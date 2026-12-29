(* A whole-object destination cannot be obtained through the implicit
   this of an assignment or by assigning to a member. Recover the exact
   lexical name even when an unrelated reference member is in scope. *)
From Stdlib Require Import String List Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxMachine NativeCxxSemantics NativeCxxTyping NativeKernelProgram NativeKernelSourceDispatch
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrMarks NativeUnrBufferJoin
  NativeUnrBufferStack NativeUnrBufferDecl NativeUnrBufferPrograms NativeUnrBufferTableScope
  NativeUnrBufferDispatch NativeUnrBufferDirect NativeUnrBufferPremiseText.
From CppL Require NativeUnrRun NativeUnrLibrary NativeUnrSource NativeCxxTokens NativeCxxProgramTokens.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module S := NativeUnrSource.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation evaluate := (S.eval kernel_names kernel_global kernel_layout kernel_tables marks).

Definition binder_case (i : positive) x (b : string * cty) :=
  if String.eqb x (fst b) && is_reference (snd b) then
    Pos.eqb i 497 && (String.eqb x "quotient" || String.eqb x "rest")
  else true.
Definition whole_name i f e :=
  match e with
  | EAssign (EId x []) _ =>
      negb (member_of x (reference_fields kernel_tables)) &&
        forallb (binder_case i x) (function_binders f)
  | _ => true end.
Definition assignments (row : positive * func) :=
  at_heap_level (snd row) || forallb (whole_name (fst row) (snd row))
    (function_expressions (snd row)).
Lemma all_assignments : forallb assignments kernel_functions = true.
Proof. vm_compute. reflexivity. Qed.

Definition no_ref v :=
  match v with VRef _ => false | _ => true end.
Definition value_fields v :=
  match v with VObj _ fs => forallb (fun p => no_ref (snd p)) fs | _ => true end.
Lemma plain_fields :
  forallb (fun p => value_fields (snd p)) (PM.elements kernel_constants) = true /\
  forallb (fun p => value_fields (snd p)) (PM.elements (nm_enumerators kernel_names)) = true.
Proof. vm_compute. now split. Qed.

Lemma outside_fields : forall m sc x v,
  forallb (fun p => value_fields (snd p)) (PM.elements m) = true ->
  scoped_lookup (look m) sc x = Some v -> value_fields v = true.
Proof.
  intros * Test. unfold scoped_lookup. apply (NativeCxxProgramTokens.first_some_forall _ _ _ (fun y => value_fields y = true)).
  intros a w Get. exact (proj1 (forallb_forall _ _) Test _ (table_case _ _ _ _ Get)).
Qed.

Lemma simple_site : forall j f a b, kernel_function j = Some f ->
  In (EAssign a b) (function_expressions f) -> whole_name j f (EAssign a b) = true.
Proof.
  intros * Found Site. unfold kernel_function in Found.
  destruct (table_lookup _ kernel_functions) as [g|] eqn:Look; [|discriminate].
  destruct (at_heap_level g) eqn:Level; [discriminate|]. injection Found as ->.
  pose proof (proj1 (forallb_forall _ _) all_assignments (j,f) (lookup_in _ _ _ _ Look)) as Pass.
  unfold assignments in Pass. cbn [snd fst] in Pass. rewrite Level in Pass.
  exact (proj1 (forallb_forall _ _) Pass _ Site).
Qed.

Definition only_outputs (i : positive) x :=
  i = 497%positive /\ (x = "quotient" \/ x = "rest").
Lemma binder_ref : forall i f x b,
  whole_name i f (EAssign (EId x []) b) = true ->
  forall t, In (x,t) (function_binders f) -> is_reference t = true -> only_outputs i x.
Proof.
  intros * Site t Here Ref. apply andb_prop in Site as [_ Test].
  pose proof (proj1 (forallb_forall _ _) Test _ Here) as B.
  unfold binder_case in B. cbn [fst snd] in B. rewrite String.eqb_refl, Ref in B.
  change (Pos.eqb i 497 && (String.eqb x "quotient" || String.eqb x "rest") = true) in B.
  rewrite andb_true_iff, orb_true_iff, Pos.eqb_eq, !String.eqb_eq in B. exact B.
Qed.

Definition direct_address f i env a p :=
  O.whole p -> exists x, a = EId x [] /\ binding_at env x p /\
    (forall t, In (x,t) (function_binders f) -> is_reference t = true -> only_outputs i x).

Section Inspection.
Context {review : traversal} {watch : monitor}.

Definition name_result env x r :=
  match r with
  | RVal v => value_fields v = true
  | RLoc p => member_of x (reference_fields kernel_tables) = false ->
              O.whole p -> binding_at env x p
  | RMove _ => True
  end.

Definition name_origin env x r :=
  match r with
  | RVal v => value_fields v = true
  | RLoc p => member_of x (reference_fields kernel_tables) = false ->
              binding_at env x p \/ exists q f, intern kernel_names x = Some f /\ p = NativeCxxValue.member q f
  | RMove _ => True
  end.

Lemma variable_origin : forall sc env x K k,
  (forall r, name_origin env x r -> scoped K closed (k r)) ->
  scoped K closed (S.variable_named kernel_names kernel_global kernel_tables sc env x k).
Proof.
  intros * Ret. unfold S.variable_named.
  destruct (assoc x env) as [l|] eqn:Bound.
  - destruct l; try exact I; apply Ret; intros _; left; eexists; [left|right]; exact Bound.
  - destruct (existsb _ _).
    + destruct (S.this_place env) as [p|], (intern kernel_names x) as [f|] eqn:Field; try exact I.
      destruct (member_of _ _) eqn:Ref.
      * cbn [S.field_access L.sequel L.peek L.done scoped]. intro v. apply receiver_peek. intro. destruct v;
          apply fresh_scope, Ret; cbn [name_origin]; rewrite Ref; discriminate.
      * apply Ret. intros _. right. exists p,f. now split.
    + destruct (enumerator _ _ _) as [v|] eqn:E.
      * apply Ret. exact (outside_fields _ _ _ _ (proj2 plain_fields) E).
      * destruct (scoped_lookup _ _ _) as [v|] eqn:G; [|exact I].
        apply Ret. exact (outside_fields _ _ _ _ (proj1 plain_fields) G).
Qed.

Lemma variable_result : forall sc env x K k,
  (forall r, name_result env x r -> scoped K closed (k r)) ->
  scoped K closed (S.variable_named kernel_names kernel_global kernel_tables sc env x k).
Proof.
  intros * Ret. apply variable_origin. intros [v|p|p] Origin;apply Ret;try exact Origin.
  intros Simple Whole. destruct (Origin Simple) as [Here|(q & f & _ & ->)];[exact Here|].
  exact (False_rect _ (O.inner_place _ _ _ _ Whole)).
Qed.

Lemma value_field_path : forall env x r f K k,
  name_result env x r ->
  (forall z, (forall p, z = RLoc p -> exists q, p = NativeCxxValue.member q f) -> scoped K closed (k z)) ->
  scoped K closed (S.field_access false f r k).
Proof.
  intros * Name Ret. destruct r as [v|p|p].
  - destruct v; try exact I. cbn [name_result value_fields] in Name.
    cbn [S.field_access]. destruct (field_get f _) as [w|] eqn:Value; [|exact I].
    pose proof (proj1 (forallb_forall _ _) Name _ (NativeCxxTokens.field_get_in _ _ _ Value)) as F.
    destruct w; try discriminate F; apply Ret; intros q Eq; discriminate.
  - apply Ret. intros q Eq. injection Eq as <-. now exists p.
  - apply Ret. intros q Eq. discriminate.
Qed.

Lemma value_field_result : forall env x r f K k,
  name_result env x r ->
  (forall z, (forall p, z = RLoc p -> ~ O.whole p) -> scoped K closed (k z)) ->
  scoped K closed (S.field_access false f r k).
Proof.
  intros * Name Ret. apply (value_field_path _ _ _ _ _ _ Name).
  intros z Inner. apply Ret. intros p Eq. destruct (Inner p Eq) as [q ->]. apply O.inner_place.
Qed.

Lemma arrow_result : forall r K k,
  (forall p, scoped K closed (k (RLoc p))) ->
  scoped K closed (S.arrow (arrows kernel_tables) r k).
Proof.
  intros * Ret. unfold S.arrow, L.sequel.
  apply read_scope. intro v. destruct v; try solve [apply pointee_scope; exact Ret].
  destruct (for_class _ _) eqn:Look; [|exact I].
  apply ordinary_call; [eapply ordinary_user; [|exact Look]; destruct review; vm_compute; reflexivity|].
  intro a. apply pointee_scope. exact Ret.
Qed.

Theorem whole_destination : forall i f a b env K k,
  kernel_function i = Some f -> In (EAssign a b) (function_expressions f) ->
  (forall r, (forall p, r = RLoc p -> direct_address f i env a p) -> scoped K closed (k r)) ->
  scoped K closed (evaluate (scope_of f) env a k).
Proof.
  intros * Found Site Ret.
  destruct (destination_name _ _ _ a Found Site eq_refl) as [(x & slot & Name)|[-> ->]].
  - destruct a; try discriminate Name.
    + match goal with args : list cty |- _ => destruct args; [|discriminate Name] end.
      cbn [named_slot] in Name. destruct (String.eqb _ _) eqn:Test; [discriminate|].
      injection Name as -> <-. cbn [S.eval]. rewrite Test.
      pose proof (simple_site _ _ _ _ Found Site) as Binders.
      apply variable_result. intros r Result. apply Ret. intros p -> Whole.
      exists x. split; [reflexivity|]. split.
      * apply Result; [|exact Whole]. apply andb_prop in Binders as [Fields _].
        now apply negb_true_iff in Fields.
      * exact (binder_ref _ _ _ _ Binders).
    + destruct a; try discriminate Name.
      match goal with args : list cty |- _ => destruct args; [|discriminate Name] end.
      cbn [named_slot] in Name. unfold field_slot in Name.
      destruct (member_of _ _) eqn:Ref; [discriminate|].
      destruct (intern _ _) as [f'|] eqn:Field; [|discriminate].
      destruct (String.eqb _ _) eqn:Test; [discriminate|].
      injection Name as -> <-. cbn [S.eval]. rewrite Test,Field,Ref. unfold L.sequel.
      apply variable_result. intros r Result. apply (value_field_result _ _ _ _ _ _ Result).
      intros z Inner. apply Ret. intros p Eq Whole. exact (False_rect _ (Inner p Eq Whole)).
  - assert (Mark : iterator_here marks (scope_of f) (EId "entry" []) = false).
    { assert (Eq : option_map (fun f => iterator_here marks (scope_of f) (EId "entry" []))
        (kernel_function 299) = Some false) by (vm_compute; reflexivity).
      rewrite Found in Eq. exact (f_equal (fun o => match o with Some b => b | _ => true end) Eq). }
    cbn [S.eval]. rewrite Mark. unfold L.sequel.
    apply variable_scope. intros r. apply arrow_result. intro q.
    apply Ret. intros p Eq Whole. injection Eq as <-. exfalso. exact (O.inner_place _ _ _ _ Whole).
Qed.
End Inspection.
