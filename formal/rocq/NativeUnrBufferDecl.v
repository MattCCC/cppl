(* The marked declarations of the captured text. Check the element type
   and that no local type alias can change it, then use the translation
   lemmas for the two exits from the scope of each declaration. *)
From Stdlib Require Import String List ZArith Bool Arith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeKernelEncoding NativeUnrMachine NativeUnrMarks NativeUnrBufferStack.
From CppL Require NativeUnrRun NativeUnrLibrary NativeUnrSource NativeUnrMarksSurvey.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Module Survey := NativeUnrMarksSurvey.
Local Abbreviation marks := NativeUnrRun.kernel_marks.

Definition fixed_type (t : cty) :=
  match t with TyName _ [] => false | _ => true end.
Definition checked_binder (sc : scope) (b : string * cty) : bool :=
  match named_class (mk_classes marks) (snd b) with
  | None => true
  | Some n => String.eqb n "FrameBuffer" && fixed_type (snd b) &&
      match resolved kernel_names sc (snd b) with Some (RVec (RClass _)) => true | _ => false end
  end.

Theorem checked_binders : forallb (fun x =>
  member_of (fn_class (snd x)) (mk_classes marks) ||
  forallb (checked_binder (scope_of (snd x))) (function_binders (snd x))) kernel_functions = true.
Proof. vm_compute. reflexivity. Qed.

Lemma local_fixed : forall t sc env, fixed_type t = true ->
  local_type kernel_names sc env t = resolved kernel_names sc t.
Proof.
  intros t sc env. destruct t; try reflexivity.
  match goal with l : list cty |- _ => destruct l end; [discriminate|reflexivity].
Qed.

Theorem marked_local : forall j f x t n env,
  In (j,f) kernel_functions -> member_of (fn_class f) (mk_classes marks) = false ->
  In (x,t) (function_binders f) -> named_class (mk_classes marks) t = Some n ->
  n = "FrameBuffer" /\ exists c, local_type kernel_names (scope_of f) env t = Some (RVec (RClass c)).
Proof.
  intros j f x t n env Fun Client B Mark.
  pose proof (proj1 (forallb_forall _ _) checked_binders (j,f) Fun) as All.
  cbn [snd] in All. rewrite Client in All. cbn [orb] in All.
  pose proof (proj1 (forallb_forall _ _) All (x,t) B) as Check.
  unfold checked_binder in Check. cbn [snd] in Check. rewrite Mark in Check.
  apply andb_prop in Check as [H D]. apply andb_prop in H as [N Fixed].
  split; [apply String.eqb_eq; exact N|]. rewrite local_fixed by exact Fixed.
  destruct (resolved _ _ _) as [u|]; [|discriminate].
  destruct u; try discriminate. match type of D with context [match ?r with _ => _ end] => destruct r end;
    try discriminate; eexists; reflexivity.
Qed.

Section Inspection.
Context {review : traversal} {watch : monitor}.

Definition respects {A} (p : L.prog A) :=
  forall K (k : A -> command), (forall a, scoped K closed (k a)) -> scoped K closed (p k).

Lemma cleanup : client_only = false -> forall p K k, In (Automatic (root p)) K ->
  (forall r, scoped K closed (k r)) -> scoped K closed (Invoke 88 [RLoc p] k).
Proof.
  intros Client p K k H Ret. cbn [scoped]. split.
  - assert (B : mark_begins marks 88 = false) by (vm_compute; reflexivity).
    rewrite B. discriminate.
  - split; [intros _ q Eq; injection Eq as <-; exact H|].
    apply calling_valid; [unfold included; rewrite Client; reflexivity|intros; reflexivity|intros; exact I|]. split; [intros _; discriminate|exact Ret].
Qed.

End Inspection.

Section Inspection.
Context {review : traversal} {watch : monitor}.

Definition in_measurement (test : monitor) (P : Prop) :=
  match test with UntilReserve _ => P | _ => True end.

Lemma at_begin_map : forall P Q, (P -> Q) -> at_begin P -> at_begin Q.
Proof. unfold at_begin. destruct picking; auto. Qed.

Lemma object_case : forall A c (body : place -> L.prog A), all_entries = true ->
  (forall a K ret, (forall v, scoped K closed (ret v)) ->
    at_begin (c = C_Proposition -> in_measurement watch (preparing K (body (at_cell a) ret)) ->
       separate (RLoc (at_cell a))) ->
    scoped K closed (body (at_cell a) ret)) ->
  respects (Text.with_object kernel_tables marks (Some "FrameBuffer") (RVec (RClass c))
    (VVec (RClass c) []) body).
Proof.
  intros A c body All Body K k Ret.
  assert (Ctor : Text.constructor_of marks (Some "FrameBuffer") = Some 83%positive) by (vm_compute; reflexivity).
  assert (Dtor : Text.destructor_of marks (Some "FrameBuffer") = Some 88%positive) by (vm_compute; reflexivity).
  rewrite (Survey.declared_shape kernel_tables marks A _ (RVec (RClass c)) _ body k _ _ Ctor eq_refl Dtor).
  cbn [scoped]. intros a May. split.
  - intros _. exists (at_cell a). split; [reflexivity|]. split; [reflexivity|exists c; reflexivity].
  - split; [discriminate|]. apply calling_valid;
      [unfold included; rewrite (unrestricted All); reflexivity|rewrite All; discriminate|intros; exact I|].
    split; [intros _; discriminate|]. intros _. split; [exact I|].
    assert (Last : saved (Automatic a :: K)
      (Destructor (Invoke 88 [RLoc (at_cell a)] (fun _ => Cleaned)))).
    { cbn [saved]. unfold inspecting_exit. destruct exits; [split; [exists 88%positive,(at_cell a); auto|]|].
      all: intros e; exact (@cleanup review watch (unrestricted All) (at_cell a) (Unwinding e :: Automatic a :: K)
        (fun _ => Cleaned) (or_intror (or_introl eq_refl)) (fun _ => I)). }
    split; [exact Last|]. apply Body.
    + intros u. cbn [scoped tl]. split; [exact I|]. split; [exact I|].
      exact (@cleanup review watch (unrestricted All) (at_cell a) (Noexcept :: Automatic a :: K)
        (fun _ => Leave (Leave (k u))) (or_intror (or_introl eq_refl)) (fun _ => Ret u)).
    + refine (at_begin_map _ _ _ (install_rest _ _ _ _ _ May)). clear May. intros May -> Read. destruct watch as [o|addr|addr| |base| ]; [exact I| | |exact I|exact I|exact I]; intros q Eq; injection Eq as <-.
      * exact (May eq_refl _ eq_refl).
      * refine (May _ eq_refl _ eq_refl).
        split; [split; [left; left; reflexivity|eexists; reflexivity]|].
        intro r. exact (conj I (conj Last Read)).
Qed.

(* Both empty initializers produce the same empty vector. The statement
   uses the evaluator's actual environment, including any local type aliases. *)
Lemma declared_object : forall sc env kind current x t i n k, all_entries = true ->
  named_class (mk_classes marks) t = Some n ->
  (n = "FrameBuffer" /\ exists c, local_type kernel_names sc (Text.declared env) t = Some (RVec (RClass c))) ->
  is_reference t = false -> i = INone \/ i = IBrace [] ->
  (forall env', (linked env -> linked env') -> respects (k env')) ->
  respects (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks
    sc kind current env (SDecl t x i) k).
Proof.
  intros sc env kind current x t i n k All Mark [-> [c Ty]] Ref Init Body K k0 Ret.
  rewrite (Survey.declaration_text _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mark Ref Init Ty).
  destruct Init as [-> | ->]; apply object_case; [exact All| |exact Ret|exact All| |exact Ret].
  all: intros a K' ret Done _; apply Body; [intro; apply linked_cons; [assumption|exact I]|exact Done].
Qed.

End Inspection.

Section Inspection.
Context {review : inspection} {watch : monitor}.

Lemma object_branch : forall A c (body : place -> L.prog A),
  (forall a K ret, (forall v, scoped K closed (ret v)) ->
    (c = C_Proposition -> in_measurement watch (preparing K (body (at_cell a) ret)) ->
       separate (RLoc (at_cell a))) ->
    scoped K closed (body (at_cell a) ret)) ->
  respects (Text.with_object kernel_tables marks (Some "FrameBuffer") (RVec (RClass c))
    (VVec (RClass c) []) body).
Proof.
  intros A c body Body. refine (@object_case review watch A c body eq_refl _). intros a K ret Done Fresh.
  apply Body; [exact Done|]. destruct watch; exact Fresh.
Qed.

End Inspection.

Section Inspection.
Context {review : inspection} {watch : monitor}.

(* The constructor-only inspection and all ordinary scans retain the
   original introduction rule. The paired scan uses object_branch. *)
Definition through_birth m :=
  match m with UntilReserve a => UntilFacts a | _ => m end.
Lemma object_at : forall A c (body : place -> L.prog A),
  (forall a, (c = C_Proposition -> @separate (through_birth watch) (RLoc (at_cell a))) ->
    @respects review (through_birth watch) A (body (at_cell a))) ->
  @respects review (through_birth watch) A
    (Text.with_object kernel_tables marks (Some "FrameBuffer") (RVec (RClass c))
       (VVec (RClass c) []) body).
Proof.
  intros A c body Body. refine (@object_branch review (through_birth watch) A c body _). intros a K ret Done Fresh.
  apply Body; [intros Eq; apply (Fresh Eq); destruct watch; exact I|exact Done].
Qed.

Theorem object_scope : forall A c (body : place -> L.prog A),
  (forall p, respects (body p)) ->
  respects (Text.with_object kernel_tables marks (Some "FrameBuffer") (RVec (RClass c))
    (VVec (RClass c) []) body).
Proof. intros A c body B. refine (@object_branch review watch A c body _). intros a K ret Done _. apply B. exact Done. Qed.

Lemma declaration_linked : forall sc env kind current x t i n k,
  named_class (mk_classes marks) t = Some n ->
  (n = "FrameBuffer" /\ exists c, local_type kernel_names sc (Text.declared env) t = Some (RVec (RClass c))) ->
  is_reference t = false -> i = INone \/ i = IBrace [] ->
  (forall env', (linked env -> linked env') -> respects (k env')) ->
  respects (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks
    sc kind current env (SDecl t x i) k).
Proof. intros. eapply (@declared_object review watch); [reflexivity|..]; eassumption. Qed.

Theorem declaration_scope : forall j f env kind current x t i n k,
  In (j,f) kernel_functions -> member_of (fn_class f) (mk_classes marks) = false ->
  In (x,t) (function_binders f) -> named_class (mk_classes marks) t = Some n ->
  is_reference t = false -> i = INone \/ i = IBrace [] ->
  (forall env', respects (k env')) ->
  respects (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks
    (scope_of f) kind current env (SDecl t x i) k).
Proof.
  intros j f env kind current x t i n k Fun Client B Mark Ref Init Body.
  exact (declaration_linked _ _ _ _ _ _ _ _ _ Mark
    (marked_local _ _ _ _ _ (Text.declared env) Fun Client B Mark) Ref Init (fun ls _ => Body ls)).
Qed.

End Inspection.
