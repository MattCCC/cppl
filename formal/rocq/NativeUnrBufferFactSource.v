(* The count read by check_under. Keep the two reads of the local
   pointer made by arrow and pointee distinct, then the read of the
   vector. No evaluation order or allocation answer is fixed here. *)
From Stdlib Require Import List String Bool ZArith Arith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeKernelEncoding NativeUnrTarget
  NativeUnrHost NativeUnrMachine NativeUnrMarks NativeUnrPlatforms NativeUnrEveryPlatform
  NativeUnrAdaptive NativeUnrBufferJoin NativeUnrBufferInput NativeUnrBufferCalls NativeUnrBufferBuild
  NativeUnrBufferLogic NativeUnrBufferAccess NativeUnrBufferEndpoint NativeUnrBufferStack NativeUnrScope.
From CppL Require NativeUnrRun NativeUnrSource NativeUnrLibrary NativeUnrMarksSurvey NativeCxxLogic.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Module Survey := NativeUnrMarksSurvey.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Definition under_scope := Scope [""] "" "kernel/src/check.cpp" [].
Definition facts_type := TyName "FrameBuffer" [TyName "Proposition" []].
Definition field_expr := EArrow (EId "arithmetic" []) "facts".
Definition count_expr := ECall (EMember field_expr "size") [].
Definition reserve_expr := ECall (EMember (EId "facts" []) "reserve") [count_expr].
Local Abbreviation evaluate :=
  (Text.eval kernel_names kernel_global kernel_layout kernel_tables marks under_scope).

(* Retain adjacency: the two statements have the same continuation
   as in the actual SSeq, with no intervening statement. *)
Fixpoint sites (s : stmt) : list (stmt * stmt) :=
  match s with
  | SSeq (SDecl t "facts" i) (SSeq b tail) => (SDecl t "facts" i,b) :: sites tail
  | SSeq a b | SIf _ _ _ a b => sites a ++ sites b
  | SBlock a | STry a _ => sites a
  | _ => []
  end.

Theorem under_text :
  match kernel_function 321 with
  | Some f => (fn_name f, scope_of f, match fn_body f with
      | Some body => sites body | None => [] end)
  | None => ("",under_scope,[])
  end = ("check_under",under_scope,[(SDecl facts_type "facts" INone,SExpr reserve_expr)]).
Proof. vm_compute. reflexivity. Qed.

Theorem under_element : forall env, local_type kernel_names under_scope env facts_type =
  Some (RVec (RClass C_Proposition)).
Proof. intros. reflexivity. Qed.

Lemma field_eval : forall env t a k,
  assoc "arithmetic" env = Some (LObj t a) ->
  evaluate env field_expr k =
    Text.arrow (arrows kernel_tables) (RLoc a)
      (fun r => Text.field_access false F_facts r k).
Proof.
  intros env t a k A. unfold field_expr.
  cbn [Text.eval]. unfold L.sequel, Text.variable_named. rewrite A.
  reflexivity.
Qed.

Lemma reserve_eval : forall env u p k,
  assoc "facts" env = Some (LObj u p) ->
  evaluate env reserve_expr k =
  evaluate env field_expr (fun r => L.read r (fun v =>
    L.observe MSize v (fun n => Invoke 95 [RLoc p; RVal n] k))).
Proof.
  intros env u p k F. unfold reserve_expr.
  rewrite (Survey.method_text kernel_names kernel_global kernel_layout kernel_tables marks
    under_scope env _ _ _ "FrameBuffer" k).
  - cbn [Text.eval]. unfold L.sequel, Text.variable_named. rewrite F. reflexivity.
  - cbn [Text.object_class]. rewrite F. reflexivity.
Qed.

Definition rows xs := VVec (RClass C_ArithmeticFact) xs.
Definition reads := [Action Access; Action Access; Action Access].

Lemma vector_node : forall path v xs, path_get path v = Some (rows xs) ->
  In (rows xs) (O.nodes v).
Proof.
  induction path as [|st path IH]; intros v xs Look; cbn [path_get] in Look.
  - injection Look as ->. apply O.nodes_self.
  - destruct (step_get st v) as [w|] eqn:Step; [|discriminate].
    destruct (O.nodes_step_get _ _ _ Step _ (IH w xs Look)) as [I|(a & b & Eq)];
      [exact I|discriminate].
Qed.

Lemma count_path : forall i v path xs, evidence_of i = Some v ->
  path_get path v = Some (rows xs) ->
  fact_count i (RClass C_Proposition) (Z.of_nat (List.length xs)).
Proof.
  intros i v path xs Ev Look. split; [reflexivity|].
  exists v, xs. exact (conj Ev (conj (vector_node _ _ _ Look) eq_refl)).
Qed.

(* This is an actual interval of the client execution. In addition to
   the value passed to reserve it preserves sigma, the stack, the store,
   the set of held cells and every grant. *)
Theorem reserve_reads : forall i pi sigma env u p t a q xs k K s,
  assoc "facts" env = Some (LObj u p) ->
  assoc "arithmetic" env = Some (LObj t a) ->
  fetch (memory s) a = Some (VPtr (Some q)) ->
  fetch (memory s) (NativeCxxValue.member q F_facts) = Some (rows xs) ->
  along i pi (sigma, Running (evaluate env reserve_expr k) K s) reads
    (sigma, Running (Invoke 95 [RLoc p; RVal (VSize (List.length xs))] k) K s).
Proof.
  intros i pi sigma env u p t a q xs k K s F A Ptr Vec.
  rewrite (reserve_eval _ _ _ _ F), (field_eval _ _ _ _ A).
  refine (along_app i pi _ [Action Access] _ [Action Access;Action Access] _ _ _).
  - eapply along_one; [cbn [Text.arrow L.sequel L.read L.load NativeUnrMachine.step perform];
      rewrite Ptr; reflexivity|reflexivity|intros; split; reflexivity].
  - refine (along_app i pi _ [Action Access] _ [Action Access] _ _ _).
    + eapply along_one; [cbn [Text.arrow L.pointee L.sequel L.read L.load NativeUnrMachine.step perform];
        rewrite Ptr; reflexivity|reflexivity|intros; split; reflexivity].
    + eapply along_one; [cbn [Text.field_access L.done L.read L.load NativeUnrMachine.step perform];
        rewrite Vec; reflexivity|reflexivity|intros; split; reflexivity].
Qed.

Definition element := RClass C_Proposition.
Definition empty := VVec element [].
Definition cleanup (p : place) := Destructor (Invoke 88 [RLoc p] (fun _ => Cleaned)).
Definition with_facts env p := ("facts", LObj (RVec element) p) :: env.
Definition following env p (tail : links -> L.prog control) (finish : control -> command) :=
  fun _ : rv => tail (with_facts env p)
    (fun c => Leave (Enter Noexcept (Invoke 88 [RLoc p] (fun _ => Leave (Leave (finish c)))))).
Definition opening kind current env tail finish :=
  Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks under_scope kind current env
    (SDecl facts_type "facts" INone) (fun ls =>
      Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks under_scope kind current ls
        (SExpr reserve_expr) tail) finish.

Lemma opening_shape : forall kind current env tail finish,
  opening kind current env tail finish =
  Begin empty (fun p => Invoke 83 [RLoc p] (fun _ =>
    Enter (cleanup p) (evaluate (with_facts env p) reserve_expr (following env p tail finish)))).
Proof.
  intros kind current env tail finish. unfold opening.
  assert (Mark : named_class (mk_classes marks) facts_type = Some "FrameBuffer") by (vm_compute; reflexivity).
  rewrite (Survey.declaration_text _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mark eq_refl
    (or_introl eq_refl) (under_element _)).
  lazymatch goal with |- _ = ?rhs =>
  change (Text.with_object kernel_tables marks (Some "FrameBuffer") (RVec element) empty
    (fun p => Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks under_scope
      kind current (with_facts env p) (SExpr reserve_expr) tail) finish = rhs) end.
  assert (Ctor : Text.constructor_of marks (Some "FrameBuffer") = Some 83%positive) by (vm_compute; reflexivity).
  assert (Dtor : Text.destructor_of marks (Some "FrameBuffer") = Some 88%positive) by (vm_compute; reflexivity).
  rewrite (Survey.declared_shape kernel_tables marks control _ (RVec element) _ _ _ _ _ Ctor eq_refl Dtor).
  reflexivity.
Qed.

Definition opening_events := [BeginCell empty; Action Control; Action Control; Action Control].
Definition ready_to_read sigma env tail finish K s : drawing :=
  let p := at_cell (next s) in
  (sigma,Running (evaluate (with_facts env p) reserve_expr (following env p tail finish))
    (cleanup p :: Automatic (next s) :: K) (born empty s)).

Lemma opening_course : forall i pi sigma kind current env tail finish K s,
  course drawing reply event count (stepping i) pi
    (sigma,Running (opening kind current env tail finish) K s)
    opening_events (ready_to_read sigma env tail finish K s).
Proof.
  intros. rewrite opening_shape. unfold opening_events.
  eapply Go; [eapply step_here; reflexivity|].
  eapply Go; [eapply step_here; reflexivity|].
  rewrite (entered_member 83 birth _ birth_marked).
  eapply Go; [eapply step_here; reflexivity|].
  eapply Go; [eapply step_here; reflexivity|]. constructor.
Qed.

Definition before_reserve sigma env tail finish K s (xs : list value) : drawing :=
  let p := at_cell (next s) in
  (sigma,Running (Invoke 95 [RLoc p; RVal (VSize (List.length xs))] (following env p tail finish))
    (cleanup p :: Automatic (next s) :: K) (born empty s)).

Definition arithmetic_rows env s xs :=
  exists t a q, assoc "arithmetic" env = Some (LObj t a) /\
    fetch (memory s) a = Some (VPtr (Some q)) /\
    fetch (memory s) (NativeCxxValue.member q F_facts) = Some (rows xs).

Lemma fetched_after_begin : forall s p v, bounded s -> fetch (memory s) p = Some v ->
  fetch (memory (born empty s)) p = Some v.
Proof.
  intros s p v Bound Fetch.
  assert (Below : NativeCxxLogic.below (next s) (memory s)).
  { intros a c L. exact (Bound _ (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ L))). }
  cbn [born memory]. rewrite NativeCxxLogic.fetch_there; [exact Fetch|].
  exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Fetch Below)).
Qed.

Theorem fact_course : forall i pi sigma kind current env tail finish K s xs,
  bounded s -> arithmetic_rows env s xs ->
  course drawing reply event count (stepping i) pi
    (sigma,Running (opening kind current env tail finish) K s)
    (opening_events ++ reads) (before_reserve sigma env tail finish K s xs).
Proof.
  intros i pi sigma kind current env tail finish K s xs Bound (t & a & q & A & Ptr & Vec).
  eapply course_app; [exact (opening_course i pi sigma kind current env tail finish K s)|].
  exact (proj1 (reserve_reads i pi sigma (with_facts env (at_cell (next s))) (RVec element)
    (at_cell (next s)) t a q xs (following env (at_cell (next s)) tail finish)
    (cleanup (at_cell (next s)) :: Automatic (next s) :: K) (born empty s) eq_refl A
    (fetched_after_begin _ _ _ Bound Ptr) (fetched_after_begin _ _ _ Bound Vec))).
Qed.

Lemma same_destination : forall i pi d es y,
  course drawing reply event count (stepping i) pi d es y ->
  forall z, course drawing reply event count (stepping i) pi d es z -> y = z.
Proof.
  intros i pi d es y C. induction C as [d|d e d' es y S _ IH]; intros z D.
  - inversion D. reflexivity.
  - inversion D as [|? ? x ? ? Step Rest]; subst.
    rewrite S in Step. injection Step as <-. exact (IH _ Rest).
Qed.

(* Project just what reserve_origin asks about the final command. *)
Definition counted i (d : drawing) :=
  match snd d with
  | Running (Invoke 95 [RLoc p;n] _) _ s =>
      forall t xs z, fetch (memory s) p = Some (VVec t xs) -> asks_for s n z -> fact_count i t z
  | _ => True
  end.

Theorem measured : forall i pi sigma kind current env tail finish K s xs v path d,
  bounded s -> arithmetic_rows env s xs -> evidence_of i = Some v ->
  path_get path v = Some (rows xs) ->
  course drawing reply event count (stepping i) pi
    (sigma,Running (opening kind current env tail finish) K s) (opening_events ++ reads) d ->
  counted i d.
Proof.
  intros i pi sigma kind current env tail finish K s xs v path d Bound Rows Ev Node Run.
  pose proof (same_destination _ _ _ _ _ (fact_course i pi sigma kind current env tail finish K s xs Bound Rows)
    _ Run) as Eq. subst d.
  cbn [counted before_reserve snd]. intros t ys z Vec [l Ask].
  cbn [born memory] in Vec. rewrite fetch_auto_top in Vec. unfold empty in Vec.
  injection Vec as <- _. injection Ask as _ <-. exact (count_path _ _ _ _ Ev Node).
Qed.

(* Remaining source coverage is a backwards question. Where did the
   current call come from, and where did the pointer at that declaration
   come from? No capacity, count conversion, choice or temporal memory
   equality at the end of the interval is assumed. *)
Definition from_facts i d :=
  exists pi sigma kind current env tail finish K s G xs v path,
    let start := (sigma, Running (opening kind current env tail finish) K s) in
    led i G start /\ arithmetic_rows env s xs /\
    evidence_of i = Some v /\ path_get path v = Some (rows xs) /\
    course drawing reply event count (stepping i) pi start (opening_events ++ reads) d.

Definition reserve_sites := forall i sigma G p n k K s,
  owed i -> NativeUnrKernelMembers.fit (environment i) ->
  led i G (sigma, Running (Invoke 95 [RLoc p;n] k) K s) -> object_place G p ->
  from_facts i (sigma, Running (Invoke 95 [RLoc p;n] k) K s).

Theorem from_facts_counted : client_sites -> forall i d, owed i ->
  NativeUnrKernelMembers.fit (environment i) -> from_facts i d -> counted i d.
Proof.
  intros Sites i d Ow Fit (pi & sigma & kind & current & env & tail & finish & K & s & G & xs & v & path &
    Le & Rows & Ev & Node & Run).
  destruct (prefix_at_clients Sites i G _ Ow Fit Le) as [((_ & _ & Bound & _) & _) _].
  exact (measured i pi sigma kind current env tail finish K s xs v path d Bound Rows Ev Node Run).
Qed.

Theorem origin_from_sites : client_sites -> reserve_sites -> reserve_origin.
Proof.
  intros Sites Sources i sigma G p n k K s t xs z Ow Fit Le Obj Vec Ask.
  pose proof (Sources _ _ _ _ _ _ _ _ Ow Fit Le Obj) as Source.
  exact (from_facts_counted Sites i _ Ow Fit Source t xs z Vec Ask).
Qed.

Theorem source_stays : client_sites -> reserve_sites -> stays.
Proof. intros Sites Source. exact (clients_stay Sites (origin_from_sites Sites Source)). Qed.

Theorem after_fact_source : client_sites -> reserve_sites -> m7 host.
Proof. intros Sites Source. exact (after_clients Sites (origin_from_sites Sites Source)). Qed.
