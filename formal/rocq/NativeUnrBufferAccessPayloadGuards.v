(* The successful comparison guards in check_under protect the exact
   binder or dereferenced premise read at the following push. *)
From Stdlib Require Import List String Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeCxxInteger
  NativeCxxSyntax NativeCxxLogic NativeCxxOperands NativeCxxParser NativeCxxTyping NativeCxxSemantics
  NativeKernelProgram NativeKernelEncoding NativeKernelSourceDispatch NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrMarks NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferEndpoint NativeUnrBufferReview NativeUnrBufferStack
  NativeUnrBufferDefinitions NativeUnrBufferActive NativeUnrBufferVisible NativeUnrBufferLinks
  NativeUnrBufferPermissions NativeUnrBufferDistance NativeUnrBufferCalls NativeUnrBufferInput
  NativeUnrBufferAccessTransfer NativeUnrBufferAccessBuiltins NativeUnrBufferAccessGrant NativeUnrBufferProjections
  NativeUnrBufferAccessSteps NativeUnrBufferAccessControl NativeUnrBufferAccessPlans
  NativeUnrBufferAccessPayload NativeUnrBufferAccessPayloadSites
  NativeUnrBufferAccessPayloadSnapshot NativeUnrBufferAccessPayloadEquality.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrRun NativeUnrBufferWholeUses
  NativeUnrBufferSize NativeUnrMarksSurvey NativeUnrBufferSelector.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Module W := NativeUnrBufferWholeUses.
Local Abbreviation enter := (NativeUnrHost.entered captured).

Section Guards.
Context {refs : reference_policy} {focus : prefix_kind}.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation reads := (read_place i a).
Local Abbreviation results := (permitted_value i a).
Local Abbreviation catch := (NativeUnrBufferDistance.catches i a n).
Local Abbreviation at_heap := (on_heap i a n).

Local Ltac ordinary := apply heap_step;
  [intros unused []|intro; exact I|intros s E pick ev y Mem Heap Step; cbn [perform] in Step].

Lemma heap_choose : forall M K k, (forall v, at_heap M K (k v)) -> at_heap M K (Choose k).
Proof. intros * Next. ordinary. injection Step as _ <-. exact (Next _ (tick s) Mem). Qed.
Lemma heap_remember : forall M K k, at_heap M K (k M) -> at_heap M K (Remember k).
Proof. intros * Next. unfold Remember. ordinary. rewrite Mem in Step. injection Step as _ <-. exact (Next _ Mem). Qed.
Lemma heap_unchanged : forall M K k, at_heap M K k -> at_heap M K (Unchanged M k).
Proof.
  intros * Next. ordinary. destruct (heap_same _ _); injection Step as _ <-;
    [exact (Next _ Mem)|apply no_stop].
Qed.

Lemma read_comparison : forall M K x y k, results x -> results y ->
  (forall b, at_heap M K (k b)) -> at_heap M K (L.equality x y k).
Proof.
  intros * X Y Next. unfold L.equality.
  repeat lazymatch goal with
    | |- at_heap _ _ (L.done _ _) => apply Next
    | |- at_heap _ _ (L.fault _ _) => apply heap_fault
    | |- at_heap _ _ (L.given _ ?u _) => destruct u; [apply Next|apply heap_fault]
    | |- at_heap _ _ (L.same_pointer ?p ?q _) =>
        destruct p,q; try solve [apply Next]; unfold L.same_pointer
    | |- at_heap _ _ (L.sequel (L.peek _) _ _) =>
        apply heap_peek; [exact (X _ (O.nodes_self _))|intros _ _];
        apply heap_peek; [exact (Y _ (O.nodes_self _))|intros _ _];
        first [apply Next|destruct (same_place _ _); [apply Next|apply heap_fault]]
    | |- at_heap _ _ (match ?t with _ => _ end _) => destruct t
    end.
Qed.

Lemma compared_right : forall M K x y k, results x -> results y ->
  (forall b, (b = true -> payload y) -> at_heap M K (k b)) ->
  at_heap M K (L.equality x y k).
Proof.
  intros * X Y Next. destruct (equality_right x y) as [Tree|[->| ->]].
  - apply read_comparison; [exact X|exact Y|]. intro. apply Next. exact (fun _ => Tree).
  - apply Next. discriminate.
  - apply heap_fault.
Qed.
Definition compared_term env deep rhs :=
  L.unsequenced (L.Operand NativeCxxOperands.Action false false
    (evaluated check_scope env (watched_term deep rhs))).

Definition select_operands (rs : list rv) : L.prog rv :=
  match rs with
  | [r;q] => L.sequel (L.read r) (fun u => L.sequel (L.read q)
      (fun v => L.sequel (L.binary BEq u v) (fun w => L.done (RVal w))))
  | _ => L.fault Control
  end.

Definition inverted r k :=
  Text.truth (casts kernel_tables) r (fun t =>
    Text.truth (casts kernel_tables) (RVal (VBool (negb t))) k).

Definition rejected deep := EUn UNot (EBin BEq (watched_term deep false) (watched_term deep true)).

Lemma test_program : forall env deep k,
  evaluated check_scope env (rejected deep) (fun r => Text.truth (casts kernel_tables) r k) =
  Choose (fun code => L.in_any_order code
    [compared_term env deep false; compared_term env deep true]
    select_operands (fun b => inverted b k)).
Proof. intros env [] k; reflexivity. Qed.

Lemma parent_place : forall env deep rhs,
  (forall k, evaluated check_scope env (watched_term deep rhs) k = Stuck Control) \/
  exists b, source_binding env (parent_name deep rhs) b.
Proof.
  intros *.
  destruct (assoc (parent_name deep rhs) env) as [[| | | |]|] eqn:Bound.
  1-2: right; eexists _,_; first [left; exact Bound|right; exact Bound].
  all: left; intro k; destruct deep,rhs; unfold evaluated;
    cbn [watched_term Text.eval]; unfold Text.variable_named; rewrite Bound; reflexivity.
Qed.

Definition readable env deep := forall rhs b, source_binding env (parent_name deep rhs) b -> reads b.

Lemma remember_operand : forall M K env deep rhs k,
  catch K -> readable env deep ->
  (forall b q, source_binding env (parent_name deep rhs) b ->
    selected_term M b deep = Some q -> reads q -> at_heap M K (k (RLoc q))) ->
  at_heap M K (L.act (compared_term env deep rhs) k).
Proof.
  intros * Catch Read Next. apply heap_remember.
  destruct (parent_place env deep rhs) as [Bad|(b & Bound)].
  - change (at_heap M K (evaluated check_scope env (watched_term deep rhs)
      (fun r => Unchanged M (k r)))). rewrite Bad. apply heap_fault.
  - eapply operand_at; [exact Catch|exact (Read _ _ Bound)|exact Bound|].
    intros q At Right. apply heap_unchanged. exact (Next _ _ Bound At Right).
Qed.

Theorem compared_operands : forall M K env deep code k,
  catch K -> readable env deep ->
  (forall y p q, source_binding env (parent_name deep true) y ->
    selected_term M y deep = Some q -> reads p -> reads q ->
    at_heap M K (select_operands [RLoc p;RLoc q] k)) ->
  at_heap M K (L.in_any_order code [compared_term env deep false;compared_term env deep true]
    select_operands k).
Proof.
  intros * Catch Read Next. unfold L.in_any_order. cbn [List.length NativeCxxOperands.indexed].
  assert (D : code mod 2 = 0 \/ code mod 2 = 1)
    by (pose proof (Nat.mod_upper_bound code 2 ltac:(lia)); lia).
  cbn [NativeCxxOperands.ordered]. destruct D as [-> | ->]; cbn [NativeCxxOperands.taken_out];
    rewrite Nat.mod_1_r; cbn [NativeCxxOperands.taken_out L.each].
  - apply remember_operand; [exact Catch|exact Read|]. intros x p _ _ Rp.
    apply remember_operand; [exact Catch|exact Read|]. intros y q Bound Q Rq.
    exact (Next y p q Bound Q Rp Rq).
  - apply remember_operand; [exact Catch|exact Read|]. intros y q Bound Q Rq.
    apply remember_operand; [exact Catch|exact Read|]. intros x p _ _ Rp.
    exact (Next y p q Bound Q Rp Rq).
Qed.

Theorem accepted_projection : forall M K env deep k,
  catch K -> readable env deep ->
  at_heap M K (k true) ->
  (forall y q v, source_binding env (parent_name deep true) y ->
    selected_term M y deep = Some q -> reads q -> fetch M q = Some v ->
    payload v -> at_heap M K (k false)) ->
  at_heap M K (evaluated check_scope env (rejected deep)
    (fun r => Text.truth (casts kernel_tables) r k)).
Proof.
  intros * Catch Read Reject Success. rewrite test_program.
  apply heap_choose. intro code. apply compared_operands; [exact Catch|exact Read|].
  intros y p q Bound Q Rp Rq. apply heap_load; [exact Rp|]. intros u _ U.
  apply heap_load; [exact Rq|]. intros v Fetch V.
  apply compared_right; [exact U|exact V|]. intros [] Tree.
  - exact (Success y q v Bound Q Rq Fetch (Tree eq_refl)).
  - exact Reject.
Qed.

(* The marked size and push_back methods both start by reading the
   receiver. At that step a whole receiver is covered by the grant. *)
Lemma member_reads : forall M K j p rs k body,
  mark_member NativeUnrRun.kernel_marks j = true ->
  enter j (RLoc p :: rs) = Load p body ->
  ready_command payload M (Load p body) ->
  (forall v, fetch M p = Some v -> at_heap M (Caller k :: K) (body v)) ->
  at_heap M K (Invoke j (RLoc p :: rs) k).
Proof.
  intros * Member Entry Ready Next s <- G sigma Try.
  destruct (continue_command _ _ _ _ _ _ _ _ Try (fun q H => match H with end) I)
    as (m & E & pick & ev & y & Le & Step & Pending).
  injection Step as _ <-. rewrite Entry in Pending.
  set (H := ghosted G (Running (Invoke j (RLoc p::rs) k) K s)) in *.
  set (c := Running (Load p body) (Caller k::K) s) in *.
  assert (Away : ~ access_at i a (H,(sigma,c))).
  { intro Hit. destruct (current_access _ _ _ _ _ _ _ Hit) as [No (q & [-> Whole] & Eq)].
    apply (No Ready). rewrite <- Eq. unfold H, ghosted, O.after.
    rewrite (member_not_new _ Member), Member.
    cbn [O.grant O.grant_of O.grants hd fst O.receiver O.cell_of].
    now rewrite (proj2 (O.wholeb_whole p) Whole). }
  apply (fewer _ _ _ _ _ _ _ (Nat.lt_le_incl _ _ Le)) in Pending.
  destruct (continue_prefix _ _ _ _ _ _ Pending Away I) as (m' & D & choice & e & z & Lt & St & More).
  apply (fewer _ _ _ _ _ _ _ (Nat.lt_le_incl _ _ Lt)) in More.
  unfold c in St. cbn [NativeUnrMachine.step perform] in St.
  destruct (fetch (memory s) p) as [v|] eqn:Read;
    [|injection St as _ <-; exact (no_stop _ _ _ _ _ _ More)].
  specialize (Next v eq_refl).
  destruct v; injection St as _ <-;
    first [exact (no_stop _ _ _ _ _ _ More)|exact (Next s eq_refl _ _ More)].
Qed.

Lemma size_here : forall M K p k, (forall d, at_heap M K (k (RVal (VSize d)))) ->
  at_heap M K (Invoke 89 [RLoc p] k).
Proof.
  intros * Next.
  eapply member_reads with (body:=fun v => L.observe MSize v (fun w => Return (RVal w))).
  - reflexivity.
  - rewrite (entered_member _ _ _ NativeUnrBufferSize.size_marked). reflexivity.
  - intros v _. destruct v; try exact I. destruct t; exact I.
  - intros v _. cbn [L.observe]. destruct (size_of v); [apply heap_return, Next|apply heap_fault].
Qed.

Lemma size_source : forall M K env k,
  (forall d, at_heap M K (k (RVal (VSize d)))) ->
  at_heap M K (evaluated check_scope env (ECall (EMember (EId "locals" []) "size") []) k).
Proof.
  intros * Next.
  destruct (W.direct_value check_scope env (EId "locals" []) eq_refl) as
    [Bad|(x & p & Eq & Bound & Class & Get)].
  - unfold evaluated in Bad |- *. cbn [Text.eval]. unfold L.sequel. rewrite Bad. apply heap_fault.
  - unfold evaluated in Get |- *.
    rewrite (NativeUnrMarksSurvey.method_text _ _ _ _ _ _ _ _ _ _ _ _ Class),Get.
    exact (size_here M K p k Next).
Qed.

Lemma checked_assumption : forall M K env b q v k, catch K -> reads b ->
  source_binding env "implication" b -> selected_term M b true = Some q ->
  fetch M q = Some v -> payload v ->
  (forall w, results w -> payload w -> at_heap M K (k (RVal w))) ->
  at_heap M K (evaluated check_scope env assumption_term k).
Proof.
  intros * Catch Read Bound Selection Fetch Tree Next.
  change (at_heap M K (evaluated check_scope env (watched_term true true)
    (fun r => evaluated check_scope env (ECall (EMember (EId "locals" []) "size") [])
      (fun count => Text.constructed kernel_layout kernel_tables (RClass 82%positive) true
        [r;count] (fun w => k (RVal w)))))).
  eapply operand_at; [exact Catch|exact Read|exact Bound|].
  intros p At Right. rewrite Selection in At. injection At as <-.
  apply size_source. intro d. apply heap_load; [exact Right|]. intros u Get Good.
  rewrite Fetch in Get. injection Get as <-. apply heap_copy; [exact Catch|].
  change (at_heap M K (L.given Construct
    (coerce kernel_layout conversion_depth (RClass 82%positive) (VInit [v;VSize d]))
    (fun w => k (RVal w)))).
  destruct (coerce _ _ _ _) as [w|] eqn:Convert; [|apply heap_fault].
  apply Next.
  - eapply permitted_conversion; [exact Convert|]. apply initial_values.
    constructor; [exact Good|]. constructor; [|constructor].
    apply O.every_leaf; [reflexivity|exact I].
  - exact (assumption_payload _ _ _ _ Tree Convert).
Qed.

End Guards.

Module Selection := NativeUnrBufferSelector.AtSelection.
Definition receiver (deep : bool) := if deep then "assumptions" else "locals".
Definition item (deep : bool) := if deep then assumption_term else watched_term false true.
Definition push_checked deep :=
  ECall (EMember (EId (receiver deep) []) "push_back") [item deep].
Definition guarded_statements deep err tail :=
  SSeq (SIf false SSkip (CExpr (rejected deep)) (SBlock (SReturn (Some err))) SSkip)
    (SSeq (SExpr (push_checked deep)) tail).

(* From the #321 body, skip only the local introduction declaration
   and its null check in the two introduction branches. *)
Definition introduction_suffix (deep : bool) :=
  match Selection.before (if deep then 16 else 15) with
  | SIf _ _ _ (SBlock body) _ => Selection.pick_after 2 body
  | _ => SSkip end.
Lemma introduction_sites : forall deep,
  exists fn args tail, introduction_suffix deep = guarded_statements deep (ECall fn args) tail.
Proof. intros []; eexists _,_,_; reflexivity. Qed.

Section Statements.
Context {refs : reference_policy} {focus : prefix_kind}.
Variable i : invocation.
Variable a n : nat.
Variable z : O.ghost * drawing.
Local Abbreviation known := (locals z i a check_scope).
Local Abbreviation catch := (NativeUnrBufferDistance.catches i a n).
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation at_heap := (on_heap i a n).
Local Abbreviation safe := (protects i a n).
Local Abbreviation run :=
  (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables
    NativeUnrRun.kernel_marks check_scope Selection.source_kind None).

Lemma readable_locals : forall env deep, known env -> readable i a env deep.
Proof.
  intros * [_ Rights] rhs p (t & [Bound|Bound]);
    pose proof (Rights _ _ Bound) as Local; cbn [local_right] in Local;
    assert (Name : W.named check_scope (parent_name deep rhs) = false)
      by (destruct deep,rhs; reflexivity); rewrite Name in Local.
  - exact (writable_read _ _ _ Local).
  - exact Local.
Qed.

Definition method_number (deep : bool) := if deep then 97%positive else 96%positive.

Lemma selected_push : forall M K env deep b q v k, catch K -> known env ->
  source_binding env (parent_name deep true) b -> selected_term M b deep = Some q ->
  fetch M q = Some v -> payload v ->
  (forall p r, handle i z p -> gives r -> safe_operand r ->
    (forall u, read_operand M r u -> payload u) ->
    at_heap M K (Invoke (method_number deep) [RLoc p;r] k)) ->
  at_heap M K (evaluated check_scope env (push_checked deep) k).
Proof.
  intros * Catch Locals Bound Select Fetch Tree Next.
  pose proof (readable_locals env deep Locals true b Bound) as Read.
  assert (Named : W.named check_scope (receiver deep) = true) by (destruct deep; reflexivity).
  unfold push_checked.
  destruct (W.direct_value check_scope env (EId (receiver deep) []) Named) as
    [Bad|(x & p & Eq & Receiver & Class & Get)].
  - unfold evaluated in Bad |- *. cbn [Text.eval]. unfold L.sequel. rewrite Bad. apply heap_fault.
  - injection Eq as <-.
    pose proof (local_handle _ _ _ _ _ _ _ Locals Named Receiver) as Handle.
    unfold evaluated in Get |- *.
    rewrite (NativeUnrMarksSurvey.method_text _ _ _ _ _ _ _ _ _ _ _ _ Class),Get.
    destruct deep.
    + change (at_heap M K (evaluated check_scope env assumption_term
        (fun r => Text.marked_method kernel_layout kernel_tables NativeUnrRun.kernel_marks
          "FrameBuffer" "push_back" (RLoc p) [r] k))).
      eapply checked_assumption; [exact Catch|exact Read|exact Bound|exact Select|exact Fetch|exact Tree|].
      intros w Good Shape. exact (Next p (RVal w) Handle Good I
        (fun u (Eq : u = w) => eq_rect_r payload Shape Eq)).
    + change (at_heap M K (evaluated check_scope env (watched_term false true)
        (fun r => Text.marked_method kernel_layout kernel_tables NativeUnrRun.kernel_marks
          "FrameBuffer" "push_back" (RLoc p) [r] k))).
      eapply operand_at; [exact Catch|exact Read|exact Bound|]. intros r At Right.
      rewrite Select in At. injection At as <-.
      assert (Path : safe_operand (RLoc q)).
      { unfold selected_term in Select. destruct (selected_at M b); [|discriminate Select].
        injection Select as <-. unfold safe_operand,NativeCxxValue.member,extend.
        cbn [NativeCxxValue.path]. intro Eq. symmetry in Eq. now apply app_cons_not_nil in Eq. }
      refine (Next p (RLoc q) Handle Right Path _).
      intros u GetU. cbn [read_operand] in GetU. rewrite Fetch in GetU. now injection GetU as <-.
Qed.

Local Abbreviation run_in :=
  (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables
    NativeUnrRun.kernel_marks check_scope).
Theorem guarded_push_in : forall kind cur env deep fn args tail K k ret, known env -> catch K ->
  safe K (L.then_
    (run_in kind cur env (SBlock (SReturn (Some (ECall fn args)))) (fun _ => L.done CNext))
    (run_in kind cur env (SSeq (SExpr (push_checked deep)) tail) k) ret) ->
  (forall p r s, handle i z p -> gives r -> safe_operand r ->
    (forall v, read_operand (memory s) r v -> payload v) ->
    excludes i a n (Running (Invoke (method_number deep) [RLoc p;r]
      (fun _ => run_in kind cur env tail k ret)) K s)) ->
  safe K (run_in kind cur env (guarded_statements deep (ECall fn args) tail) k ret).
Proof.
  intros * Locals Catch Reject Next s.
  assert (Safe : at_heap (memory s) K
    (evaluated check_scope env (rejected deep) (fun r => Text.truth (casts kernel_tables) r
      (fun bad => L.then_
        (if bad then run_in kind cur env (SBlock (SReturn (Some (ECall fn args)))) (fun _ => L.done CNext)
         else L.done CNext)
        (run_in kind cur env (SSeq (SExpr (push_checked deep)) tail) k) ret)))).
  { apply accepted_projection; [exact Catch|exact (readable_locals _ _ Locals)|intros t _; apply Reject|].
    intros b q v Bound Select _ Fetch Tree.
    eapply selected_push; [exact Catch|exact Locals|exact Bound|exact Select|exact Fetch|exact Tree|].
    intros p r Held Good Shape All t Mem. apply Next; [exact Held|exact Good|exact Shape|].
    rewrite Mem. exact All. }
  exact (Safe s eq_refl).
Qed.

Theorem guarded_push : forall env deep fn args tail K k ret, known env -> catch K ->
  safe K (evaluated check_scope env (ECall fn args)
    (fun r => Text.finish kernel_layout Selection.source_kind r ret)) ->
  (forall p r s, handle i z p -> gives r -> safe_operand r ->
    (forall v, read_operand (memory s) r v -> payload v) ->
    excludes i a n (Running (Invoke (method_number deep) [RLoc p;r]
      (fun _ => run env tail k ret)) K s)) ->
  safe K (run env (guarded_statements deep (ECall fn args) tail) k ret).
Proof. exact (guarded_push_in Selection.source_kind None). Qed.

End Statements.
