From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableLogic NativeUnrTableSearch
  NativeUnrTablePicks NativeUnrTablePickedHost NativeUnrTableRangeSteps NativeUnrTableBuilder NativeUnrTableBirth
  NativeUnrTableArguments NativeUnrTableClientPath NativeUnrTableRegistrationConstrain
  NativeUnrTablePathStep NativeUnrTableBuildPrefix.
From CppL Require NativeUnrSource NativeUnrRun NativeUnrMarks NativeUnrBufferEndpoint NativeUnrBufferHost
  NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees Linear.
Import BodySteps ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class
  NativeUnrMarks.table_entry NativeUnrMarks.given_here.
From CppL Require Import NativeUnrTableBuildProposition NativeUnrTableBuildEqualityInputs
  NativeUnrTableBuildValue NativeUnrTableBuildLinks NativeUnrTableBuildOperand NativeUnrTableBuildRunFinish
  NativeUnrTableBuildEmpty NativeUnrTableBuildText NativeUnrTableSubtractText NativeUnrTableValueLookup
  NativeUnrTableRegistrationNext NativeUnrTablePathRanges NativeUnrTablePathCoverage NativeUnrTablePathRepeat
  NativeUnrTableBuildPrefixFlow NativeUnrTableRegistrationInput.
From CppL Require NativeUnrTableStack NativeKernelLinearMembers Syntax.
Local Abbreviation charged := NativeUnrTableStack.charged.
From CppL Require Import NativeUnrTableBuildFactOperands NativeUnrTableBuildFactReturn
  NativeUnrTableBuildEntry NativeUnrTableBuildRemainder NativeUnrTablePathConvertText NativeUnrTableRegistrationBound.
From CppL Require Import NativeUnrTableBuildNormalPair NativeUnrTablePathGuard NativeUnrTablePathReturn.
From CppL Require NativeUnrBufferStack.
Local Abbreviation actual_plan i := (turn (actual i)).
From CppL Require Import NativeUnrTableBuildTruthTests NativeUnrTableBuildNormalCompare NativeUnrTableBuildFactCompare
  NativeUnrTableBuildNormalized NativeUnrTableBuildDiffer NativeUnrTableBuildQuotient
  NativeUnrTableTree NativeUnrTablePathEqualityCall.
From CppL Require NativeKernelLiteral.
Local Abbreviation box f := (expression_pointer f).
Local Abbreviation eq_frames n K := (NativeUnrTableBuildFactOperands.equality_frame n K).
From CppL Require Import NativeUnrTableBuildTruthCall NativeUnrTableRegistrationConstrain.
From CppL Require NativeKernelCheckRefinement NativeKernelSizes.
Local Opaque NativeCxxInteger.convert.
Definition holds_heap M (n : nat) h := (n,Cell 0 (VBool h))::M.
Definition truth_env a p n :=
  [("holds",LObj (RInt KBool) (at_cell n));("condition",LRef (RClass C_Term) p);
   ("this",LRef RAny (at_cell a))].
Definition truth_start := Eval vm_compute in match kernel_function 439 with
  | Some f => match fn_body f with Some (SBlock b) => b | _ => SSkip end
  | _ => SSkip end.
Definition truth_exit c := then_ (done c) (done CNext)
    (fun z => NativeUnrSource.returned division_kind z (fun u => Leave (Return u))).
Definition truth_body a p n :=
  run_statement division_kind None (truth_env a p n) truth_start (fun _ => done CNext) truth_exit.
Definition truth_local n k K := Automatic n::Caller k::K.

Lemma truth_enter : forall E a p k K M n t h,
  fetch M p = Some (enc_of_term t) ->
  passage E [] (Running (ask_truth a p h k) K (State M n))
    (Running (truth_body a p n) (truth_local n k K) (State (holds_heap M n h) (S n))).
Proof.
  intros * Arg. unfold ask_truth. nested_call. expose_source.
  eapply pass_peek;[exact Arg|reflexivity|expose_source].
  apply pass_begin. rewrite NativeCxxInteger.convert_in_kind by (destruct h;reflexivity). apply resting.
Qed.

Definition prim_env a p n :=
  ("primitive",LObj RPtr (at_cell (S (S n)))) :: truth_env a p n.
Definition prim_tail := Eval vm_compute in match truth_start with
  | SSeq _ (SSeq _ rest) => rest | _ => SSkip end.
Definition prim_body a p n := run_statement division_kind None (prim_env a p n) prim_tail
  (fun _ => done CNext) (fun u => Leave (truth_exit u)).
Definition prim_heap M n h addr :=
  (S (S n),Cell 0 (VPtr addr)) :: holds_heap M n h.
Definition prim_frames n k K := Automatic (S (S n)) :: truth_local n k K.
Definition prim_part p cl j := extend (generation cl) (NativeCxxValue.member p F_node) (PAlt j).

Lemma prim_enter : forall E a p k K M n t h cl j val,
  let addr := if has_type (RClass C_Prim) val then Some (prim_part p cl j) else None in
  root p < n -> lookup (root p) M = Some cl -> current p cl = true ->
  fetch M p = Some (enc_of_term t) ->
  enc_of_term t = VObj C_Term [(F_node,VAlt j val)] -> has_type (RClass C_Literal) val = false ->
  passage E [] (Running (ask_truth a p h k) K (State M n))
    (Running (prim_body a p n) (prim_frames n k K) (State (prim_heap M n h addr) (S (S (S n))))).
Proof.
  intros * Back At Live Arg Shape Nonlit.
  assert (Node : fetch (holds_heap M n h) (NativeCxxValue.member p F_node) = Some (VAlt j val)).
  { unfold holds_heap. rewrite NativeCxxLogic.fetch_there by (change (root p <> n);lia).
    eapply NativeCxxLogic.fetch_member;[rewrite Shape in Arg;exact Arg|reflexivity]. }
  assert (Slot : lookup (root (NativeCxxValue.member p F_node)) (holds_heap M n h) = Some cl).
  { unfold holds_heap. rewrite NativeCxxHeapLogic.lookup_cons_ne by (change (root p <> n);lia). exact At. }
  eapply (passage_join E [] _ _ [] _ (truth_enter E a p k K M n t h Arg)).
  expose_source. eapply pass_load;[exact Node|reflexivity|reflexivity|expose_source].
  rewrite Nonlit. expose_source. apply pass_begin. expose_source.
  eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  apply pass_leave. expose_source. eapply pass_load;[exact Node|reflexivity|reflexivity|expose_source].
  unfold addr. destruct (has_type (RClass C_Prim) val).
  - expose_source. eapply pass_part;[exact Slot|exact Live|expose_source]. apply pass_begin. apply resting.
  - expose_source. apply pass_begin. apply resting.
Qed.

Theorem truth_finish : forall i sigma own h k K M n a p ds limits G r St term holds mark
    plan pre picks entry ret F L f prior price t result slot gen cq gq xc xg rc rg,
  let c := ask_truth a p holds k in let site := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in
  let J := F ++ Caller k :: K in let cfg := ends ret F (State L f) prior in
  let node := (picks,ends ret J (State L f) prior) in
  let point := response_point (actual i) picks own entry ret J prior 0 in
  owed i -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M p = Some (enc_of_term term) -> root p <> a -> NativeKernelTrees.term_fits term ->
  n <= mark ->
  (exists cmd frame0 frames heap clock, S mark < clock /\
    passage (actual i) [] (Running (ask_truth a p holds Return) [] (State M n))
      (Running cmd (frame0::frames) (State heap clock))) ->
  copy_walk (actual i) first pre point -> through_call i site (table_reply i plan) pre node ->
  client_at i point node -> scope_on mark (snd node) ->
  passage (actual i) price cfg (ends Return [] t result) ->
  (result = Normal (accepted VUnit) -> builder_links a (memory t) slot gen cq gq xc xg rc rg) ->
  completed_unit i own site first k K M n a ds limits G r
     (truth_post ds limits G St term holds) slot gen cq gq xc xg rc rg.
Proof.
  intros * Ow At Builder Input Away Size Older Intro Copy Run Seen Scope Exit Kept.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Obj).
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj Low) as Earlier.
  eapply (scoped_unit_at mark i sigma own h k K M n a 439%positive [RLoc p;RVal (VBool holds)]
    ds limits G r _ plan pre picks entry ret F L f prior price t result);
    [exact Ow|exact At| |exact Intro|exact Copy|exact Run|exact Seen|lia|exact Scope|exact Exit|exact Kept].
  intro E. exact (NativeKernelCheckRefinement.truth_holds ds limits G E M n a r St (RLoc p) term holds
    Low Earlier Builder Input Away Size).
Qed.

From CppL Require Import NativeUnrTableIndexGuard.

Definition lit_part p cl := prim_part p cl 1.
Definition lit_heap M n h p cl := eq_memory (holds_heap M n h) (S n) (lit_part p cl).
Definition lit_frames n k K := Automatic (S n)::truth_local n k K.
Definition impossible_call a := Invoke 459 [RLoc (at_cell a);RVal (enc_expression [] 0);RVal (V_wide 1)].
Definition truth_reply (ret : rv -> command) :=
  forall ok v, let r := RVal (VExp RUnit (RClass C_CoreError) ok v) in ret r = Leave (Leave (Return r)).

Lemma lit_enter : forall E a p k K M n w s z h cl fields,
  let N := lit_heap M n h p cl in let F := lit_frames n k K in
  root p < n -> lookup (root p) M = Some cl -> current p cl = true ->
  fetch M p = Some (enc_of_term (Syntax.Lit w s z)) -> fits_wide z ->
  fetch N (at_cell a) = Some (VObj C_Builder fields) ->
  exists ret, truth_reply ret /\
    let ok := Bool.eqb (negb (Z.eqb z 0)) h in
    let cmd := if ok then ret (accepted VUnit) else impossible_call a ret in
    passage E [] (Running (ask_truth a p h k) K (State M n))
    (Running cmd F (State N (if ok then S (S (S n)) else S (S (S (S n)))))).
Proof.
  intros * Back At Live Arg Size Builder.
  set (V := VObj C_Literal [(F_type,type_value w s);(F_value,V_wide z)]).
  assert (Node : fetch (holds_heap M n h) (NativeCxxValue.member p F_node) = Some (VAlt 1 V)).
  { unfold holds_heap. rewrite NativeCxxLogic.fetch_there by (change (root p <> n);lia).
    eapply NativeCxxLogic.fetch_member;[exact Arg|reflexivity]. }
  assert (Slot : lookup (root (NativeCxxValue.member p F_node)) (holds_heap M n h) = Some cl).
  { unfold holds_heap. rewrite NativeCxxHeapLogic.lookup_cons_ne by (change (root p <> n);lia). exact At. }
  assert (Number : fetch N (NativeCxxValue.member (lit_part p cl) F_value) = Some (V_wide z)).
  { unfold N,lit_heap,eq_memory. rewrite NativeCxxLogic.fetch_there by (change (root p <> S n);lia).
    assert (Get : fetch (holds_heap M n h) (lit_part p cl) = Some V).
    { eapply NativeCxxLogic.fetch_extend;[exact Slot|exact Node|reflexivity]. }
    eapply NativeCxxLogic.fetch_member;[exact Get|reflexivity]. }
  assert (Flag : fetch N (at_cell n) = Some (VBool h)).
  { unfold N,lit_heap,eq_memory. rewrite NativeCxxLogic.fetch_there by (change (n <> S n);lia).
    exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
  destruct (Z.eqb z 0) eqn:Zero, h.
  2,3: exists (fun u => Leave (Leave (Return u))).
  1,4: eexists.
  all: split.
  2,4,6,8: cbv zeta;
    eapply (passage_join E [] _ _ [] _ (truth_enter E a p k K M n _ _ Arg));
    expose_source; eapply pass_load;[exact Node|reflexivity|reflexivity|expose_source];
    eapply pass_part;[exact Slot|exact Live|expose_source]; apply pass_begin; expose_source;
    eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source];
    apply pass_order; intro digit; cbv beta; binary_arguments; expose_source; apply pass_remember; expose_source;
    do 2 (eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source]);
    eapply pass_load;[exact Number|reflexivity|reflexivity|expose_source];
    change (Z.max 128 32) with 128%Z;
    rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind z) Size)),
      (NativeCxxInteger.convert_in_kind (KI 128) 0 eq_refl);
    expose_source; apply pass_unchanged;[reflexivity|expose_source]; eapply pass_load;[exact Flag|reflexivity|reflexivity|expose_source];
    rewrite Zero;expose_source; do 2 rewrite NativeCxxInteger.convert_in_kind by reflexivity;
    expose_source;first [apply resting|
      apply pass_order;intro pick;cbv beta;binary_arguments;expose_source;
      eapply pass_peek;[exact Builder|reflexivity|expose_source];
      rewrite NativeCxxInteger.convert_in_kind by reflexivity;apply resting].
  all: intros [] v;reflexivity.
Qed.
