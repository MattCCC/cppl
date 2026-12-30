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
From CppL Require Import NativeUnrTableBuildTruthCall NativeUnrTableRegistrationConstrain.
From CppL Require NativeKernelCheckRefinement NativeKernelSizes.
Local Opaque NativeCxxInteger.convert.
From CppL Require Import NativeUnrTableBuildTruthEntry NativeUnrTableIndexGuard NativeUnrTableBuildBoundsReturn.

From CppL Require Import NativeUnrTableBuildTruth NativeUnrTablePathOutcome.
From CppL Require NativeKernelLinearSystem NativeKernelLinearRanges NativeKernelLinearSystemMain.

Definition false_message := "an arithmetic fact must be an equality of integers".
Definition false_result E n :=
  match serve E (S n) 0 [Text (String.length false_message)] with
  | Some err => Thrown err
  | None => Normal (rejected (NativeKernelSubtractDiagnostic.malformed false_message))
  end.
Lemma false_calls : forall E a p k K M n refute,
  let c := proposition_call refute a p k in
  fetch M p = Some (enc_of_prop Syntax.PFalse) ->
  if refute then passage E [] (Running c K (State M n))
                  (Running (k (accepted VUnit)) K (State M n))
  else passage E (diagnostic_cost (S n) false_message) (Running c K (State M n))
    (ends k K (State M (diagnostic_clock E (S n) false_message)) (false_result E n)).
Proof.
  intros * Arg.
  assert (Node : fetch M (NativeCxxValue.member p F_node) = Some (VAlt 5 (VObj C_Falsity [])))
    by (eapply NativeCxxLogic.fetch_member;[exact Arg|reflexivity]).
  destruct refute;unfold c,proposition_call;nested_call;expose_source.
  all: eapply pass_peek;[exact Arg|reflexivity|expose_source];
    eapply pass_load;[exact Node|reflexivity|reflexivity|expose_source].
  - step_control. apply resting.
  - apply pass_begin. expose_source.
    repeat (eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source]).
    unfold diagnostic_cost,diagnostic_clock,false_result.
    apply pass_acquire. cbn [born memory next].
    destruct (serve E (S n) 0 [Text (String.length false_message)]) eqn:Serve.
    + apply pass_drop. refine (crossing _ _ (Action Unwind) _ _ [] _ _ (resting _ _));[exact I|intros;reflexivity].
    + expose_source.
      eapply (passage_join E [] _ _ [] _
        (report_reply E false_message ((n,Cell 0 (VPtr None))::M) (S (S n)) (Automatic n::Caller k::K) _)).
      expose_source. apply pass_leave. expose_source. step_control. apply resting.
Qed.

Lemma false_complete : forall i sigma own h k K M n refute a p ds limits G r St
    slot gen cq gq xc xg rc rg,
  let c := proposition_call refute a p k in let site := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in
  client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  builder_links a M slot gen cq gq xc xg rc rg ->
  fetch M p = Some (enc_of_prop Syntax.PFalse) ->
  completed_unit i own site first k K M n a ds limits G r
     (proposition_post refute ds limits G St Syntax.PFalse) slot gen cq gq xc xg rc rg.
Proof.
  intros * At Builder Links Input.
  set (d := if refute then n else diagnostic_clock (actual i) (S n) false_message).
  set (result := if refute then Normal (accepted VUnit) else false_result (actual i) n).
  set (cost := if refute then [] else diagnostic_cost (S n) false_message).
  assert (Go : passage (actual i) cost (Running c K (State M n)) (ends k K (State M d) result)).
  { destruct refute;[exact (false_calls _ a p k K M n true Input)|exact (false_calls _ a p k K M n false Input)]. }
  destruct (client_progress i site [] (actual_plan i) sigma own h c K M n k K (State M d) result cost
    ltac:(apply keep_course;[constructor|intros [Lost|Lost];discriminate Lost]) At Go)
    as (es & out & live & Free & Charge & Move & Done & Seen).
  exists (actual_plan i),es,sigma,live,M,d,result.
  split;[apply followed_copy;exists out;exact (conj (physical_client _ _ _ Move) (eq_trans Charge (eq_sym Free)))|].
  split;[exact Done|]. split;[exact Seen|].
  assert (Level : NativeKernelLinear.level_at M a r) by
    exact (proj1 (proj2 (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Builder))).
  split.
  { unfold result,false_result. rewrite Free. unfold cost,diagnostic_cost.
    destruct refute;[intros ex Bad;discriminate Bad|].
    destruct (serve (actual i) (S n) 0 [Text (String.length false_message)]) eqn:Serve;
      intros ex Bad _;[injection Bad as ->|discriminate Bad].
    do 3 eexists. split;[left;reflexivity|exact Serve]. }
  split;[exact (NativeKernelLinearMembers.moved_refl _ _ _ _ _ _ _ Builder)|].
  split;[unfold d,diagnostic_clock;destruct refute;[lia|destruct (serve _ _ _ _);lia]|].
  split;[|intros;exact Links].
  unfold result. unfold cost in Free. destruct refute.
  - left. exists St. split;[reflexivity|]. split;[exact Builder|]. exists 0. intros. reflexivity.
  - unfold false_result. destruct (serve (actual i) (S n) 0 [Text (String.length false_message)]) eqn:Serve.
    + split;[exact (serve_kind _ _ _ _ _ Serve)|]. split;[|exact Level].
      do 3 eexists. split;[apply asked_for;rewrite Free;left;reflexivity|exact Serve].
    + right. eexists. split;[reflexivity|]. split;[|exact Level].
      exists 6%Z,false_message. split;[lia|reflexivity].
Qed.

Theorem proposition_invoked : forall i sigma own h k K M n refute a p ds limits G r St P
    slot gen cq gq xc xg rc rg Fs,
  let c := proposition_call refute a p k in let site := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  builder_links a M slot gen cq gq xc xg rc rg ->
  fetch M p = Some (enc_of_prop P) -> root p <> a -> NativeKernelTrees.prop_fits P ->
  NativeKernelLinearSystem.admitted P -> fits_size (List.length Fs) ->
  NativeKernelLinear.eventually (fun j => Linear.facts (signature_of ds) (body_of ds) G
    (S (max_term_depth limits)) j Linear.empty Fs) St ->
  completed_unit i own site first k K M n a ds limits G r
     (proposition_post refute ds limits G St P) slot gen cq gq xc xg rc rg.
Proof.
  intros * Ow Fit At Builder Links Input Away Size Allowed Limit Prefix.
  destruct P as [T x y| | | | | |];try contradiction.
  2: exact (false_complete i sigma own h k K M n refute a p ds limits G r St
    slot gen cq gq xc xg rc rg At Builder Links Input).
  destruct T as [w s| | |];try contradiction.
  destruct (Nat.eqb w 1 && negb s) eqn:Bit.
  - apply andb_true_iff in Bit. destruct Bit as [Width Sign].
    apply Nat.eqb_eq in Width. apply negb_true_iff in Sign. subst w s.
    exact (proj1 (boolean_equation i sigma own h k K M n refute a p ds limits G r St x y
      slot gen cq gq xc xg rc rg Fs (truth_invoked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      Ow Fit At Builder Links Input Away Size Limit Prefix)).
  - assert (Direct : direct_equation refute) by (destruct refute;[exact refuted_direct|exact fact_direct]).
    exact (Direct i sigma own h k K M n a p ds limits G r St x y w s slot gen cq gq xc xg rc rg Fs
      Ow Fit At Builder Links Limit Prefix Input Away Size Bit).
Qed.
