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
From CppL Require Import NativeUnrTableBuildNormalPair NativeUnrTableBuildFactCompare
  NativeUnrTableBuildBoundsReturn NativeUnrTablePathGuard.
From CppL Require NativeKernelLiteral NativeUnrBufferStack.

Definition not_literal t := exists j value,
  enc_of_term t = VObj C_Term [(F_node,VAlt j value)] /\ has_type (RClass C_Literal) value = false.
Definition normalized_pair M f l d r := normal_slot d r (normal_slot f l M).
Local Abbreviation box f := (expression_pointer f).

Lemma values_after_tests : forall E refute a p n f d lhs rhs M K,
  let N := normal_slot f lhs M in
  f < d -> not_literal rhs -> not_literal lhs ->
  passage E [] (Running (boolean_rhs refute a p n f (RVal (normalized rhs))) (Automatic f :: K) (State N d))
    (Running (eq_command refute a p n) K (State M (S (S (S d))))).
Proof.
  intros * Early (j & right & R & NotR) (u & left & L & NotL).
  set (B := normalized_pair M f lhs d rhs).
  assert (X : lookup d B = Some (Cell 0 (normalized rhs))) by apply NativeCxxHeapLogic.lookup_cons_eq.
  assert (Y : lookup f B = Some (Cell 0 (normalized lhs))).
  { unfold B,normalized_pair,normal_slot. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
    apply NativeCxxHeapLogic.lookup_cons_eq. }
  assert (Node : fetch B (NativeCxxValue.member (box d) F_node) = Some (VAlt j right)).
  { unfold fetch. change (root _) with d. rewrite X. unfold normalized. rewrite R. reflexivity. }
  destruct refute; expose_source;apply pass_begin;expose_source.
  all: eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  all: do 2 (eapply pass_load;[exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ X)|reflexivity|reflexivity|expose_source]).
  all: eapply pass_part;[exact X|reflexivity|expose_source].
  all: eapply pass_load;[exact Node|reflexivity|reflexivity|expose_source].
  all: rewrite NotR;expose_source;apply pass_begin;expose_source.
  all: eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  all: apply pass_leave;expose_source.
  all: assert (Plain : NativeUnrMarks.iterator_here NativeUnrRun.kernel_marks division_scope
       (EId "lhs" []) = false) by (vm_compute; reflexivity).
  all: rewrite Plain;expose_source.
  all: do 2 (eapply pass_load;[exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Y)|reflexivity|reflexivity|expose_source]).
  all: eapply pass_part;[exact Y|reflexivity|expose_source].
  all: assert (Other : fetch B (NativeCxxValue.member (box f) F_node) = Some (VAlt u left))
    by (unfold fetch;change (root _) with f;rewrite Y;unfold normalized;rewrite L;reflexivity).
  all: eapply pass_load;[exact Other|reflexivity|reflexivity|expose_source].
  all: rewrite NotL;expose_source;apply pass_begin;expose_source.
  all: eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  all: do 3 (apply pass_leave;expose_source);apply resting.
Qed.

From CppL Require Import NativeUnrTableBuildDiffer NativeUnrTableBuildNormalized.

Definition at_comparison i first own M n refute a p k K x y :=
  exists cl tau held f events,
    let q := equality_part p cl in let N := eq_store M n q 1 false in
    let cmd := eq_command refute a p n in let F := equality_frame n (Caller k::K) in
    fetch M q = Some (eq_value 1 false x y) /\ n < f /\
    walk NativeUnrBufferEndpoint.point event non_table_step first events (at_host i tau own held cmd F) /\
    client_at i (at_host i tau own held cmd F) (tau,Running cmd F (State N f)).

Lemma compare_position_from_source : forall i sigma own h k K M n refute a p ds limits G r St x y
    slot gen cq gq xc xg rc rg Fs cl hist tau held f d lhs rhs,
  let c := proposition_call refute a p k in let site := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in let P := Syntax.PEq (Syntax.TInt 1 false) x y in
  let q := equality_part p cl in let N := eq_store M n q 1 false in
  let L := normal_slot f lhs N in let F := Automatic f :: equality_frame n (Caller k::K) in
  let cmd := boolean_rhs refute a p n f (RVal (normalized rhs)) in
  let target := (tau,Running cmd F (State L d)) in let last := at_host i tau own held cmd F in
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M p = Some (enc_of_prop P) -> root p <> a -> NativeKernelTrees.prop_fits P ->
  fetch M q = Some (eq_value 1 false x y) -> S n < f -> f < d ->
  followed first hist last -> through_call i site (table_reply i (turn (actual i))) hist target ->
  client_at i last target -> not_literal rhs -> not_literal lhs ->
  (builder_links a M slot gen cq gq xc xg rc rg -> fits_size (List.length Fs) ->
  NativeKernelLinear.eventually (fun j => Linear.facts (signature_of ds) (body_of ds) G
    (S (max_term_depth limits)) j Linear.empty Fs) St ->
  completed_unit i own site first k K M n a ds limits G r
     (proposition_post refute ds limits G St P) slot gen cq gq xc xg rc rg) /\
  (forall events, walk NativeUnrBufferEndpoint.point event non_table_step first events last ->
    at_comparison i first own M n refute a p k K x y).
Proof.
  intros * Ow Fit At Builder Input Away Size EqObj Early Later Walk Run Last NotR NotL.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Obj).
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj Low) as Older. change (a < n) in Older.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Input Low) as Back.
  set (J := equality_frame n (Caller k :: K)).
  set (t := S (S (S d))).
  pose proof (values_after_tests (actual i) refute a p n f d lhs rhs N J Later NotR NotL) as Text.
  destruct (client_progress i site hist (turn (actual i)) tau own held cmd F L d
    (fun _ => eq_command refute a p n) J (State N t) (Normal (RVal VUnit)) [] Run Last Text)
    as (es & out & live & Cost & Paid & Step & End & Here).
  split.
  2: { intros events Client. exists cl,tau,live,t,(events ++ out).
       split;[exact EqObj|]. split;[unfold t;lia|].
       exact (conj (walks_together _ _ _ Client _ _ Step) Here). }
  intros Links Limit Prefix.
  pose proof (follow_part _ _ _ _ _ _ Walk (physical_client _ _ _ Step) (eq_trans Paid (eq_sym Cost))) as Whole.
  destruct (prefix_count _ _ _ _ _ _ Prefix) as (Acc & Room).
  assert (Max : (Z.of_nat (3 * List.length Fs + 1) <= 3 * 2 ^ 63)%Z).
  { unfold fits_size in Limit. rewrite Nat2Z.inj_add,Nat2Z.inj_mul. lia. }
  assert (Compare : comparison_invoked refute) by (destruct refute;[exact goal_compare|exact fact_compare]).
  eapply (compared_operands i sigma own h k K M n refute a p ds limits G r St 1 false x y
    slot gen cq gq xc xg rc rg q t (3 * List.length Fs));
    [exact Compare|exact Ow|exact Fit|exact At|exact Builder|exact Input|exact Away|exact Size|
     exact Room|exact Max|exact EqObj|exact Away|exact Back|exact Older|unfold t;lia|].
  eapply (equality_lhs i site first (turn (actual i)) (hist ++ es) tau own live k K M n refute a p q t
    ds limits G r St x y 1 false slot gen cq gq xc xg rc rg (3 * List.length Fs));
    [exact Ow|exact Fit|apply followed_copy;exact Whole|exact End|exact Here|exact Builder|exact Links|
     exact Older|exact Acc|exact Room|rewrite Nat2Z.inj_add in Max;lia|exact EqObj|exact Away|exact Back|exact (proj1 (proj2 Size))|exact (proj1 Size)].
Qed.

Lemma compare_position : forall i sigma own h k K M n refute a p ds limits G r St x y
    slot gen cq gq xc xg rc rg Fs cl hist tau held f d lhs rhs,
  let c := proposition_call refute a p k in let site := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in let P := Syntax.PEq (Syntax.TInt 1 false) x y in
  let q := equality_part p cl in let N := eq_store M n q 1 false in
  let L := normal_slot f lhs N in let F := Automatic f :: equality_frame n (Caller k::K) in
  let cmd := boolean_rhs refute a p n f (RVal (normalized rhs)) in
  let target := (tau,Running cmd F (State L d)) in let last := at_host i tau own held cmd F in
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G r St -> builder_links a M slot gen cq gq xc xg rc rg ->
  fetch M p = Some (enc_of_prop P) -> root p <> a -> NativeKernelTrees.prop_fits P ->
  fetch M q = Some (eq_value 1 false x y) -> S n < f -> f < d ->
  followed first hist last -> through_call i site (table_reply i (turn (actual i))) hist target ->
  client_at i last target -> not_literal rhs -> not_literal lhs ->
  (fits_size (List.length Fs) ->
  NativeKernelLinear.eventually (fun j => Linear.facts (signature_of ds) (body_of ds) G
    (S (max_term_depth limits)) j Linear.empty Fs) St ->
  completed_unit i own site first k K M n a ds limits G r
     (proposition_post refute ds limits G St P) slot gen cq gq xc xg rc rg) /\
  (forall events, walk NativeUnrBufferEndpoint.point event non_table_step first events last ->
    at_comparison i first own M n refute a p k K x y).
Proof.
  intros * Ow Fit At Builder Links Input Away Size EqObj Early Later Walk Run Last NotR NotL.
  destruct (compare_position_from_source i sigma own h k K M n refute a p ds limits G r St x y
    slot gen cq gq xc xg rc rg Fs cl hist tau held f d lhs rhs Ow Fit At Builder
    Input Away Size EqObj Early Later Walk Run Last NotR NotL) as (Finish & Position).
  exact (conj (Finish Links) Position).
Qed.

Lemma compare_after_tests : forall i sigma own h k K M n refute a p ds limits G r St x y
    slot gen cq gq xc xg rc rg Fs cl hist tau held f d lhs rhs,
  let c := proposition_call refute a p k in let site := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in let P := Syntax.PEq (Syntax.TInt 1 false) x y in
  let q := equality_part p cl in let N := eq_store M n q 1 false in
  let L := normal_slot f lhs N in let F := Automatic f :: equality_frame n (Caller k::K) in
  let cmd := boolean_rhs refute a p n f (RVal (normalized rhs)) in
  let target := (tau,Running cmd F (State L d)) in let last := at_host i tau own held cmd F in
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G r St -> builder_links a M slot gen cq gq xc xg rc rg ->
  fetch M p = Some (enc_of_prop P) -> root p <> a -> NativeKernelTrees.prop_fits P ->
  fits_size (List.length Fs) ->
  NativeKernelLinear.eventually (fun j => Linear.facts (signature_of ds) (body_of ds) G
    (S (max_term_depth limits)) j Linear.empty Fs) St ->
  fetch M q = Some (eq_value 1 false x y) -> S n < f -> f < d ->
  followed first hist last -> through_call i site (table_reply i (turn (actual i))) hist target ->
  client_at i last target -> not_literal rhs -> not_literal lhs ->
  completed_unit i own site first k K M n a ds limits G r
     (proposition_post refute ds limits G St P) slot gen cq gq xc xg rc rg /\
  (forall events, walk NativeUnrBufferEndpoint.point event non_table_step first events last ->
    at_comparison i first own M n refute a p k K x y).
Proof.
  intros * Ow Fit At Builder Links Input Away Size Limit Prefix EqObj Early Later Walk Run Last NotR NotL.
  destruct (compare_position i sigma own h k K M n refute a p ds limits G r St x y
    slot gen cq gq xc xg rc rg Fs cl hist tau held f d lhs rhs Ow Fit At Builder Links
    Input Away Size EqObj Early Later Walk Run Last NotR NotL) as (Finish & Position).
  exact (conj (Finish Limit Prefix) Position).
Qed.
