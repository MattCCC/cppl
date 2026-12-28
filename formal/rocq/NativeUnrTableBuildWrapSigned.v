From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTableCompared NativeUnrTablePickedPolicy NativeUnrTablePickedWalk NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues NativeKernelLinearMembers
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeUnrTableRank NativeUnrTableValues NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeCxxOrderBridge NativeUnrCalls NativeUnrBufferTags.
From CppL Require Import NativeUnrTableDispatch NativeUnrTableSource
  NativeUnrTableBirth NativeUnrTableArguments NativeUnrTablePathStep NativeUnrTableRegistrationHost NativeUnrTableSubtractCalls
  NativeUnrTableSubtractBridge NativeUnrTableSubtractReference NativeUnrTableSubtractDispatch NativeUnrTableClientPath NativeUnrTableRegistrationConstrain.
From CppL Require Import NativeUnrTableSubtractResult NativeUnrTableSubtractText NativeUnrTableRangeSteps NativeUnrTableBuildEmpty.
From CppL Require NativeUnrTablePathRepeat NativeKernelSubtractDiagnostic.
From CppL Require NativeUnrTableIndexGuard NativeKernelTypes NativeKernelLinearStatic LinearCanonical Semantics NativeKernelLinearWrap NativeKernelLinearState Linear Normalize NativeUnrTablePathGuard NativeKernelLinearTranslation NativeKernelCheckRefinement NativeKernelLinearConstraints NativeUnrTablePathRecurse NativeUnrBufferFuel.
From CppL Require Import NativeUnrTableRegistrationInput.
From CppL Require Import NativeUnrTableScaleMultiply NativeUnrTableScaleProduct NativeUnrTableScaleText NativeUnrTableSubtractRange.
From CppL Require Import NativeUnrTableBuildWrapTools NativeUnrTableSubtractLoop.
From CppL Require Import NativeUnrTableBuildWrapRow NativeUnrTableBuildWrapProduct NativeUnrTableBuildWrapSums.
From CppL Require Import NativeUnrTableBuildWrapDiv.
From CppL Require Import NativeUnrTableBuildWrapMagnitude.
Import MagnitudeSteps.
Import BodySteps NativeUnrRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation charged := NativeUnrTableStack.charged.
Local Abbreviation diagnostic_cost := NativeUnrTablePathRepeat.diagnostic_cost.

Local Abbreviation fuel_place a := (NativeCxxValue.member (at_cell a) F_fuel_).
Local Abbreviation pushed_frame := NativeKernelLinearRanges.scope_object.
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry NativeUnrMarks.given_here.
Local Abbreviation converted x := (NativeCxxInteger.convert (KI 128) x).
Local Abbreviation fits x := (NativeCxxInteger.in_kind (KI 128) x).
Local Abbreviation power w := (2 ^ Z.of_nat w)%Z.
Local Abbreviation run_entry := NativeUnrRun.kernel_enter.
Local Abbreviation run_open := NativeUnrRun.kernel_open.

Definition abs_input E M n (op : NativeUnrLibrary.operand) x :=
  forall c k K, n <= c ->
   passage E [] (Running (act op k) K (State M c))
     (Running (k (RVal (unsigned_wide (Z.abs x)))) K (State M (S (S c)))).
Definition abs_cell op p := forall k, act op k =
  Invoke 496 [RLoc p] (fun r =>
     NativeUnrLibrary.into kernel_layout (RInt (KU 128)) r (fun w => k (RVal w))).

Lemma absolute_input : forall E M n op p x,
  abs_cell op p -> NativeCxxLogic.below n M -> fetch M p = Some (V_wide x) -> fits_wide x ->
  abs_input E M n op x.
Proof.
  intros * Op Below Old Fit c k K Later.
  rewrite Op. eapply (passage_join E [] _ _ [] _ (absolute_given E M c x (RLoc p)
       (NativeCxxLogic.below_later _ _ _ Below Later) Old Fit _ _)).
  cbn [ends]. expose_source.
  assert (Range : NativeCxxInteger.in_kind (KU 128) (Z.abs x) = true).
  { apply NativeCxxLogic.in_range. change (0 <= Z.abs x <= 2^128-1)%Z. unfold fits_wide in Fit; lia. }
  rewrite (NativeCxxInteger.convert_in_kind _ _ Range). apply resting.
Qed.
Definition before_div n := S (S (S (S (S n)))).

(* A choice of the call order may put either magnitude first. The two
   output references add no ticks in any of the twenty-four orders. *)
Lemma magnitude_order : forall E M n A (a b c d : NativeUnrLibrary.operand) x y q
    (fn : list rv -> NativeUnrLibrary.prog A) k K rs last,
  abs_input E M n a x -> abs_input E M n b y ->
  (forall h, act c h = h (RLoc (at_cell q))) ->
  (forall h, act d h = h (RLoc (at_cell (S q)))) ->
  passage E rs (Running (fn (mag_args (Z.abs x) (Z.abs y) q) k) K (State M (before_div n))) last ->
  passage E rs (Running (Choose (fun i => in_any_order i [a;b;c;d] fn k)) K (State M n)) last.
Proof.
  intros * Left Right Q R Next. apply pass_order. intro ticket.
  change (tick (State M n)) with (State M (S n)).
  assert (First : ticket mod 4 = 0 \/ ticket mod 4 = 1 \/ ticket mod 4 = 2 \/ ticket mod 4 = 3)
    by (pose proof (Nat.mod_upper_bound ticket 4 ltac:(discriminate)); lia).
  assert (Second : ticket / 4 mod 3 = 0 \/ ticket / 4 mod 3 = 1 \/ ticket / 4 mod 3 = 2)
    by (pose proof (Nat.mod_upper_bound (ticket/4) 3 ltac:(discriminate)); lia).
  assert (Third : ticket / 4 / 3 mod 2 = 0 \/ ticket / 4 / 3 mod 2 = 1)
    by (pose proof (Nat.mod_upper_bound (ticket/4/3) 2 ltac:(discriminate)); lia).
  unfold in_any_order. cbn [map List.length NativeCxxOperands.indexed NativeCxxOperands.ordered].
  destruct First as [-> | [-> | [-> | ->]]]; cbn [NativeCxxOperands.taken_out];
    destruct Second as [-> | [-> | ->]]; cbn [NativeCxxOperands.taken_out];
    destruct Third as [-> | ->]; rewrite Nat.mod_1_r;
    cbn [NativeCxxOperands.taken_out]; cbv beta iota delta [NativeUnrLibrary.each NativeUnrLibrary.sequel].
  all: repeat first [rewrite Q|rewrite R
    |lazymatch goal with |- passage _ _ (Running (act ?op _) _ (State _ ?i)) _ =>
      first [eapply (passage_join E [] _ _ _ _ (Left i _ _ ltac:(lia)))
           | eapply (passage_join E [] _ _ _ _ (Right i _ _ ltac:(lia)))]
     end].
  all: exact Next.
Qed.

Definition signed_id (rem : bool) := if rem then 499%positive else 498%positive.
Definition signed_args x y := [RVal (V_wide x);RVal (V_wide y)].
Definition signed_result (rem : bool) x y := RVal (V_wide (if rem then Z.rem x y else Z.quot x y)).
Definition signed_heap n x y M := mag_pair (S (S n)) 0 0 (wide_pair n x y M).
Module SignedSteps.
Ltac scalar_reads :=
  cbn [tick born memory next root at_cell];
  try unfold signed_heap; try unfold mag_pair; try unfold wide_pair;
  repeat first [exact (NativeCxxLogic.fetch_here _ _ _ [] _)
               |rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell]; lia)].
Ltac scalar_load := expose_source; eapply pass_load; [scalar_reads|reflexivity|reflexivity|].

Lemma scalar_prefix : forall E x y n M,
  passage E [] x y ->
  (exists v f, n <= f /\ passage E [] y (Stopped (Returned (State M f) v))) ->
  exists v f, n <= f /\ passage E [] x (Stopped (Returned (State M f) v)).
Proof.
  intros * First (v & f & Later & Last). exists v,f.
  exact (conj Later (passage_join _ [] _ _ [] _ First Last)).
Qed.
Ltac scalar_compare Fit :=
  scalar_load; expose_source; change (Z.max 128 32) with 128%Z;
  rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind _ ) Fit)),
    (NativeCxxInteger.convert_in_kind (KI 128) 0 eq_refl).
Ltac sign_operand Fit :=
  intros h J; expose_source; apply NativeUnrTableIndexGuard.pass_remember;
  scalar_compare Fit; apply NativeUnrTableIndexGuard.pass_unchanged; [reflexivity|]; apply resting.
End SignedSteps.
Import SignedSteps.

Lemma signed_body : forall rem E M n x y,
  NativeCxxLogic.below n M -> fits_wide x -> fits_wide y -> y <> 0%Z ->
  exists v f, n <= f /\ table_path E (signed_id rem) (signed_args x y)
      (State M n) [] (State M f) (Normal v).
Proof.
  intros * Below X Y Nonzero.
  set (q := S (S n)). set (j := S (S q)).
  assert (Safe : NativeCxxLogic.below j (signed_heap n x y M)).
  { unfold signed_heap,mag_pair,wide_pair. repeat apply NativeCxxLogic.below_cons;
      first [solve [eapply NativeCxxLogic.below_later; [exact Below|lia]]|lia]. }
  destruct (unsigned_divided E (wide_pair n x y M) (before_div j) q (Z.abs x) (Z.abs y)
      ltac:(unfold before_div; lia) ltac:(unfold fits_wide in X; lia) ltac:(unfold fits_wide in Y; lia))
    as (d & Later & Divide).
  assert (Body : exists v f, n <= f /\ passage E []
      (Running (run_entry (signed_id rem) (signed_args x y)) [] (State M n))
      (Stopped (Returned (State M f) v))).
  { destruct rem; unfold signed_id, signed_args.
    all: eapply scalar_prefix;
      [source_body; expose_source;
      rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind x) X));
      apply pass_begin; expose_source;
      rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind y) Y));
      apply pass_begin; expose_source;
      do 2 (rewrite (NativeCxxInteger.convert_in_kind (KU 128) 0 eq_refl); apply pass_begin; expose_source);
      eapply magnitude_order with (x:=x) (y:=y) (q:=q);
      [eapply (absolute_input _ _ _ _ (at_cell n)); [intro;reflexivity|exact Safe|scalar_reads|exact X]
      |eapply (absolute_input _ _ _ _ (at_cell (S n))); [intro;reflexivity|exact Safe|scalar_reads|exact Y]
      |intro; reflexivity|intro; reflexivity
      |eapply (passage_join E [] _ _ [] _ (Divide _ _)); cbn [ends]; apply resting]|].
    - eapply scalar_prefix; [scalar_compare X; apply resting|].
      destruct (Z.ltb x 0); eexists _,d; split; [unfold before_div in Later; lia| |unfold before_div in Later; lia|].
      all: scalar_load; do 4 (expose_source; apply pass_leave); expose_source; step_control; apply resting.
    - eapply scalar_prefix.
      { expose_source. eapply two_inputs; [sign_operand X|sign_operand Y|apply resting]. }
      assert (Older : S q < S d) by (unfold before_div in Later; lia).
      destruct (Z.ltb x 0), (Z.ltb y 0).
      all: eexists _, (S (S d)); split; [unfold before_div in Later; lia|].
      all: expose_source; apply pass_begin; scalar_load; scalar_load;
        do 5 (expose_source; apply pass_leave); expose_source; step_control; apply resting. }
  destruct Body as (v & f & Time & Run). exists v,f. split; [exact Time|].
  intros k K. apply passage_call; [intros; apply outside_number; destruct rem; reflexivity|exact Run].
Qed.

Lemma signed_division : forall rem E M n x y,
  NativeCxxLogic.below n M -> fits_wide x -> fits_wide y -> (2 <= y)%Z ->
  exists f, n <= f /\ table_path E (signed_id rem) (signed_args x y)
      (State M n) [] (State M f) (Normal (signed_result rem x y)).
Proof.
  intros * Below X Y Pos.
  destruct (signed_body rem E M n x y Below X Y ltac:(lia)) as (v & f & Time & Run).
  exists f. split; [exact Time|].
  assert (Eq : v = signed_result rem x y).
  { destruct rem.
    - exact (pure_path E 499 _ _ _ _ _ _ _
       (NativeKernelTypes.remainder_spec (NativeUnrRun.choosing_as E)
          (RVal (V_wide x)) (RVal (V_wide y)) x y M n Below eq_refl eq_refl X Y ltac:(lia)) Run).
    - pose proof (NativeKernelLinearWrap.quotient_small x y X Pos) as [Range _].
      exact (pure_path E 498 _ _ _ _ _ _ _
       (NativeKernelTypes.divide_spec (NativeUnrRun.choosing_as E)
          (RVal (V_wide x)) (RVal (V_wide y)) x y M n Below eq_refl eq_refl X Y ltac:(lia)
          ltac:(unfold fits_wide; lia)) Run). }
  now subst v.
Qed.
