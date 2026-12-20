From Stdlib Require Import List Bool Arith Lia Permutation ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxRepresentation NativeCxxLogic NativeCxxFrames NativeKernelObjects NativeKernelEncoding
  NativeKernelRepresentation KernelEntry NativeObligations NativeKernelSoundness NativeKernelOwnerStorage
  NativeKernelCallerLifetime NativeKernelCallerHistory NativeKernelArgumentOwners
  NativeKernelMemoryImage NativeKernelImageStorage.
From CppL Require Import NativeCxxOperands NativeKernelObservedInputs.
From CppL Require Import NativeKernelOwnerCuts.
From CppL Require Import NativeKernelOwnerCandidates.
From CppL Require Import NativeKernelOwnerAmbiguity.
From CppL Require Import NativeKernelPublicLocations NativeKernelBorrowFrame.
From CppL Require Import NativeKernelCallerInstruction NativeKernelCallerReplay NativeKernelCallerStackEffect NativeKernelCallerGenerations.
From CppL Require Import NativeKernelCallerExpiry NativeKernelBorrowWindow NativeKernelSlotReplacement NativeKernelSelectorReplacement.
From CppL Require Import NativeKernelPathReplacement NativeKernelPathOrder NativeKernelProjectionApart NativeKernelAssignProjection.
From CppL Require Import NativeKernelSlotFrame.
From CppL Require Import NativeKernelStableInputs.
From CppL Require Import NativeKernelProjectionExchange NativeKernelSelectorExchange NativeKernelWritableProjection NativeKernelPathExchange.
From CppL Require Import NativeKernelCallerExchange NativeKernelCallerPermutation NativeKernelCallerSwaps NativeKernelSwapCoverage.
From CppL Require Import NativeKernelEditSelection NativeKernelEditFront NativeKernelEditPlan NativeKernelEditPlanCoverage.
From CppL Require Import NativeKernelResidualSwap.
From CppL Require Import NativeKernelEditMinimum NativeKernelEditStability.
From CppL Require Import NativeKernelStackOwners NativeKernelSubtractionInputs NativeKernelBoundaryKeys NativeKernelRootRewrite.
From CppL Require Import NativeKernelLinkedCells NativeKernelFreshExtension NativeKernelCellRestore NativeKernelHistoryBoundary.
From CppL Require Import NativeKernelHistoryInitial NativeKernelStoreBoundary NativeKernelCellDistance NativeKernelRetireDistance.
From CppL Require Import NativeKernelHistoryCost NativeKernelHistoryLower NativeKernelHistoryMinimum NativeKernelHistoryDuration.
From CppL Require Import NativeKernelHistoryLengths NativeKernelCallerSpans NativeKernelSpanTimetable.
Import ListNotations.
Local Open Scope nat_scope.


(* A plan is local to one interval. No exchange can move a write
   across a kernel call or a stack lifetime boundary. *)
Definition gap_program := list caller_instruction.
Definition gap_script := list nat.

Fixpoint arrange (f : gap_script -> gap_program -> option gap_program) plans gaps :=
  match plans,gaps with
  | [],[] => Some []
  | plan::rest,ops::tail =>
      match f plan ops,arrange f rest tail with
      | Some result,Some more => Some (result::more)
      | _,_ => None
      end
  | _,_ => None
  end.

Definition schedule_gaps := arrange order_edits.
Definition exchange_gaps := arrange edit_swaps.

Theorem arrange_cons : forall f plan rest ops tail output,
  arrange f (plan::rest) (ops::tail) = Some output <->
  exists result more, output = result::more /\ f plan ops = Some result /\ arrange f rest tail = Some more.
Proof.
  intros *. cbn [arrange].
  destruct (f plan ops) as [result|],(arrange f rest tail) as [more|]; split;
    try discriminate; try solve [intros (u & v & _ & A & B);congruence].
  - injection 1 as <-. now exists result,more.
  - intros (u & v & Eq & A & B). congruence.
Qed.

Theorem arrange_possible : forall f gaps output,
  (exists plans, arrange f plans gaps = Some output) <->
  Forall2 (fun ops result => exists plan, f plan ops = Some result) gaps output.
Proof.
  intros f gaps output;split.
  - intros [plans Hit]. revert gaps output Hit. induction plans as [|p ps IH];
      intros [|ops rest] output Hit;try discriminate.
    + injection Hit as <-. constructor.
    + apply arrange_cons in Hit as (result & tail & -> & One & More).
      constructor;[now exists p|now apply IH].
  - intro All. induction All as [|ops result rest tail [p One] All [ps More]].
    + now exists [].
    + exists (p::ps). apply arrange_cons. now exists result,tail.
Qed.

Theorem gap_order_coverage : forall gaps output,
  (exists plans, schedule_gaps plans gaps = Some output) <->
  (exists scripts, exchange_gaps scripts gaps = Some output).
Proof.
  intros *. unfold schedule_gaps,exchange_gaps. rewrite !arrange_possible. split; intro All;
  induction All;constructor;try assumption;now apply mixed_order_coverage.
Qed.

Theorem gap_order_compile : forall plans gaps output,
  schedule_gaps plans gaps = Some output ->
  exchange_gaps (map compile_edits plans) gaps = Some output.
Proof.
  unfold schedule_gaps,exchange_gaps. induction plans as [|p ps IH];
    intros [|ops rest] output Hit;try discriminate; [exact Hit|].
  apply arrange_cons in Hit as (result & tail & -> & One & More).
  apply arrange_cons. exists result,tail. split;[reflexivity|].
  exact (conj (plan_compiled _ _ _ One) (IH _ _ More)).
Qed.

Theorem gap_order_unique : forall plans other gaps output,
  schedule_gaps plans gaps = Some output -> schedule_gaps other gaps = Some output ->
  plans = other.
Proof.
  unfold schedule_gaps. induction plans as [|p ps IH];
    intros [|q qs] [|ops rest] output A B;try discriminate;[reflexivity|].
  apply arrange_cons in A as (result & tail & -> & One & More).
  apply arrange_cons in B as (second & later & Eq & Two & Last).
  injection Eq as <- <-. f_equal.
  - exact (edit_plan_unique _ _ _ _ One Two).
  - exact (IH _ _ _ More Last).
Qed.

Theorem gap_exchange_reverse : forall scripts gaps output,
  exchange_gaps scripts gaps = Some output -> exchange_gaps (map (@rev _) scripts) output = Some gaps.
Proof.
  unfold exchange_gaps. induction scripts as [|p ps IH];intros [|ops rest] output Hit;try discriminate.
  - now injection Hit as <-.
  - apply arrange_cons in Hit as (result & tail & -> & One & More).
    apply arrange_cons. exists ops,rest. split;[reflexivity|].
    exact (conj (edit_swaps_reverse _ _ _ One) (IH _ _ More)).
Qed.
