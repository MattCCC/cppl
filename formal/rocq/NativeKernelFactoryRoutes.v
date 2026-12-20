From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Each index selects one position among the operands still to be
   run. Out-of-range positions retain source order for the suffix.
   No decidable equality on operand functions is required. *)
Fixpoint take_at (k : nat) (us : list operand) :=
  match us with
  | [] => None
  | u::tail =>
    match k with
    | O => Some ([],u,tail)
    | S j => match take_at j tail with
        | None => None
        | Some (ls,v,rs) => Some (u::ls,v,rs)
        end
    end
  end.

Lemma take_exact : forall ls u rs, take_at (length ls) (ls ++ u::rs) = Some (ls,u,rs).
Proof.
  induction ls as [|a ls IH]; intros u rs; [reflexivity|].
  cbn [length app take_at]. now rewrite IH.
Qed.

Lemma take_sound : forall k us ls u rs, take_at k us = Some (ls,u,rs) ->
  us = ls ++ u::rs /\ length ls = k.
Proof.
  induction k as [|k IH]; intros [|v vs] ls u rs H; try discriminate.
  - injection H as <- <- <-. now split.
  - cbn [take_at] in H.
    destruct (take_at k vs) as [[[left x] right]|] eqn:Pick; [|discriminate].
    injection H as <- <- <-. destruct (IH _ _ _ _ Pick) as [-> <-]. now split.
Qed.

Fixpoint arrange_by (picks : list nat) (us : list operand) : list operand * evaluation rv :=
  match picks with
  | [] => (us,in_turn false us)
  | k::more =>
    match take_at k us with
    | None => (us,in_turn false us)
    | Some (ls,u,rs) =>
      let '(order,run) := arrange_by more (ls++rs) in
      (u::order,fun f => chain (act u) (fun r => run (fun vs => f (put_result k r vs))))
    end
  end.

Theorem arrange_by_sound : forall picks us,
  arranged rv us (fst (arrange_by picks us)) (snd (arrange_by picks us)).
Proof.
  induction picks as [|k more IH]; intros us; [apply source_order|].
  cbn [arrange_by]. destruct (take_at k us) as [[[ls u] rs]|] eqn:Pick; [|apply source_order].
  destruct (take_sound _ _ _ _ _ Pick) as [-> <-].
  specialize (IH (ls++rs)). destruct (arrange_by more (ls++rs)) as [order run].
  exact (choose_argument rv ls u rs order run IH).
Qed.

Theorem arrange_by_complete : forall us order run, arranged rv us order run ->
  exists picks, arrange_by picks us = (order,run) /\ length picks = length us.
Proof.
  intros * Plan. induction Plan as [|ls u rs order run Rest [picks [Do Size]]].
  - exists []. now split.
  - exists (length ls::picks). split.
    + cbn [arrange_by]. rewrite take_exact,Do. reflexivity.
    + cbn [length]. rewrite Size,!length_app. cbn. lia.
Qed.

Theorem every_permutation_selectable : forall us order, Permutation order us ->
  exists picks, fst (arrange_by picks us) = order /\ length picks = length us.
Proof.
  intros us order Perm. destruct (every_order rv order us Perm) as [run Plan].
  destruct (arrange_by_complete _ _ _ Plan) as [picks [Run Len]].
  exists picks. now rewrite Run.
Qed.

Definition indexed_strategy (route : list nat -> positive -> list nat) : row_strategy :=
  fun path i us => snd (arrange_by (route path i) us).

Lemma indexed_strategy_ok : forall route, strategy_ok (indexed_strategy route).
Proof.
  intros route path i us. exists (fst (arrange_by (route path i) us)). apply arrange_by_sound.
Qed.
