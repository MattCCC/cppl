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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Select the source helper by its resolved function number and
   require precisely the argument shapes accepted by the proof. *)
Definition infer_build F i args :=
  match args with
  | [OperatorPart o; FormatPart; TermPart x] =>
      if Pos.eqb i (floats "f1" 0) then Some (TermPart (FloatFacts.f1 o F x)) else None
  | [OperatorPart o; FormatPart; TermPart x; TermPart y] =>
      if Pos.eqb i (floats "f2" 0) then Some (TermPart (FloatFacts.f2 o F x y)) else None
  | [TermPart x] =>
      if Pos.eqb i (floats "is1" 0) then Some (PropPart (FloatFacts.is1 x))
      else if Pos.eqb i (floats "is0" 0) then Some (PropPart (FloatFacts.is0 x)) else None
  | [PropPart P;PropPart Q] =>
      if Pos.eqb i (floats "implies" 0) then Some (PropPart (PImp P Q)) else None
  | [FormatPart;PropPart P] =>
      if Pos.eqb i (floats "all1" 0) then Some (PropPart (FloatFacts.all1 F P))
      else if Pos.eqb i (floats "all2" 0) then Some (PropPart (FloatFacts.all2 F P))
      else if Pos.eqb i (floats "all3" 0) then Some (PropPart (FloatFacts.all3 F P)) else None
  | [FormatPart;TermPart x] =>
      if Pos.eqb i (floats "fin" 0) then Some (PropPart (FloatFacts.fin F x)) else None
  | [FormatPart;TermPart x;TermPart y] =>
      if Pos.eqb i (floats "fle" 0) then Some (PropPart (FloatFacts.fle F x y))
      else if Pos.eqb i (floats "flt" 0) then Some (PropPart (FloatFacts.flt F x y)) else None
  | _ => None
  end.

Theorem infer_build_sound : forall F i args v,
  infer_build F i args = Some v -> float_build F i args v.
Proof.
  intros * H. unfold infer_build in H.
  repeat lazymatch type of H with
  | (if Pos.eqb ?a ?b then _ else _) = _ =>
      let Eq := fresh "Eq" in destruct (Pos.eqb a b) eqn:Eq;
      [apply Pos.eqb_eq in Eq; subst a|]; try discriminate
  | (match ?x with _ => _ end) = _ => destruct x; try discriminate
  end; injection H as <-; constructor.
Qed.

Theorem infer_build_exact : forall F i args v,
  infer_build F i args = Some v <-> float_build F i args v.
Proof. split; [apply infer_build_sound|intros H; destruct H; reflexivity]. Qed.

Theorem infer_build_unique : forall F i args a b,
  float_build F i args a -> float_build F i args b -> a = b.
Proof.
  intros * A B. apply infer_build_exact in A. apply infer_build_exact in B. congruence.
Qed.

Lemma inferred_factory : forall E M n p F i args v, below n M ->
  gives M (RLoc p) (V_fmt F) -> Forall part_fits args ->
  infer_build F i args = Some v ->
  part_fits v /\ factory_units E M n i (map (part_result p) args) (part_result p v).
Proof.
  intros * B Read Sizes Check. apply infer_build_sound in Check. split.
  - exact (float_build_fits _ _ _ _ Check Sizes).
  - exact (float_build_factory _ _ _ _ _ _ _ _ B Read Check Sizes).
Qed.
