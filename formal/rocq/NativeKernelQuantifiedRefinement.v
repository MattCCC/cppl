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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelIndependentQuantifiers NativeKernelNestedLast NativeKernelQuantifiedSafety NativeKernelQuantifiedConstruction NativeKernelQuantifiedOverflow NativeKernelQuantifiedConstructors NativeKernelQuantifiedMap NativeKernelCheckedChain NativeKernelQuantifiedInvocation NativeKernelQuantifiedExits NativeKernelQuantifiedPartition NativeKernelFinalDepth NativeKernelQuantifiedFrame NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


(* The zero shift exits before looking at either quantifier in substitution.cpp. *)
Lemma zero_avoids_body : forall i P, checked_pshift index_bound 0 i P = Some P.
Proof. reflexivity. Qed.

Lemma quantified_shift : forall h q T i P, h <> 0 ->
  quantified_value q T (checked_pshift index_bound h) i P =
    checked_pshift index_bound h i (quantified_prop q T P).
Proof.
  intros * NZ. rewrite (checked_pshift_walk _ h i _ NZ).
  unfold quantified_value,under_value,checked_bind. destruct q; cbn [quantified_prop checked_pwalk].
  all: destruct (checked_index_add index_bound i 1) as [j|]; [|reflexivity].
  all: rewrite (checked_pshift_walk _ h j _ NZ); reflexivity.
Qed.

Lemma quantified_inst : forall u q T i P,
  quantified_value q T (checked_pinst index_bound u) i P =
    checked_pinst index_bound u i (quantified_prop q T P).
Proof.
  intros. unfold quantified_value,under_value,checked_bind,checked_pinst.
  destruct q; cbn [quantified_prop checked_pwalk];
    destruct (checked_index_add index_bound i 1); reflexivity.
Qed.

Inductive entered_body M b : traversal_mode -> (nat -> prop -> option prop) -> Prop :=
| NonzeroShift : forall h, fetch M b = Some (V_index h) -> fits_index h -> h <> 0 ->
    entered_body M b LiftBody (checked_pshift index_bound h)
| WithArgument : forall u, fetch M b = Some (enc_of_term u) -> term_fits u ->
    entered_body M b ReplaceBody (checked_pinst index_bound u).

Lemma entered_traversal : forall M b k f, entered_body M b k f -> traversal_map M b k f.
Proof. intros * H. destruct H; now constructor. Qed.

Theorem quantify_refines : forall M b k f, entered_body M b k f ->
  forall q T i P, quantified_value q T f i P = f i (quantified_prop q T P).
Proof.
  intros * H. destruct H; intros; [now apply quantified_shift|apply quantified_inst].
Qed.

Theorem independent_refinement : forall E sc env M k q p b i P f t T n,
  nested_setup env M k q p b i P -> entered_body M b k f -> binder_type env M q t T ->
  below n M -> forall child_order child,
  arranged rv (fact_args E sc env (under_args k q)) child_order child ->
  forall order run, arranged rv (ordered_quantifier_args E sc env k q child) order run ->
  checked_run (run (kernel E (quantify_id q)))
    M n (f i (quantified_prop q T P)) enc_of_prop prop_fits.
Proof.
  intros * Setup Entry Ty B co child Inner order run Outer.
  rewrite <- (quantify_refines _ _ _ _ Entry q T i P).
  exact (independent_checked E sc env M k q p b i P f t T n Setup
    (entered_traversal _ _ _ _ Entry) Ty B co child Inner order run Outer).
Qed.
