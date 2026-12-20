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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition premise_values ps := map (fun P => enc_of_prop P) ps.

Definition mono_values p ps t u :=
  [RLoc p; RVal (VInit (premise_values ps)); RVal (enc_of_term t); RVal (enc_of_term u)].

Definition mono_result F ps t u := RVal (enc_of_prop (FloatFacts.mono F ps t u)).

Lemma mono_factory : forall E M n p F ps t u,
  below n M -> gives M (RLoc p) (V_fmt F) -> length ps <= 2 ->
  Forall prop_fits ps -> term_fits t -> term_fits u ->
  factory E M n mono_id (mono_values p ps t u) (mono_result F ps t u).
Proof.
  intros * B Read Len Fits T U. apply yields_factory; [exact B|]. intros m Size.
  destruct ps as [|P [|Q [|R tail]]]; cbn [length] in Len; try lia.
  - apply float_mono0_spec; auto; reflexivity.
  - apply Forall_cons_iff in Fits as [HP _]. apply float_mono1_spec; auto; reflexivity.
  - apply Forall_cons_iff in Fits as [HP Rest]. apply Forall_cons_iff in Rest as [HQ _].
    apply float_mono2_spec; auto; reflexivity.
Qed.

Lemma premise_inputs : forall p ps,
  map (part_result p) (map PropPart ps) = map RVal (premise_values ps).
Proof. intros. unfold premise_values. now rewrite !map_map. Qed.

Lemma premise_bounds : forall ps, Forall part_fits (map PropPart ps) -> Forall prop_fits ps.
Proof. induction ps; intros H; [constructor|]. apply Forall_cons_iff in H as [X Y]. constructor; [exact X|exact (IHps Y)]. Qed.

Lemma premise_source : forall E sc env M n p F es ps,
  below n M -> fmt_read env M p F -> operator_clear env ->
  infer_parts (infer_tree 16 sc F) es = Some (map PropPart ps) ->
  Forall prop_fits ps /\ supply E sc env M n (EList es) (RVal (VInit (premise_values ps))).
Proof.
  intros * B Read C Parts.
  destruct (inferred_parts_correct 16 E sc env M n p F _ _ B Read C Parts) as [Fit Ready].
  split; [now apply premise_bounds|]. apply list_supply. now rewrite premise_inputs in Ready.
Qed.

Theorem mono_source : forall E sc env M n p F es x y ps t u,
  below n M -> fmt_read env M p F -> operator_clear env ->
  infer_parts (infer_tree 16 sc F) es = Some (map PropPart ps) ->
  infer_tree 16 sc F x = Some (TermPart t) ->
  infer_tree 16 sc F y = Some (TermPart u) -> length ps <= 2 ->
  let args := [EId "f" [];EList es;x;y] in
  supplies E sc env M n args (mono_values p ps t u) /\
  factory E M n mono_id (mono_values p ps t u) (mono_result F ps t u).
Proof.
  intros * B R C Parts Left Right Size args.
  destruct (premise_source E _ _ _ _ _ _ _ _ B R C Parts) as [Fits List].
  destruct (inferred_tree_correct 16 E sc env M n p F B R C _ _ Left) as [T A].
  destruct (inferred_tree_correct 16 E sc env M n p F B R C _ _ Right) as [U D].
  split.
  - constructor; [exact (format_supply E sc env M n p F R)|].
    constructor; [exact List|]. constructor; [exact A|]. constructor; [exact D|constructor].
  - exact (mono_factory E _ _ _ _ _ _ _ B (proj2 R) Size Fits T U).
Qed.
