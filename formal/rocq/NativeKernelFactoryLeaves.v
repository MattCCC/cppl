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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma timed_supply : forall E sc env M n e r k,
  drops_self env e = false -> moved_names e = [] ->
  timed_operand M n (fact_arg E sc env e) (r,k) ->
  supply E sc env M n e r.
Proof.
  intros * Keep No Time. split; [exact Keep|]. split; [exact No|].
  intros m Le. exists (Returned (State M (m+k)) r). split; [exact (Time m Le)|].
  split; [reflexivity|]. split; [cbn;lia|reflexivity].
Qed.

Lemma variable_supply : forall E sc env M n i z,
  below n M -> variable_index i z = true ->
  supply E sc env M n (variable_call i z) (index_value z).
Proof.
  intros. split; [reflexivity|]. split; [reflexivity|]. now apply variable_contract.
Qed.

Lemma literal_supply : forall E sc env M n p F c,
  below n M -> fmt_read env M p F ->
  supply E sc env M n (constant_expr c) (RVal (constant_value F c)).
Proof.
  intros. eapply timed_supply; [reflexivity|reflexivity|].
  exact (timed_constant E sc env M n p F c H H0).
Qed.

Lemma format_supply : forall E sc env M n p F, fmt_read env M p F ->
  supply E sc env M n (EId "f" []) (RLoc p).
Proof.
  intros. destruct (format_operand E sc env M p F H) as [Keep Eval].
  split; [exact Keep|]. split; [reflexivity|]. intros m Le. rewrite Eval.
  apply wp_ret. exact (conj eq_refl (conj (le_n m) eq_refl)).
Qed.

Lemma named_supply : forall E sc env M n name r,
  name <> "std::is_same_v" -> drops_self env (EId name []) = false ->
  variable_named kernel_names kernel_global kernel_tables sc env name = NativeCxxMachine.ret r ->
  supply E sc env M n (EId name []) r.
Proof.
  intros * Different Keep Eval. split; [exact Keep|]. split; [reflexivity|].
  intros m Le. unfold fact_arg,argument_role. cbn [operand_of act].
  rewrite eval_name, (proj2 (String.eqb_neq _ _) Different), Eval.
  apply wp_ret. exact (conj eq_refl (conj (le_n m) eq_refl)).
Qed.

Lemma yields_factory : forall E M n i rs v,
  below n M ->
  (forall m, below m M -> pure (kernel E i rs) M m (yields v) only_allocation) ->
  factory E M n i rs (RVal v).
Proof.
  intros * B Spec m Le. eapply wp_mono; [apply Spec; exact (below_later _ _ _ B Le)| |].
  - intros s r [Same [Size Eq]]. split; [exact Same|]. split; [exact Size|].
    symmetry. exact Eq.
  - auto.
Qed.
