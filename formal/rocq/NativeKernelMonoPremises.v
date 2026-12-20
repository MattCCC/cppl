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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* List elements run left-to-right. Their paths include the index
   in the braced list as well as that list's argument position. *)
Fixpoint values_in_order E (us : list operand) : exec (list value) :=
  match us with
  | [] => NativeCxxMachine.ret []
  | u::tail => chain (act u) (fun r => chain (obtain E r) (fun v =>
      chain (values_in_order E tail) (fun vs => NativeCxxMachine.ret (v::vs))))
  end.

Definition premise_run E us :=
  chain (values_in_order E us) (fun vs => NativeCxxMachine.ret (RVal (VInit vs))).

Lemma sequence_values : forall E M n us vs,
  contracts M n only_allocation us (map (@eq rv) (map RVal vs)) ->
  forall j, n <= j -> pure (values_in_order E us) M j (eq vs) only_allocation.
Proof.
  intros E M n us vs. revert us. induction vs as [|v vs IH]; intros us Cs j Le;
    inversion Cs; subst.
  - apply wp_ret. exact (conj eq_refl (conj (le_n _) eq_refl)).
  - match goal with
    | One : argument_contract _ _ _ _ _, Tail : Forall2 _ _ _ |- _ =>
      specialize (One j Le); specialize (IH _ Tail)
    end.
    cbn [values_in_order]. apply wp_chain. eapply wp_pure; [eassumption| |].
    + intros k r Ge <-. apply wp_chain_ret. apply wp_chain.
      eapply wp_pure; [apply IH;lia| |].
      * intros m xs Bound <-. apply wp_ret. split; [reflexivity|]. split; [cbn;lia|reflexivity].
      * intros m ex Bound Fail. split; [reflexivity|]. split; [cbn;lia|exact Fail].
    + intros k ex Ge Fail. exact (conj eq_refl (conj Ge Fail)).
Qed.

Theorem sequence_supplies : forall E M n us vs,
  contracts M n only_allocation us (map (@eq rv) (map RVal vs)) ->
  argument_contract M n only_allocation (Operand Action (premise_run E us) [])
    (eq (RVal (VInit vs))).
Proof.
  intros * Cs j Le. apply wp_chain.
  eapply wp_pure; [exact (sequence_values E _ _ _ _ Cs j Le)| |].
  - intros m xs Ge <-. apply wp_ret. exact (conj eq_refl (conj Ge eq_refl)).
  - intros m ex Ge Fail. exact (conj eq_refl (conj Ge Fail)).
Qed.

Definition premise_roles E sc env F pick es :=
  row_children (row_run 16 E sc env F pick) [1] 0 es.

Theorem scheduled_premises : forall E sc env M n p F pick es ps,
  below n M -> fmt_read env M p F -> operator_clear env -> strategy_ok pick ->
  infer_parts (infer_tree 16 sc F) es = Some (map PropPart ps) ->
  argument_contract M n only_allocation
    (Operand Action (premise_run E (premise_roles E sc env F pick es)) [])
    (eq (RVal (VInit (premise_values ps)))).
Proof.
  intros * B R C OK Check. apply sequence_supplies.
  pose proof (children_scheduled E sc env M n p _ _ _ _
    (row_scheduled 16 E sc env M n p F pick B R C OK) Check [1] 0) as Children.
  rewrite premise_inputs in Children. exact (proj2 (proj2 (schedules_sound _ _ _ _ _) _ _ _ Children)).
Qed.
