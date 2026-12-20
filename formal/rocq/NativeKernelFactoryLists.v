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

(* An initializer-list is evaluated in lexical order. The
   expressions that produce its elements may be individually
   scheduled. With prvalue elements obtain has no copy or move. *)
Definition values_ready M n (run : expr -> exec rv) e v :=
  forall j, n <= j -> pure (run e) M j (eq (RVal v)) only_allocation.

Lemma ordered_list_values : forall E M n run es vs,
  Forall2 (values_ready M n run) es vs ->
  forall j, n <= j -> pure (argument_list E run es) M j (eq vs) only_allocation.
Proof.
  intros * Ready. induction Ready as [|e v es vs First Rest IH]; intros j Le.
  - apply wp_ret. exact (conj eq_refl (conj (le_n _) eq_refl)).
  - cbn [argument_list]. apply wp_chain. eapply wp_pure; [exact (First j Le)| |].
    + intros k r Ge <-. apply wp_chain_ret. apply wp_chain.
      eapply wp_pure; [apply IH;lia| |].
      * intros m xs Bound <-. apply wp_ret. split; [reflexivity|].
        split; [cbn;lia|reflexivity].
      * intros m x Bound Fail. split; [reflexivity|]. split; [cbn;lia|exact Fail].
    + intros k x Ge Fail. exact (conj eq_refl (conj Ge Fail)).
Qed.

Definition as_list E run es :=
  chain (argument_list E run es) (fun vs => NativeCxxMachine.ret (RVal (VInit vs))).

Theorem initializer_values : forall E M n run es vs,
  Forall2 (values_ready M n run) es vs ->
  forall j, n <= j -> pure (as_list E run es) M j (eq (RVal (VInit vs))) only_allocation.
Proof.
  intros * Ready j Le. apply wp_chain. eapply wp_pure;
    [exact (ordered_list_values E _ _ _ _ _ Ready j Le)| |].
  - intros m xs Ge <-. apply wp_ret. exact (conj eq_refl (conj Ge eq_refl)).
  - intros m x Ge Fail. exact (conj eq_refl (conj Ge Fail)).
Qed.

Lemma list_inputs : forall E sc env M n es vs,
  supplies E sc env M n es (map RVal vs) ->
  moved_names (EList es) = [] /\
  Forall2 (values_ready M n (eval kernel_names kernel_global kernel_layout E kernel_tables
    (kernel E) sc env)) es vs.
Proof.
  intros E sc env M n es vs. revert es.
  induction vs as [|v vs IH]; intros es Inputs; inversion Inputs; subst.
  - split; [reflexivity|constructor].
  - match goal with
    | One : supply _ _ _ _ _ _ _, Tail : Forall2 _ _ _ |- _ =>
      destruct One as [_ [Moves Act]]; destruct (IH _ Tail) as [Rest Ready]
    end.
    split.
    + cbn [moved_names] in *. rewrite Moves. exact Rest.
    + constructor; [exact Act|exact Ready].
Qed.

Theorem list_supply : forall E sc env M n es vs,
  supplies E sc env M n es (map RVal vs) ->
  supply E sc env M n (EList es) (RVal (VInit vs)).
Proof.
  intros * Inputs. destruct (list_inputs _ _ _ _ _ _ _ Inputs) as [Moves Values].
  split; [reflexivity|]. split; [exact Moves|].
  intros j Le. unfold fact_arg,argument_role. cbn [operand_of act]. rewrite eval_list.
  exact (initializer_values E _ _ _ _ _ Values j Le).
Qed.
