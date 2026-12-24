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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
From CppL Require Import NativeKernelFloatFactoryStrategy NativeKernelFactoryRoutes NativeKernelFloatFactoryResults NativeKernelIntegerFactoryParts NativeKernelPremiseHeap NativeKernelPremisePlaces NativeKernelPredicateLiteral.
From CppL Require Import NativeKernelDynamicSchedule.
From CppL Require Import NativeKernelDynamicParts.
From CppL Require Import NativeKernelNanLocals NativeKernelScaleSites NativeKernelRowOwners.
From CppL Require Import NativeKernelNanSites.
From CppL Require Import NativeKernelNanTests.
From CppL Require Import NativeKernelNanPlans NativeKernelNestedRowResults.
From CppL Require Import NativeKernelNanCases.
From CppL Require Import NativeKernelPredicatePartition NativeKernelScalePartition NativeKernelPredicateSelection NativeKernelCheckPartition.
From CppL Require Import NativeKernelNanPartition NativeKernelPairReplay NativeKernelTwoEvaluations NativeKernelBracedInteger NativeKernelRecursiveExits NativeKernelQuantifierMove.
From CppL Require Import NativeKernelQuantifierSites NativeKernelMaskedOperand.
From CppL Require Import NativeKernelQuantifierReads.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition quant_heap M i g P : heap := (i,Cell g (enc_of_prop P)) :: M.
Definition spent_heap M i g : heap := (i,Cell g VMoved) :: M.
(* The locals that a call which moves the object of x meets: the object is the
   newest cell, and the integer type that `t` names is another. *)
Definition moving_local x env M a i w s :=
  moving_names x env a i /\ root a <> i /\ fetch M a = Some (V_int w s).
Definition quant_local := moving_local "p".
Definition outer_local := moving_local "inner".

Lemma moving_reads : forall x env M a i w s g P, moving_local x env M a i w s ->
  fetch (quant_heap M i g P) a = Some (V_int w s) /\
  fetch (spent_heap M i g) a = Some (V_int w s).
Proof.
  intros * [_ [Other Get]]. unfold quant_heap,spent_heap. now rewrite !fetch_there by assumption.
Qed.

Lemma local_reads : forall env M a i w s g P, quant_local env M a i w s ->
  fetch (quant_heap M i g P) a = Some (V_int w s) /\
  fetch (spent_heap M i g) a = Some (V_int w s).
Proof. exact (moving_reads "p"). Qed.

Lemma quant_mask : forall M i g P,
  without [at_cell i] (quant_heap M i g P) = Some (spent_heap M i g).
Proof.
  intros. unfold quant_heap,spent_heap,at_cell. cbn [without].
  rewrite (assign_here false i g (enc_of_prop P) [] VMoved VMoved M eq_refl). reflexivity.
Qed.

Lemma moving_roles : forall x E sc env M a i w s triple,
  moving_local x env M a i w s ->
  fact_args E sc env [quant_first triple;moving_expr x] =
    [fact_arg E sc env (quant_first triple);fact_arg E sc env (moving_expr x)].
Proof.
  intros * [[Name _] _].
  pose proof (proj1 (named_cell E sc env M "t" a ltac:(discriminate) Name)) as Keep.
  destruct triple;[|reflexivity]. unfold fact_args,call_roles.
  cbn [roles_in quant_first]. now rewrite Keep.
Qed.

Lemma quant_roles : forall E sc env M a i w s triple,
  quant_local env M a i w s ->
  fact_args E sc env (quant_tail triple) =
    [fact_arg E sc env (quant_first triple);fact_arg E sc env moved_p].
Proof. exact (moving_roles "p"). Qed.

Lemma quant_tail_step : forall E sc env M j a i g w s P triple,
  type_resolves sc -> quant_local env M a i w s ->
  forall Q X, let st := State (quant_heap M i g P) j in
  wp (kernel E (quant_inner triple) [quant_value triple a w s;RMove (at_cell i)]) Q X st ->
  wp (act (fact_arg E sc env (quant_action triple))) Q X st.
Proof.
  intros * Resolve Local Q X st Post.
  destruct (local_reads env M a i w s g P Local) as [Get After].
  assert (K : kind (fact_arg E sc env (quant_first triple)) = Name \/
              kind (fact_arg E sc env (quant_first triple)) = Action).
  { destruct triple;[now left|now right]. }
  assert (No : spent (fact_arg E sc env (quant_first triple)) = []) by (destruct triple;reflexivity).
  pose proof (proj1 Local) as Names.
  unfold quant_action,fact_arg,argument_role. cbn [operand_of act]. rewrite eval_function.
  change (wp (operands E false (fact_args E sc env (quant_tail triple))
    (kernel E (quant_inner triple))) Q X st).
  rewrite (quant_roles E sc env M a i w s triple Local).
  refine (masked_pair rv E (fact_arg E sc env (quant_first triple)) (fact_arg E sc env moved_p) (quant_name sc env) st (at_cell i) (spent_heap M i g)
    (quant_value triple a w s) (RMove (at_cell i)) K eq_refl No eq_refl
    (quant_object sc env (quant_heap M i g P) j a i Names) (quant_mask M i g P) _
    (quant_whole _ _ _ _ triple After) _ (quant_move_read E sc env (quant_heap M i g P) j a i Names)
    (kernel E (quant_inner triple)) Q X Post).
  - intros d. exact (proj2 (quant_first_read E sc env _ a i w s triple Resolve Names After) d j).
  - intros d. exact (proj2 (quant_first_read E sc env _ a i w s triple Resolve Names Get) d j).
Qed.
