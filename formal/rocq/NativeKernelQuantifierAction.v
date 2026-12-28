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
From CppL Require Import NativeKernelQuantifierTail NativeKernelFactoryTypeCalls.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition inner_prop (triple : bool) w s P :=
  let T := TInt w s in
  if triple then PAll T (PAll T P) else PAll T P.
Definition moved_result M i g j (v : rv) t r :=
  memory t = spent_heap M i g /\ j <= next t /\ r = v.
Definition moved_exception M i g j t e :=
  memory t = spent_heap M i g /\ j <= next t /\ only_allocation e.

Lemma quant_callee : forall E M j a i g w s P triple,
  below j M -> i < j -> fits_width w -> prop_fits P ->
  fetch (quant_heap M i g P) a = Some (V_int w s) ->
  fetch (spent_heap M i g) a = Some (V_int w s) ->
  wp (kernel E (quant_inner triple) [quant_value triple a w s;RMove (at_cell i)])
    (moved_result M i g j (RVal (enc_of_prop (inner_prop triple w s P))))
    (moved_exception M i g j) (State (quant_heap M i g P) j).
Proof.
  intros * B L W Fit Get After. pose proof (statement_copies P Fit) as Copy.
  destruct triple.
  - refine (all2_moved E a w s [(F_node,enc_prop_node (native_of_prop P))]
      i g M j _ _ B L W Get After Copy _ _).
    + intros m Ge. exact (conj eq_refl (conj Ge eq_refl)).
    + intros m e Ge X. exact (conj eq_refl (conj Ge X)).
  - refine (forall_moved E w s [(F_node,enc_prop_node (native_of_prop P))]
      i g M j _ _ B L W Copy _ _).
    + intros m Ge. exact (conj eq_refl (conj Ge eq_refl)).
    + intros m e Ge X. exact (conj eq_refl (conj Ge X)).
Qed.

(* At the real callee the moved statement is already a prvalue and the
   platform has consumed the order choice. Both numbered factories have
   contracts on exactly these arguments. *)
Lemma quant_after_move : forall E M j a i g w s P triple,
  below j M -> i < j -> fits_width w -> prop_fits P ->
  fetch (spent_heap M i g) a = Some (V_int w s) ->
  wp (kernel E (quant_inner triple) [quant_value triple a w s;RVal (enc_of_prop P)])
    (moved_result M i g j (RVal (enc_of_prop (inner_prop triple w s P))))
    (moved_exception M i g j) (State (spent_heap M i g) (S j)).
Proof.
  intros * B L W Fit Get.
  pose proof (below_later _ _ _ (below_cons j i (Cell g VMoved) M B L) (Nat.le_succ_diag_r j)) as Fresh.
  destruct triple.
  - exact (pure_later _ _ _ _ _ _ _ (Nat.le_succ_diag_r j)
      (int_all2_spec E a (RVal (enc_of_prop P)) w s P _ (S j) Fresh Get eq_refl W Fit)).
  - exact (pure_later _ _ _ _ _ _ _ (Nat.le_succ_diag_r j)
      (proposition_all_spec E (RVal (enc_ty (TInt w s))) (RVal (enc_of_prop P))
        (TInt w s) P _ (S j) Fresh eq_refl eq_refl W Fit)).
Qed.

Theorem moving_post : forall x, x <> "std::is_same_v" ->
  forall E sc env M j a i g w s P triple,
  below j M -> i < j -> fits_width w -> prop_fits P ->
  type_resolves sc -> moving_local x env M a i w s ->
  wp (recursive_source E sc env (quant_inner triple) [quant_first triple;moving_expr x])
    (moved_result M i g j (RVal (enc_of_prop (inner_prop triple w s P))))
    (moved_exception M i g j) (State (quant_heap M i g P) j).
Proof.
  intros x Ne E sc env M j a i g w s P triple B L W Fit Resolve Local.
  destruct (moving_reads x env M a i w s g P Local) as [_ After].
  destruct (quant_after_move E M j a i g w s P triple B L W Fit After) as (o & [m Run] & Post).
  exists o. split; [|exact Post]. exists m. intros d D.
  rewrite (quant_source_unit x Ne E sc env M j a i g w s P triple Resolve Local).
  exact (Run d D).
Qed.

Theorem quant_action_spec : forall E sc env M j a i g w s P triple,
  below j M -> i < j -> fits_width w -> prop_fits P ->
  type_resolves sc -> quant_local env M a i w s ->
  wp (act (fact_arg E sc env (quant_action triple)))
    (moved_result M i g j (RVal (enc_of_prop (inner_prop triple w s P))))
    (moved_exception M i g j) (State (quant_heap M i g P) j).
Proof.
  intros * B L W Fit Resolve Local.
  exact (moving_post "p" ltac:(discriminate) E sc env M j a i g w s P triple B L W Fit Resolve Local).
Qed.
