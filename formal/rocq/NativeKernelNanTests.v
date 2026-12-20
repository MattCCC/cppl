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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition truth_of (b : bool) t := if b then FloatFacts.is1 t else FloatFacts.is0 t.
Definition tested_prop b F o t := truth_of b (FloatFacts.f1 o F t).

Section Predicates.
Context (E : platform) (sc : scope) (env : environment) (M : heap) (n : nat) (p : place) (F : fmt).
Hypothesis B : below n M.
Hypothesis Read : fmt_read env M p F.
Hypothesis Clear : operator_clear env.

Lemma planned_unary : forall d x o e t, recognize_op sc x = Some o ->
  dynamic_part E sc env M n p F d e (TermPart t) ->
  dynamic_part E sc env M n p F (S d) (nan_test x e) (TermPart (FloatFacts.f1 o F t)).
Proof.
  intros * Name T.
  refine (dynamic_build E sc env M n p F d _ [EId x [];EId "f" [];e] _ _ B Read eq_refl (BuildUnary F o t) _).
  constructor;[exact (dynamic_operator E sc env M n p F d x o Clear Name)|].
  constructor;[exact (dynamic_format E sc env M n p F d Read)|].
  constructor;[exact T|constructor].
Qed.

Lemma planned_test : forall d b x o e t, recognize_op sc x = Some o ->
  dynamic_part E sc env M n p F d e (TermPart t) ->
  dynamic_part E sc env M n p F (S (S d)) (tested_value b x e) (PropPart (tested_prop b F o t)).
Proof.
  intros * Name T. pose proof (planned_unary d x o e t Name T) as U.
  destruct b.
  - refine (dynamic_build E sc env M n p F (S d) _ [nan_test x e] _ _ B Read eq_refl
      (BuildTrue F (FloatFacts.f1 o F t)) _).
    constructor;[exact U|constructor].
  - refine (dynamic_build E sc env M n p F (S d) _ [nan_test x e] _ _ B Read eq_refl
      (BuildFalse F (FloatFacts.f1 o F t)) _).
    constructor;[exact U|constructor].
Qed.

Lemma planned_implication : forall d x y P Q,
  dynamic_part E sc env M n p F d x (PropPart P) ->
  dynamic_part E sc env M n p F d y (PropPart Q) ->
  dynamic_part E sc env M n p F (S d) (ECall (EFunction nan_id) [x;y]) (PropPart (PImp P Q)).
Proof.
  intros * L R.
  assert (Node : infer_leaf sc F (ECall (EFunction nan_id) [x;y]) = None)
    by (destruct x;try reflexivity;destruct l;reflexivity).
  refine (dynamic_build E sc env M n p F d _ [x;y] _ _ B Read Node (BuildImplies F P Q) _).
  constructor;[exact L|]. constructor;[exact R|constructor].
Qed.

Definition bind_two e := ECall (EFunction (floats "all2" 0)) [EId "f" [];e].

Lemma planned_all2 : forall d e P,
  dynamic_part E sc env M n p F d e (PropPart P) ->
  dynamic_part E sc env M n p F (S d) (bind_two e) (PropPart (FloatFacts.all2 F P)).
Proof.
  intros * Arg.
  refine (dynamic_build E sc env M n p F d _ [EId "f" [];e] _ _ B Read eq_refl (BuildTwo F P) _).
  constructor;[exact (dynamic_format E sc env M n p F d Read)|]. constructor;[exact Arg|constructor].
Qed.
End Predicates.

Definition nan_scope sc :=
  recognize_op sc "FloatOp::IsNan" = Some IsNan /\
  recognize_op sc "FloatOp::IsFinite" = Some IsFinite.

Lemma nan_site_form : forall id f i es, In (id,f) kernel_functions ->
  In (i,es) (nan_sites id f) ->
  i = nan_id /\ (es = nan_args \/ es = finite_args \/ es = finite_inner).
Proof.
  intros * Owner Site.
  assert (Member : In (i,es) (by_function nan_sites)).
  { unfold by_function. apply in_flat_map. exists (id,f). now split. }
  rewrite nan_code in Member.
  destruct Member as [H|[H|[H|[]]]];injection H as <- <-;auto.
Qed.

Lemma nan_site_scope : forall id f p, In (id,f) kernel_functions ->
  In p (nan_sites id f) -> nan_scope (scope_of f).
Proof.
  intros * Owner Site.
  assert (Member : In (nan_signature (scope_of f)) (flat_map nan_scopes kernel_functions)).
  { apply in_flat_map. exists (id,f). split; [exact Owner|]. unfold nan_scopes.
    apply in_map_iff. exists p. now split. }
  rewrite nan_lookup in Member. apply repeat_spec in Member.
  unfold nan_signature in Member. injection Member as A B. now split.
Qed.
