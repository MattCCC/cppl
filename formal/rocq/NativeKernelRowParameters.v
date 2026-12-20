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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Formal parameter cells for row and f, followed by any unrelated
   local cell. The proofs do not need to rely on the declared tags. *)
Definition row_env n tr tf :=
  [("f",BObj tf (at_cell (S n))); ("row",BObj tr (at_cell n))].

Definition row_state M n k F :=
  extended (extended (State M n) (V_index k)) (V_fmt F).

Lemma row_env_clear : forall n tr tf, operator_clear (row_env n tr tf).
Proof.
  intros. apply operator_format_binding. apply operator_clear_cons;
    [reflexivity|apply operator_clear_nil].
Qed.

Lemma row_state_below : forall M n k F, below n M ->
  below (S (S n)) (memory (row_state M n k F)).
Proof.
  intros * B. exact (below_extended _ (V_fmt F)
    (below_extended (State M n) (V_index k) B)).
Qed.

Lemma row_format_read : forall M n k F tr tf,
  fmt_read (row_env n tr tf) (memory (row_state M n k F)) (at_cell (S n)) F.
Proof. intros. split; [exists tf; now left|apply fetch_here]. Qed.

Lemma row_index_read : forall M n k F, below n M ->
  fetch (memory (row_state M n k F)) (at_cell n) = Some (V_index k).
Proof.
  intros * B. pose proof (below_extended (State M n) (V_index k) B) as First.
  eapply fetch_extends; [|exact (parameter_extends _ _ _ First)]. apply fetch_here.
Qed.

Lemma format_survives : forall env M p F M',
  fmt_read env M p F -> extends M M' -> fmt_read env M' p F.
Proof. intros * [Names Gives] Extra. split; [exact Names|exact (gives_extends _ _ _ _ Gives Extra)]. Qed.

Lemma format_local : forall env M p F x b, x <> "f" -> fmt_read env M p F ->
  fmt_read ((x,b)::env) M p F.
Proof.
  intros * Ne [[t Names] Value]. split; [|exact Value].
  exists t. cbn [assoc]. rewrite String.eqb_sym, (proj2 (String.eqb_neq _ _) Ne). exact Names.
Qed.

Theorem row_fresh_run : forall id f i es E M n k F tr tf,
  In (id,f) kernel_functions -> In (i,es) (row_sites 16 id f) -> below n M ->
  let env := row_env n tr tf in
  let s := row_state M n k F in
  forall route,
  exists a x y, ends (row_source E f env i es) s x /\ ends (row_selected E f env i es F route) s y /\
    factory_exit (memory s) (next s) (part_result (at_cell (S n)) a) x /\
    factory_exit (memory s) (next s) (part_result (at_cell (S n)) a) y.
Proof.
  intros * Member Site B env s route.
  exact (row_termination id f i es E env (memory s) (S (S n)) (at_cell (S n)) F Member Site
    (row_state_below M n k F B) (row_format_read M n k F tr tf) (row_env_clear n tr tf)
    route _ (le_n _)).
Qed.
