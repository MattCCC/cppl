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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelRowParameters NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* float_row_from adds a reference before creating t. Keeping the
   tail abstract also covers float_row_at without that reference. *)
Definition with_type env m := ("t", BObj (RClass C_Type) (at_cell m))::env.
Definition type_state M m F := extended (State M m) (enc_ty (TFloat F)).

Lemma with_type_read : forall env M m F,
  type_read (with_type env m) (memory (type_state M m F)) (at_cell m) (TFloat F).
Proof.
  intros. split; [exists (RClass C_Type); now left|].
  split; [apply fetch_here|exact I].
Qed.

Lemma with_type_clear : forall env m, operator_clear env -> operator_clear (with_type env m).
Proof. intros. apply operator_clear_cons; [reflexivity|assumption]. Qed.

Lemma with_type_format : forall env M m F p, below m M -> fmt_read env M p F ->
  fmt_read (with_type env m) (memory (type_state M m F)) p F.
Proof.
  intros * B Read. apply format_local; [discriminate|].
  eapply format_survives; [exact Read|exact (parameter_extends M m _ B)].
Qed.

Lemma with_reference_frame : forall env M F p t q,
  operator_clear env -> fmt_read env M p F ->
  let env' := ("n",BRef t q)::env in operator_clear env' /\ fmt_read env' M p F.
Proof.
  intros * C R env'. split.
  - apply operator_clear_cons; [reflexivity|exact C].
  - apply format_local; [discriminate|exact R].
Qed.

Theorem live_type_frame : forall id f i es E env M m F p,
  In (id,f) kernel_functions -> In (i,es) (row_and_typed id f) ->
  below m M -> fmt_read env M p F -> operator_clear env ->
  let s := type_state M m F in
  let names := with_type env m in
  exists r, forall route j, next s <= j ->
    pure (row_source E f names i es) (memory s) j (eq r) only_allocation /\
    pure (selected_row f i es E names F route) (memory s) j (eq r) only_allocation.
Proof.
  intros * Member Site B R C s names.
  apply (both_row_classes id f i es E names (memory s) (next s) p F Member Site).
  - exact (below_extended (State M m) _ B).
  - exact (with_type_format env M m F p B R).
  - now apply with_type_clear.
  - intros _. exists (at_cell m). apply with_type_read.
Qed.

Theorem full_row_frame : forall id f i es E M m k F tr tf,
  In (id,f) kernel_functions -> In (i,es) (row_and_typed id f) -> below m M ->
  let base := row_state M m k F in
  let s := type_state (memory base) (next base) F in
  let names := with_type (row_env m tr tf) (next base) in
  exists r, forall route,
    pure (row_source E f names i es) (memory s) (next s) (eq r) only_allocation /\
    pure (selected_row f i es E names F route) (memory s) (next s) (eq r) only_allocation.
Proof.
  intros * Member Site B base s names.
  destruct (live_type_frame id f i es E (row_env m tr tf) (memory base) (next base) F
    (at_cell (S m)) Member Site (row_state_below M m k F B)
    (row_format_read M m k F tr tf) (row_env_clear m tr tf)) as [r Good].
  exists r. intros route. exact (Good route (next s) (le_n _)).
Qed.
