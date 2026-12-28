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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition mono_roles E sc env F pick es x y :=
  [fact_arg E sc env (EId "f" []);
   Operand Action (premise_run E (premise_roles E sc env F pick es)) [];
   Operand (role_of x) (row_run 16 E sc env F pick [2] x) [];
   Operand (role_of y) (row_run 16 E sc env F pick [3] y) []].

Definition mono_in_order E sc env F pick es x y :=
  pick [] mono_id (mono_roles E sc env F pick es x y) (kernel E mono_id).

Lemma scheduled_terms : forall E sc env M n p F pick x t pos,
  below n M -> fmt_read env M p F -> operator_clear env -> strategy_ok pick ->
  infer_tree 16 sc F x = Some (TermPart t) ->
  argument_contract M n only_allocation
    (Operand (role_of x) (row_run 16 E sc env F pick [pos] x) [])
    (eq (RVal (enc_of_term t))).
Proof.
  intros * B R C OK Check. pose proof (row_scheduled 16 E sc env M n p F
    pick B R C OK x (TermPart t) Check [pos]) as Run.
  exact (proj2 (proj1 (schedules_sound _ _ _ _ _) _ _ _ Run)).
Qed.

Theorem mono_contracts : forall E sc env M n p F pick es x y ps t u,
  below n M -> fmt_read env M p F -> operator_clear env -> strategy_ok pick ->
  infer_parts (infer_tree 16 sc F) es = Some (map PropPart ps) ->
  infer_tree 16 sc F x = Some (TermPart t) ->
  infer_tree 16 sc F y = Some (TermPart u) ->
  contracts M n only_allocation (mono_roles E sc env F pick es x y)
    (map (@eq rv) (mono_values p ps t u)).
Proof.
  intros * B R C OK Parts Left Right.
  constructor; [exact (proj2 (proj2 (format_supply E sc env M n p F R)))|].
  constructor; [exact (scheduled_premises E sc env M n p F pick es ps B R C OK Parts)|].
  constructor; [exact (scheduled_terms E sc env M n p F pick x t 2 B R C OK Left)|].
  constructor; [exact (scheduled_terms E sc env M n p F pick y u 3 B R C OK Right)|constructor].
Qed.

Theorem mono_both : forall E sc env M n p F es x y ps t u,
  below n M -> fmt_read env M p F -> operator_clear env ->
  infer_parts (infer_tree 16 sc F) es = Some (map PropPart ps) ->
  infer_tree 16 sc F x = Some (TermPart t) ->
  infer_tree 16 sc F y = Some (TermPart u) -> length ps <= 2 ->
  let args := [EId "f" [];EList es;x;y] in
  let r := mono_result F ps t u in
  let source := act (fact_arg E sc env (ECall (EFunction mono_id) args)) in
  value_after M n source r /\
  forall pick, strategy_ok pick -> value_after M n (mono_in_order E sc env F pick es x y) r.
Proof.
  intros * B R C Parts Left Right Size args r source.
  destruct (mono_source E sc env M n p F es x y ps t u B R C Parts Left Right Size)
    as [Inputs Body]. split.
  - exact (proj2 (proj2 (factory_supplies _ _ _ _ _ _ _ _ _ Inputs Body))).
  - intros pick OK. pose proof (mono_contracts E sc env M n p F pick es x y ps t u
      B R C OK Parts Left Right) as Cs.
    destruct (OK [] mono_id (mono_roles E sc env F pick es x y)) as [order Plan].
    exact (ordered_node E M n _ _ _ _ _ _ Cs (proj1 Body) Plan).
Qed.

Definition mono_selected E sc env F args route : exec rv :=
  match args with
  | [_;EList es;x;y] => mono_in_order E sc env F (indexed_strategy route) es x y
  | _ => undefined end.

Theorem mono_results : forall id f i args E env M n p F,
  In (id,f) kernel_functions -> In (i,args) (mono_sites id f) ->
  below n M -> fmt_read env M p F -> operator_clear env ->
  nested_outcomes (row_source E f env i args) (mono_selected E (scope_of f) env F args) M n.
Proof.
  intros * Owner Site B R C.
  destruct (mono_at_site _ _ _ _ Owner Site) as [-> All].
  destruct (All F) as [ps [t [u Check]]].
  destruct (mono_input_sound _ _ _ _ _ _ Check) as (es & x & y & -> & Parts & Left & Right & Len).
  destruct (mono_both E _ _ _ _ _ _ _ _ _ _ _ _ B R C Parts Left Right Len) as [A D].
  exists (mono_result F ps t u). intros route j Size. split.
  - exact (A j Size).
  - exact (D _ (indexed_strategy_ok route) j Size).
Qed.
