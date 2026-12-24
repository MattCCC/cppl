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
From CppL Require Import NativeKernelQuantifierPartition NativeKernelQuantifierSites NativeKernelPropositions NativeKernelSubstitution NativeKernelConnectiveConstructors NativeKernelFactoryTypeCalls NativeKernelBoxedField NativeKernelSpendingOrders NativeKernelCleanActions NativeKernelCleanInterleave NativeKernelTwoEvaluations NativeKernelRecursiveExits NativeKernelRowOwners.
From CppL Require Import CheckedSubstitution.
From CppL Require Import NativeKernelExistentialSite.
From CppL Require Import NativeKernelExistentialReads.
From CppL Require Import NativeKernelGoalShift.
From CppL Require Import NativeKernelExistentialOrders NativeKernelMaskedExact NativeKernelLateReplay NativeKernelMemberOrders.
From CppL Require Import NativeKernelExistentialNested.
From CppL Require Import NativeKernelNanPartition NativeKernelExistentialFinish NativeKernelExistentialSchedule.
From CppL Require Import NativeKernelEqualityPartition NativeKernelRemainingChecks NativeKernelIntegerMethod NativeKernelFacts NativeKernelRelativeOrder NativeKernelRelativeDepth NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelFinalTrial NativeKernelFinalDepth.
From CppL Require Import NativeKernelRowEqualitySites NativeKernelFromTypesSite.
From CppL Require Import NativeKernelFromTypesVerified NativeKernelNanSites NativeKernelNanLocals NativeKernelBracedInteger.
From CppL Require Import NativeKernelStaticMoveSites.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition floating_term_id := term_header "Term::float_primitive" 0.
Definition ordinary_term_id := term_header "Term::primitive" 0.
Definition float_type_expr := ECall (EFunction (type_header "Type::floating" 0)) [EId "f" []].
Definition move_name_expr x := ECall (EId "std::move" []) [EId x []].
Definition moving_terms (two : bool) :=
  if two then [move_name_expr "a";move_name_expr "b"] else [move_name_expr "a"].
(* f1 and f2 name the type, `Type type = Type::floating(f);`, before the call,
   which moves it. *)
Definition floating_arguments two := [EId "op" [];move_name_expr "type";EList (moving_terms two)].
Definition less_arguments := [EId "PrimOp::LessEqual" [];EId "n" [];EList [row_index 1;row_index 0]].
Definition cast_operand z := nan_test "FloatOp::FOfInt" (row_index z).
Definition compare_arguments :=
  [EId "FloatOp::FLe" [];EId "f" [];cast_operand 1;cast_operand 0].
Definition true_expr e := ECall (EFunction (floats "is1" 0)) [e].
Definition monotone_arguments :=
  [true_expr (ECall (EFunction ordinary_term_id) less_arguments);
   true_expr (ECall (EFunction (floats "f2" 0)) compare_arguments)].
Definition trunc_arguments := [EId "FloatOp::FTrunc" [];EId "t" [];EList [cast_operand 0]].
Definition round_trip_arguments :=
  [EId "t" [];ECall (EFunction floating_term_id) trunc_arguments;row_index 0].
Definition induction_tail := ECall (EFunction premise_imp) [EId "body" [];move_name_expr "next"].
Definition induction_clause := ECall (EFunction premise_imp) [move_name_expr "range";induction_tail].
(* induction_step names the type of its binder, `Type binder_type{binder};`,
   before the call, which moves it. *)
Definition induction_arguments := [move_name_expr "binder_type";induction_clause].

(* The sites that the classes before leave: the two of float_row_from. The
   calls of f1, f2 and induction_step that stood here have one operand that
   acts beside moved names now, and are static move sites. *)
Theorem after_types_code : by_function after_types =
  [(nan_id,monotone_arguments);(equation_id,round_trip_arguments)].
Proof. vm_compute. reflexivity. Qed.

Theorem after_types_owners : owner_sizes (fun _ => after_types) = [("float_row_from",2)].
Proof. vm_compute. reflexivity. Qed.

Theorem after_types_shape : forall id f i es, In (id,f) kernel_functions ->
  In (i,es) (after_types id f) ->
  (i = nan_id /\ es = monotone_arguments) \/
  (i = equation_id /\ es = round_trip_arguments).
Proof.
  intros * Owner Site.
  assert (Member : In (i,es) (by_function after_types)).
  { unfold by_function. apply in_flat_map. exists (id,f). now split. }
  rewrite after_types_code in Member.
  destruct Member as [H|[H|[]]];injection H as <- <-.
  - left;now split.
  - right;now split.
Qed.

(* The calls of f1 and f2 among the static move sites. *)
Definition floating_test id (p : site) :=
  ((Pos.eqb id (floats "f1" 0) || Pos.eqb id (floats "f2" 0)) && calling floating_term_id p)%bool.
Definition floating_calls id f := filter (floating_test id) (cast_sites id f).

Theorem floating_code : by_function floating_calls =
  [(floating_term_id,floating_arguments false);(floating_term_id,floating_arguments true)].
Proof. vm_compute. reflexivity. Qed.

Theorem floating_owners : owner_sizes (fun _ => floating_calls) = [("f1",1);("f2",1)].
Proof. vm_compute. reflexivity. Qed.

Theorem floating_shape : forall id f i es, In (id,f) kernel_functions ->
  In (i,es) (floating_calls id f) ->
  i = floating_term_id /\ (exists two, es = floating_arguments two) /\ In (i,es) (cast_sites id f) /\
  fields_of_class kernel_names (sc_class (scope_of f)) = [].
Proof.
  intros * Owner Site.
  assert (Member : In (i,es) (by_function floating_calls)).
  { unfold by_function. apply in_flat_map. exists (id,f). now split. }
  rewrite floating_code in Member.
  assert (Cast : In (i,es) (cast_sites id f)).
  { unfold floating_calls in Site. apply filter_In in Site as [Cast _]. exact Cast. }
  assert (Empty : fields_of_class kernel_names (sc_class (scope_of f)) = []).
  { unfold cast_sites in Cast. apply filter_In in Cast as [_ Test]. unfold cast_site in Test.
    destruct (fields_of_class kernel_names (sc_class (scope_of f)));[reflexivity|discriminate]. }
  destruct Member as [H|[H|[]]];injection H as <- <-;
    (split;[reflexivity|split;[|split;[exact Cast|exact Empty]]]);
    [now exists false|now exists true].
Qed.
