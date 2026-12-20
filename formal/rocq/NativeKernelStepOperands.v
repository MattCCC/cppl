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
From CppL Require Import NativeKernelExistentialPartition NativeKernelDynamicParts NativeKernelDynamicSchedule NativeKernelNanPlans NativeKernelNanLocals NativeKernelNanSites NativeKernelNanTests NativeKernelBitSites NativeKernelBitScope NativeKernelIntegerFactoryNames NativeKernelBracedInteger.
From CppL Require Import NativeKernelRowEqualitySites.
From CppL Require Import NativeKernelRowEqualityNames.
From CppL Require Import NativeKernelBracedEquality.
From CppL Require Import Semantics Typing.
From CppL Require Import NativeKernelNegationEquality NativeKernelDivisionEquality.
From CppL Require Import NativeKernelRemainingFive NativeKernelFromTypesSite NativeKernelFromTypesVerified NativeKernelFactoryLists NativeKernelConversionLists NativeKernelFactoryTypeCalls NativeKernelScheduledTruth NativeKernelScheduledExpressions.
From CppL Require Import NativeKernelConversionSupply NativeKernelConversionPlans NativeKernelComparisonSites NativeKernelEqualitySchedules NativeKernelCheckedModes NativeKernelCheckedPosts NativeKernelCheckedExits NativeKernelCheckPlans NativeKernelCheckExits NativeKernelEqualityPartition NativeKernelEqualityExits.
From CppL Require Import NativeKernelMaskedOperand NativeKernelManyMoves NativeKernelManyOrders NativeKernelObservedMoves.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition step_sites id f := filter (calling universal_id) (after_comparisons id f).
Definition after_step id f := filter (fun p => negb (calling universal_id p)) (after_comparisons id f).

Lemma step_divide : forall id f, Permutation (after_comparisons id f)
  (step_sites id f ++ after_step id f).
Proof. intros. exact (separate_sites (calling universal_id) (after_comparisons id f)). Qed.

Theorem step_code : by_function step_sites = [(universal_id,induction_arguments)].
Proof. vm_compute. reflexivity. Qed.

Theorem step_owners : owner_sizes (fun _ => step_sites) = [("induction_step",1)].
Proof. vm_compute. reflexivity. Qed.

Definition step_scopes (fn : positive * func) :=
  map (fun _ => resolved kernel_names (scope_of (snd fn)) (TyName "Type" []))
    (step_sites (fst fn) (snd fn)).
Theorem step_resolutions : flat_map step_scopes kernel_functions = [Some (RClass C_Type)].
Proof. vm_compute. reflexivity. Qed.

Theorem step_shape : forall id f i es, In (id,f) kernel_functions ->
  In (i,es) (step_sites id f) ->
  i = universal_id /\ es = induction_arguments /\ type_resolves (scope_of f).
Proof.
  intros * Owner Site.
  assert (Member : In (i,es) (by_function step_sites)).
  { unfold by_function. apply in_flat_map. exists (id,f). now split. }
  assert (TypeName : In (resolved kernel_names (scope_of f) (TyName "Type" []))
                      (flat_map step_scopes kernel_functions)).
  { apply in_flat_map. exists (id,f). split;[exact Owner|]. unfold step_scopes.
    apply in_map_iff. exists (i,es). now split. }
  rewrite step_resolutions in TypeName. rewrite step_code in Member.
  destruct Member as [H|[]]. injection H as <- <-.
  split;[reflexivity|]. split;[reflexivity|]. destruct TypeName as [H|[]]. exact (eq_sym H).
Qed.

Theorem after_step_code : by_function after_step =
  [(floating_term_id,floating_arguments false);(floating_term_id,floating_arguments true)].
Proof. vm_compute. reflexivity. Qed.

Theorem after_step_owners : owner_sizes (fun _ => after_step) = [("f1",1);("f2",1)].
Proof. vm_compute. reflexivity. Qed.

Definition step_binder := type_expr (EId "binder" []).
Definition root_object sc env x := object_named kernel_names kernel_global kernel_tables sc env (EId x []).

Lemma root_object_read : forall sc env x p, cell_named env x p ->
  forall t, reads_now (root_object sc env x) t (RLoc p).
Proof.
  intros * [ty [Local|Ref]] [M j] d;unfold root_object;cbn [object_named];
    unfold variable_named;first [now rewrite Local|now rewrite Ref].
Qed.

Theorem step_operands : forall E sc env, fact_args E sc env induction_arguments =
  [fact_arg E sc env step_binder;fact_arg E sc env induction_clause].
Proof. reflexivity. Qed.

Theorem step_consumes : forall E sc env, spent (fact_arg E sc env induction_clause) =
  [root_object sc env "range";root_object sc env "next"].
Proof. reflexivity. Qed.

Lemma step_addresses : forall E sc env a b,
  cell_named env "range" a -> cell_named env "next" b ->
  forall t, addresses_now (spent (fact_arg E sc env induction_clause)) t [a;b].
Proof.
  intros * Range Next t. rewrite step_consumes.
  exact (two_addresses _ _ _ a b (root_object_read sc env "range" a Range t)
    (root_object_read sc env "next" b Next t)).
Qed.

Lemma step_reads_binder : forall E sc env p w s, type_resolves sc -> cell_named env "binder" p ->
  reads_from (fact_arg E sc env step_binder) p (V_int w s) (RVal (enc_ty (TInt w s))).
Proof.
  intros * Resolve Name [M j] Get d.
  exact (proj2 (braced_integer_read E sc env M (EId "binder" []) (RLoc p) w (sign_number s) Resolve
    (named_cell E sc env M "binder" p ltac:(discriminate) Name) Get) d j).
Qed.

Definition step_input env M p a b w s :=
  cell_named env "binder" p /\ fetch M p = Some (V_int w s) /\
  cell_named env "range" a /\ cell_named env "next" b /\
  root p <> root a /\ root p <> root b.

Theorem step_order : forall A E sc env M j p a b w s,
  type_resolves sc -> step_input env M p a b w s ->
  let us := fact_args E sc env induction_arguments in
  forall (k : list rv -> exec A) t y, ends (operands E false us k) (State M j) (Returned t y) ->
    forall order run, arranged A us order run -> ends (run k) (State M j) (Returned t y).
Proof.
  intros * Resolve (Name & Get & Range & Next & X & Y). rewrite step_operands.
  assert (Away : avoids_root p [a;b]) by (repeat constructor;assumption).
  exact (observed_exits A E (fact_arg E sc env step_binder) (fact_arg E sc env induction_clause)
    (root_object sc env "range") [root_object sc env "next"] [a;b] p
    (V_int w s) (RVal (enc_ty (TInt w s))) eq_refl eq_refl eq_refl eq_refl
    (step_addresses E sc env a b Range Next) Away
    (step_reads_binder E sc env p w s Resolve Name) (State M j) Get).
Qed.
