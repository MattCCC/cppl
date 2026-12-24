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
From CppL Require Import NativeKernelStaticMoveOperands NativeKernelStaticMoveSites NativeKernelStaticMoveReturns.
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

(* induction_step names the type of its binder before the call that binds it.
   The call then has one operand that acts beside names that are moved, which
   is a static move site: the call is found there, and the two classes above
   hold no site any more. *)
Definition step_test id (p : site) :=
  (Pos.eqb id (goal_function "induction_step" 0) && calling universal_id p)%bool.
Definition step_calls id f := filter (step_test id) (cast_sites id f).

Theorem step_code : by_function step_calls = [(universal_id,induction_arguments)].
Proof. vm_compute. reflexivity. Qed.

Theorem step_owners : owner_sizes (fun _ => step_calls) = [("induction_step",1)].
Proof. vm_compute. reflexivity. Qed.

Theorem step_sites_code : by_function step_sites = [].
Proof. vm_compute. reflexivity. Qed.

Theorem after_step_code : by_function after_step = [].
Proof. vm_compute. reflexivity. Qed.

Theorem after_step_owners : owner_sizes (fun _ => after_step) = [].
Proof. vm_compute. reflexivity. Qed.

Lemma step_sites_none : forall id f p, In (id,f) kernel_functions -> ~ In p (step_sites id f).
Proof.
  intros id f p Owner Site.
  assert (Member : In p (by_function step_sites)).
  { unfold by_function. apply in_flat_map. exists (id,f). split;[exact Owner|exact Site]. }
  rewrite step_sites_code in Member. exact Member.
Qed.

Lemma after_step_none : forall id f p, In (id,f) kernel_functions -> ~ In p (after_step id f).
Proof.
  intros id f p Owner Site.
  assert (Member : In p (by_function after_step)).
  { unfold by_function. apply in_flat_map. exists (id,f). split;[exact Owner|exact Site]. }
  rewrite after_step_code in Member. exact Member.
Qed.

(* The scope of the site still resolves `Type` to the kernel's class: the
   declaration before the call needs it where the operand `Type{binder}` did. *)
Definition step_scopes (fn : positive * func) :=
  map (fun _ => resolved kernel_names (scope_of (snd fn)) (TyName "Type" []))
    (step_calls (fst fn) (snd fn)).
Theorem step_resolutions : flat_map step_scopes kernel_functions = [Some (RClass C_Type)].
Proof. vm_compute. reflexivity. Qed.

(* The site is a static move site of a function without fields. *)
Theorem step_shape : forall id f i es, In (id,f) kernel_functions ->
  In (i,es) (step_calls id f) ->
  i = universal_id /\ es = induction_arguments /\ In (i,es) (cast_sites id f) /\
  fields_of_class kernel_names (sc_class (scope_of f)) = [] /\ type_resolves (scope_of f).
Proof.
  intros * Owner Site.
  assert (Member : In (i,es) (by_function step_calls)).
  { unfold by_function. apply in_flat_map. exists (id,f). split;[exact Owner|exact Site]. }
  assert (TypeName : In (resolved kernel_names (scope_of f) (TyName "Type" []))
                      (flat_map step_scopes kernel_functions)).
  { apply in_flat_map. exists (id,f). split;[exact Owner|]. unfold step_scopes.
    apply in_map_iff. exists (i,es). split;[reflexivity|exact Site]. }
  rewrite step_resolutions in TypeName. rewrite step_code in Member.
  destruct Member as [H|[]]. injection H as <- <-.
  split;[reflexivity|]. split;[reflexivity|].
  unfold step_calls in Site. apply filter_In in Site as [Cast _].
  split;[exact Cast|].
  split;[|destruct TypeName as [H|[]];exact (eq_sym H)].
  unfold cast_sites in Cast. apply filter_In in Cast as [_ Test]. unfold cast_site in Test.
  destruct (fields_of_class kernel_names (sc_class (scope_of f)));[reflexivity|discriminate].
Qed.

(* The type that the call gives up is the one the statement before the return
   declares from the binder: the calls of the statement that follows such a
   declaration, read off the body. *)
Definition names_binder (e : expr) : bool :=
  match e with EId b [] => String.eqb b "binder" | _ => false end.
Definition names_binder_type (s : stmt) : bool :=
  match s with
  | SDecl (TyName n []) x (IBrace [e]) =>
      (String.eqb n "Type" && String.eqb x "binder_type" && names_binder e)%bool
  | _ => false
  end.
Fixpoint typed_in (s : stmt) : list site :=
  match s with
  | SSeq a b => if names_binder_type a then statement_sites b else typed_in a ++ typed_in b
  | SBlock a => typed_in a
  | SIf _ head _ a b => typed_in head ++ typed_in a ++ typed_in b
  | SWhile _ a => typed_in a
  | SFor head _ _ a => typed_in head ++ typed_in a
  | SForRange _ _ _ a => typed_in a
  | SSwitch _ gs => flat_map (fun g => typed_in (snd g)) gs
  | STry a hs => typed_in a ++ flat_map (fun h => typed_in (snd h)) hs
  | _ => []
  end.
Definition typed_calls id :=
  flat_map (fun fn => if Pos.eqb (fst fn) id
    then match fn_body (snd fn) with Some s => typed_in s | None => [] end else [])
    kernel_functions.

Example step_declared :
  filter (calling universal_id) (typed_calls (goal_function "induction_step" 0)) =
  [(universal_id,induction_arguments)].
Proof. vm_compute. reflexivity. Qed.

Definition step_binder := move_name_expr "binder_type".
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

(* What the two operands move from: the named type, and the two statements. *)
Theorem step_consumes : forall E sc env,
  spent (fact_arg E sc env step_binder) = [root_object sc env "binder_type"] /\
  spent (fact_arg E sc env induction_clause) =
    [root_object sc env "range";root_object sc env "next"].
Proof. intros. split;reflexivity. Qed.

Lemma step_addresses : forall E sc env a b,
  cell_named env "range" a -> cell_named env "next" b ->
  forall t, addresses_now (spent (fact_arg E sc env induction_clause)) t [a;b].
Proof.
  intros * Range Next t. rewrite (proj2 (step_consumes E sc env)).
  exact (two_addresses _ _ _ a b (root_object_read sc env "range" a Range t)
    (root_object_read sc env "next" b Next t)).
Qed.

(* The first operand only names the type: its place, in the store as it is. *)
Lemma step_reads_binder : forall E sc env c, cell_named env "binder_type" c ->
  assoc "std::move" env = None ->
  forall t, reads_now (act (fact_arg E sc env step_binder)) t (RMove c).
Proof.
  intros * Name Clear [M j] d.
  destruct (named_cell E sc env M "binder_type" c ltac:(discriminate) Name) as [Keep Read].
  unfold step_binder,move_name_expr,fact_arg,argument_role in *. cbn [operand_of act] in *.
  rewrite eval_call,Clear.
  change (operands E false (fact_args E sc env [EId "binder_type" []])
    (library_function kernel_layout E "std::move" []) d (State M j) =
    Some (Returned (State M j) (RMove c))).
  unfold fact_args,call_roles. cbn [roles_in]. rewrite Keep.
  change (chain (NativeCxxSemantics.eval kernel_names kernel_global kernel_layout E kernel_tables
    (kernel E) sc env (EId "binder_type" [])) (fun r => library_function kernel_layout E "std::move" [] [r])
    d (State M j) = Some (Returned (State M j) (RMove c))).
  unfold chain at 1. rewrite Read. reflexivity.
Qed.

Lemma step_moves : forall E sc env, free false (fact_args E sc env induction_arguments) = false.
Proof. reflexivity. Qed.

(* One operand acts: the nested implication. The other names an object. *)
Lemma step_actions : cast_actions induction_arguments = 1.
Proof. reflexivity. Qed.

(* Where the call returns, every order of its two operands returns the same in
   the same store. Nothing is asked of the store: the operand that does not act
   is a name, which evaluates alike wherever it stands. *)
Theorem step_order : forall A E sc env,
  fields_of_class kernel_names (sc_class sc) = [] -> assoc "std::move" env = None ->
  let us := fact_args E sc env induction_arguments in
  forall (k : list rv -> exec A) s t y, ends (operands E false us k) s (Returned t y) ->
    forall order run, arranged A us order run -> ends (run k) s (Returned t y).
Proof.
  intros * Empty Clear us k s t y [h Src] order run Plan.
  exists h. intros d Ge.
  pose proof (raw_return A E us (passive_arguments kernel_names kernel_global kernel_layout E
    kernel_tables (kernel E) sc env induction_arguments) k d s t y (Src d Ge)) as Source.
  unfold us in Source. rewrite step_moves in Source.
  pose proof (no_invalid A _ _ _ (source_order A (fact_args E sc env induction_arguments))
    k d s t y Source) as Good.
  assert (Count : cast_actions induction_arguments <= 1) by (rewrite step_actions; apply le_n).
  rewrite (single_action_order A _ _ _ Plan (cast_single E sc env Empty Clear induction_arguments Count Good)).
  exact Source.
Qed.

(* The orders agree with one another on every outcome, an exception as well,
   once the operands are valid, which a returning evaluation shows. *)
Theorem step_orders_agree : forall A E sc env,
  fields_of_class kernel_names (sc_class sc) = [] -> assoc "std::move" env = None ->
  let us := fact_args E sc env induction_arguments in
  Forall (fun u => ~ invalid_operand u) us ->
  forall l r left right, arranged A us l left -> arranged A us r right ->
  forall (k : list rv -> exec A) d s, left k d s = right k d s.
Proof.
  intros * Empty Clear us Good l r left right L R k d s.
  assert (Count : cast_actions induction_arguments <= 1) by (rewrite step_actions; apply le_n).
  pose proof (cast_single E sc env Empty Clear induction_arguments Count Good) as One.
  rewrite (single_action_order A _ _ _ L One), (single_action_order A _ _ _ R One). reflexivity.
Qed.
