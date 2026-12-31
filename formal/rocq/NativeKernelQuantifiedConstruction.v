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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelQuantifiedConstructors NativeKernelQuantifiedMap NativeKernelCheckedChain NativeKernelQuantifiedInvocation NativeKernelQuantifiedExits NativeKernelQuantifiedPartition NativeKernelFinalDepth NativeKernelQuantifiedFrame NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
From CppL Require NativeCxxUnitRules.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition binder_type env M q t T :=
  (exists a obj, cell_named env (quant_name q) a /\ fetch M a = Some (VPtr (Some obj)) /\
    t = member obj F_binder) /\ fetch M t = Some (enc_ty T) /\ ty_fits T.

Definition construct_after E sc env k q t :=
  chain (recursive_source E sc env (recursive_prop k) (under_args k q))
    (fun r => kernel E (quantify_id q) [RLoc t;r]).

(* Left to right, the operands read the binder, then construct after the
   nested call, at any counter. *)
Lemma quantify_in_turn : forall E sc env M k q t T j d, binder_type env M q t T ->
  in_turn false (quantify_prefix E sc env q ++ [fact_arg E sc env (under_call k q)])
    (kernel E (quantify_id q)) d (State M j) = construct_after E sc env k q t d (State M j).
Proof.
  intros * [(a & obj & Name & Ptr & ->) _].
  pose proof (quant_binder_field E sc env M q a obj Name Ptr) as [_ Read].
  unfold quantify_prefix. cbn [app in_turn]. unfold chain at 1. rewrite Read. reflexivity.
Qed.

(* For a pair of class parameters, a copied member may allocate before
   or after the second expression. Preserve both orders and the state at
   each exit, including failure to copy and substitution overflow. *)
Definition statement_pair E c u v :=
  [value_unit E kernel_layout u (NativeCxxUnits.ByValue (RClass c));
   value_unit E kernel_layout v (NativeCxxUnits.ByValue (RClass C_Proposition))].

Lemma statement_arguments : forall E M n i c u v p w
  (P Q : rv -> Prop) (X : exception_kind -> Prop),
  all_spent [u;v] = [] ->
  (forall j, n <= j -> ends (act u) (State M j) (Returned (State M j) (RLoc p))) ->
  fetch M p = Some w -> proper w = true -> copying w = CopyOk ->
  NativeCxxUnitRules.settled kernel_layout (RClass c) w ->
  (forall j, n <= j -> pure (act v) M j P X) ->
  (forall r, P r -> exists fs, r = RVal (VObj C_Proposition fs)) ->
  (forall j r, n <= j -> P r -> pure (kernel E i [RVal w;r]) M j Q X) ->
  (forall e, only_allocation e -> X e) ->
  let us := statement_pair E c u v in
  pure (operands E false us (kernel E i)) M n Q X /\
  all_orders us (kernel E i) (returns M n Q) (returns M n X) (State M n).
Proof.
  intros * Clean Read Get Good Copy Ready Action Shape Body Raise us.
  eapply (argument_orders rv E us (kernel E i) M n X [eq (RVal w);P]);[|exact Clean| |].
  - constructor.
    + intros j Le. apply NativeCxxUnitRules.wp_unit.
      exists (Returned (State M j) (RLoc p)). split;[exact (Read j Le)|].
      apply (NativeCxxUnitRules.wp_unit_read E kernel_layout (RClass c) p w M M Name []
        (returns M j (eq (RVal w))) (returns M j X) j ltac:(discriminate) eq_refl Get Good Copy Ready).
      * split;[reflexivity|]. split;[cbn [next];destruct (owns_storage w);lia|reflexivity].
      * intros e Err. exact (conj eq_refl (conj (Nat.le_succ_diag_r j) (Raise e Err))).
    + constructor;[|constructor]. intros j Le. apply NativeCxxUnitRules.wp_unit.
      eapply wp_pure;[exact (Action j Le)| |].
      * intros k r L Post. destruct (Shape r Post) as [fs ->].
        apply (NativeCxxUnitRules.wp_unit_constant E kernel_layout (RClass C_Proposition)
          (VObj C_Proposition fs) (VObj C_Proposition fs) Name []
          (returns M j P) (returns M j X) (State M k) ltac:(discriminate) eq_refl).
        exact (conj eq_refl (conj L Post)).
      * intros k e L Err. exact (conj eq_refl (conj L Err)).
  - intros j rs Le Values. inversion Values as [|p0 r0 ps vs A T];subst.
    inversion T as [|p1 r1 qs ws B U];subst. inversion U;subst.
    exact (pure_later _ _ _ _ _ _ _ Le (Body j _ Le B)).
  - intros j e Le Err. exact (conj eq_refl (conj Le Err)).
Qed.

Definition quantify_units E sc env k q :=
  statement_pair E C_Type (fact_arg E sc env (EArrow (EId (quant_name q) []) "binder"))
    (fact_arg E sc env (under_call k q)).

Lemma quantify_source : forall E sc env k q,
  recursive_source E sc env (quantify_id q) (quantify_args k q) =
    operands E false (quantify_units E sc env k q) (kernel E (quantify_id q)).
Proof. intros. destruct k,q;reflexivity. Qed.

(* The call runs its operands in the order the platform takes, from the
   state the group begins them in. *)
Theorem quantify_direct : forall E sc env M k q j,
  let us := quantify_units E sc env k q in
  exists order run, arranged rv us order run /\
  same_tail (State M j)
    (recursive_source E sc env (quantify_id q) (quantify_args k q))
    (fun d s => run (kernel E (quantify_id q)) d (NativeCxxOrderBridge.begun us s)).
Proof.
  intros E sc env M k q j us. rewrite quantify_source.
  assert (Clean : all_spent us = []) by (destruct k,q;reflexivity).
  destruct (NativeCxxOrderBridge.operands_arranged rv E us (kernel E (quantify_id q)) (State M j) Clean)
    as (order' & run' & Plan' & Same).
  exists order', run'. split; [exact Plan'|]. exists 0. intros d _. exact (Same d).
Qed.

Definition quantified_value q T f i P :=
  checked_bind (under_value f i P) (fun R => Some (quantified_prop q T R)).

Theorem construct_checked : forall E sc env M k q p b i P f t T n,
  nested_setup env M k q p b i P -> traversal_map M b k f -> binder_type env M q t T ->
  below n M -> checked_run (construct_after E sc env k q t)
    M n (quantified_value q T f i P) enc_of_prop prop_fits.
Proof.
  intros * Ready Map [_ [Get Ty]] B.
  unfold construct_after,quantified_value. eapply checked_chain.
  - exact (under_checked E sc env M k q p b i P f n Ready Map B).
  - intros R Eq Fit j Le. exact (construct_quantifier E q (RLoc t) T R M j
      (below_later _ _ _ B Le) Get Ty Fit).
Qed.

Lemma quantify_child : forall E sc env M q i P f t T n v,
  binder_type env M q t T -> below n M -> spent v = [] ->
  (forall j, n <= j -> checked_run (act v) M j (under_value f i P) enc_of_prop prop_fits) ->
  let us := statement_pair E C_Type
    (fact_arg E sc env (EArrow (EId (quant_name q) []) "binder")) v in
  let result := quantified_value q T f i P in
  checked_run (operands E false us (kernel E (quantify_id q))) M n result enc_of_prop prop_fits /\
  all_orders us (kernel E (quantify_id q))
    (returns M n (computes result enc_of_prop prop_fits)) (returns M n (overflows result)) (State M n).
Proof.
  intros * [(a & obj & Name & Ptr & ->) [Get Ty]] B Clean Child us result.
  unfold us.
  eapply (statement_arguments E M n (quantify_id q) C_Type _ _ (member obj F_binder) (enc_ty T)
    (computes (under_value f i P) enc_of_prop prop_fits)).
  - cbn [all_spent]. rewrite Clean. destruct q;reflexivity.
  - intros j Le. exists 0. intros d _.
    exact (proj2 (quant_binder_field E sc env M q a obj Name Ptr) d j).
  - exact Get.
  - reflexivity.
  - exact (ty_copies T Ty).
  - split;[discriminate|reflexivity].
  - intros j Le. eapply wp_pure.
    + exact (Child j Le).
    + intros m r L Done. exact (conj eq_refl (conj L Done)).
    + intros m e L Err. split;[reflexivity|]. split;[exact L|].
      eapply overflows_mono;[exact Err|]. unfold result,quantified_value,checked_bind. now intros ->.
  - intros r (R & OK & -> & Fit). eexists. reflexivity.
  - intros j r Le (R & OK & -> & Fit). unfold result,quantified_value,checked_bind. rewrite OK.
    exact (construct_quantifier E q (RVal (enc_ty T)) T R M j
      (below_later _ _ _ B Le) eq_refl Ty Fit).
  - intros e Err. now left.
Qed.

Theorem quantify_both : forall E sc env M k q p b i P f t T n,
  nested_setup env M k q p b i P -> traversal_map M b k f -> binder_type env M q t T ->
  below n M ->
  let result := quantified_value q T f i P in
  checked_run (recursive_source E sc env (quantify_id q) (quantify_args k q))
    M n result enc_of_prop prop_fits /\
  all_orders (quantify_units E sc env k q) (kernel E (quantify_id q))
    (returns M n (computes result enc_of_prop prop_fits)) (returns M n (overflows result)) (State M n).
Proof.
  intros * Ready Map Ty B result. rewrite quantify_source.
  apply (quantify_child E sc env M q i P f t T n (fact_arg E sc env (under_call k q)) Ty B).
  - destruct k,q;reflexivity.
  - intros j Le. exact (under_checked E sc env M k q p b i P f j Ready Map (below_later _ _ _ B Le)).
Qed.

Theorem quantify_checked : forall E sc env M k q p b i P f t T n,
  nested_setup env M k q p b i P -> traversal_map M b k f -> binder_type env M q t T ->
  below n M -> checked_run (recursive_source E sc env (quantify_id q) (quantify_args k q))
    M n (quantified_value q T f i P) enc_of_prop prop_fits.
Proof.
  intros * Ready Map Ty B.
  exact (proj1 (quantify_both E sc env M k q p b i P f t T n Ready Map Ty B)).
Qed.

Theorem quantify_permuted : forall E sc env M k q p b i P f t T n,
  nested_setup env M k q p b i P -> traversal_map M b k f -> binder_type env M q t T ->
  below n M -> let us := fact_args E sc env (quantify_args k q) in
  forall order run, Permutation order us -> arranged rv us order run ->
  checked_run (run (kernel E (quantify_id q)))
    M n (quantified_value q T f i P) enc_of_prop prop_fits.
Proof.
  intros * Ready Map Ty B us order run Perm Plan.
  assert (Frame := nested_ready_frame _ _ _ _ _ _ _ _ Ready).
  destruct (final_trial_turn rv (live_heap M) 2 (quantify_prefix E sc env q)
    (fact_arg E sc env (under_call k q)) (binder_read E sc env M k q (quantified_setup _ _ _ _ Frame))
    (under_preserves E sc env M k q Frame)) as [m Orders].
  eapply checked_tail; [|exact (construct_checked E sc env M k q p b i P f t T n Ready Map Ty B)].
  exists m. intros d D. rewrite (Orders d D order run Plan _ (State M n) (conj eq_refl B)).
  symmetry. exact (quantify_in_turn E sc env M k q t T n d Ty).
Qed.
