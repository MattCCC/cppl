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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition infer_proposition w s i args :=
  match args with
  | [IntTerm x] =>
      if Pos.eqb i (ints "is1" 0) then Some (IntProp (IntFacts.is1 x))
      else if Pos.eqb i (ints "is0" 0) then Some (IntProp (IntFacts.is0 x))
      else None
  | [IntProp A;IntProp B] =>
      if Pos.eqb i (ints "implies" 0) then Some (IntProp (PImp A B)) else None
  | [IntCell;IntProp A] =>
      if Pos.eqb i (ints "all2" 0) then Some (IntProp (both_int w s A))
      else if Pos.eqb i (ints "all3" 0) then Some (IntProp (three_int w s A))
      else if Pos.eqb i (ints "quotient_product_fits" 0) then Some (IntProp (product_condition w s A))
      else None
  | [IntCell;IntProp A;IntProp B] =>
      if Pos.eqb i (ints "toward_zero" 0) then Some (IntProp (toward_condition w s A B)) else None
  | [IntCell;IntProp A;IntTerm x;IntTerm y] =>
      if Pos.eqb i (ints "antitone" 0) then Some (IntProp (antitone_condition w s A x y)) else None
  | _ => None end.

Theorem infer_proposition_exact : forall w s i args a,
  infer_proposition w s i args = Some a <-> proposition_step w s i args a.
Proof.
  intros *; split; intros H; [|destruct H;reflexivity].
  unfold infer_proposition in H.
  repeat lazymatch type of H with
  | (if Pos.eqb ?a ?b then _ else _) = _ =>
      let Eq := fresh "Eq" in destruct (Pos.eqb a b) eqn:Eq;
      [apply Pos.eqb_eq in Eq; subst a|]; try discriminate
  | (match ?x with _ => _ end) = _ => destruct x; try discriminate
  end; injection H as <-; constructor.
Qed.

Definition int_build w s i args :=
  match numeric_step w s i args with
  | Some v => Some v | None => infer_proposition w s i args end.

Lemma int_build_valid : forall E env M n p q w s,
  below n M -> integer_frame env M p q w s ->
  forall i args v, int_build w s i args = Some v -> Forall int_fits args ->
  int_fits v /\ factory_units E M n i (map (int_result w s p q) args) (int_result w s p q v).
Proof.
  intros * B Frame i args v H All. unfold int_build in H.
  destruct (numeric_step _ _ _ _) eqn:Num.
  - injection H as <-. exact (numeric_step_valid E _ _ _ _ _ _ _ B Frame _ _ _ Num All).
  - apply infer_proposition_exact in H. destruct Frame as [_ [_ [Read [_ Width]]]].
    split; [exact (proposition_step_fits _ _ _ _ _ Width H All)|].
    exact (proposition_step_valid _ _ _ _ _ _ _ _ _ _ B Read Width H All).
Qed.

Definition int_scan sc w s := scan_call (integer_atom sc) (int_build w s).

Theorem int_scan_sound : forall E sc env M n p q w s,
  below n M -> integer_frame env M p q w s -> primitive_clear env ->
  forall d e v, int_scan sc w s d e = Some v ->
  checked_tree (integer_atom sc) E sc env M n int_fits (int_result w s p q) d e v.
Proof.
  intros * B R C. apply scan_call_sound.
  - exact (integer_atom_valid E sc env M n p q w s B R C).
  - exact (int_build_valid E env M n p q w s B R).
Qed.

Definition integer_site f (p : site) :=
  match int_scan (scope_of f) 0 true 17 (ECall (EFunction (fst p)) (snd p)) with
  | Some _ => true | None => false end.

Definition integer_sites id f := filter (integer_site f) (after_typed id f).
Definition after_integer id f := filter (fun p => negb (integer_site f p)) (after_typed id f).

Theorem integer_owner_counts : owner_sizes (fun _ => integer_sites) =
  [("quotient_product_fits",1);("toward_zero",1);("int_row",19)].
Proof. vm_compute. reflexivity. Qed.

Theorem integer_counts :
  (length (by_function integer_sites), length (by_function after_integer)) = (21,80).
Proof. vm_compute. reflexivity. Qed.

Theorem integer_partition : Permutation direct_calls
    (by_function (fun id f => extended_body id f ++ row_and_typed id f ++ integer_sites id f)
     ++ by_function after_integer).
Proof.
  apply partition_by_function. intros id f.
  eapply Permutation_trans; [apply split_extended|]. rewrite <- app_assoc.
  apply Permutation_app_head. eapply Permutation_trans; [apply split_typed|].
  rewrite <- app_assoc. apply Permutation_app_head. apply separate_sites.
Qed.
