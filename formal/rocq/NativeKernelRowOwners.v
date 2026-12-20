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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition has_rows (f_sites : nat -> positive -> func -> list site) d (fn : positive * func) :=
  negb (Nat.eqb (length (f_sites d (fst fn) (snd fn) : list site)) 0).

Definition row_owners := filter (has_rows row_sites 16) kernel_functions.

Lemma owner_in_rows : forall id f entry, In (id,f) kernel_functions ->
  In entry (row_sites 16 id f) -> In (id,f) row_owners.
Proof.
  intros * Here Site. apply filter_In. split; [exact Here|].
  unfold has_rows. cbn [fst snd]. destruct (row_sites 16 id f); [contradiction|reflexivity].
Qed.

Definition owner_sizes (test : nat -> positive -> func -> list site) :=
  map (fun fn => (fn_name (snd fn), length (test 16 (fst fn) (snd fn))))
    (filter (has_rows test 16) kernel_functions).

Definition describe_owner (fn : positive * func) :=
  (fn_name (snd fn),length (row_sites 16 (fst fn) (snd fn))).

Theorem row_owners_exact : map describe_owner row_owners =
  [("float_row_at",41);("float_row_from",1)].
Proof. vm_compute. reflexivity. Qed.

Lemma owner_of_two : forall owners id f, In (id,f) owners ->
  map describe_owner owners = [("float_row_at",41);("float_row_from",1)] ->
  fn_name f = "float_row_at" \/ fn_name f = "float_row_from".
Proof.
  intros * Member Exact. pose proof (in_map describe_owner _ _ Member) as Listed.
  rewrite Exact in Listed. destruct Listed as [Eq|[Eq|[]]];
    apply (f_equal (@fst string nat)) in Eq; cbn [describe_owner fst snd] in Eq; auto.
Qed.

Local Opaque row_owners kernel_functions row_sites.
Theorem row_owner : forall id f entry, In (id,f) kernel_functions ->
  In entry (row_sites 16 id f) ->
  fn_name f = "float_row_at" \/ fn_name f = "float_row_from".
Proof.
  intros * Member Site.
  exact (owner_of_two row_owners id f (owner_in_rows id f entry Member Site) row_owners_exact).
Qed.
Local Transparent row_owners kernel_functions row_sites.

Definition owner_count (name : string) :=
  fold_right (fun p acc => if String.eqb (fst p) name then snd p + acc else acc)
    0 (owner_sizes after_rows).

Theorem residual_row_counts :
  (length (owner_sizes after_rows),owner_count "float_row_at",
   owner_count "float_row_from",owner_count "int_row",owner_count "check_under",
   owner_count "shift",owner_count "instantiate") = (34,24,2,15,7,8,8).
Proof. vm_compute. reflexivity. Qed.

Theorem row_parameter_names :
  map (fun fn => map par_name (fn_params (snd fn))) row_owners =
    [["row";"f"];["row";"f";"n"]].
Proof. vm_compute. reflexivity. Qed.
