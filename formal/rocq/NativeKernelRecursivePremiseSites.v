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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition recursive_id := check_function "check_under" 0.
Definition premise_sites id f := filter (calling recursive_id) (after_mono id f).
Definition after_premises id f :=
  filter (fun p => negb (calling recursive_id p)) (after_mono id f).

Theorem split_premises : forall id f, Permutation (after_mono id f)
  (premise_sites id f ++ after_premises id f).
Proof. intros. exact (separate_sites _ _). Qed.

Inductive premise_kind := BaseCase | StepCase | OpenCase.

Definition premise_callee k := match k with
  | BaseCase => goal_function "induction_base" 0
  | StepCase => goal_function "induction_step" 0
  | OpenCase => goal_function "existential_premise" 0 end.

Definition premise_inputs k := match k with
  | OpenCase => [EUn UDeref (EId "existential" []);EId "proposition" []]
  | _ => [EId "type" [];EUn UDeref (EId "motive" [])] end.

Definition premise_evidence k := EUn UDeref (EArrow
  (EId (match k with OpenCase => "opening" | _ => "induction" end) [])
  (match k with BaseCase => "base" | StepCase => "step" | OpenCase => "consequence" end)).

Definition premise_args k :=
  [EId "context" [];EId "locals" [];EId "assumptions" [];
   ECall (EFunction (premise_callee k)) (premise_inputs k);
   premise_evidence k; EId "limits" []; EBin BAdd (EId "depth" []) (EInt 1 SufNone)].

Theorem premise_calls_exact : by_function premise_sites =
  map (fun k => (recursive_id,premise_args k)) [BaseCase;StepCase;OpenCase].
Proof. vm_compute. reflexivity. Qed.

Theorem premise_owners : owner_sizes (fun _ => premise_sites) = [("check_under",3)].
Proof. vm_compute. reflexivity. Qed.

Theorem premise_residual_count : length (by_function after_premises) = 63.
Proof. vm_compute. reflexivity. Qed.

Lemma premise_shape : forall id f i es, In (id,f) kernel_functions ->
  In (i,es) (premise_sites id f) -> i = recursive_id /\ exists k, es = premise_args k.
Proof.
  intros * Owner Site.
  assert (Member : In (i,es) (by_function premise_sites)).
  { unfold by_function. apply in_flat_map. exists (id,f). now split. }
  rewrite premise_calls_exact in Member. apply in_map_iff in Member as [k [Eq _]].
  injection Eq as <- <-. split; [reflexivity|now exists k].
Qed.
