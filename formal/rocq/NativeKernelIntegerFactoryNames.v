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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition primitive_names : list (string * op) :=
  [("PrimOp::AddWrap",AddWrap);("PrimOp::Equal",OEq);
   ("PrimOp::Less",OLt);("PrimOp::LessEqual",OLe);
   ("PrimOp::MulFits",MulFits);("PrimOp::MulWrap",MulWrap);
   ("PrimOp::Quotient",OQuot);("PrimOp::Remainder",ORem)].

Definition primitive_clear (env : environment) :=
  forall x o, assoc x primitive_names = Some o -> assoc x env = None.

Definition recognize_primitive sc x :=
  match fields_of_class kernel_names (sc_class sc), assoc x primitive_names with
  | [], Some o =>
    match enumerator kernel_names sc x with
    | Some (VEnum t z) =>
      if negb (String.eqb x "std::is_same_v") && Pos.eqb t E_PrimOp &&
         Z.eqb z (Z.of_nat (op_number o)) then Some o else None
    | _ => None end
  | _, _ => None
  end.

Theorem recognize_primitive_sound : forall E sc env M n p q w s x o,
  primitive_clear env -> recognize_primitive sc x = Some o ->
  supply E sc env M n (EId x []) (int_result w s p q (IntOp o)).
Proof.
  intros * Clear Check. unfold recognize_primitive in Check.
  destruct (fields_of_class _ _) eqn:No; [|discriminate].
  destruct (assoc x primitive_names) as [k|] eqn:Known; [|discriminate].
  destruct (enumerator _ _ _) as [v|] eqn:Enum; [|discriminate].
  destruct v; try discriminate.
  match type of Check with (if ?b then _ else _) = _ => destruct b eqn:Test end;
    [|discriminate].
  injection Check as ->. apply andb_true_iff in Test as [Left Number].
  apply andb_true_iff in Left as [NotSpecial Tag].
  apply negb_true_iff, String.eqb_neq in NotSpecial.
  apply Pos.eqb_eq in Tag. apply Z.eqb_eq in Number. subst.
  specialize (Clear x o Known). apply named_supply; [exact NotSpecial| |].
  - cbn [drops_self]. now rewrite Clear.
  - unfold variable_named. now rewrite Clear,No,Enum.
Qed.

Definition integer_name sc x :=
  if String.eqb x "t" then Some IntCell else
  if String.eqb x "zero" then Some ZeroCell else
  option_map IntOp (recognize_primitive sc x).

Lemma integer_name_valid : forall E sc env M n p q w s x a,
  integer_frame env M p q w s -> primitive_clear env ->
  integer_name sc x = Some a ->
  int_fits a /\ supply E sc env M n (EId x []) (int_result w s p q a).
Proof.
  intros * [TypeAt [ZeroAt _]] Clear H. unfold integer_name in H.
  destruct (String.eqb x "t") eqn:One.
  - apply String.eqb_eq in One. subst. injection H as <-.
    split; [exact I|]. apply cell_supplies; [discriminate|exact TypeAt].
  - destruct (String.eqb x "zero") eqn:Two.
    + apply String.eqb_eq in Two. subst. injection H as <-.
      split; [exact I|]. apply cell_supplies; [discriminate|exact ZeroAt].
    + destruct (recognize_primitive sc x) eqn:Op; [|discriminate]. injection H as <-.
      split; [exact I|now apply recognize_primitive_sound].
Qed.

Lemma primitive_binding : forall x b env,
  assoc x primitive_names = None -> primitive_clear env -> primitive_clear ((x,b)::env).
Proof.
  intros * Unknown Clean y o Hit. cbn [assoc].
  destruct (String.eqb y x) eqn:Eq; [|now apply (Clean y o)].
  apply String.eqb_eq in Eq. subst. congruence.
Qed.
