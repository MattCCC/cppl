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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Names here nominate candidates only. Resolve each enumerator in
   the actual scope and compare both the enum tag and its payload. *)
Definition operator_names : list (string * fop) :=
  [("FloatOp::FAdd", FAdd);
   ("FloatOp::FSub", FSub);
   ("FloatOp::FMul", FMul);
   ("FloatOp::FDiv", FDiv);
   ("FloatOp::FNeg", FNeg);
   ("FloatOp::FEq", FEq);
   ("FloatOp::FLt", FLt);
   ("FloatOp::FLe", FLe);
   ("FloatOp::FUnord", FUnord);
   ("FloatOp::IsNan", IsNan);
   ("FloatOp::IsInf", IsInf);
   ("FloatOp::IsFinite", IsFinite);
   ("FloatOp::Signbit", Signbit);
   ("FloatOp::FOfInt", FOfInt);
   ("FloatOp::FTrunc", FTrunc);
   ("FloatOp::FConvert", FConvert)].

Definition operator_clear (env : environment) :=
  forall x o, assoc x operator_names = Some o -> assoc x env = None.

Definition recognize_op sc x :=
  match fields_of_class kernel_names (sc_class sc), assoc x operator_names with
  | [], Some o =>
    match enumerator kernel_names sc x with
    | Some (VEnum t z) =>
      if negb (String.eqb x "std::is_same_v") && Pos.eqb t E_FloatOp &&
         Z.eqb z (Z.of_nat (fop_number o)) then Some o else None
    | _ => None end
  | _, _ => None
  end.

Theorem recognize_op_sound : forall E sc env M n p x o,
  operator_clear env -> recognize_op sc x = Some o ->
  supply E sc env M n (EId x []) (part_result p (OperatorPart o)).
Proof.
  intros * Clear Check. unfold recognize_op in Check.
  destruct (fields_of_class _ _) eqn:No; [|discriminate].
  destruct (assoc x operator_names) as [k|] eqn:Known; [|discriminate].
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

Lemma operator_clear_nil : operator_clear [].
Proof. intros x o H. reflexivity. Qed.

Lemma operator_clear_cons : forall x b env,
  assoc x operator_names = None -> operator_clear env -> operator_clear ((x,b)::env).
Proof.
  intros * Unknown Clean y o Hit. cbn [assoc].
  destruct (String.eqb y x) eqn:Eq; [|now apply (Clean y o)].
  apply String.eqb_eq in Eq. subst. congruence.
Qed.

Lemma operator_format_binding : forall b env, operator_clear env ->
  operator_clear (("f",b)::env).
Proof. intros. apply operator_clear_cons; [reflexivity|assumption]. Qed.
