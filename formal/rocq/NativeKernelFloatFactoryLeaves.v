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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition infer_literal F i :=
  if Pos.eqb i (constant_id PosZero) then Some (TermPart (FLit F 0))
  else if Pos.eqb i (constant_id NegZero) then Some (TermPart (FLit F (nzero_bits F)))
  else if Pos.eqb i (constant_id UnitFloat) then Some (TermPart (FLit F (one_bits F)))
  else None.

Definition infer_leaf sc F e :=
  match e with
  | EId x [] => if String.eqb x "f" then Some FormatPart
                else option_map OperatorPart (recognize_op sc x)
  | ECall (EFunction i) [EInt z SufNone] =>
      if variable_index i z then Some (TermPart (Var (Z.to_nat z))) else None
  | ECall (EFunction i) [EId x []] =>
      if String.eqb x "f" then infer_literal F i else None
  | _ => None
  end.

Definition correct_part E sc env M n p e v :=
  part_fits v /\ supply E sc env M n e (part_result p v).

Lemma literal_correct : forall E sc env M n p F i v, below n M ->
  fmt_read env M p F -> infer_literal F i = Some v ->
  correct_part E sc env M n p (ECall (EFunction i) [EId "f" []]) v.
Proof.
  intros * B Read H. unfold infer_literal in H.
  repeat lazymatch type of H with
  | (if Pos.eqb ?a ?b then _ else _) = _ =>
      let Eq := fresh "Eq" in destruct (Pos.eqb a b) eqn:Eq;
      [apply Pos.eqb_eq in Eq; subst a|]; try discriminate
  end; injection H as <-; split.
  all: try (destruct F; cbn [part_fits term_fits one_bits nzero_bits]; unfold fits_word; lia).
  - exact (literal_supply E sc env M n p F PosZero B Read).
  - exact (literal_supply E sc env M n p F NegZero B Read).
  - exact (literal_supply E sc env M n p F UnitFloat B Read).
Qed.

Lemma variable_correct : forall E sc env M n p i z, below n M ->
  variable_index i z = true ->
  correct_part E sc env M n p (variable_call i z) (TermPart (Var (Z.to_nat z))).
Proof.
  intros * B Check. split; [|exact (variable_supply E sc env M n i z B Check)].
  unfold variable_index in Check. apply andb_true_iff in Check as [Left Size].
  apply andb_true_iff in Left as [_ Sign]. apply Z.leb_le in Sign. apply Z.ltb_lt in Size.
  cbn [part_fits term_fits]. unfold fits_index. lia.
Qed.

Lemma name_correct : forall E sc env M n p F x v, fmt_read env M p F ->
  operator_clear env -> infer_leaf sc F (EId x []) = Some v ->
  correct_part E sc env M n p (EId x []) v.
Proof.
  intros * Read Clear Check. cbn [infer_leaf] in Check.
  destruct (String.eqb x "f") eqn:Name.
  - apply String.eqb_eq in Name. subst x. injection Check as <-.
    split; [exact I|exact (format_supply E sc env M n p F Read)].
  - destruct (recognize_op sc x) eqn:Op; [|discriminate]. injection Check as <-.
    split; [exact I|now apply recognize_op_sound].
Qed.

Theorem leaf_correct : forall E sc env M n p F e v, below n M ->
  fmt_read env M p F -> operator_clear env -> infer_leaf sc F e = Some v ->
  correct_part E sc env M n p e v.
Proof.
  intros * B Read Clear Check. destruct e; try discriminate.
  - destruct l; try discriminate. exact (name_correct E sc env M n p F _ _ Read Clear Check).
  - destruct e; try discriminate. destruct l as [|a tail]; try discriminate.
    destruct a; try discriminate.
    all: repeat lazymatch type of Check with
    | infer_leaf _ _ _ = _ => cbn [infer_leaf] in Check
    | (if variable_index ?i ?z then _ else _) = _ =>
        destruct (variable_index i z) eqn:Test; [injection Check as <-; now apply variable_correct|discriminate]
    | (if String.eqb ?x "f" then _ else _) = _ =>
        destruct (String.eqb x "f") eqn:Name; [apply String.eqb_eq in Name; subst x;
          exact (literal_correct E sc env M n p F _ _ B Read Check)|discriminate]
    | (match ?x with _ => _ end) = _ => destruct x; try discriminate
    end.
Qed.
