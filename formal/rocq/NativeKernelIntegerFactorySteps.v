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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition integer_atom sc e :=
  if variable_argument e then
    match e with ECall _ [EInt z _] => Some (IntTerm (Var (Z.to_nat z))) | _ => None end
  else match e with
  | EId x [] => integer_name sc x
  | EUn UNeg (EInt z SufNone) =>
    if Z.eqb z 1 then Some (IntNumber (KI 32) (-1)) else None
  | _ => None end.

Lemma integer_atom_valid : forall E sc env M n p q w s,
  below n M -> integer_frame env M p q w s -> primitive_clear env ->
  forall e a, integer_atom sc e = Some a ->
  int_fits a /\ supply E sc env M n e (int_result p q a).
Proof.
  intros * B Frame Clear e a H. unfold integer_atom in H.
  destruct (variable_argument e) eqn:Var.
  - destruct (variable_form _ Var) as [i [z [-> Index]]]. injection H as <-.
    exact (variable_correct E sc env M n p i z B Index).
  - destruct e; try discriminate.
    + destruct l; try discriminate. exact (integer_name_valid E sc env M n p q w s _ _ Frame Clear H).
    + repeat lazymatch type of H with
      | (if Z.eqb ?z 1 then _ else _) = _ =>
         destruct (Z.eqb z 1) eqn:One; [apply Z.eqb_eq in One; subst z|discriminate]
      | (match ?x with _ => _ end) = _ => destruct x; try discriminate
      end. injection H as <-. exact (int_minus_one_valid E sc env M n p q).
Qed.

Definition numeric_step w s i args :=
  match args with
  | [IntCell] =>
    if Pos.eqb i minimum_id then Some (IntNumber (KI 128) (lowest_value w (sign_number s))) else None
  | [IntCell;IntNumber k z] =>
    if Pos.eqb i literal_id then Some (IntTerm (Lit w s z)) else None
  | [IntOp o;IntCell;a;b] =>
    match integer_input w s a, integer_input w s b with
    | Some x,Some y => if Pos.eqb i (ints "p2" 0) then Some (IntTerm (Prim o w s [x;y])) else None
    | _,_ => None end
  | _ => None
  end.

Theorem numeric_step_valid : forall E env M n p q w s,
  below n M -> integer_frame env M p q w s ->
  forall i args v, numeric_step w s i args = Some v -> Forall int_fits args ->
  int_fits v /\ factory_units E M n i (map (int_result p q) args) (int_result p q v).
Proof.
  intros * B Frame i args v H Fits. pose proof Frame as [_ [_ [Read [_ Width]]]].
  unfold numeric_step in H.
  repeat lazymatch type of H with
  | (if Pos.eqb ?a ?b then _ else _) = _ =>
      let Eq := fresh "Eq" in destruct (Pos.eqb a b) eqn:Eq;
      [apply Pos.eqb_eq in Eq; subst a|]; try discriminate
  | (match integer_input ?w ?s ?a with _ => _ end) = _ =>
      let Hx := fresh "Input" in destruct (integer_input w s a) eqn:Hx; try discriminate
  | (match ?x with _ => _ end) = _ => destruct x; try discriminate
  end; injection H as <-;
  repeat match goal with
    | G : Forall int_fits (_ :: _) |- _ => apply Forall_cons_iff in G; destruct G
  end.
  - split; [apply lowest_fits|now apply minimum_factory].
  - split; [now split|]. apply int_literal_factory; assumption.
  - eapply p2_factory; eassumption.
Qed.
