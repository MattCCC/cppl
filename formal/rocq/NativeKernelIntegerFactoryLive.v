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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Carry the zero's storage obligation with that argument. This
   permits integer helpers that do not declare a local named zero. *)
Definition int_type_frame env M p w s :=
  cell_named env "t" p /\ gives M (RLoc p) (V_int w s) /\ fits_width w.

Definition live_int_part M q w s a :=
  int_fits a /\ (a = ZeroCell -> gives M (RLoc q) (enc_of_term (Lit w s 0))).

Lemma live_input : forall M p q w s a x, live_int_part M q w s a ->
  integer_input w s a = Some x -> gives M (int_result w s p q a) (enc_of_term x).
Proof.
  intros * [_ Good] Test. destruct a; try discriminate; injection Test as <-;
    [now apply Good|reflexivity].
Qed.

Theorem live_numeric : forall E env M n p q w s,
  below n M -> int_type_frame env M p w s ->
  forall i args v, numeric_step w s i args = Some v -> Forall (live_int_part M q w s) args ->
  live_int_part M q w s v /\ factory_units E M n i (map (int_result w s p q) args) (int_result w s p q v).
Proof.
  intros * B [_ [Read W]] i args v H Fits. unfold numeric_step in H.
  repeat lazymatch type of H with
  | (if Pos.eqb ?a ?b then _ else _) = _ =>
      let Eq := fresh "Eq" in destruct (Pos.eqb a b) eqn:Eq;
      [apply Pos.eqb_eq in Eq; subst a|]; try discriminate
  | (match integer_input ?w ?s ?a with _ => _ end) = _ =>
      let Hx := fresh "Input" in destruct (integer_input w s a) eqn:Hx; try discriminate
  | (match ?x with _ => _ end) = _ => destruct x; try discriminate
  end; injection H as <-;
  repeat match goal with
    | G : Forall _ (_ :: _) |- _ => apply Forall_cons_iff in G; destruct G
  end.
  - split; [split; [apply lowest_fits|discriminate]|now apply minimum_factory].
  - assert (Good : fits_wide z) by
      (match goal with H : live_int_part _ _ _ _ (IntNumber _ _) |- _ => exact (proj1 H) end).
    split; [split; [now split|discriminate]|now apply int_literal_factory].
  - match goal with
    | A : live_int_part _ _ _ _ ?a, X : integer_input _ _ ?a = Some ?x,
      D : live_int_part _ _ _ _ ?b, Y : integer_input _ _ ?b = Some ?y |- _ =>
      pose proof (live_input _ p _ _ _ _ _ A X) as GX;
      pose proof (live_input _ p _ _ _ _ _ D Y) as GY;
      pose proof (integer_input_fits _ _ _ _ W (proj1 A) X) as FX;
      pose proof (integer_input_fits _ _ _ _ W (proj1 D) Y) as FY
    end.
    split.
    + split; [|discriminate]. cbn [int_fits term_fits every List.length].
      repeat split; try assumption; try exact I; unfold fits_size; lia.
    + cbn [map int_result]. factory_body.
      all: apply yields_factory; [exact B|]; intros m Low; apply int_p2_spec; try assumption; reflexivity.
  - match goal with
    | H : live_int_part _ _ _ _ ZeroCell |- _ => pose proof (proj2 H eq_refl) as Zero
    end.
    assert (Z : term_fits (Lit w s 0)) by (split; [exact W|unfold fits_wide; lia]).
    repeat match goal with H : live_int_part _ _ _ _ _ |- _ => apply proj1 in H end.
    split; [split; [split; [exact W|split; assumption]|discriminate]|].
    apply int_equation_units; assumption.
  - repeat match goal with H : live_int_part _ _ _ _ _ |- _ => apply proj1 in H end.
    split; [split; [split; [exact W|split; assumption]|discriminate]|].
    apply int_equation_units; try assumption; reflexivity.
  - repeat match goal with H : live_int_part _ _ _ _ _ |- _ => apply proj1 in H end.
    split; [split; [split; assumption|discriminate]|].
    apply int_binder_units; assumption.
Qed.

Lemma live_int_fits : forall M q w s args, Forall (live_int_part M q w s) args ->
  Forall int_fits args.
Proof. intros * All. induction All; [constructor|]. constructor; [exact (proj1 H)|assumption]. Qed.

Theorem live_build : forall E env M n p q w s,
  below n M -> int_type_frame env M p w s ->
  forall i args v, int_build w s i args = Some v -> Forall (live_int_part M q w s) args ->
  live_int_part M q w s v /\ factory_units E M n i (map (int_result w s p q) args) (int_result w s p q v).
Proof.
  intros * B TypeFrame i args v H All. unfold int_build in H.
  destruct (numeric_step _ _ _ _) eqn:Num.
  - injection H as <-. exact (live_numeric E _ _ _ _ _ _ _ B TypeFrame _ _ _ Num All).
  - apply infer_proposition_exact in H. destruct TypeFrame as [_ [Read W]].
    apply live_int_fits in All. split.
    + split; [exact (proposition_step_fits _ _ _ _ _ W H All)|destruct H;discriminate].
    + exact (proposition_step_valid _ _ _ _ _ _ _ _ _ _ B Read W H All).
Qed.
