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
From CppL Require Import NativeKernelBracedInteger.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition int_brace sc e :=
  match e with
  | EBraced (TyName t []) [EId x []] =>
    match resolved kernel_names sc (TyName t []) with
    | Some (RClass k) =>
      String.eqb t "Type" && String.eqb x "t" && Pos.eqb k C_Type
    | _ => false end
  | _ => false end.

Lemma int_brace_form : forall sc e, int_brace sc e = true ->
  e = type_expr (EId "t" []) /\ type_resolves sc.
Proof.
  intros * H. unfold int_brace in H.
  repeat lazymatch type of H with
  | (match resolved ?ns ?sc ?ty with _ => _ end) = _ =>
      destruct (resolved ns sc ty) as [r|] eqn:Resolve; [destruct r|]; try discriminate
  | (match ?x with _ => _ end) = _ => destruct x; try discriminate
  end.
  apply andb_true_iff in H as [Names K]. apply andb_true_iff in Names as [T X].
  apply String.eqb_eq in T,X. apply Pos.eqb_eq in K. subst.
  split; [reflexivity|exact Resolve].
Qed.

Lemma int_brace_supply : forall E sc env M n p w s e,
  cell_named env "t" p -> gives M (RLoc p) (V_int w s) -> int_brace sc e = true ->
  supply E sc env M n e (RVal (enc_ty (TInt w s))).
Proof.
  intros * Cell Get H. destruct (int_brace_form _ _ H) as [-> Resolve].
  pose proof (named_cell E sc env M "t" p ltac:(discriminate) Cell) as Name.
  exact (named_value_supply E sc env M n _ _
    (braced_integer_read E sc env M _ _ w (sign_number s) Resolve Name Get) eq_refl).
Qed.

Definition integer_atom sc e :=
  if int_brace sc e then Some TypeBrace else
  if variable_argument e then
    match e with ECall _ [EInt z _] => Some (IntTerm (Var (Z.to_nat z))) | _ => None end
  else match e with
  | EInt 1 SufNone => Some (IntNumber (KI 32) 1)
  | EId x [] => integer_name sc x
  | EUn UNeg (EInt z SufNone) =>
    if Z.eqb z 1 then Some (IntNumber (KI 32) (-1)) else None
  | _ => None end.

Lemma integer_atom_valid : forall E sc env M n p q w s,
  below n M -> integer_frame env M p q w s -> primitive_clear env ->
  forall e a, integer_atom sc e = Some a ->
  int_fits a /\ supply E sc env M n e (int_result w s p q a).
Proof.
  intros * B Frame Clear e a H. unfold integer_atom in H.
  destruct (int_brace sc e) eqn:Brace.
  { injection H as <-. destruct Frame as [Cell [_ [Read _]]].
    split; [exact I|exact (int_brace_supply E sc env M n p w s e Cell Read Brace)]. }
  destruct (variable_argument e) eqn:Var.
  - destruct (variable_form _ Var) as [i [z [-> Index]]]. injection H as <-.
    exact (variable_correct E sc env M n p i z B Index).
  - destruct e; try discriminate.
    + repeat lazymatch type of H with
      | (match ?x with _ => _ end) = _ => destruct x; try discriminate
      end. injection H as <-. exact (int_one_valid E sc env M n p q w s).
    + destruct l; try discriminate. exact (integer_name_valid E sc env M n p q w s _ _ Frame Clear H).
    + repeat lazymatch type of H with
      | (if Z.eqb ?z 1 then _ else _) = _ =>
         destruct (Z.eqb z 1) eqn:One; [apply Z.eqb_eq in One; subst z|discriminate]
      | (match ?x with _ => _ end) = _ => destruct x; try discriminate
      end. injection H as <-. exact (int_minus_one_valid E sc env M n p q w s).
Qed.

Lemma int_equation_units : forall E M n w s x y r,
  below n M -> fits_width w -> term_fits x -> term_fits y ->
  gives M r (enc_of_term y) ->
  factory_units E M n (prop_header "Proposition::equality" 0)
    [RVal (enc_ty (TInt w s));RVal (enc_of_term x);r]
    (RVal (enc_of_prop (PEq (TInt w s) x y))).
Proof.
  intros * B W X Y Get. factory_body.
  all: apply yields_factory; [exact B|]; intros m Bound;
    apply proposition_equality_spec; try assumption; reflexivity.
Qed.

Lemma int_binder_units : forall E M n w s P,
  below n M -> fits_width w -> prop_fits P ->
  factory_units E M n (prop_header "Proposition::for_all" 0)
    [RVal (enc_ty (TInt w s));RVal (enc_of_prop P)]
    (RVal (enc_of_prop (PAll (TInt w s) P))).
Proof.
  intros * B W Fit. factory_body.
  all: apply yields_factory; [exact B|]; intros m Bound;
    apply proposition_all_spec; try assumption; reflexivity.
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
  | [TypeBrace;IntTerm x;ZeroCell] =>
    if Pos.eqb i (prop_header "Proposition::equality" 0)
    then Some (IntProp (PEq (TInt w s) x (Lit w s 0))) else None
  | [TypeBrace;IntTerm x;IntTerm (Lit u t z)] =>
    if Pos.eqb i (prop_header "Proposition::equality" 0)
    then Some (IntProp (PEq (TInt w s) x (Lit u t z))) else None
  | [TypeBrace;IntProp P] =>
    if Pos.eqb i (prop_header "Proposition::for_all" 0)
    then Some (IntProp (PAll (TInt w s) P)) else None
  | _ => None
  end.

Theorem numeric_step_valid : forall E env M n p q w s,
  below n M -> integer_frame env M p q w s ->
  forall i args v, numeric_step w s i args = Some v -> Forall int_fits args ->
  int_fits v /\ factory_units E M n i (map (int_result w s p q) args) (int_result w s p q v).
Proof.
  intros * B Frame i args v H Fits. pose proof Frame as [_ [_ [Read [Zero Width]]]].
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
  - assert (Z : term_fits (Lit w s 0)) by (split; [exact Width|unfold fits_wide; lia]).
    split; [split; [exact Width|now split]|].
    apply int_equation_units; assumption.
  - split; [split; [exact Width|now split]|].
    apply int_equation_units; try assumption; reflexivity.
  - split; [now split|]. apply int_binder_units; assumption.
Qed.
