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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Inductive integer_part :=
| IntCell
| ZeroCell
| IntOp (o : op)
| IntTerm (t : term)
| IntProp (P : prop)
| IntNumber (k : ikind) (z : Z)
| TypeBrace.

Definition int_result w s p q a :=
  match a with
  | IntCell => RLoc p | ZeroCell => RLoc q
  | IntOp o => RVal (VEnum E_PrimOp (Z.of_nat (op_number o)))
  | IntTerm x => RVal (enc_of_term x)
  | IntProp P => RVal (enc_of_prop P)
  | IntNumber k z => RVal (VInt k z)
  | TypeBrace => RVal (enc_ty (TInt w s))
  end.

Definition int_fits a :=
  match a with
  | IntTerm x => term_fits x | IntProp P => prop_fits P
  | IntNumber _ z => fits_wide z
  | _ => True end.

Definition integer_input w s a :=
  match a with
  | IntTerm x => Some x | ZeroCell => Some (Lit w s 0) | _ => None end.

Definition cell_named env name p :=
  exists t, assoc name env = Some (BObj t p) \/ assoc name env = Some (BRef t p).

Definition integer_frame env M p q w s :=
  cell_named env "t" p /\ cell_named env "zero" q /\
  gives M (RLoc p) (V_int w s) /\ gives M (RLoc q) (enc_of_term (Lit w s 0)) /\ fits_width w.

Lemma integer_input_gives : forall env M p q w s a x,
  integer_frame env M p q w s -> integer_input w s a = Some x ->
  gives M (int_result w s p q a) (enc_of_term x).
Proof.
  intros * [_ [_ [_ [Zero _]]]] One. destruct a; try discriminate;
    injection One as <-; [exact Zero|reflexivity].
Qed.

Lemma integer_input_fits : forall w s a x, fits_width w -> int_fits a ->
  integer_input w s a = Some x -> term_fits x.
Proof.
  intros * W Fit One. destruct a; try discriminate; injection One as <-; [|exact Fit].
  cbn [term_fits]. split; [exact W|unfold fits_wide; lia].
Qed.

Lemma cell_supplies : forall E sc env M n name p,
  name <> "std::is_same_v" -> cell_named env name p ->
  supply E sc env M n (EId name []) (RLoc p).
Proof.
  intros * Diff [t [Obj|Ref]]; apply named_supply; try assumption;
    cbn [drops_self]; unfold variable_named; first [now rewrite Obj|now rewrite Ref].
Qed.

Theorem p2_factory : forall E env M n p q w s o a b x y,
  below n M -> integer_frame env M p q w s ->
  int_fits a -> int_fits b -> integer_input w s a = Some x -> integer_input w s b = Some y ->
  let v := IntTerm (Prim o w s [x;y]) in
  int_fits v /\ factory_units E M n (ints "p2" 0)
    (map (int_result w s p q) [IntOp o;IntCell;a;b]) (int_result w s p q v).
Proof.
  intros * B Frame Left Right X Y v.
  pose proof (integer_input_gives _ _ _ _ _ _ _ _ Frame X) as GX.
  pose proof (integer_input_gives _ _ _ _ _ _ _ _ Frame Y) as GY.
  destruct Frame as [_ [_ [TypeRead [_ W]]]].
  pose proof (integer_input_fits _ _ _ _ W Left X) as FX.
  pose proof (integer_input_fits _ _ _ _ W Right Y) as FY.
  split.
  - cbn [v int_fits term_fits every List.length]. repeat split; try assumption;
      try exact I; unfold fits_size; lia.
  - cbn [map int_result v]. factory_body.
    all: apply yields_factory; [exact B|]; intros m Low; apply int_p2_spec; try assumption; reflexivity.
Qed.
