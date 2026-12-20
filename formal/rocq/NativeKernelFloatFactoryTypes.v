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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Typed values in the floating-row sublanguage. The format is a
   borrowed parameter. All constructed terms and propositions are
   represented by value. *)
Inductive part_value :=
| FormatPart
| OperatorPart (o : fop)
| TermPart (t : term)
| PropPart (P : prop).

Definition part_result p a :=
  match a with
  | FormatPart => RLoc p
  | OperatorPart o => RVal (VEnum E_FloatOp (Z.of_nat (fop_number o)))
  | TermPart t => RVal (enc_of_term t)
  | PropPart P => RVal (enc_of_prop P)
  end.

Definition part_fits a :=
  match a with
  | FormatPart | OperatorPart _ => True
  | TermPart t => term_fits t
  | PropPart P => prop_fits P
  end.

Inductive float_build F : positive -> list part_value -> part_value -> Prop :=
| BuildUnary : forall o x, float_build F (floats "f1" 0)
    [OperatorPart o; FormatPart; TermPart x] (TermPart (FloatFacts.f1 o F x))
| BuildBinary : forall o x y, float_build F (floats "f2" 0)
    [OperatorPart o; FormatPart; TermPart x; TermPart y] (TermPart (FloatFacts.f2 o F x y))
| BuildTrue : forall x, float_build F (floats "is1" 0) [TermPart x]
    (PropPart (FloatFacts.is1 x))
| BuildFalse : forall x, float_build F (floats "is0" 0) [TermPart x]
    (PropPart (FloatFacts.is0 x))
| BuildImplies : forall P Q, float_build F (floats "implies" 0) [PropPart P;PropPart Q]
    (PropPart (PImp P Q))
| BuildOne : forall P, float_build F (floats "all1" 0) [FormatPart;PropPart P]
    (PropPart (FloatFacts.all1 F P))
| BuildTwo : forall P, float_build F (floats "all2" 0) [FormatPart;PropPart P]
    (PropPart (FloatFacts.all2 F P))
| BuildThree : forall P, float_build F (floats "all3" 0) [FormatPart;PropPart P]
    (PropPart (FloatFacts.all3 F P))
| BuildFinite : forall x, float_build F (floats "fin" 0) [FormatPart;TermPart x]
    (PropPart (FloatFacts.fin F x))
| BuildLE : forall x y, float_build F (floats "fle" 0) [FormatPart;TermPart x;TermPart y]
    (PropPart (FloatFacts.fle F x y))
| BuildLT : forall x y, float_build F (floats "flt" 0) [FormatPart;TermPart x;TermPart y]
    (PropPart (FloatFacts.flt F x y)).

Local Ltac unpack_parts :=
  repeat match goal with
    | H : Forall part_fits (_ :: _) |- _ => apply Forall_cons_iff in H; destruct H
    | H : Forall part_fits [] |- _ => clear H
  end; cbn [part_fits] in *.

Theorem float_build_fits : forall F i args a, float_build F i args a ->
  Forall part_fits args -> part_fits a.
Proof.
  intros * Step Sizes. destruct Step; unpack_parts;
    cbn [FloatFacts.f1 FloatFacts.f2 FloatFacts.is1 FloatFacts.is0 FloatFacts.all1
      FloatFacts.all2 FloatFacts.all3 FloatFacts.fin FloatFacts.fle FloatFacts.flt
      term_fits prop_fits ty_fits every List.length];
    repeat split; try assumption; try exact I;
    unfold fits_size, fits_width, fits_wide; lia.
Qed.

Theorem float_build_factory : forall E M n p F i args a, below n M ->
  gives M (RLoc p) (V_fmt F) -> float_build F i args a -> Forall part_fits args ->
  factory E M n i (map (part_result p) args) (part_result p a).
Proof.
  intros E M n p F i args a B Read Step Sizes. destruct Step; unpack_parts;
    cbn [map part_result]; (apply yields_factory; [exact B|intros m Bound]).
  - eapply float_f1_spec; eauto; reflexivity.
  - eapply float_f2_spec; eauto; reflexivity.
  - eapply float_is1_spec; eauto; reflexivity.
  - eapply float_is0_spec; eauto; reflexivity.
  - eapply float_implies_spec; eauto; reflexivity.
  - eapply float_all1_spec; eauto; reflexivity.
  - eapply float_all2_spec; eauto; reflexivity.
  - eapply float_all3_spec; eauto; reflexivity.
  - eapply float_fin_spec; eauto; reflexivity.
  - eapply float_fle_spec; eauto; reflexivity.
  - eapply float_flt_spec; eauto; reflexivity.
Qed.
