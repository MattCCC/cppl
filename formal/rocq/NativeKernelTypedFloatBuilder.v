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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition equality_id := prop_header "Proposition::equality" 0.
Definition forall_id := prop_header "Proposition::for_all" 0.

Definition extra_build T i args :=
  if Pos.eqb i equality_id then
    match args with
    | [TypeSlot;Plain (TermPart x);Plain (TermPart y)] =>
      Some (Plain (PropPart (PEq T x y)))
    | _ => None end
  else if Pos.eqb i forall_id then
    match args with
    | [TypeSlot;Plain (PropPart P)] => Some (Plain (PropPart (PAll T P)))
    | _ => None end
  else if Pos.eqb i disjunction_id then
    match args with
    | [Plain (PropPart P);Plain (PropPart Q)] => Some (Plain (PropPart (POr P Q)))
    | _ => None end
  else None.

Definition typed_build F T i args :=
  match extra_build T i args with
  | Some v => Some v
  | None =>
    match strip_plain args with
    | Some vs => option_map Plain (infer_build F i vs)
    | None => None end
  end.

Lemma extra_build_sound : forall E M n p q T i args v, below n M ->
  gives M (RLoc q) (enc_ty T) -> ty_fits T ->
  extra_build T i args = Some v -> Forall typed_fits args ->
  typed_fits v /\ factory_units E M n i (map (typed_result p q) args) (typed_result p q v).
Proof.
  intros * B Read TypeFit H Fit. unfold extra_build in H.
  repeat lazymatch type of H with
  | (if Pos.eqb ?a ?b then _ else _) = _ =>
      let Eq := fresh "Eq" in destruct (Pos.eqb a b) eqn:Eq;
      [apply Pos.eqb_eq in Eq; subst a|]; try discriminate
  | (match ?x with _ => _ end) = _ => destruct x; try discriminate
  end; injection H as <-;
  repeat match goal with
    | G : Forall typed_fits (_ :: _) |- _ => apply Forall_cons_iff in G; destruct G
  end; cbn [map typed_result typed_fits part_result part_fits] in *; split.
  - cbn [prop_fits]. split; [exact TypeFit|now split].
  - now apply equality_factory.
  - cbn [prop_fits]. now split.
  - now apply quantifier_factory.
  - cbn [prop_fits]. now split.
  - now apply disjunction_factory.
Qed.

Theorem typed_build_sound : forall E M n p q F T,
  below n M -> gives M (RLoc p) (V_fmt F) -> gives M (RLoc q) (enc_ty T) -> ty_fits T ->
  forall i args v, typed_build F T i args = Some v -> Forall typed_fits args ->
  typed_fits v /\ factory_units E M n i (map (typed_result p q) args) (typed_result p q v).
Proof.
  intros * B Format Read Fit i args v H All. unfold typed_build in H.
  destruct (extra_build _ _ _) eqn:Extra.
  - injection H as <-. exact (extra_build_sound _ _ _ _ _ _ _ _ _ B Read Fit Extra All).
  - destruct (strip_plain args) eqn:PlainArgs; [|discriminate].
    apply strip_exact in PlainArgs. subst args.
    destruct (infer_build _ _ _) eqn:Build; [|discriminate]. injection H as <-.
    destruct (plain_inputs p q _ All) as [Fits Eq]. rewrite Eq.
    exact (inferred_factory _ _ _ _ _ _ _ _ B Format Fits Build).
Qed.

Theorem typed_scan_sound : forall E sc env M n p q F T,
  below n M -> fmt_read env M p F -> operator_clear env -> type_read env M q T ->
  forall d e v, scan_call (typed_atom sc F) (typed_build F T) d e = Some v ->
  checked_tree (typed_atom sc F) E sc env M n typed_fits (typed_result p q) d e v.
Proof.
  intros * B R C Read. apply scan_call_sound.
  - exact (typed_atom_sound E sc env M n p q F T B R C Read).
  - exact (typed_build_sound E M n p q F T B (proj2 R) (proj1 (proj2 Read)) (proj2 (proj2 Read))).
Qed.
