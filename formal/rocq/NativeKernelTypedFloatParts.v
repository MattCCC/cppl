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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Inductive typed_part := TypeSlot | Plain (a : part_value).
Definition typed_result p q a :=
  match a with TypeSlot => RLoc q | Plain v => part_result p v end.
Definition typed_fits a := match a with TypeSlot => True | Plain v => part_fits v end.

Definition type_read env M q T :=
  (exists tag, assoc "t" env = Some (BObj tag q) \/ assoc "t" env = Some (BRef tag q)) /\
  gives M (RLoc q) (enc_ty T) /\ ty_fits T.

Definition type_name e := match e with
  | EId name [] => String.eqb name "t" | _ => false end.

Definition typed_atom sc F e :=
  if type_name e then Some TypeSlot else option_map Plain (infer_leaf sc F e).

Lemma type_slot_supply : forall E sc env M n q T,
  type_read env M q T -> supply E sc env M n (EId "t" []) (RLoc q).
Proof.
  intros * [[tag [Obj|Ref]] _]; apply named_supply; try discriminate;
    cbn [drops_self]; unfold variable_named; first [now rewrite Obj|now rewrite Ref].
Qed.

Lemma typed_atom_sound : forall E sc env M n p q F T,
  below n M -> fmt_read env M p F -> operator_clear env -> type_read env M q T ->
  forall e a, typed_atom sc F e = Some a ->
  typed_fits a /\ supply E sc env M n e (typed_result p q a).
Proof.
  intros * B Read Clear Cell e a H. unfold typed_atom in H.
  destruct (type_name e) eqn:Test.
  - injection H as <-. destruct e; try discriminate. destruct l; try discriminate.
    cbn [type_name] in Test. apply String.eqb_eq in Test. subst.
    split; [exact I|exact (type_slot_supply E sc env M n q T Cell)].
  - destruct (infer_leaf sc F e) eqn:Leaf; [|discriminate].
    injection H as <-. exact (leaf_correct E sc env M n p F _ _ B Read Clear Leaf).
Qed.

Fixpoint strip_plain xs :=
  match xs with
  | [] => Some []
  | Plain v :: tail => option_map (cons v) (strip_plain tail)
  | TypeSlot :: _ => None
  end.

Lemma strip_exact : forall xs vs,
  strip_plain xs = Some vs <-> xs = map Plain vs.
Proof.
  intros xs vs. split.
  - revert vs. induction xs as [|[|a] xs IH]; cbn [strip_plain]; intros vs H; try discriminate.
    + now injection H as <-.
    + destruct (strip_plain xs) eqn:Rest; [|discriminate]. injection H as <-.
      cbn. f_equal. now apply IH.
  - intros ->. induction vs; [reflexivity|]. cbn [map strip_plain]. now rewrite IHvs.
Qed.

Lemma plain_inputs : forall p q vs, Forall typed_fits (map Plain vs) ->
  Forall part_fits vs /\ map (typed_result p q) (map Plain vs) = map (part_result p) vs.
Proof.
  intros p q vs. induction vs as [|v vs IH]; [split;constructor|].
  intros All. apply Forall_cons_iff in All as [First Rest].
  destruct (IH Rest) as [Fits Eq]. split; [now constructor|]. cbn [map]. now rewrite Eq.
Qed.
