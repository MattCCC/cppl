From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelFactSteps NativeKernelFloatFactTerms NativeKernelFloatMonotonicity
  NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelFloatBasicRows NativeKernelIntFactTerms NativeKernelRowOrder
  NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeKernelHelperSelection NativeCxxOperandPair
  NativeKernelFloatBindings NativeKernelFloatTermsOrder NativeKernelFloatTestsOrder
  NativeKernelIntegerBindings NativeKernelQuotientOrder NativeKernelPredicateHelpers
  NativeKernelMonotoneHelpers NativeKernelHelperCoverage NativeKernelHelperLinks NativeKernelNestedQuantifiers.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

(* Track the moved premise and body through each nested call, including failure. *)
Lemma nested_implies_moved : forall pick refuse A B g i M n (Q : state -> rv -> Prop) (E : state -> exception_kind -> Prop),
  below n M -> i < n ->
  copying (VObj C_Proposition A) = CopyOk -> copying (VObj C_Proposition B) = CopyOk ->
  (forall m, n <= m -> Q (State ((i, Cell g VMoved) :: M) m)
    (RVal (VObj C_Proposition [(F_node, VAlt 2 (VObj C_Implies
      [(F_premise, box (VObj C_Proposition A)); (F_conclusion, box (VObj C_Proposition B))]))]))) ->
  (forall m e, n <= m -> only_allocation e -> E (State ((i, Cell g VMoved) :: M) m) e) ->
  wp (helper_call float_implies_body pick refuse [RVal (VObj C_Proposition A); RMove (at_cell i)]) Q E
    (State ((i, Cell g (VObj C_Proposition B)) :: M) n).
Proof.
  intros pick refuse A B g i M n Q E H L C1 C2 K X.
  inline_props. run_nested.
  all: first [apply K; lia | apply X; [lia | assumption]].
Qed.

Ltac nested_move_body :=
  lazymatch goal with
  | |- wp (helper_call float_implies_body _ _ [RVal _; RMove (at_cell _)]) _ _ _ =>
      eapply nested_implies_moved;
        [below_tac | lia | copying_tac | copying_tac
        | let m := fresh "m" in let Lm := fresh "Lm" in intros m Lm; cbv beta iota delta [box]
        | let m := fresh "m" in let Lm := fresh "Lm" in let x := fresh "x" in let X := fresh "X" in intros m x Lm X; cbv beta iota]
  end.
Lemma nested_all3_moved : forall pick refuse a F A i g M n (Q : state -> rv -> Prop) (E : state -> exception_kind -> Prop),
  below n M -> i < n -> gives ((i, Cell g (VObj C_Proposition A)) :: M) a (V_fmt F) ->
  copying (VObj C_Proposition A) = CopyOk ->
  (forall m, n <= m -> Q (State ((i, Cell g VMoved) :: M) m)
    (RVal (quantify_three (enc_ty (TFloat F)) (VObj C_Proposition A)))) ->
  (forall m e, n <= m -> only_allocation e -> E (State ((i, Cell g VMoved) :: M) m) e) ->
  wp (assembled link_all3 pick refuse [a; RMove (at_cell i)]) Q E
    (State ((i, Cell g (VObj C_Proposition A)) :: M) n).
Proof.
  intros pick refuse a F A i g M n Q E H L G C K X.
  inline_terms. inline_props.
  run_nested. all: first [apply K; lia | apply X; [lia | assumption]].
Qed.
Ltac nested_quantify_step :=
  lazymatch goal with
  | |- wp (assembled link_all3 _ _ [RLoc _; RMove (at_cell _)]) _ _ _ =>
      eapply nested_all3_moved;
        [below_tac | lia | gives_tac | copying_tac
        | let m := fresh "m" in let Lm := fresh "Lm" in intros m Lm; cbv beta iota delta [quantify_three quantify box]
        | let m := fresh "m" in let Lm := fresh "Lm" in let x := fresh "x" in let X := fresh "X" in intros m x Lm X; cbv beta iota]
  end.
Lemma nested_implies_both : forall pick refuse A B g i M N p n (Q : state -> rv -> Prop) (E : state -> exception_kind -> Prop),
  below n M -> i < n -> root p <> i ->
  fetch M p = Some (VObj C_Proposition A) -> assign false M p VMoved = Some N -> below n N ->
  copying (VObj C_Proposition A) = CopyOk -> copying (VObj C_Proposition B) = CopyOk ->
  (forall m, n <= m -> Q (State ((i, Cell g VMoved) :: N) m)
    (RVal (VObj C_Proposition [(F_node, VAlt 2 (VObj C_Implies
      [(F_premise, box (VObj C_Proposition A)); (F_conclusion, box (VObj C_Proposition B))]))]))) ->
  (forall m e, n <= m -> only_allocation e -> E (State ((i, Cell g VMoved) :: N) m) e) ->
  wp (helper_call float_implies_body pick refuse [RMove p; RMove (at_cell i)]) Q E
    (State ((i, Cell g (VObj C_Proposition B)) :: M) n).
Proof.
  intros pick refuse A B g i M N p n Q E H L D F T H' C1 C2 K X.
  assert (F1 : fetch ((i, Cell g (VObj C_Proposition B)) :: M) p = Some (VObj C_Proposition A))
    by (rewrite fetch_there by exact D; exact F).
  inline_props. repeat nested_step.
  eapply wp_store; [apply assign_there; [exact D | exact T] | cbv beta iota].
  run_nested.
  all: first [apply K; lia | apply X; [lia | assumption]].
Qed.
Ltac nested_move_premise :=
  lazymatch goal with
  | |- wp (helper_call float_implies_body _ _ [RMove _; RMove (at_cell _)]) _ _ _ =>
      eapply nested_implies_both;
        [below_tac | lia | cbn [root at_cell]; lia | fetch_tac | assign_tac | below_tac | copying_tac | copying_tac
        | let m := fresh "m" in let Lm := fresh "Lm" in intros m Lm; cbv beta iota delta [box]
        | let m := fresh "m" in let Lm := fresh "Lm" in let x := fresh "x" in let X := fresh "X" in intros m x Lm X; cbv beta iota]
  end.
