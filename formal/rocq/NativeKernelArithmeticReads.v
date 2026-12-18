(* Literal arithmetic in call arguments, including depth + 1 in
   recursive checks. The right operand cannot be a string, so even
   addition cannot trigger a concatenation request. *)
From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition arithmetic_op op :=
  match op with
  | BAdd | BSub | BMul | BDiv | BRem | BShl | BShr | BAnd | BOr | BXor
  | BLt | BLe | BGt | BGe => true
  | _ => false
  end.

Fixpoint arithmetic_read sc e :=
  observed_argument sc e ||
  match e with
  | EBin op a (EInt _ _) => arithmetic_op op && arithmetic_read sc a
  | EUn (UAddr | UNeg | UCompl) a => arithmetic_read sc a
  | EList [] => true
  | _ => false
  end.

Lemma literal_integer : forall z s x, literal_value z s = Some x ->
  exists k, x = VInt k z.
Proof.
  intros z s x. destruct s; unfold literal_value;
    repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    intros Eq; try discriminate; injection Eq as <-; eexists; reflexivity.
Qed.

Lemma integer_result : forall r, observes (integer r).
Proof. intros [[k z]|]; leaf_observation. Qed.

Lemma arithmetic_result : forall E op v k z, arithmetic_op op = true ->
  observes (binary E op v (VInt k z)).
Proof.
  intros E op v k z Num. destruct op; try discriminate Num;
    destruct v; first [apply integer_result|leaf_observation].
Qed.

Lemma literal_right : forall u v, kind v = Constant -> interfere [u; v] = false.
Proof.
  intros u v H. unfold interfere. cbn [concerned]. rewrite H. now destruct (kind u).
Qed.

Lemma read_shape : forall sc e,
  arithmetic_read sc e = observed_argument sc e ||
  match e with
  | EBin op a (EInt _ _) => arithmetic_op op && arithmetic_read sc a
  | EUn (UAddr | UNeg | UCompl) a => arithmetic_read sc a
  | EList [] => true
  | _ => false
  end.
Proof. intros sc e. destruct e; reflexivity. Qed.

#[local] Set Default Proof Using "Type".
Section Evaluation.
Variable E : platform.
Variables (sc : scope) (env : environment).
Local Abbreviation evaluate := (eval kernel_names kernel_global kernel_layout E kernel_tables (kernel E) sc env).

Lemma evaluate_arithmetic : forall op a z suffix, arithmetic_op op = true ->
  evaluate (EBin op a (EInt z suffix)) =
    (r <- evaluate a ; x <- read r ; r <- evaluate (EInt z suffix) ; y <- read r ;
       v <- binary E op x y ; NativeCxxMachine.ret (RVal v)).
Proof.
  intros op a z suffix Test. rewrite eval_binary.
  destruct op; try discriminate Test; cbv zeta; try rewrite literal_right by reflexivity; reflexivity.
Qed.

Lemma arithmetic_observes : forall op a z suffix,
  arithmetic_op op = true -> observes (evaluate a) ->
  observes (evaluate (EBin op a (EInt z suffix))).
Proof.
  intros op a z suffix Test Arg. rewrite evaluate_arithmetic by exact Test.
  apply observes_chain; [exact Arg|]. intros r. apply observes_chain; [apply observes_read|].
  intros x. cbn [eval]. destruct (literal_value z suffix) as [v|] eqn:Lit.
  - destruct (literal_integer _ _ _ Lit) as [k ->].
    intros d s t w Run. change (chain (binary E op x (VInt k z)) (fun v => NativeCxxMachine.ret (RVal v)) d s =
      Some (Returned t w)) in Run.
    apply chain_returned in Run as [u [v [Step End]]].
    injection End as -> _. exact (arithmetic_result _ _ _ _ _ Test _ _ _ _ Step).
  - leaf_observation.
Qed.

Lemma numeric_observation : forall e, arithmetic_read sc e = true -> observes (evaluate e).
Proof.
  fix IH 1. intros e Num. rewrite read_shape in Num.
  apply Bool.orb_true_iff in Num as [Known|Num].
  - exact (observed_evaluation E sc env e Known).
  - destruct e; try discriminate Num.
    + destruct l; try discriminate Num.
      change (observes (NativeCxxMachine.ret (RVal (VInit [])))). leaf_observation.
    + destruct u; try discriminate Num; rewrite eval_unary;
        (apply observes_chain; [apply IH; assumption|]).
      all: intros r; first [destruct r; leaf_observation|
        apply observes_chain; [apply observes_read|]; intros v;
        apply observes_chain; [destruct v; first [apply integer_result|leaf_observation]|intros; leaf_observation]].
    + destruct e2; try discriminate Num. apply Bool.andb_true_iff in Num as [Test Arg].
      apply arithmetic_observes; [exact Test|exact (IH _ Arg)].
Qed.
End Evaluation.
