(* The only costs in these argument lists are the two local cells
   of each var call. A name missing from the environment cannot be
   used to obtain a normal result. *)
From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Lemma timed_variable : forall E sc env M n i z,
  below n M -> variable_index i z = true ->
  timed_operand M n (fact_arg E sc env (variable_call i z)) (index_value z, 2).
Proof.
  intros E sc env M n i z Bound Valid m Le.
  unfold variable_index in Valid. apply Bool.andb_true_iff in Valid as [First Size].
  apply Bool.andb_true_iff in First as [Choice Sign].
  assert (Range : (0 <= z < 2 ^ 31)%Z) by
    (split; [now apply Z.leb_le|now apply Z.ltb_lt]).
  assert (Fit : fits_index (Z.to_nat z)) by (unfold fits_index; lia).
  assert (Arg : gives M (RVal (VInt (KI 32) z)) (VInt (KI 32) (Z.of_nat (Z.to_nat z)))).
  { rewrite Z2Nat.id by lia. reflexivity. }
  unfold fact_arg, variable_call, argument_role. cbn [operand_of act]. rewrite eval_function.
  cbn [filter negb modes_for argument_units roles_in drops_self operand_of role_of names_object moved_names map operands interfere concerned kind].
  cbn [in_turn act eval literal_value]. rewrite Size.
  cbn [snd fst]. rewrite Nat.add_comm. cbn [Nat.add].
  pose proof (below_later _ _ _ Bound Le) as Now.
  assert (Steps : wp (kernel E i [RVal (VInt (KI 32) z)])
    (fun s r => s = State M (S (S m)) /\ r = index_value z) (fun _ _ => False) (State M m)).
  { apply Bool.orb_true_iff in Choice as [F|I].
    - apply Pos.eqb_eq in F. subst i. exact (float_var_clock E _ _ _ _ _ Now Arg Fit).
    - apply Pos.eqb_eq in I. subst i. exact (int_var_clock E _ _ _ _ _ Now Arg Fit). }
  destruct Steps as [[s r| | |] [End H]]; try contradiction.
  destruct H as [-> ->]. exact End.
Qed.

Theorem fact_timing : forall E sc env es M n,
  fields_of_class kernel_names (sc_class sc) = [] -> below n M ->
  fact_expressions es = true ->
  let us := fact_args E sc env es in
  Forall (fun u => ~invalid_operand u) us ->
  exists xs, Forall2 (timed_operand M n) us xs.
Proof.
  intros E sc env es M n Empty Bound. unfold fact_expressions, fact_args, call_roles.
  induction es as [|e es IH]; intros Test.
  - intros. exists []. constructor.
  - apply Bool.andb_true_iff in Test as [One Rest]. specialize (IH Rest).
    cbn [roles_in]. destruct (drops_self env e); [exact IH|].
    intros Good. apply Forall_cons_iff in Good as [Valid Tail].
    destruct (IH Tail) as [xs Times].
    apply Bool.orb_true_iff in One as [Bare|Var].
    + destruct (bare_argument E (kernel E) sc env e Bare Empty) as [_ [_ [[r Fixed]|Invalid]]].
      * exists ((r,0) :: xs). constructor; [|exact Times].
        intros m _. cbn [snd fst]. rewrite Nat.add_0_r. exists 0. intros. apply Fixed.
      * contradiction.
    + destruct (variable_form _ Var) as [i [z [-> Index]]].
      exists ((index_value z,2) :: xs). constructor; [now apply timed_variable|exact Times].
Qed.
