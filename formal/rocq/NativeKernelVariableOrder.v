(* The var helpers in the integer and floating fact tables. An argument
   that calls one of them reads a literal index. Its whole evaluation,
   including the call, must work at the counter left by its predecessors. *)
From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition variable_call i z := ECall (EFunction i) [EInt z SufNone].
Definition variable_index (i : positive) (z : Z) :=
  (Pos.eqb i (floats "var" 0) || Pos.eqb i (ints "var" 0)) &&
  (0 <=? z)%Z && (z <? 2 ^ 31)%Z.
Definition variable_argument (e : expr) :=
  match e with
  | ECall (EFunction i) [EInt z SufNone] => variable_index i z
  | _ => false
  end.

Lemma variable_form : forall e, variable_argument e = true ->
  exists i z, e = variable_call i z /\ variable_index i z = true.
Proof.
  intros e. destruct e; try discriminate. destruct e; try discriminate.
  destruct l as [|a tail]; [discriminate|]. destruct a; try discriminate.
  destruct l; try discriminate. destruct tail; [|discriminate]. intros H. do 2 eexists. split; [reflexivity|exact H].
Qed.

Definition fact_arg E sc env :=
  argument_role kernel_names kernel_global kernel_layout E kernel_tables (kernel E) sc env.
Definition fact_args E sc env :=
  call_roles kernel_names kernel_global kernel_layout E kernel_tables (kernel E) sc env.
Definition index_value z := RVal (enc_of_term (Var (Z.to_nat z))).

Lemma variable_contract : forall E sc env M n i z,
  below n M -> variable_index i z = true ->
  argument_contract M n only_allocation (fact_arg E sc env (variable_call i z)) (eq (index_value z)).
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
  change (pure (kernel E i [RVal (VInt (KI 32) z)]) M m (eq (index_value z)) only_allocation).
  pose proof (below_later _ _ _ Bound Le) as Now.
  apply Bool.orb_true_iff in Choice as [F|I].
  - apply Pos.eqb_eq in F. subst i.
    eapply pure_weaken; [exact (float_var_spec E _ _ _ _ _ Now Arg Fit)| |auto].
    intros r ->. reflexivity.
  - apply Pos.eqb_eq in I. subst i.
    eapply pure_weaken; [exact (int_var_spec E _ _ _ _ _ Now Arg Fit)| |auto].
    intros r ->. reflexivity.
Qed.

Lemma fixed_contract : forall M n u r,
  (forall d s, act u d s = Some (Returned s r)) ->
  argument_contract M n only_allocation u (eq r).
Proof.
  intros M n u r Fixed m _. eapply wp_now; [intros d; exact (Fixed d (State M m))|]. split; [reflexivity|].
  split; [apply le_n|reflexivity].
Qed.

Definition fact_expressions es := forallb (fun e => bare e || variable_argument e) es.

(* An unresolved name is independent of the order. The other alternative
   supplies one value per syntactic position, before choosing the order. *)
Lemma fact_contracts : forall E sc env es M n,
  fields_of_class kernel_names (sc_class sc) = [] -> below n M ->
  fact_expressions es = true ->
  let us := fact_args E sc env es in
  (exists u, In u us /\ invalid_operand u) \/
  (all_spent us = [] /\ exists vs : list rv,
    contracts M n only_allocation us (map (@eq rv) vs)).
Proof.
  intros E sc env es M n Empty Bound. unfold fact_expressions, fact_args, call_roles.
  induction es as [|e es IH]; intros Test.
  - right. split; [reflexivity|]. exists []. constructor.
  - apply Bool.andb_true_iff in Test as [One Rest]. specialize (IH Rest).
    cbn [roles_in]. destruct (drops_self env e); [exact IH|].
    destruct IH as [[u [InTail Bad]]|[Spent [vs Tail]]].
    + left. exists u. split; [now right|exact Bad].
    + apply Bool.orb_true_iff in One as [Bare|Var].
      * destruct (bare_argument E (kernel E) sc env e Bare Empty) as [No [_ [[r Fixed]|Invalid]]].
        -- right. split; [cbn [all_spent]; now rewrite No, Spent|].
           exists (r :: vs). constructor; [now apply fixed_contract|exact Tail].
        -- left. exists (fact_arg E sc env e). split; [now left|exact Invalid].
      * destruct (variable_form _ Var) as [i [z [-> Valid]]].
        right. split.
        -- cbn [all_spent argument_role operand_of spent moved_names variable_call map joined app].
           exact Spent.
        -- exists (index_value z :: vs). constructor; [now apply variable_contract|exact Tail].
Qed.
