(* Alternate term and list comparison through any finite number of
   selected depths. A deeper call uses the original term comparator.
   The loop invariant records every earlier pair in the common prefix. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxOrder NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelPolynomials.
From CppL Require Import NativeCxxDepth NativeCxxProgramDepth NativeKernelSizes.
From CppL Require NativeComparatorLaws NativeTermIdentity NativeTermOrder.
From CppL Require Import NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeCxxOperandPair
  NativeKernelRowOrder NativeKernelHelperSelection NativeKernelWalkOrder NativeKernelArithmetic NativeKernelDescriptions NativeKernelNumericResults
  NativeKernelComparison NativeKernelListOrder NativeKernelComparatorOrders.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
#[local] Unset Lia Cache.
Local Open Scope nat_scope.

#[local] Hint Resolve inlined_term_literal inlined_term_primitive inlined_is_arithmetic inlined_arity : inlined_functions.



Definition list_order_code (E : platform) :
    grouping -> (list rv -> exec rv) -> rv -> rv -> exec rv :=
  ltac:(let src := constr:(fun a b =>
          kernel_body E (kernel E) (arith_id "compare_lists") [a;b]) in
        let body := eval residual in src in
        let sub := constr:(kernel E (arith_id "compare")) in
        let lifted := eval pattern (@among rv), sub in body in
        lazymatch lifted with ?f _ _ => exact f end).

Lemma original_list_loop : forall E a b,
  list_order_code E (@among rv) (kernel E (arith_id "compare")) a b =
    kernel_body E (kernel E) (arith_id "compare_lists") [a;b].
Proof. reflexivity. Qed.

Definition order_list pick E call (args : list rv) :=
  match args with
  | [a;b] => list_order_code E (table_group pick) call a b
  | _ => undefined
  end.

Ltac enter_list_loop :=
  lazymatch goal with
  | |- pure (order_list ?pick ?E ?call ?args) ?M ?n ?P ?X =>
      let body := eval lazy beta iota zeta delta [order_list list_order_code table_group] in
          (order_list pick E call args) in
      lazymatch body with
      | context [selected pick _ _] =>
          lazymatch body with context [call _] => change (pure body M n P X) end
      end
  end.

Ltac loop_steps call Terms :=
  repeat first [take_comparison call Terms | walk_order
    | lazymatch goal with
      | |- wp _ _ _ _ /\ _ => split
      | |- True => exact Logic.I
      | |- wp (initialize _ _ (RInt _) (VInit [VInt _ _])) _ _ _ =>
          eapply wp_initialize_braced; [solve [range] | cbv beta iota]
      | |- (_ <= _ <= _)%Z => solve [cbn [List.length map] in *; rewrite ?length_map in *; lia]
      | |- wp (part _ (PIdx (Z.to_nat ?z))) _ _ _ =>
          closed_number z; let k := eval vm_compute in (Z.to_nat z) in change (Z.to_nat z) with k
      end
    | hide_values | known_values | extra_step | step | progress cbn [spent]].

Ltac loop_cases call Terms :=
  repeat (loop_steps call Terms; try (split_if; kinds;
    try (exfalso; first [congruence | lia | clean_types; congruence
      | cbn [sign_number List.length] in *; rewrite ?length_map in *; lia]))).

Theorem list_order_step : forall pick E call,
  term_comparator call -> list_comparator (order_list pick E call).
Proof.
  intros pick refuse call Terms. unfold term_comparator in Terms.
  intros a b ts us M n B A1 A2 Hts Hus Lts Lus. enter_list_loop. repeat bind. known_bounds. numerals.
  repeat first [choose_helper | selected_row_step | extra_step | step].
    rewrite !length_map, <- Nat2Z.inj_min, (Z.mod_small (Z.of_nat (Nat.min _ _))) by lia.
    lazymatch goal with |- wp (repeat _ _ _) _ _ {| memory := (?x, Cell ?g (VInt (KU 64) _)) :: ?R; next := ?k |} =>
      eapply (wp_repeat (fun v s => exists i k', v = (Nat.min (List.length ts) (List.length us) - i)%nat /\ (i <= Nat.min (List.length ts) (List.length us))%nat /\
        (forall j t u, (j < i)%nat -> nth_error ts j = Some t -> nth_error us j = Some u -> tcmp t u = Eq) /\ (k <= k')%nat /\
        s = {| memory := (x, Cell g (VInt (KU 64) (Z.of_nat i))) :: R; next := k' |}) _ _ _ _ _ (Nat.min (List.length ts) (List.length us)))
    end.
    + exists 0%nat; eexists. split; [lia|]. split; [lia|]. split; [intros; lia|]. split; [|reflexivity]. lia.
    + intros ? s (i & k' & -> & Hi & Hp & Hk & ->).
      destruct (Nat.lt_ge_cases i (Nat.min (List.length ts) (List.length us))) as [Lt|Ge].
      * destruct (nth_error ts i) as [t|] eqn:Et; [|apply nth_error_None in Et; lia].
        destruct (nth_error us i) as [u|] eqn:Eu; [|apply nth_error_None in Eu; lia].
        assert (Nt : nth_error (map enc_of_term ts) i = Some (enc_of_term t)) by (rewrite nth_error_map, Et; reflexivity).
        assert (Nu : nth_error (map enc_of_term us) i = Some (enc_of_term u)) by (rewrite nth_error_map, Eu; reflexivity).
        pose proof (every_nth _ _ _ _ _ Hts Et). pose proof (every_nth _ _ _ _ _ Hus Eu).
        loop_cases call Terms. all: orders_decided.
        all: first [ leave; cbv beta; erewrite lcmp_found by (eassumption || congruence); congruence
                   | eexists (Nat.min (List.length ts) (List.length us) - S i)%nat; split; [lia|];
                     exists (S i); eexists; split; [reflexivity|]; split; [lia|]; split;
                       [eapply prefix_next; eassumption|];
                     split; [|rewrite Nat2Z.inj_succ; reflexivity]; lia ].
      * loop_cases call Terms. all: leave; unfold yields; rewrite Nat2Z.inj_compare, (lcmp_sizes ts us); [reflexivity|];
        intros j t u J; apply Hp; lia.
Qed.

Fixpoint nested_terms (picks : list selection) E : list rv -> exec rv :=
  match picks with
  | [] => kernel E (arith_id "compare")
  | pick::rest => order_terms E (order_list pick E (nested_terms rest E))
  end.

Definition nested_factors pick rest E :=
  order_factors E (order_list pick E (nested_terms rest E)).

Theorem nested_terms_ok : forall picks E, term_comparator (nested_terms picks E).
Proof.
  induction picks as [|pick rest IH]; intros E.
  - exact (compare_spec describe_type_spec E).
  - apply term_order_step. apply list_order_step. apply IH.
Qed.

Theorem nested_factors_ok : forall pick rest E,
  factor_comparator (nested_factors pick rest E).
Proof. intros. apply factor_order_step, list_order_step, nested_terms_ok. Qed.

Theorem nested_terms_agree : forall picks choices E F a b t u M n,
  below n M -> gives M a (enc_of_term t) -> gives M b (enc_of_term u) ->
  term_fits t -> term_fits u ->
  agrees_on_return M n (nested_terms picks E [a;b]) (nested_terms choices F [a;b]).
Proof.
  intros. eapply unique_answers;
    [eapply (nested_terms_ok picks E a b t u); assumption
    |eapply (nested_terms_ok choices F a b t u); assumption |].
  unfold yields. congruence.
Qed.

Theorem nested_factors_agree : forall pick rest choice tail E F k k' M n,
  below n M -> every term_fits k -> every term_fits k' ->
  fits_size (List.length k) -> fits_size (List.length k') ->
  let args := [RVal (VObj C_FactorOrder []); RVal (enc_factors k); RVal (enc_factors k')] in
  agrees_on_return M n (nested_factors pick rest E args) (nested_factors choice tail F args).
Proof.
  intros. eapply unique_answers;
    [eapply (nested_factors_ok pick rest E k k'); assumption
    |eapply (nested_factors_ok choice tail F k k'); assumption |].
  unfold yields. congruence.
Qed.
