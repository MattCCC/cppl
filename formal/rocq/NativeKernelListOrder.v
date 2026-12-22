From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxOrder NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelPolynomials.
From CppL Require Import NativeCxxDepth NativeCxxProgramDepth NativeKernelSizes.
From CppL Require NativeComparatorLaws NativeTermIdentity NativeTermOrder.
From CppL Require Import NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeCxxOperandPair
  NativeKernelRowOrder NativeKernelHelperSelection NativeKernelWalkOrder NativeKernelArithmetic NativeKernelDescriptions NativeKernelNumericResults.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
#[local] Unset Lia Cache.
Local Open Scope nat_scope.

#[local] Hint Resolve inlined_term_literal inlined_term_primitive inlined_is_arithmetic inlined_arity : inlined_functions.


Abbreviation arith_id name := ltac:(function_number "kernel/src/arithmetic.cpp" name 0) (only parsing).

(* The two indexed reads range over the actual vectors. A reference
   to either element is still meaningful after evaluating the other. *)
Definition list_compare_body : helper (arith_id "compare_lists") 2 := ltac:(capture_helper).
Definition represent_body : helper (arith_id "representability") 3 := ltac:(capture_helper).

Lemma captured_list_comparison : forall E a b,
  grouped_body list_compare_body (@among rv) E [a; b] =
    kernel_body E (kernel E) (arith_id "compare_lists") [a; b].
Proof. intros. apply as_captured. reflexivity. Qed.

Lemma captured_representability : forall E a b c,
  grouped_body represent_body (@among rv) E [a; b; c] =
    kernel_body E (kernel E) (arith_id "representability") [a; b; c].
Proof. intros. apply as_captured. reflexivity. Qed.

Ltac arithmetic_steps :=
  repeat first [walk_order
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

Ltac arithmetic_cases :=
  repeat (arithmetic_steps; try (split_if; kinds;
    try (exfalso; first [congruence | lia | clean_types; congruence
      | cbn [sign_number List.length] in *; rewrite ?length_map in *; lia]))).

#[local] Hint Resolve describe_type_spec : kernel_specs.

Theorem selected_list_compare : forall pick refuse a b ts us M n,
  below n M -> gives M a (V_terms ts) -> gives M b (V_terms us) -> every term_fits ts -> every term_fits us ->
  fits_size (List.length ts) -> fits_size (List.length us) ->
  pure (helper_call list_compare_body pick refuse [a; b]) M n (yields (VOrder (lcmp ts us))) only_allocation.
Proof.
  intros pick refuse a b ts us M n B A1 A2 Hts Hus Lts Lus. enter_helper. repeat bind. known_bounds. numerals.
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
        arithmetic_cases. all: orders_decided.
        all: first [ leave; cbv beta; erewrite lcmp_found by (eassumption || congruence); congruence
                   | eexists (Nat.min (List.length ts) (List.length us) - S i)%nat; split; [lia|];
                     exists (S i); eexists; split; [reflexivity|]; split; [lia|]; split;
                       [eapply prefix_next; eassumption|];
                     split; [|rewrite Nat2Z.inj_succ; reflexivity]; lia ].
      * arithmetic_cases. all: leave; unfold yields; rewrite Nat2Z.inj_compare, (lcmp_sizes ts us); [reflexivity|];
        intros j t u J; apply Hp; lia.
Qed.

Theorem compare_orders_agree : forall pick E F a b ts us M n,
  below n M -> gives M a (V_terms ts) -> gives M b (V_terms us) -> every term_fits ts -> every term_fits us ->
  fits_size (List.length ts) -> fits_size (List.length us) ->
  agrees_on_return M n (kernel E (arith_id "compare_lists") [a; b])
    (helper_call list_compare_body pick F [a; b]).
Proof.
  intros pick E F a b ts us M n B A1 A2 Hts Hus Lts Lus.
  eapply unique_answers; [eapply (compare_lists_spec describe_type_spec E a b ts us); assumption
    | eapply (selected_list_compare pick F a b ts us); assumption |].
  unfold yields. congruence.
Qed.
