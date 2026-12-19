(* The empty-table branch enters constant_code after its two loads.
   The preceding table copy has returned. Both halves of lhs.constant
   are loaded once, then saved on the stack before testing rhs.terms. *)
From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeWideSubtract
  NativeX86Wide NativeX86Linear NativeWideMemory.
Import ListNotations.
Local Open Scope Z_scope.

Definition direct_code := skipn 10 constant_code.

Lemma copy_decode : decode copy_code = Some (Block
  [Op Load64 0 15 16; Op Load64 1 15 24; Op Store64 0 4 16; Op Store64 1 4 24;
   Op Load64 2 14 0] (TestZero 2) 0x85).
Proof. vm_compute. reflexivity. Qed.

Lemma direct_decode : decode direct_code = Some (Block
  [Op Sub64 0 14 16; Op Sbb64 1 14 24; Op Store64 0 4 16; Op Store64 1 4 24]
  (OnOverflow false) 0x8e).
Proof. vm_compute. reflexivity. Qed.

Definition separated p q := p + 32 <= q \/ q + 32 <= p.
Definition copied m stack lhs := write_wide m stack (low m lhs) (high m lhs).

Lemma copied_words : forall m stack lhs, data_words m -> data_words (copied m stack lhs).
Proof.
  intros m stack lhs W a. unfold copied, write_wide, put.
  destruct (a =? offset stack 24), (a =? offset stack 16); apply W.
Qed.

Lemma copied_fields : forall m stack lhs,
  low (copied m stack lhs) stack = low m lhs /\
  high (copied m stack lhs) stack = high m lhs.
Proof.
  intros. unfold copied, low, high, write_wide, put.
  rewrite !Z.eqb_refl, (proj2 (Z.eqb_neq _ _) (separate_halves stack)). split; reflexivity.
Qed.

Lemma untouched_rhs : forall m stack lhs rhs,
  field_fits stack -> field_fits rhs -> separated stack rhs ->
  copied m stack lhs (offset rhs 0) = m rhs /\
  read_wide (copied m stack lhs) rhs = read_wide m rhs.
Proof.
  intros m stack lhs rhs S R A. destruct (field_offsets _ S) as (L & H & _).
  destruct (field_offsets _ R) as (L' & H' & _). unfold separated in A.
  assert (Z0 : offset rhs 0 = rhs).
  { unfold offset, field_fits in *. rewrite Z.add_0_r. apply Z.mod_small. lia. }
  unfold copied, read_wide, low, high. rewrite Z0, !write_frame by lia. split; reflexivity.
Qed.

(* Both arms of the root test and the live registers on the direct edge. *)
Theorem copy_execution : forall pc s,
  let r := regs s in let m := mem s in
  field_fits (r 4) -> field_fits (r 14) -> separated (r 4) (r 14) ->
  exists u, execute copy_code pc s =
    Some (u, offset pc (if m (r 14) =? 0 then 0xb2 else 0x2d)) /\
    mem u = copied m (r 4) (r 15) /\
    regs u 4 = r 4 /\ regs u 14 = r 14 /\
    regs u 0 = low (mem u) (regs u 4) /\ regs u 1 = high (mem u) (regs u 4).
Proof.
  intros pc s r m P Q A.
  pose proof (proj1 (untouched_rhs m _ (r 15) _ P Q A)) as Root.
  destruct (copied_fields m (r 4) (r 15)) as [L H].
  unfold execute. rewrite copy_decode.
  cbn [body fold_left step reg base displacement operation_of regs mem cf ofl
       put Z.eqb Pos.eqb relative branch].
  lazymatch goal with |- exists _, Some (?u, _) = _ /\ _ => exists u end.
  split.
  - unfold copied, low, high, write_wide, m, r in Root. rewrite Root.
    unfold m, r. destruct (mem s (regs s 14) =? 0); reflexivity.
  - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [symmetry; exact L | symmetry; exact H].
Qed.

Theorem direct_execution : forall pc s, data_words (mem s) ->
  regs s 0 = low (mem s) (regs s 4) -> regs s 1 = high (mem s) (regs s 4) ->
  block_result direct_code pc s (regs s 4) (regs s 14) 0xa6 0x18.
Proof.
  intros pc s W L H.
  pose proof (proj1 (arithmetic_result _ (regs s 4) (regs s 14) W)) as O.
  unfold block_result; cbv zeta; unfold execute; rewrite direct_decode.
  cbn [body fold_left step reg base displacement operation_of regs mem cf ofl
       put Z.eqb Pos.eqb relative branch].
  rewrite L, H. lazymatch goal with |- exists _, Some (?t, _) = _ /\ _ => exists t end.
  split; [|apply arithmetic_result; assumption].
  rewrite <- O. unfold low, high. destruct (overflow64 _ _ _); reflexivity.
Qed.
