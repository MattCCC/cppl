#!/usr/bin/env bash
# Evaluate the import correspondences in the pinned MathComp environment.
# Only C++L proof replay can establish an imported target.
set -euo pipefail
export LC_ALL=C
work=$(mktemp -d "${1:?scratch}/bridges.XXXXXXXX")
rocq top -quiet > "$work/log" 2>&1 <<'ROCQ'
From Stdlib Require Import ZArith NArith PeanoNat Lia.
Lemma binary_nat :
  (forall n, N.of_nat (N.to_nat n) = n) /\
  (forall n, N.to_nat (N.of_nat n) = n) /\
  (forall x y, N.to_nat (x + y) = N.to_nat x + N.to_nat y) /\
  (forall x y, N.to_nat (x * y) = N.to_nat x * N.to_nat y) /\
  (forall x y, N.to_nat (x - y) = N.to_nat x - N.to_nat y) /\
  (forall x y, N.to_nat (x / y) = N.to_nat x / N.to_nat y) /\
  (forall x y, N.to_nat (x mod y) = N.to_nat x mod N.to_nat y) /\
  (forall x, N.to_nat (N.succ x) = S (N.to_nat x)) /\
  (forall x, N.to_nat (N.pred x) = Nat.pred (N.to_nat x)).
Proof.
  repeat split.
  - exact N2Nat.id.
  - exact Nat2N.id.
  - exact N2Nat.inj_add.
  - exact N2Nat.inj_mul.
  - exact N2Nat.inj_sub.
  - exact N2Nat.inj_div.
  - exact N2Nat.inj_mod.
  - exact N2Nat.inj_succ.
  - exact N2Nat.inj_pred.
Qed.
Lemma positive_carrier :
  (forall p, 0 < Pos.to_nat p) /\
  (forall p, Pos.of_nat (Pos.to_nat p) = p) /\
  (forall n, n <> 0 -> Pos.to_nat (Pos.of_nat n) = n) /\
  (forall p, Pos.to_nat (xI p) = S (2 * Pos.to_nat p)) /\
  (forall p, Pos.to_nat (xO p) = 2 * Pos.to_nat p) /\
  (forall x y, Pos.to_nat (x + y) = Pos.to_nat x + Pos.to_nat y) /\
  (forall x y, Pos.to_nat (x * y) = Pos.to_nat x * Pos.to_nat y) /\
  (forall p, Pos.to_nat (Pos.succ p) = S (Pos.to_nat p)).
Proof.
  repeat split.
  - exact Pos2Nat.is_pos.
  - exact Pos2Nat.id.
  - exact Nat2Pos.id.
  - exact Pos2Nat.inj_xI.
  - exact Pos2Nat.inj_xO.
  - exact Pos2Nat.inj_add.
  - exact Pos2Nat.inj_mul.
  - exact Pos2Nat.inj_succ.
Qed.
Lemma order_and_sub :
  (forall x y, (x <= y)%N <-> N.to_nat x <= N.to_nat y) /\
  (forall x y, (x < y)%N <-> N.to_nat x < N.to_nat y) /\
  (forall x y, (x <= y)%positive <-> Pos.to_nat x <= Pos.to_nat y) /\
  (forall x y, (x < y)%positive <-> Pos.to_nat x < Pos.to_nat y) /\
  (forall x y, Pos.to_nat (x - y) = Nat.max 1 (Pos.to_nat x - Pos.to_nat y)).
Proof.
  repeat split; intros; lia.
Qed.
Lemma signed_constructors p :
  Zpos p = Z.of_nat (Pos.to_nat p) /\ Zneg p = (- Z.of_nat (Pos.to_nat p))%Z.
Proof. split; lia. Qed.
Lemma zero_divisor :
  (forall n, Nat.div n 0 = 0 /\ Nat.modulo n 0 = n) /\
  (forall n, Z.quot n 0 = 0%Z /\ Z.rem n 0 = n).
Proof.
  split.
  - intro n. split. apply Nat.div_0_r. apply Nat.mod_0_r.
  - intros [|p|p]; split; reflexivity.
Qed.
Lemma divides_nat d n : Nat.divide d n <-> Nat.modulo n d = 0.
Proof.
  destruct d.
  - rewrite Nat.mod_0_r. unfold Nat.divide. split.
    + intros [q H]. lia.
    + intro H. exists 0. lia.
  - symmetry. apply Nat.mod_divide. lia.
Qed.
Lemma divides_binary d n : (d | n)%N <-> N.modulo n d = 0%N.
Proof.
  destruct d.
  - rewrite N.mod_0_r. unfold N.divide. split.
    + intros [q H]. lia.
    + intro H. exists 0%N. lia.
  - symmetry. apply N.mod_divide. lia.
Qed.
Lemma divides_signed d n : (d | n)%Z <-> Z.rem n d = 0%Z.
Proof.
  destruct (Z.eq_dec d 0) as [-> | H].
  - rewrite (proj2 (proj2 zero_divisor n)). unfold Z.divide. split.
    + intros [q H]. lia.
    + intro H. exists 0%Z. lia.
  - symmetry. exact (Z.rem_divide _ _ H).
Qed.
From mathcomp Require Import all_boot.
Lemma ssr_operations :
  addn = Init.Nat.add /\ muln = Init.Nat.mul /\ subn = Init.Nat.sub /\
  (forall x y, is_true (x <= y) <-> (x <= y)%coq_nat).
Proof.
  split; first exact addnE. split; first exact mulnE. split; first exact subnE.
  intros x y. split; [exact: (elimT leP) | exact: (introT leP)].
Qed.
Lemma ssr_division m d :
  m %/ d = Nat.div m d /\ m %% d = Nat.modulo m d.
Proof.
  destruct d as [|d].
  - rewrite divn0 modn0 Nat.div_0_r Nat.mod_0_r. split; reflexivity.
  - have h : (m %% d.+1 < d.+1)%coq_nat by apply/ltP; exact: ltn_pmod.
    have e := divn_eq m d.+1.
    rewrite mulnC addnE mulnE in e.
    split. exact (Nat.div_unique _ _ _ _ h e). exact (Nat.mod_unique _ _ _ _ h e).
Qed.
Lemma ssr_divides d n : is_true (d %| n) <-> Nat.modulo n d = 0.
Proof.
  rewrite -divides_nat. split.
  - move/dvdnP => [q H]. exists q. by rewrite mulnE in H.
  - move=> [q H]. apply/dvdnP. exists q. by rewrite mulnE.
Qed.
Print Assumptions divides_nat.
Print Assumptions divides_binary.
Print Assumptions divides_signed.
Print Assumptions ssr_divides.
Print Assumptions binary_nat.
Print Assumptions positive_carrier.
Print Assumptions order_and_sub.
Print Assumptions signed_constructors.
Print Assumptions zero_divisor.
Print Assumptions ssr_operations.
Print Assumptions ssr_division.
ROCQ
if grep -q 'Error:\|Axioms:' "$work/log" ||
    [[ $(grep -c 'Closed under the global context' "$work/log") != 11 ]]; then
    grep -B2 -A4 -m3 'Error:\|Axioms:' "$work/log" >&2 || true
    echo "Bridge check failed, see $work/log" >&2
    exit 1
fi
echo '11 Rocq bridges closed under the global context'
