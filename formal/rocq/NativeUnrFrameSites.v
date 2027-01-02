(* The same client name keeps its header address across all calls.
   Reserve one aligned region per distinct name, in list order. *)
From Stdlib Require Import List ZArith Lia Permutation.
From CppL Require Import NativeCxxPlatform NativeCxxRepresentation NativeWideSubtract
  NativeKernelBufferHeader NativeKernelBufferLedger.
From CppL Require NativeUnrFrameBank.
Import ListNotations.
Local Open Scope Z_scope.
Module Bank := NativeUnrFrameBank.

Fixpoint headers (b : Z) (names : list nat) :=
  match names with
  | [] => []
  | _ :: rest => header_region b :: headers (b + 32) rest end.
Fixpoint address (b : Z) (names : list nat) (a : nat) :=
  match names with
  | [] => 0
  | x :: rest => if Nat.eqb a x then b else address (b + 32) rest a end.

Definition fits b (names : list nat) :=
  0 < b /\ (8 | b) /\ b + 32 * Z.of_nat (length names) <= radix.

Local Lemma advance : forall b x names, fits b (x :: names) -> header_fits b /\ fits (b + 32) names.
Proof.
  intros b x names (Positive & [k Eq] & End).
  cbn [length] in End. rewrite Nat2Z.inj_succ in End.
  split; [split; [exact Positive|]; split; [lia|now exists k]|].
  split; [lia|]. split; [exists (k + 4); lia|lia].
Qed.

Local Lemma entry : forall names b a, fits b names -> In a names ->
  b <= address b names a /\ header_fits (address b names a) /\
  In (header_region (address b names a)) (headers b names).
Proof.
  induction names as [|x names IH]; intros b a Enough Used; [contradiction|].
  destruct (advance _ _ _ Enough) as [Fits Tail]. cbn [headers address].
  destruct (Nat.eqb_spec a x) as [->|Ne].
  - split; [lia|]. split; [exact Fits|now left].
  - destruct Used as [Eq|Used]; [congruence|].
    destruct (IH _ _ Tail Used) as (Bound & Aligned & Here).
    split; [lia|]. split; [exact Aligned|now right].
Qed.

Lemma locations : forall names b bs, fits b names ->
  Bank.locations (headers b names ++ bs) names (address b names).
Proof.
  intros names b bs Enough. split.
  - intros a Used. destruct (entry _ _ _ Enough Used) as (_ & Fits & Present).
    split; [exact Fits|apply in_or_app; now left].
  - revert b Enough. induction names as [|x names IH]; intros b Enough a c A C Ne; [contradiction|].
    pose proof (proj2 (advance _ _ _ Enough)) as Tail. cbn [address].
    destruct (Nat.eqb_spec a x) as [->|Ax], (Nat.eqb_spec c x) as [->|Cx]; [contradiction| | |].
    + left. apply (proj1 (entry _ _ c Tail ltac:(destruct C; congruence))).
    + right. apply (proj1 (entry _ _ a Tail ltac:(destruct A; congruence))).
    + apply IH; first [assumption | destruct C; congruence | destruct A; congruence].
Qed.

Lemma separate : forall names b, fits b names -> disjoint (headers b names).
Proof.
  intros names b Enough. exists (headers b names). split; [reflexivity|].
  assert (Go : forall ids u lo, fits u ids -> lo <= u -> laid lo (headers u ids)).
  { induction ids as [|x ids IH]; intros u lo Fits Low.
    - cbn [headers laid]. destruct Fits as (_ & _ & End).
      change (u + 32 * 0 <= radix) in End.
      change (lo <= radix - 1 + 1). lia.
    - cbn [headers laid header_region base extent]. split; [exact Low|].
      split; [unfold difference_max, size_bits; split; compute; discriminate|].
      exact (IH _ _ (proj2 (advance _ _ _ Fits)) (Z.le_refl _)). }
  exact (Go _ _ _ Enough (Z.lt_le_incl _ _ (proj1 Enough))).
Qed.
