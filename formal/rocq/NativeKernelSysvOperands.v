From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelObjects NativeKernelLinearState NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideEmpty
  NativeWideMemory NativeWideFields NativeWideInputs NativeX86Copy NativeX86Empty
  NativeX86Result NativeX86Image NativeX86Epilogue NativeX86Stack NativeWideCaller NativeWideImage NativeWideFinish
  NativeX86Entry NativeX86Clone NativeWideFrame NativeWideInvocation.
From CppL Require Import NativeKernelSysvFrames NativeKernelSysvSave NativeKernelSysvCall NativeKernelSysvBack.
From CppL Require Import NativeKernelSysvInputs.
From CppL Require Import NativeKernelSysvExit.
From CppL Require Import NativeKernelSysvInvocation.
Import ListNotations.
Local Open Scope Z_scope.

(* Initialize just the three words observed for an empty expression.
   Padding and every other word in the incoming bank stay unchanged. *)
Definition store_empty_at m p l h := write_wide (put m p 0) p l h.
Definition empty_operand (m : bank) p v := m p = 0 /\ read_wide m p = v.
Definition touches_operand p a := a = p \/ a = offset p 16 \/ a = offset p 24.

Theorem stored_operand : forall m p l h, field_fits p ->
  empty_operand (store_empty_at m p l h) p (wide l h).
Proof.
  intros * Fits. unfold empty_operand,store_empty_at.
  destruct (field_offsets p Fits) as [Low [High _]]. split;[|apply read_written].
  rewrite write_frame;[unfold put;now rewrite Z.eqb_refl|lia|lia].
Qed.

Theorem stored_data : forall m p l h, data_words m -> word l -> word h ->
  data_words (store_empty_at m p l h).
Proof.
  intros * M L H. unfold store_empty_at,write_wide.
  repeat apply put_words;first [assumption|unfold word,radix;lia].
Qed.

Theorem stored_other : forall m p l h a, ~ touches_operand p a ->
  store_empty_at m p l h a = m a.
Proof.
  intros * Away. unfold touches_operand in Away. unfold store_empty_at.
  rewrite write_frame;try tauto. unfold put. destruct (a =? p) eqn:Test;[|reflexivity].
  apply Z.eqb_eq in Test. tauto.
Qed.

Theorem operand_footprint : forall p a, field_fits p -> touches_operand p a ->
  p <= a < p+32 /\ (8 | a).
Proof.
  intros * Fits Hit. destruct (field_offsets _ Fits) as [Low [High [L H]]].
  pose proof (proj2 (fits_address _ Fits)) as P.
  unfold touches_operand in Hit. rewrite Low,High in Hit.
  destruct Hit as [->|[->| ->]];split;first [assumption|lia].
Qed.

Theorem operand_preserved : forall (m : bank) p (n : bank),
  (forall a, touches_operand p a -> n a = m a) ->
  forall v, empty_operand m p v -> empty_operand n p v.
Proof.
  intros m p n Eq v [Root Value].
  unfold empty_operand,read_wide,low,high in *.
  rewrite (Eq p), (Eq (offset p 16)), (Eq (offset p 24));unfold touches_operand;auto.
Qed.

Theorem separate_operands : forall p q a, field_fits p -> field_fits q ->
  separated p q -> touches_operand p a -> ~ touches_operand q a.
Proof.
  intros * P Q Apart Left Right.
  pose proof (proj1 (operand_footprint _ _ P Left)).
  pose proof (proj1 (operand_footprint _ _ Q Right)). unfold separated in Apart. lia.
Qed.

Theorem install_operand : forall m p v, data_words m -> field_fits p ->
  in_kind (KI 128) v = true ->
  exists n, data_words n /\ empty_operand n p v /\
    forall a, ~ touches_operand p a -> n a = m a.
Proof.
  intros * M P Val. destruct (wide_words _ Val) as (l & h & L & H & <-).
  exists (store_empty_at m p l h).
  exact (conj (stored_data _ _ _ _ M L H) (conj (stored_operand _ _ _ _ P) (stored_other _ _ _ _))).
Qed.

Theorem operand_pair : forall m p q x y, data_words m -> field_fits p -> field_fits q ->
  in_kind (KI 128) x = true -> in_kind (KI 128) y = true ->
  separated p q \/ (p = q /\ x = y) ->
  exists n, data_words n /\ empty_operand n p x /\ empty_operand n q y /\
    forall a, ~ touches_operand p a -> ~ touches_operand q a -> n a = m a.
Proof.
  intros * M P Q X Y Shape.
  destruct (install_operand m p x M P X) as (u & U & L & Keep).
  destruct Shape as [Apart|[<- <-]].
  - destruct (install_operand u q y U Q Y) as (n & N & R & Same).
    exists n. split;[exact N|]. split.
    + apply (operand_preserved u);[|exact L]. intros a Hit. apply Same.
      exact (separate_operands _ _ _ P Q Apart Hit).
    + split;[assumption|]. intros a A B. rewrite (Same _ B). exact (Keep _ A).
  - exists u. split;[assumption|]. split;[assumption|]. split;[assumption|].
    intros. now apply Keep.
Qed.
