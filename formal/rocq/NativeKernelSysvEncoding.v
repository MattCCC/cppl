From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelObjects NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideEmpty
  NativeWideMemory NativeWideFields NativeWideInputs NativeX86Copy NativeX86Empty
  NativeX86Result NativeX86Image NativeX86Epilogue NativeX86Stack NativeWideCaller NativeWideImage NativeWideFinish
  NativeX86Entry NativeX86Clone NativeWideFrame NativeWideInvocation NativeWideSuccess NativeWideExact.
From CppL Require Import NativeKernelSysvFrames NativeKernelSysvSave NativeKernelSysvCall NativeKernelSysvBack.
From CppL Require Import NativeKernelSysvInputs.
From CppL Require Import NativeKernelSysvExit.
From CppL Require Import NativeKernelSysvInvocation.
From CppL Require Import NativeKernelSysvOperands.
From CppL Require Import NativeKernelSysvExact NativeKernelSysvLayout.
Import ListNotations.
Local Open Scope Z_scope.

Definition lower_word x := x mod radix.
Definition upper_word x := let h := x / radix in if h <? 0 then h+radix else h.

Theorem lower_word_valid : forall x, word (lower_word x).
Proof. intro. apply Z.mod_pos_bound. unfold radix. lia. Qed.

Theorem upper_word_valid : forall x, in_kind (KI 128) x = true -> word (upper_word x).
Proof.
  intros x Hit. cbn [in_kind] in Hit. rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in Hit.
  pose proof (Z.div_mod x radix ltac:(unfold radix;lia)) as Eq.
  pose proof (lower_word_valid x) as Bound.
  unfold word,lower_word,upper_word,radix in *. destruct (Z.ltb_spec (x / 2^64) 0);lia.
Qed.

Theorem split_constant : forall x, in_kind (KI 128) x = true ->
  wide (lower_word x) (upper_word x) = x.
Proof.
  intros x Hit. cbn [in_kind] in Hit. rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in Hit.
  pose proof (Z.div_mod x radix ltac:(unfold radix;lia)) as Eq.
  pose proof (lower_word_valid x) as Bound.
  unfold word,wide,signed64,lower_word,upper_word,radix in *.
  destruct (Z.ltb_spec (x / 2^64) 0).
  - destruct (Z.ltb_spec (x / 2^64 + 2^64) (2^63));lia.
  - destruct (Z.ltb_spec (x / 2^64) (2^63));lia.
Qed.

Theorem wide_injective : forall l h a b, word l -> word h -> word a -> word b ->
  wide l h = wide a b -> l = a /\ h = b.
Proof.
  intros * L H A B Eq. unfold wide,signed64,word,radix in *.
  destruct (Z.ltb_spec h (2^63)),(Z.ltb_spec b (2^63));lia.
Qed.

Theorem split_existing : forall l h, word l -> word h ->
  lower_word (wide l h) = l /\ upper_word (wide l h) = h.
Proof.
  intros * L H. pose proof (wide_range _ _ L H) as Fits.
  exact (wide_injective _ _ _ _ (lower_word_valid _) (upper_word_valid _ Fits)
    L H (split_constant _ Fits)).
Qed.

Definition initialize_empty m p v := store_empty_at m p (lower_word v) (upper_word v).

Theorem initialized_empty : forall m p v, data_words m -> field_fits p ->
  in_kind (KI 128) v = true ->
  data_words (initialize_empty m p v) /\ empty_operand (initialize_empty m p v) p v.
Proof.
  intros * M P X. split.
  - exact (stored_data _ _ _ _ M (lower_word_valid _) (upper_word_valid _ X)).
  - unfold initialize_empty. pose proof (stored_operand m p (lower_word v) (upper_word v) P) as H.
    now rewrite (split_constant _ X) in H.
Qed.

Theorem initialized_idempotent : forall m p v, data_words m -> empty_operand m p v ->
  forall a, initialize_empty m p v a = m a.
Proof.
  intros m p v M [Root <-] a.
  destruct (split_existing (low m p) (high m p) (M _) (M _)) as [Lo Hi].
  unfold initialize_empty,read_wide. rewrite Lo,Hi. unfold store_empty_at,write_wide,put,low,high.
  destruct (a =? offset p 24) eqn:H;[apply Z.eqb_eq in H;now subst a|].
  destruct (a =? offset p 16) eqn:L;[apply Z.eqb_eq in L;now subst a|].
  destruct (a =? p) eqn:R;[apply Z.eqb_eq in R;now subst a|reflexivity].
Qed.
