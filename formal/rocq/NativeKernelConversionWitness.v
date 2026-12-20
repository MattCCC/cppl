From Stdlib Require Import ZArith Lia Bool.
From CppL Require Import Syntax Semantics NativeKernelLinear NativeKernelConversionBounds
  NativeKernelLinearWrap.
Local Open Scope Z_scope.
#[local] Unset Lia Cache.

Definition possible_wrap w s t u q :=
  exists x, in_range w s x /\ x = wrap t u x + q * modulus t.
Definition wrap_limits w s t u :=
  wrap_interval (min_int w s) (max_int w s) (min_int t u) (max_int t u) (modulus t).

Lemma conversion_modulus : forall t, machine_width t ->
  2 <= modulus t <= 18446744073709551616.
Proof. intros t T. pose proof (machine_powers t T). unfold modulus. lia. Qed.

Lemma wrap_residue : forall t u x y q, machine_width t -> in_range t u y ->
  x = y + q * modulus t -> wrap t u x = y.
Proof.
  intros * T Y ->. pose proof (conversion_modulus t T).
  transitivity (wrap t u y).
  - unfold wrap. now rewrite Z.mod_add by lia.
  - apply wrap_small;[unfold machine_width in T;lia|exact Y].
Qed.

Theorem possible_iff : forall w s t u q, machine_width w -> machine_width t ->
  (possible_wrap w s t u q <-> wrap_limits w s t u q).
Proof.
  intros * W T. pose proof (conversion_modulus t T).
  pose proof (machine_value_bounds w s W). pose proof (machine_value_bounds t u T).
  unfold wrap_limits. rewrite wrap_complete by lia. split.
  - intros (x & X & Eq). exists x,(wrap t u x). split;[exact X|]. split;[|exact Eq].
    apply wrap_in_range. unfold machine_width in T. lia.
  - intros (x & y & X & Y & Eq). exists x. split;[exact X|].
    rewrite (wrap_residue t u x y q T Y Eq). exact Eq.
Qed.

Lemma integer_decomposition : forall t u x, machine_width t ->
  exists q, x = wrap t u x + q * modulus t.
Proof.
  intros * T. pose proof (conversion_modulus t T).
  pose proof (Z.div_mod x (modulus t) ltac:(lia)) as Eq. unfold wrap.
  destruct (u && (max_int t u <? x mod modulus t))%bool.
  - exists (x / modulus t + 1). nia.
  - exists (x / modulus t). nia.
Qed.

Theorem unique_wrap_count : forall w s t u x, machine_width w -> machine_width t ->
  in_range w s x -> exists! q, wrap_limits w s t u q /\ x = wrap t u x + q * modulus t.
Proof.
  intros * W T X. destruct (integer_decomposition t u x T) as [q Eq].
  exists q. split.
  - split;[|exact Eq]. apply (possible_iff w s t u q W T). exists x. now split.
  - intros r [_ Other]. pose proof (conversion_modulus t T).
    exact (realized_unique x (wrap t u x) (modulus t) q r ltac:(lia) Eq Other).
Qed.
