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
From CppL Require Import NativeKernelSysvEncoding.
Import ListNotations.
Local Open Scope Z_scope.

(* Reuse an incoming bank, changing only the return word and the
   words necessary for the two values. Aliasing requires equal inputs. *)
Definition install_pair m p q x y := initialize_empty (initialize_empty m p x) q y.
Definition build_input s p q m pc x y :=
  install_pair (put m (frame_location s 136) pc) p q x y.

Definition compatible_values p q x y := separate_inputs p q || ((p =? q) && (x =? y)).

Theorem compatible_values_exact : forall p q x y, compatible_values p q x y = true <->
  separated p q \/ (p = q /\ x = y).
Proof.
  intros *. unfold compatible_values.
  now rewrite orb_true_iff,andb_true_iff,!Z.eqb_eq,separate_inputs_spec.
Qed.

Theorem installed_pair : forall m p q x y,
  data_words m -> field_fits p -> field_fits q ->
  in_kind (KI 128) x = true -> in_kind (KI 128) y = true ->
  compatible_values p q x y = true ->
  let n := install_pair m p q x y in data_words n /\ empty_operand n p x /\ empty_operand n q y.
Proof.
  intros * M P Q X Y Good. cbv zeta. unfold install_pair.
  destruct (initialized_empty _ _ _ M P X) as [W L].
  destruct (initialized_empty _ _ _ W Q Y) as [N H].
  split;[exact N|]. split;[|exact H]. apply compatible_values_exact in Good as [Apart|[-> ->]].
  - apply (operand_preserved (initialize_empty m p x));[|exact L].
    intros a Hit. apply stored_other. exact (separate_operands _ _ _ P Q Apart Hit).
  - exact H.
Qed.

Theorem installed_other : forall m p q x y a,
  ~ touches_operand p a -> ~ touches_operand q a -> install_pair m p q x y a = m a.
Proof.
  intros * A B. unfold install_pair,initialize_empty.
  rewrite (stored_other _ _ _ _ _ B),(stored_other _ _ _ _ _ A). reflexivity.
Qed.

Theorem built_input : forall s p q dst m pc x y, placed_arguments s p q dst ->
  data_words m -> word pc -> in_kind (KI 128) x = true -> in_kind (KI 128) y = true ->
  compatible_values p q x y = true ->
  let n := build_input s p q m pc x y in
  data_words n /\ n (frame_location s 136) = pc /\ empty_operand n p x /\ empty_operand n q y.
Proof.
  intros * [Stack P Q D Left Right Out] M Pc X Y Compatible.
  cbv zeta. unfold build_input.
  destruct (installed_pair _ _ _ _ _ (put_words m (frame_location s 136) pc M Pc)
    P Q X Y Compatible) as [W Values].
  split;[assumption|]. split;[|assumption].
  rewrite installed_other.
  - unfold put. now rewrite Z.eqb_refl.
  - exact (operand_avoids_stack _ _ P Left 136 ltac:(lia)).
  - exact (operand_avoids_stack _ _ Q Right 136 ltac:(lia)).
Qed.

Theorem built_other : forall s p q m pc x y a,
  untouched_at s p q a -> build_input s p q m pc x y a = m a.
Proof.
  intros * [N [P Q]]. unfold build_input. rewrite (installed_other _ _ _ _ _ _ P Q).
  unfold put. now rewrite (proj2 (Z.eqb_neq _ _) N).
Qed.

Theorem install_idempotent : forall m p q x y, data_words m ->
  empty_operand m p x -> empty_operand m q y ->
  forall a, install_pair m p q x y a = m a.
Proof.
  intros * M P Q a. unfold install_pair.
  assert (W : data_words (initialize_empty m p x)).
  { intros u. rewrite (initialized_idempotent _ _ _ M P). apply M. }
  assert (Other : empty_operand (initialize_empty m p x) q y).
  { apply (operand_preserved m);[intros;now apply initialized_idempotent|assumption]. }
  rewrite (initialized_idempotent _ _ _ W Other).
  exact (initialized_idempotent _ _ _ M P a).
Qed.
