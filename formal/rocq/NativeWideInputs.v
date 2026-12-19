(* Reachability of both direct outcomes for arbitrary signed operands.
   Construct the machine and source inputs instead of assuming two heaps
   already describe the same values. The empty table roots use zero. *)
From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxMachine
  NativeCxxLogic NativeCxxRepresentation NativeKernelLinearState
  NativeWideSubtract NativeWideEmpty NativeX86Wide NativeX86Linear NativeWideMemory
  NativeX86Copy NativeWideCaller NativeX86Result NativeWideImage.
Import ListNotations.
Local Open Scope Z_scope.

Lemma viewed_bytes : forall m, byte_memory (view m).
Proof.
  intros m a. unfold view.
  apply (proj1 (Forall_nth _ _) (digits_bytes _ _)). rewrite digits_length.
  pose proof (Z.mod_pos_bound a 8 ltac:(lia)); lia.
Qed.

Lemma pack_view : forall m a, data_words m -> (8 | a) -> pack (view m) a = m a.
Proof.
  intros m a W A. unfold pack. rewrite view_word by assumption. rewrite spelled_digits.
  apply Z.mod_small. apply W.
Qed.

Lemma constant_view : forall m p, data_words m -> field_fits p ->
  constant_at (view m) p = read_wide m p.
Proof.
  intros m p W P. destruct (field_representation _ _ W P) as [_ [_ [_ F]]].
  symmetry. exact F.
Qed.

Definition inputs xl xh yl yh :=
  write_wide (write_wide (fun _ => 0) 512 xl xh) 768 yl yh.

Lemma input_words : forall xl xh yl yh, word xl -> word xh -> word yl -> word yh ->
  data_words (inputs xl xh yl yh).
Proof.
  intros xl xh yl yh X H Y K a. unfold inputs, write_wide, put.
  repeat match goal with |- word (if ?b then _ else _) => destruct b end;
    first [assumption | unfold word, radix; lia].
Qed.

Lemma input_values : forall x y, in_kind (KI 128) x = true -> in_kind (KI 128) y = true ->
  exists b, byte_memory b /\
    pack b 256 = 0 /\ pack b 512 = 0 /\ pack b 768 = 0 /\
    constant_at b 512 = x /\ constant_at b 768 = y.
Proof.
  intros x y X Y. destruct (wide_words x X) as (xl & xh & L & H & V).
  destruct (wide_words y Y) as (yl & yh & R & K & T).
  pose proof (input_words xl xh yl yh L H R K) as W.
  exists (view (inputs xl xh yl yh)). split; [apply viewed_bytes|].
  rewrite (pack_view _ 256 W ltac:(exists 32; reflexivity)),
          (pack_view _ 512 W ltac:(exists 64; reflexivity)),
          (pack_view _ 768 W ltac:(exists 96; reflexivity)).
  do 3 (split; [reflexivity|]).
  assert (A : field_fits 512) by (unfold field_fits, radix; repeat split; [lia | lia | exists 32; lia]).
  assert (B : field_fits 768) by (unfold field_fits, radix; repeat split; [lia | lia | exists 48; lia]).
  rewrite (constant_view _ _ W A), (constant_view _ _ W B).
  split; [exact V | exact T].
Qed.

(* rbx = result buffer, rsp = stack, r14 = rhs, r15 = lhs. Initial flag
   values and all unrelated registers are arbitrary. *)
Definition registers (r : bank) := put (put (put (put r 3 1024) 4 256) 14 768) 15 512.

Theorem all_constant_pairs : forall x y r c o refuse,
  in_kind (KI 128) x = true -> in_kind (KI 128) y = true ->
  let z := convert (KI 128) (x - y) in let ok := in_kind (KI 128) (x - y) in
  exists b, byte_memory b /\
    pack b 256 = 0 /\ pack b 512 = 0 /\ pack b 768 = 0 /\
    constant_at b 512 = x /\ constant_at b 768 = y /\
    observed (Cpu (registers r) (pack b) c o) 1024 0 z ok /\
    pure (builder_call refuse (RVal (enc_expression [] x)) (RVal (enc_expression [] y)))
      [] 0 (empty_result [] z ok) only_allocation.
Proof.
  intros x y r c o refuse X Y z ok.
  destruct (input_values x y X Y) as (b & B & Zs & Zl & Zr & L & R).
  exists b. split; [exact B|]. split; [exact Zs|]. split; [exact Zl|]. split; [exact Zr|].
  split; [exact L|]. split; [exact R|].
  assert (Fits : forall p, 0 <= p <= 1024 -> (16 | p) -> field_fits p).
  { unfold field_fits, radix. intros. split; [lia|]. split; [lia|assumption]. }
  assert (S : field_fits 256) by (apply Fits; [lia | exists 16; reflexivity]).
  assert (P : field_fits 512) by (apply Fits; [lia | exists 32; reflexivity]).
  assert (Q : field_fits 768) by (apply Fits; [lia | exists 48; reflexivity]).
  assert (T : result_fits 1024) by (split; [apply Fits; [lia | exists 64; reflexivity] | unfold radix; lia]).
  assert (A : separated 256 768) by (left; lia).
  pose proof (builder_image b (registers r) c o refuse [] 0
    (RVal (enc_expression [] x)) (RVal (enc_expression [] y)) [] B S Q P T A Zr
    (below_nil _) (f_equal (enc_expression []) (eq_sym L))
    (f_equal (enc_expression []) (eq_sym R))) as J.
  change (registers r 15) with 512 in J. change (registers r 14) with 768 in J.
  change (registers r 4) with 256 in J. rewrite L, R, Zs in J. exact J.
Qed.
