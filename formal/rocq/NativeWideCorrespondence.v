(* The same two observations on the byte execution and the captured source:
   the control edge (success/refusal) and the destination after the call.
   p and q are the base addresses at entry to the inlined block. *)
From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxLogic NativeKernelObjects NativeKernelEncoding
  NativeKernelCertificate NativeKernelLinearState NativeWideSource
  NativeWideSubtract NativeX86Wide NativeX86Linear.
Import ListNotations.
Local Open Scope nat_scope.

Definition agrees code pc s p q ok fail refuse M n loc (after : Z -> heap) :=
  exists t, execute code pc s =
    Some (t, offset pc (if negb (ofl t) then ok else fail)) /\
    data_words (mem t) /\
    (forall a, a <> offset p 16 -> a <> offset p 24 -> mem t a = mem s a) /\
    wp (run_subtract refuse loc (read_wide (mem s) q))
      (fun final r =>
        final = State (after (read_wide (mem t) p)) (S (S n)) /\
        r = RVal (VBool (negb (ofl t))))
      (fun _ _ => False) (State M n).

Lemma operand_range : forall m p, data_words m ->
  in_kind (KI 128) (read_wide m p) = true.
Proof. intros m p W. apply wide_range; apply W. Qed.

Theorem coefficient_agrees : forall pc s refuse M n a g rows k i v,
  data_words (mem s) -> below n M ->
  lookup a M = Some (Cell g (enc_expression rows k)) ->
  nth_error rows i = Some (v, read_wide (mem s) (regs s 0%Z)) ->
  agrees coefficient_code pc s (regs s 0%Z) (regs s 15%Z) 0x1e%Z 0x145%Z refuse M n
    (member (Place a (Some g) [PField F_terms; PRow i]) s_second)
    (fun z => update a (Cell g (enc_expression (set_coefficient i z rows) k)) M).
Proof.
  intros pc s refuse M n a g rows k i v W B L N.
  destruct (coefficient_execution pc s W) as (t & X & O & R & D & F).
  exists t. rewrite O, R. split; [exact X|]. split; [exact D|]. split; [exact F|].
  eapply subtract_coefficient; [apply operand_range; exact W | exact B | exact L | exact N].
Qed.

Theorem constant_agrees : forall pc s refuse M n a g rows,
  data_words (mem s) -> below n M ->
  lookup a M = Some (Cell g (enc_expression rows (read_wide (mem s) (regs s 4%Z)))) ->
  agrees constant_code pc s (regs s 4%Z) (regs s 14%Z) 0xb0%Z 0x22%Z refuse M n
    (member (at_cell a) F_constant)
    (fun z => update a (Cell g (enc_expression rows z)) M).
Proof.
  intros pc s refuse M n a g rows W B L.
  destruct (constant_execution pc s W) as (t & X & O & R & D & F).
  exists t. rewrite O, R. split; [exact X|]. split; [exact D|]. split; [exact F|].
  eapply subtract_constant; [apply operand_range; exact W | exact B | exact L].
Qed.

(* Construct a live source expression for any machine input. In particular
   neither agreement relies on assuming an assignment or a successful call. *)
Definition local_expression rows k : heap := [(0, Cell 0 (enc_expression rows k))].

Lemma local_live : forall rows k, below 1 (local_expression rows k).
Proof.
  intros rows k a c L. unfold local_expression in L. cbn [lookup] in L.
  destruct (Nat.eqb_spec a 0); [lia | discriminate].
Qed.

Theorem both_subtractions : forall s pc refuse, data_words (mem s) ->
  let x := read_wide (mem s) (regs s 0%Z) in
  let y := read_wide (mem s) (regs s 4%Z) in
  agrees coefficient_code pc s (regs s 0%Z) (regs s 15%Z) 0x1e%Z 0x145%Z refuse
    (local_expression [(0,x)] 0%Z) 1
    (member (Place 0 (Some 0) [PField F_terms; PRow 0]) s_second)
    (fun z => local_expression [(0,z)] 0%Z) /\
  agrees constant_code pc s (regs s 4%Z) (regs s 14%Z) 0xb0%Z 0x22%Z refuse
    (local_expression [] y) 1 (member (at_cell 0) F_constant)
    (fun z => local_expression [] z).
Proof.
  intros s pc refuse W x y. split.
  - exact (coefficient_agrees pc s refuse _ 1 0 0 [(0,x)] 0%Z 0 0 W (local_live _ _) eq_refl eq_refl).
  - exact (constant_agrees pc s refuse _ 1 0 0 [] W (local_live _ _) eq_refl).
Qed.
