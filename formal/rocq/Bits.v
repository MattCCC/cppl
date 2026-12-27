(* The identities by which compiler/obligations/src/bits.cpp states C++ shifts
   and bitwise operators with the core's ring, quotient and remainder
   primitives (KERNEL.md 4), proven over the integers and the model's wrap.

   On values of w bits, C++ gives `<<` and `>>` the product with, and the
   floor quotient by, 2^k, and `&`, `|` and `^` their two's complement
   meaning, which on the integers is Z.land, Z.lor and Z.lxor. The lowering
   states each with AddWrap, SubWrap, MulWrap, Quotient, Remainder and
   Convert, transcribed here as add_w, sub_w, mul_w, quot_w, rem_z and wrap;
   prims_agree shows each is prim_eval of Semantics.v at every machine width,
   the only types C++ shifts and bitwise operators have (never z).

   These are correspondence lemmas, not kernel trust: the kernel never relies
   on them. They model the identities, not bits.cpp. Nothing here says the C++
   builds these formulas: it is tied to them by reading and by its tests only.
   A sum the C++ nests as a balanced tree is any tree here (sum_tree), the runs
   of a constant mask are computed by scan, and the selection by_count makes
   on an unknown shift count is its balanced Select tree (select_count), with
   fuel that never runs out where the theorems use it. *)

From Stdlib Require Import ZArith List Bool Lia.
Import ListNotations.
From CppL Require Import Syntax Semantics.

Open Scope Z_scope.

(* ------------------------------------------------------------------------ *)
(* The primitives the lowering uses, on integers.                           *)

Definition add_w (w : nat) (s : bool) (a b : Z) : Z := wrap w s (a + b).
Definition sub_w (w : nat) (s : bool) (a b : Z) : Z := wrap w s (a - b).
Definition mul_w (w : nat) (s : bool) (a b : Z) : Z := wrap w s (a * b).
Definition quot_w (w : nat) (s : bool) (a b : Z) : Z :=
  if b =? 0 then 0 else wrap w s (Z.quot a b).
Definition rem_z (a b : Z) : Z := if b =? 0 then a else Z.rem a b.

Lemma prims_agree : forall (Abs : Type) w s a b, (1 <= w)%nat ->
  prim_eval Abs AddWrap w s [VZ a; VZ b] = VZ (add_w w s a b) /\
  prim_eval Abs SubWrap w s [VZ a; VZ b] = VZ (sub_w w s a b) /\
  prim_eval Abs MulWrap w s [VZ a; VZ b] = VZ (mul_w w s a b) /\
  prim_eval Abs OQuot w s [VZ a; VZ b] = VZ (quot_w w s a b) /\
  prim_eval Abs ORem w s [VZ a; VZ b] = VZ (rem_z a b) /\
  prim_eval Abs OConvert w s [VZ a] = VZ (wrap w s a).
Proof. intros Abs [|w] s a b Hw; [lia|]. repeat split; reflexivity. Qed.

Lemma pow2_pos : forall n : nat, 0 < 2 ^ Z.of_nat n.
Proof. intros. apply Z.pow_pos_nonneg; lia. Qed.

Lemma wrap_unsigned : forall w z, wrap w false z = z mod modulus w.
Proof. intros. reflexivity. Qed.

Lemma wrap_mod : forall w s z, wrap w s z mod modulus w = z mod modulus w.
Proof.
  intros w s z. assert (Hm : 0 < modulus w) by apply pow2_pos. unfold wrap. cbv zeta.
  destruct (s && (max_int w s <? z mod modulus w)).
  - rewrite Zminus_mod, Z_mod_same_full, Z.sub_0_r, !Z.mod_mod by lia. reflexivity.
  - apply Z.mod_mod. lia.
Qed.

Lemma wrap_eq_mod : forall w s a b, a mod modulus w = b mod modulus w -> wrap w s a = wrap w s b.
Proof. intros w s a b E. unfold wrap. rewrite E. reflexivity. Qed.

(* ------------------------------------------------------------------------ *)
(* A value as the sum of its bits.                                           *)

Definition bit (x : Z) (i : nat) : Z := Z.b2z (Z.testbit x (Z.of_nat i)).

Lemma bit_cases : forall x i, bit x i = 0 \/ bit x i = 1.
Proof. intros. unfold bit. destruct (Z.testbit x (Z.of_nat i)); simpl; auto. Qed.

Lemma bit_land : forall x y i, bit (Z.land x y) i = bit x i * bit y i.
Proof.
  intros. unfold bit. rewrite Z.land_spec.
  destruct (Z.testbit x (Z.of_nat i)), (Z.testbit y (Z.of_nat i)); reflexivity.
Qed.

(* weigh f n: the sum over i < n of 2^i * f i. *)
Fixpoint weigh (f : nat -> Z) (n : nat) : Z :=
  match n with
  | O => 0
  | S n' => weigh f n' + 2 ^ Z.of_nat n' * f n'
  end.

Lemma weigh_ext : forall f g n, (forall i, (i < n)%nat -> f i = g i) -> weigh f n = weigh g n.
Proof.
  intros f g n. induction n as [|n IH]; intros H; cbn [weigh]; [reflexivity|].
  rewrite IH by (intros i Hi; apply H; lia). rewrite H by lia. reflexivity.
Qed.

Lemma weigh_comb : forall f g a b c n,
  weigh (fun i => a * f i + b * g i + c * (f i * g i)) n =
  a * weigh f n + b * weigh g n + c * weigh (fun i => f i * g i) n.
Proof. intros. induction n as [|n IH]; cbn [weigh]; [ring|]. rewrite IH. ring. Qed.

Lemma mod_pow2_succ : forall x n,
  x mod 2 ^ Z.of_nat (S n) = x mod 2 ^ Z.of_nat n + 2 ^ Z.of_nat n * bit x n.
Proof.
  intros x n. unfold bit. rewrite Z.testbit_spec' by lia.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
  assert (HP : 0 < 2 ^ Z.of_nat n) by apply pow2_pos.
  set (P := 2 ^ Z.of_nat n) in *.
  pose proof (Z.div_mod x P ltac:(lia)) as Hx.
  pose proof (Z.mod_pos_bound x P HP) as Hr.
  pose proof (Z.div_mod (x / P) 2 ltac:(lia)) as Hq.
  pose proof (Z.mod_pos_bound (x / P) 2 ltac:(lia)) as Hb.
  symmetry. apply (Z.mod_unique x (2 * P) (x / P / 2)).
  - left. assert (E : (x / P) mod 2 = 0 \/ (x / P) mod 2 = 1) by lia.
    destruct E as [E|E]; rewrite E; lia.
  - rewrite Hx at 1. rewrite Hq at 1. ring.
Qed.

Lemma mod_pow2_weigh : forall x n, x mod 2 ^ Z.of_nat n = weigh (bit x) n.
Proof.
  intros x n. induction n as [|n IH].
  - cbn [weigh]. change (2 ^ Z.of_nat 0) with 1. apply Z.mod_1_r.
  - rewrite mod_pow2_succ, IH. reflexivity.
Qed.

Lemma mod_pow2_testbit : forall a n i, 0 <= n -> 0 <= i ->
  Z.testbit (a mod 2 ^ n) i = (i <? n) && Z.testbit a i.
Proof.
  intros a n i Hn Hi. destruct (Z.ltb_spec i n); cbn [andb].
  - apply Z.mod_pow2_bits_low. lia.
  - apply Z.mod_pow2_bits_high. lia.
Qed.

Lemma land_mod_distr : forall a b n, 0 <= n ->
  Z.land a b mod 2 ^ n = Z.land (a mod 2 ^ n) (b mod 2 ^ n).
Proof.
  intros a b n Hn. apply Z.bits_inj'. intros i Hi.
  rewrite Z.land_spec, !mod_pow2_testbit, Z.land_spec by lia.
  destruct (i <? n); reflexivity.
Qed.

Lemma lor_mod_distr : forall a b n, 0 <= n ->
  Z.lor a b mod 2 ^ n = Z.lor (a mod 2 ^ n) (b mod 2 ^ n).
Proof.
  intros a b n Hn. apply Z.bits_inj'. intros i Hi.
  rewrite Z.lor_spec, !mod_pow2_testbit, Z.lor_spec by lia.
  destruct (i <? n); reflexivity.
Qed.

Lemma lxor_mod_distr : forall a b n, 0 <= n ->
  Z.lxor a b mod 2 ^ n = Z.lxor (a mod 2 ^ n) (b mod 2 ^ n).
Proof.
  intros a b n Hn. apply Z.bits_inj'. intros i Hi.
  rewrite Z.lxor_spec, !mod_pow2_testbit, Z.lxor_spec by lia.
  destruct (i <? n); reflexivity.
Qed.

(* A bitwise operation of two values of w bits is a value of w bits. *)
Lemma bitwise_range : forall w (f : Z -> Z -> Z) x y,
  (forall a b n, 0 <= n -> f a b mod 2 ^ n = f (a mod 2 ^ n) (b mod 2 ^ n)) ->
  0 <= x < modulus w -> 0 <= y < modulus w ->
  0 <= f x y < modulus w /\ f x y mod modulus w = f x y.
Proof.
  intros w f x y Hf Hx Hy. pose proof (pow2_pos w) as P. unfold modulus in *.
  assert (E : f x y mod 2 ^ Z.of_nat w = f x y).
  { rewrite Hf by lia. rewrite !Z.mod_small by lia. reflexivity. }
  split; [|exact E]. rewrite <- E. apply Z.mod_pos_bound. exact P.
Qed.

Lemma land_range : forall w x y, 0 <= x < modulus w -> 0 <= y < modulus w ->
  0 <= Z.land x y < modulus w /\ Z.land x y mod modulus w = Z.land x y.
Proof. intros w x y Hx Hy. exact (bitwise_range w Z.land x y land_mod_distr Hx Hy). Qed.

Lemma land_weigh : forall w x y, 0 <= x < modulus w -> 0 <= y < modulus w ->
  Z.land x y = weigh (fun i => bit x i * bit y i) w.
Proof.
  intros w x y Hx Hy. destruct (land_range w x y Hx Hy) as [_ E].
  rewrite <- E. unfold modulus. rewrite mod_pow2_weigh.
  apply weigh_ext. intros i _. apply bit_land.
Qed.

(* `a | b = a + b - (a & b)` and `a ^ b = a + b - 2 (a & b)` over w bits. *)
Lemma lor_sum : forall w x y, 0 <= x < modulus w -> 0 <= y < modulus w ->
  Z.lor x y = x + y - Z.land x y.
Proof.
  intros w x y Hx Hy.
  destruct (bitwise_range w Z.lor x y lor_mod_distr Hx Hy) as [_ Eo].
  unfold modulus in Eo. rewrite <- Eo, mod_pow2_weigh.
  rewrite (weigh_ext _ (fun i => 1 * bit x i + 1 * bit y i + (-1) * (bit x i * bit y i))).
  2: { intros i _. cbv beta. unfold bit. rewrite Z.lor_spec.
       destruct (Z.testbit x (Z.of_nat i)), (Z.testbit y (Z.of_nat i)); reflexivity. }
  rewrite (weigh_comb (bit x) (bit y) 1 1 (-1)).
  rewrite <- (land_weigh w x y Hx Hy), <- !mod_pow2_weigh, !Z.mod_small by (unfold modulus in *; lia).
  ring.
Qed.

Lemma lxor_sum : forall w x y, 0 <= x < modulus w -> 0 <= y < modulus w ->
  Z.lxor x y = x + y - 2 * Z.land x y.
Proof.
  intros w x y Hx Hy.
  destruct (bitwise_range w Z.lxor x y lxor_mod_distr Hx Hy) as [_ Eo].
  unfold modulus in Eo. rewrite <- Eo, mod_pow2_weigh.
  rewrite (weigh_ext _ (fun i => 1 * bit x i + 1 * bit y i + (-2) * (bit x i * bit y i))).
  2: { intros i _. cbv beta. unfold bit. rewrite Z.lxor_spec.
       destruct (Z.testbit x (Z.of_nat i)), (Z.testbit y (Z.of_nat i)); reflexivity. }
  rewrite (weigh_comb (bit x) (bit y) 1 1 (-2)).
  rewrite <- (land_weigh w x y Hx Hy), <- !mod_pow2_weigh, !Z.mod_small by (unfold modulus in *; lia).
  ring.
Qed.

(* ------------------------------------------------------------------------ *)
(* Sums nested in any shape.                                                 *)

Inductive sum_tree : Type :=
| Leaf : Z -> sum_tree
| Node : sum_tree -> sum_tree -> sum_tree.

(* Each node an AddWrap of its two halves at the given type. *)
Fixpoint tree_value (w : nat) (s : bool) (t : sum_tree) : Z :=
  match t with
  | Leaf z => z
  | Node l r => add_w w s (tree_value w s l) (tree_value w s r)
  end.

Fixpoint leaves (t : sum_tree) : list Z :=
  match t with
  | Leaf z => [z]
  | Node l r => leaves l ++ leaves r
  end.

Fixpoint total (l : list Z) : Z :=
  match l with
  | [] => 0
  | z :: l' => z + total l'
  end.

Lemma total_app : forall l1 l2, total (l1 ++ l2) = total l1 + total l2.
Proof. induction l1 as [|z l1 IH]; intros l2; cbn [app total]; [ring|]. rewrite IH. ring. Qed.

Lemma tree_value_total : forall w s t, (1 <= w)%nat -> Forall (in_range w s) (leaves t) ->
  tree_value w s t = wrap w s (total (leaves t)).
Proof.
  intros w s t Hw. induction t as [z|l IHl r IHr]; intros H; cbn [tree_value leaves total] in *.
  - inversion H; subst. rewrite Z.add_0_r. symmetry. apply wrap_small; assumption.
  - apply Forall_app in H as [Hl Hr]. rewrite IHl, IHr by assumption. rewrite total_app.
    unfold add_w. apply wrap_eq_mod. assert (0 < modulus w) by apply pow2_pos.
    rewrite Z.add_mod, !wrap_mod, <- Z.add_mod by lia. reflexivity.
Qed.

Lemma total_map_mod : forall w (A : Type) (f g : A -> Z) (l : list A),
  (forall a, In a l -> f a mod modulus w = g a mod modulus w) ->
  total (map f l) mod modulus w = total (map g l) mod modulus w.
Proof.
  intros w A f g l. assert (Hm : 0 < modulus w) by apply pow2_pos.
  induction l as [|a l IH]; intros E; cbn [map total]; [reflexivity|].
  rewrite Z.add_mod by lia. rewrite (E a (in_eq a l)).
  rewrite IH by (intros b Hb; apply E, in_cons, Hb).
  rewrite <- Z.add_mod by lia. reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* `x & m` for a constant mask m (masked, low_bits).                         *)

(* The maximal runs [lo, hi) of set bits of m among positions p .. p+n-1;
   start is the position a run still open at p began at. *)
Fixpoint scan (m : Z) (p n : nat) (start : option nat) : list (nat * nat) :=
  match n with
  | O => match start with Some lo => [(lo, p)] | None => [] end
  | S n' =>
      if Z.testbit m (Z.of_nat p)
      then scan m (S p) n' (match start with Some lo => Some lo | None => Some p end)
      else match start with
           | Some lo => (lo, p) :: scan m (S p) n' None
           | None => scan m (S p) n' None
           end
  end.

Definition runs (w : nat) (m : Z) : list (nat * nat) := scan m 0 w None.

(* x's bits within a run: those below hi less those below lo. *)
Definition span (x : Z) (r : nat * nat) : Z :=
  x mod 2 ^ Z.of_nat (snd r) - x mod 2 ^ Z.of_nat (fst r).

Lemma scan_total : forall x m n p start,
  total (map (span x) (scan m p n start)) =
  weigh (fun i => bit x i * bit m i) (p + n) - weigh (fun i => bit x i * bit m i) p +
  match start with Some lo => x mod 2 ^ Z.of_nat p - x mod 2 ^ Z.of_nat lo | None => 0 end.
Proof.
  intros x m n. induction n as [|n IH]; intros p start.
  - rewrite Nat.add_0_r. destruct start as [lo|]; cbn [scan map total]; try unfold span;
      cbn [fst snd]; ring.
  - replace (p + S n)%nat with (S p + n)%nat by lia.
    assert (Wp : weigh (fun i => bit x i * bit m i) (S p) =
                 weigh (fun i => bit x i * bit m i) p + 2 ^ Z.of_nat p * (bit x p * bit m p))
      by reflexivity.
    pose proof (mod_pow2_succ x p) as Mp.
    cbn [scan]. destruct (Z.testbit m (Z.of_nat p)) eqn:B.
    + assert (Bm : bit m p = 1) by (unfold bit; rewrite B; reflexivity).
      destruct start as [lo|]; cbv beta iota; rewrite IH; cbv beta iota; rewrite Wp, Mp, Bm; ring.
    + assert (Bm : bit m p = 0) by (unfold bit; rewrite B; reflexivity).
      destruct start as [lo|]; cbv beta iota.
      * cbn [map total]. rewrite IH. cbv beta iota. unfold span. cbn [fst snd].
        rewrite Wp, Bm. ring.
      * rewrite IH. cbv beta iota. rewrite Wp, Bm. ring.
Qed.

Lemma runs_total : forall w x m,
  total (map (span x) (runs w m)) = weigh (fun i => bit x i * bit m i) w.
Proof. intros. unfold runs. rewrite scan_total. cbn [Nat.add weigh]. ring. Qed.

(* low_bits: the remainder by 2^p, none of the bits at 0 and all at w. *)
Definition low_bits (w : nat) (x : Z) (p : nat) : Z :=
  if Nat.eqb p 0 then 0 else if Nat.leb w p then x else rem_z x (2 ^ Z.of_nat p).

Lemma low_bits_spec : forall w x p, 0 <= x < modulus w -> low_bits w x p = x mod 2 ^ Z.of_nat p.
Proof.
  intros w x p Hx. unfold low_bits, modulus in *.
  destruct (Nat.eqb_spec p 0) as [->|N]; cbv beta iota.
  - change (2 ^ Z.of_nat 0) with 1. rewrite Z.mod_1_r. reflexivity.
  - destruct (Nat.leb_spec w p) as [L|L]; cbv beta iota.
    + symmetry. apply Z.mod_small. split; [lia|].
      assert (2 ^ Z.of_nat w <= 2 ^ Z.of_nat p) by (apply Z.pow_le_mono_r; lia). lia.
    + unfold rem_z. pose proof (pow2_pos p).
      destruct (Z.eqb_spec (2 ^ Z.of_nat p) 0); [lia|]. apply Z.rem_mod_nonneg; lia.
Qed.

(* A run's term: its upper bits, less its lower ones unless it starts at 0. *)
Definition run_term (w : nat) (x : Z) (r : nat * nat) : Z :=
  if Nat.eqb (fst r) 0 then low_bits w x (snd r)
  else sub_w w false (low_bits w x (snd r)) (low_bits w x (fst r)).

Lemma run_term_mod : forall w x r, 0 <= x < modulus w ->
  run_term w x r mod modulus w = span x r mod modulus w.
Proof.
  intros w x [lo hi] Hx. unfold run_term, span. cbn [fst snd].
  rewrite !low_bits_spec by exact Hx.
  destruct (Nat.eqb_spec lo 0) as [->|N]; cbv beta iota.
  - change (2 ^ Z.of_nat 0) with 1. rewrite Z.mod_1_r, Z.sub_0_r. reflexivity.
  - unfold sub_w. apply wrap_mod.
Qed.

Lemma run_term_range : forall w x r, (1 <= w)%nat -> 0 <= x < modulus w ->
  in_range w false (run_term w x r).
Proof.
  intros w x [lo hi] Hw Hx. unfold run_term. cbn [fst snd].
  destruct (Nat.eqb lo 0); cbv beta iota.
  - rewrite low_bits_spec by exact Hx. unfold in_range.
    change (min_int w false) with 0. change (max_int w false) with (modulus w - 1).
    pose proof (pow2_pos hi) as P.
    pose proof (Z.mod_pos_bound x _ P). pose proof (Z.mod_le x _ ltac:(lia) P). lia.
  - unfold sub_w. apply wrap_in_range. exact Hw.
Qed.

Theorem masked_lowered : forall w x m t, (1 <= w)%nat -> 0 <= x < modulus w -> 0 <= m < modulus w ->
  leaves t = map (run_term w x) (runs w m) -> tree_value w false t = Z.land x m.
Proof.
  intros w x m t Hw Hx Hm E.
  assert (Hr : Forall (in_range w false) (leaves t)).
  { rewrite E. apply Forall_forall. intros z Hz. apply in_map_iff in Hz as [r [<- _]].
    apply run_term_range; assumption. }
  rewrite (tree_value_total w false t Hw Hr), E.
  destruct (land_range w x m Hx Hm) as [R _].
  rewrite <- (wrap_small w false (Z.land x m) Hw)
    by (unfold in_range; change (min_int w false) with 0;
        change (max_int w false) with (modulus w - 1); lia).
  apply wrap_eq_mod.
  rewrite (total_map_mod w _ (run_term w x) (span x))
    by (intros r _; apply run_term_mod; exact Hx).
  rewrite runs_total, <- (land_weigh w x m Hx Hm). reflexivity.
Qed.

(* No run: the C++ states the literal 0, which is `x & m`. *)
Lemma masked_empty : forall w x m, 0 <= x < modulus w -> 0 <= m < modulus w ->
  runs w m = [] -> Z.land x m = 0.
Proof.
  intros w x m Hx Hm E. rewrite (land_weigh w x m Hx Hm), <- (runs_total w x m), E. reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* `x & y` of two unknown values (bit, conjoined).                           *)

(* Bit i: x truncated over 2^i, then its remainder by 2 unless i is the top
   position, where the quotient is already 0 or 1. *)
Definition lowered_bit (w : nat) (x : Z) (i : nat) : Z :=
  let down := if Nat.eqb i 0 then x else quot_w w false x (2 ^ Z.of_nat i) in
  if Nat.eqb (S i) w then down else rem_z down 2.

Lemma lowered_bit_spec : forall w x i, (1 <= w)%nat -> 0 <= x < modulus w -> (i < w)%nat ->
  lowered_bit w x i = bit x i.
Proof.
  intros w x i Hw Hx Hi. unfold lowered_bit, bit.
  rewrite Z.testbit_spec' by lia.
  pose proof (pow2_pos i) as P.
  assert (Hdown : (if Nat.eqb i 0 then x else quot_w w false x (2 ^ Z.of_nat i)) =
                  x / 2 ^ Z.of_nat i).
  { destruct (Nat.eqb_spec i 0) as [->|N]; cbv beta iota.
    - change (2 ^ Z.of_nat 0) with 1. rewrite Z.div_1_r. reflexivity.
    - unfold quot_w. destruct (Z.eqb_spec (2 ^ Z.of_nat i) 0); [lia|].
      rewrite Z.quot_div_nonneg by lia. apply wrap_small; [exact Hw|].
      unfold in_range. change (min_int w false) with 0.
      change (max_int w false) with (modulus w - 1).
      assert (x / 2 ^ Z.of_nat i <= x) by (apply Z.div_le_upper_bound; nia).
      pose proof (Z.div_pos x _ ltac:(lia) P). lia. }
  cbv zeta. rewrite Hdown.
  destruct (Nat.eqb_spec (S i) w) as [E|N]; cbv beta iota.
  - symmetry. apply Z.mod_small. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; [lia|]. subst w. unfold modulus in Hx.
    rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hx by lia. lia.
  - unfold rem_z. destruct (Z.eqb_spec 2 0); [lia|].
    apply Z.rem_mod_nonneg; [apply Z.div_pos; lia|lia].
Qed.

(* Position i's weighted term: the product of the two bits, times 2^i
   unless i is 0. *)
Definition conj_term (w : nat) (x y : Z) (i : nat) : Z :=
  let both := mul_w w false (lowered_bit w x i) (lowered_bit w y i) in
  if Nat.eqb i 0 then both else mul_w w false (2 ^ Z.of_nat i) both.

Lemma conj_term_spec : forall w x y i, (1 <= w)%nat -> 0 <= x < modulus w -> 0 <= y < modulus w ->
  (i < w)%nat -> conj_term w x y i = 2 ^ Z.of_nat i * (bit x i * bit y i).
Proof.
  intros w x y i Hw Hx Hy Hi. unfold conj_term.
  rewrite !lowered_bit_spec by assumption.
  assert (Hlt : 2 ^ Z.of_nat i < modulus w) by (unfold modulus; apply Z.pow_lt_mono_r; lia).
  pose proof (pow2_pos i) as P.
  assert (Hb : bit x i * bit y i = 0 \/ bit x i * bit y i = 1).
  { destruct (bit_cases x i) as [E1|E1]; destruct (bit_cases y i) as [E2|E2];
      rewrite E1, E2; auto. }
  assert (Eb : mul_w w false (bit x i) (bit y i) = bit x i * bit y i).
  { unfold mul_w. apply wrap_small; [exact Hw|]. unfold in_range.
    change (min_int w false) with 0. change (max_int w false) with (modulus w - 1). lia. }
  rewrite Eb. destruct (Nat.eqb_spec i 0) as [->|N]; cbv beta iota zeta.
  - change (2 ^ Z.of_nat 0) with 1. ring.
  - unfold mul_w. apply wrap_small; [exact Hw|]. unfold in_range.
    change (min_int w false) with 0. change (max_int w false) with (modulus w - 1).
    destruct Hb as [E|E]; rewrite E; lia.
Qed.

Lemma total_seq : forall x y n,
  total (map (fun i => 2 ^ Z.of_nat i * (bit x i * bit y i)) (seq 0 n)) =
  weigh (fun i => bit x i * bit y i) n.
Proof.
  intros x y n. induction n as [|n IH]; [reflexivity|].
  rewrite seq_S, map_app, total_app, IH. cbn [map total weigh Nat.add]. ring.
Qed.

Theorem conjoined_lowered : forall w x y t, (1 <= w)%nat -> 0 <= x < modulus w ->
  0 <= y < modulus w -> leaves t = map (conj_term w x y) (seq 0 w) ->
  tree_value w false t = Z.land x y.
Proof.
  intros w x y t Hw Hx Hy E.
  assert (Ev : map (conj_term w x y) (seq 0 w) =
               map (fun i => 2 ^ Z.of_nat i * (bit x i * bit y i)) (seq 0 w)).
  { apply map_ext_in. intros i Hi. apply in_seq in Hi. apply conj_term_spec; auto. lia. }
  assert (Hr : Forall (in_range w false) (leaves t)).
  { rewrite E, Ev. apply Forall_forall. intros z Hz. apply in_map_iff in Hz as [i [<- Hi]].
    apply in_seq in Hi.
    assert (Hlt : 2 ^ Z.of_nat i < modulus w) by (unfold modulus; apply Z.pow_lt_mono_r; lia).
    pose proof (pow2_pos i) as P. unfold in_range.
    change (min_int w false) with 0. change (max_int w false) with (modulus w - 1).
    destruct (bit_cases x i) as [E1|E1]; destruct (bit_cases y i) as [E2|E2];
      rewrite E1, E2; lia. }
  rewrite (tree_value_total w false t Hw Hr), E, Ev, total_seq.
  rewrite <- (land_weigh w x y Hx Hy). apply wrap_small; [exact Hw|].
  destruct (land_range w x y Hx Hy) as [R _]. unfold in_range.
  change (min_int w false) with 0. change (max_int w false) with (modulus w - 1). lia.
Qed.

(* ------------------------------------------------------------------------ *)
(* `|` and `^` from `&` (combined), and `x ^ ~0`.                            *)

Theorem or_lowered : forall w x y, (1 <= w)%nat -> 0 <= x < modulus w -> 0 <= y < modulus w ->
  sub_w w false (add_w w false x y) (Z.land x y) = Z.lor x y.
Proof.
  intros w x y Hw Hx Hy.
  destruct (bitwise_range w Z.lor x y lor_mod_distr Hx Hy) as [R _].
  rewrite (lor_sum w x y Hx Hy) in *. unfold sub_w, add_w.
  rewrite <- (wrap_small w false (x + y - Z.land x y) Hw)
    by (unfold in_range; change (min_int w false) with 0;
        change (max_int w false) with (modulus w - 1); lia).
  apply wrap_eq_mod. rewrite Zminus_mod, wrap_mod, <- Zminus_mod. reflexivity.
Qed.

Theorem xor_lowered : forall w x y, (1 <= w)%nat -> 0 <= x < modulus w -> 0 <= y < modulus w ->
  sub_w w false (add_w w false x y) (mul_w w false 2 (Z.land x y)) = Z.lxor x y.
Proof.
  intros w x y Hw Hx Hy.
  destruct (bitwise_range w Z.lxor x y lxor_mod_distr Hx Hy) as [R _].
  rewrite (lxor_sum w x y Hx Hy) in *. unfold sub_w, add_w, mul_w.
  rewrite <- (wrap_small w false (x + y - 2 * Z.land x y) Hw)
    by (unfold in_range; change (min_int w false) with 0;
        change (max_int w false) with (modulus w - 1); lia).
  apply wrap_eq_mod. rewrite Zminus_mod, !wrap_mod, <- Zminus_mod. reflexivity.
Qed.

(* `x ^ m` where m is every bit: the greatest value less x. *)
Theorem xor_ones_lowered : forall w x, (1 <= w)%nat -> 0 <= x < modulus w ->
  sub_w w false (max_int w false) x = Z.lxor x (max_int w false).
Proof.
  intros w x Hw Hx.
  assert (Hm : max_int w false = modulus w - 1) by reflexivity.
  assert (P : 0 < modulus w) by apply pow2_pos.
  assert (Ho : max_int w false = Z.ones (Z.of_nat w)).
  { rewrite Z.ones_equiv, Hm. unfold modulus. lia. }
  assert (Ha : Z.land x (max_int w false) = x).
  { rewrite Ho, Z.land_ones by lia. apply Z.mod_small. exact Hx. }
  rewrite (lxor_sum w x (max_int w false) Hx) by (rewrite Hm; lia).
  rewrite Ha. unfold sub_w. rewrite wrap_small; [lia|exact Hw|].
  unfold in_range. change (min_int w false) with 0. rewrite Hm. lia.
Qed.

(* ------------------------------------------------------------------------ *)
(* Shifts (shifted, and the obligations of definedness.cpp).                 *)

(* `x << k` is congruent to x * 2^k modulo 2^w, which is C++'s value. *)
Theorem shl_lowered : forall w s x k, 0 <= k ->
  mul_w w s x (wrap w s (2 ^ k)) = wrap w s (Z.shiftl x k).
Proof.
  intros w s x k Hk. unfold mul_w. rewrite Z.shiftl_mul_pow2 by lia. apply wrap_eq_mod.
  assert (0 < modulus w) by apply pow2_pos.
  rewrite Z.mul_mod, wrap_mod, <- Z.mul_mod by lia. reflexivity.
Qed.

(* The overflow obligation, `x <= max >> k`, says exactly that x * 2^k does
   not pass the type's greatest value. *)
Lemma shift_overflow_bound : forall w s x k, 0 <= x -> 0 <= k ->
  x <= Z.shiftr (max_int w s) k <-> x * 2 ^ k <= max_int w s.
Proof.
  intros w s x k Hx Hk. rewrite Z.shiftr_div_pow2 by lia.
  assert (P : 0 < 2 ^ k) by (apply Z.pow_pos_nonneg; lia).
  pose proof (Z.mul_div_le (max_int w s) (2 ^ k) P) as Hd.
  split; intros H.
  - nia.
  - apply Z.div_le_lower_bound; [exact P|]. lia.
Qed.

(* Where it holds, the product is the shift exactly, without wrapping. *)
Theorem shl_exact : forall w s x k, (1 <= w)%nat -> 0 <= k -> 0 <= x ->
  x <= Z.shiftr (max_int w s) k -> mul_w w s x (wrap w s (2 ^ k)) = Z.shiftl x k.
Proof.
  intros w s x k Hw Hk Hx Hb. rewrite shl_lowered by exact Hk.
  apply (shift_overflow_bound w s x k Hx Hk) in Hb.
  rewrite Z.shiftl_mul_pow2 by exact Hk. apply wrap_small; [exact Hw|].
  pose proof (range_has_zero w s Hw) as H0. unfold in_range in *.
  assert (0 < 2 ^ k) by (apply Z.pow_pos_nonneg; lia). nia.
Qed.

Lemma quot_pow : forall w s x d, (1 <= w)%nat -> 0 <= x -> in_range w s x -> 0 < d ->
  quot_w w s x d = x / d.
Proof.
  intros w s x d Hw Hx Hr Hd.
  unfold quot_w. destruct (Z.eqb_spec d 0); [lia|].
  rewrite Z.quot_div_nonneg by lia. apply wrap_small; [exact Hw|].
  pose proof (range_has_zero w s Hw) as H0. unfold in_range in *.
  pose proof (Z.div_pos x d Hx Hd).
  assert (x / d <= x) by (apply Z.div_le_upper_bound; nia). lia.
Qed.

(* `x >> k` of a value the NegativeShift obligation keeps nonnegative (an
   unsigned value always is), at a count below the width: the truncating
   quotient by the literal wrap(2^k) is the floor quotient by 2^k. At a
   signed type and k = w - 1 that literal is -2^(w-1), and both are 0. *)
Theorem shr_lowered : forall w s x k, (1 <= w)%nat -> (k < w)%nat -> 0 <= x -> in_range w s x ->
  quot_w w s x (wrap w s (2 ^ Z.of_nat k)) = Z.shiftr x (Z.of_nat k).
Proof.
  intros w s x k Hw Hk Hx Hr.
  rewrite Z.shiftr_div_pow2 by lia.
  pose proof (pow2_pos k) as Pk.
  pose proof (pow_split w Hw) as Hs.
  assert (Hlt : 2 ^ Z.of_nat k < 2 ^ Z.of_nat w) by (apply Z.pow_lt_mono_r; lia).
  pose proof (range_has_zero w s Hw) as H0. unfold in_range in H0.
  destruct (Z_le_gt_dec (2 ^ Z.of_nat k) (max_int w s)) as [Hle|Hgt].
  - assert (Hin : in_range w s (2 ^ Z.of_nat k)) by (unfold in_range; lia).
    rewrite (wrap_small w s _ Hw Hin). apply quot_pow; assumption.
  - destruct s.
    + assert (Hmax : max_int w true = 2 ^ (Z.of_nat w - 1) - 1) by reflexivity.
      rewrite Hmax in Hgt.
      assert (Hk1 : Z.of_nat k = Z.of_nat w - 1).
      { destruct (Z.eq_dec (Z.of_nat k) (Z.of_nat w - 1)) as [E|N]; [exact E|exfalso].
        assert (2 ^ Z.of_nat k < 2 ^ (Z.of_nat w - 1)) by (apply Z.pow_lt_mono_r; lia). lia. }
      rewrite Hk1 in *.
      set (h := 2 ^ (Z.of_nat w - 1)) in *.
      assert (Ew : wrap w true h = - h).
      { unfold wrap. replace (modulus w) with (2 * h) by (unfold modulus; lia).
        rewrite Hmax. cbv zeta. rewrite Z.mod_small by lia.
        destruct (Z.ltb_spec (h - 1) h); [|lia]. cbn [andb]. lia. }
      rewrite Ew. unfold quot_w. destruct (Z.eqb_spec (- h) 0); [lia|].
      unfold in_range in Hr. rewrite Hmax in Hr.
      rewrite Z.quot_opp_r by lia. rewrite Z.quot_small by lia. rewrite Z.div_small by lia.
      apply wrap_small; [exact Hw|]. apply range_has_zero. exact Hw.
    + exfalso. change (max_int w false) with (2 ^ Z.of_nat w - 1) in Hgt. lia.
Qed.

(* ------------------------------------------------------------------------ *)
(* Signed operands, reinterpreted as w bits and back (Convert).              *)

Lemma unsigned_of_wrap : forall w z, 0 <= wrap w false z < modulus w.
Proof. intros w z. rewrite wrap_unsigned. apply Z.mod_pos_bound. apply pow2_pos. Qed.

(* A signed value of w bits is one whose bits from w - 1 up are all equal. *)
Lemma signed_range_div : forall w z, (1 <= w)%nat ->
  in_range w true z <-> Z.shiftr z (Z.of_nat w - 1) = 0 \/ Z.shiftr z (Z.of_nat w - 1) = -1.
Proof.
  intros w z Hw.
  assert (Hmin : min_int w true = - 2 ^ (Z.of_nat w - 1)) by reflexivity.
  assert (Hmax : max_int w true = 2 ^ (Z.of_nat w - 1) - 1) by reflexivity.
  unfold in_range. rewrite Hmin, Hmax, Z.shiftr_div_pow2 by lia.
  assert (Hd : 0 < 2 ^ (Z.of_nat w - 1)) by (apply Z.pow_pos_nonneg; lia).
  set (d := 2 ^ (Z.of_nat w - 1)) in *.
  pose proof (Z.mul_div_le z d Hd) as H1. pose proof (Z.mul_succ_div_gt z d Hd) as H2.
  split.
  - intros [Lo Hi].
    assert (-1 <= z / d) by (apply Z.div_le_lower_bound; lia).
    assert (z / d < 1) by (apply Z.div_lt_upper_bound; lia).
    lia.
  - intros [E|E]; rewrite E in H1, H2; lia.
Qed.

Lemma signed_range_bitwise : forall (f : Z -> Z -> Z) w x y,
  (forall a b n, Z.shiftr (f a b) n = f (Z.shiftr a n) (Z.shiftr b n)) ->
  (forall a b, (a = 0 \/ a = -1) -> (b = 0 \/ b = -1) -> f a b = 0 \/ f a b = -1) ->
  (1 <= w)%nat -> in_range w true x -> in_range w true y -> in_range w true (f x y).
Proof.
  intros f w x y Hs Hc Hw Hx Hy.
  apply (signed_range_div w x Hw) in Hx. apply (signed_range_div w y Hw) in Hy.
  apply (signed_range_div w (f x y) Hw). rewrite Hs. apply Hc; assumption.
Qed.

Lemma sign_land : forall a b, (a = 0 \/ a = -1) -> (b = 0 \/ b = -1) ->
  Z.land a b = 0 \/ Z.land a b = -1.
Proof. intros a b [-> | ->] [-> | ->]; simpl; auto. Qed.

Lemma sign_lor : forall a b, (a = 0 \/ a = -1) -> (b = 0 \/ b = -1) ->
  Z.lor a b = 0 \/ Z.lor a b = -1.
Proof. intros a b [-> | ->] [-> | ->]; simpl; auto. Qed.

Lemma sign_lxor : forall a b, (a = 0 \/ a = -1) -> (b = 0 \/ b = -1) ->
  Z.lxor a b = 0 \/ Z.lxor a b = -1.
Proof. intros a b [-> | ->] [-> | ->]; simpl; auto. Qed.

(* For signed x and y, the operation on their w-bit reinterpretations, read
   back as the signed type, is the operation on x and y. *)
Theorem signed_and : forall w x y, (1 <= w)%nat -> in_range w true x -> in_range w true y ->
  wrap w true (Z.land (wrap w false x) (wrap w false y)) = Z.land x y.
Proof.
  intros w x y Hw Hx Hy.
  assert (R : in_range w true (Z.land x y))
    by (apply signed_range_bitwise; auto using Z.shiftr_land, sign_land).
  rewrite <- (wrap_small w true (Z.land x y) Hw R).
  apply wrap_eq_mod. rewrite !wrap_unsigned. unfold modulus. pose proof (pow2_pos w).
  rewrite <- land_mod_distr by lia. apply Z.mod_mod. lia.
Qed.

Theorem signed_or : forall w x y, (1 <= w)%nat -> in_range w true x -> in_range w true y ->
  wrap w true (Z.lor (wrap w false x) (wrap w false y)) = Z.lor x y.
Proof.
  intros w x y Hw Hx Hy.
  assert (R : in_range w true (Z.lor x y))
    by (apply signed_range_bitwise; auto using Z.shiftr_lor, sign_lor).
  rewrite <- (wrap_small w true (Z.lor x y) Hw R).
  apply wrap_eq_mod. rewrite !wrap_unsigned. unfold modulus. pose proof (pow2_pos w).
  rewrite <- lor_mod_distr by lia. apply Z.mod_mod. lia.
Qed.

Theorem signed_xor : forall w x y, (1 <= w)%nat -> in_range w true x -> in_range w true y ->
  wrap w true (Z.lxor (wrap w false x) (wrap w false y)) = Z.lxor x y.
Proof.
  intros w x y Hw Hx Hy.
  assert (R : in_range w true (Z.lxor x y))
    by (apply signed_range_bitwise; auto using Z.shiftr_lxor, sign_lxor).
  rewrite <- (wrap_small w true (Z.lxor x y) Hw R).
  apply wrap_eq_mod. rewrite !wrap_unsigned. unfold modulus. pose proof (pow2_pos w).
  rewrite <- lxor_mod_distr by lia. apply Z.mod_mod. lia.
Qed.

(* The whole of `x & y` at a signed type, put together. *)
Corollary signed_conjoined : forall w x y t, (1 <= w)%nat -> in_range w true x ->
  in_range w true y -> leaves t = map (conj_term w (wrap w false x) (wrap w false y)) (seq 0 w) ->
  wrap w true (tree_value w false t) = Z.land x y.
Proof.
  intros w x y t Hw Hx Hy E.
  rewrite (conjoined_lowered w _ _ t Hw (unsigned_of_wrap w x) (unsigned_of_wrap w y) E).
  apply signed_and; assumption.
Qed.

(* ------------------------------------------------------------------------ *)
(* An unknown shift count (select_count, by_count).                          *)

Definition lt_z (a b : Z) : Z := if a <? b then 1 else 0.
Definition select_z (c t f : Z) : Z := if c =? 1 then t else f.

Lemma select_prims_agree : forall (Abs : Type) w s a b c,
  prim_eval Abs OLt w s [VZ a; VZ b] = VZ (lt_z a b) /\
  prim_eval Abs OSelect w s [VZ c; VZ a; VZ b] = VZ (select_z c a b).
Proof.
  intros. split; [reflexivity|]. unfold select_z. simpl. destruct (c =? 1); reflexivity.
Qed.

Lemma select_lt : forall c m t f, select_z (lt_z c m) t f = if c <? m then t else f.
Proof. intros. unfold select_z, lt_z. destruct (c <? m); reflexivity. Qed.

(* The arm among arm first .. arm last the count c selects: the halves split
   at middle, the lower taken when c < middle, each a Select on a Less. fuel
   bounds the recursion only: at least last - first, it never runs out. *)
Fixpoint select_count (fuel : nat) (c : Z) (arm : nat -> Z) (first last : nat) : Z :=
  match fuel with
  | O => arm first
  | S fuel' =>
      if Nat.eqb first last then arm first
      else
        let middle := (first + (last - first + 1) / 2)%nat in
        select_z (lt_z c (Z.of_nat middle))
          (select_count fuel' c arm first (middle - 1))
          (select_count fuel' c arm middle last)
  end.

(* The position a count selects: first below the range, last above it. *)
Definition clamp (c : Z) (first last : nat) : nat :=
  if c <? Z.of_nat first then first else if Z.of_nat last <? c then last else Z.to_nat c.

Lemma clamp_point : forall c n, clamp c n n = n.
Proof.
  intros c n. unfold clamp.
  destruct (Z.ltb_spec c (Z.of_nat n)); [reflexivity|].
  destruct (Z.ltb_spec (Z.of_nat n) c); [reflexivity|].
  replace c with (Z.of_nat n) by lia. apply Nat2Z.id.
Qed.

Theorem select_count_clamp : forall fuel c arm first last, (first <= last)%nat ->
  (last - first <= fuel)%nat -> select_count fuel c arm first last = arm (clamp c first last).
Proof.
  induction fuel as [|fuel IH]; intros c arm first last Hfl Hf; cbn [select_count].
  - replace last with first by lia. rewrite clamp_point. reflexivity.
  - destruct (Nat.eqb_spec first last) as [<-|N]; cbv beta iota zeta.
    + rewrite clamp_point. reflexivity.
    + pose proof (Nat.div_mod (last - first + 1) 2 ltac:(lia)) as Hd.
      pose proof (Nat.mod_upper_bound (last - first + 1) 2 ltac:(lia)) as Hu.
      set (q := ((last - first + 1) / 2)%nat) in *.
      set (r := ((last - first + 1) mod 2)%nat) in *.
      rewrite select_lt. destruct (Z.ltb_spec c (Z.of_nat (first + q))) as [L|L].
      * rewrite IH by lia. f_equal. unfold clamp.
        destruct (Z.ltb_spec c (Z.of_nat first)); [reflexivity|].
        destruct (Z.ltb_spec (Z.of_nat (first + q - 1)) c); [lia|].
        destruct (Z.ltb_spec (Z.of_nat last) c); [lia|]. reflexivity.
      * rewrite IH by lia. f_equal. unfold clamp.
        destruct (Z.ltb_spec c (Z.of_nat (first + q))); [lia|].
        destruct (Z.ltb_spec c (Z.of_nat first)); [lia|].
        destruct (Z.ltb_spec (Z.of_nat last) c); reflexivity.
Qed.

(* by_count on a count that is not a constant: the selection over 0 .. reach,
   reach the width less one or, below it, the greatest count the count's type
   holds. A constant count takes its arm directly, which the theorems at a
   fixed count above state. *)
Definition reach (w cw : nat) (cs : bool) : nat :=
  Z.to_nat (Z.min (Z.of_nat w - 1) (Z.max 0 (max_int cw cs))).

Definition by_count (w cw : nat) (cs : bool) (c : Z) (arm : nat -> Z) : Z :=
  select_count (reach w cw cs) c arm 0 (reach w cw cs).

(* Every count of its type below the width selects its own arm. *)
Theorem by_count_sound : forall w cw cs c arm, (1 <= w)%nat -> in_range cw cs c ->
  0 <= c < Z.of_nat w -> by_count w cw cs c arm = arm (Z.to_nat c).
Proof.
  intros w cw cs c arm Hw Hc Hk. unfold by_count.
  rewrite select_count_clamp by lia. f_equal.
  assert (Hr : Z.of_nat (reach w cw cs) = Z.min (Z.of_nat w - 1) (Z.max 0 (max_int cw cs)))
    by (unfold reach; apply Z2Nat.id; lia).
  unfold clamp. unfold in_range in Hc. rewrite Hr.
  destruct (Z.ltb_spec c (Z.of_nat 0)); [lia|].
  destruct (Z.ltb_spec (Z.min (Z.of_nat w - 1) (Z.max 0 (max_int cw cs))) c); [lia|].
  reflexivity.
Qed.

(* The arms shifted selects among: the literal wrap(2^p). *)
Definition scale (w : nat) (s : bool) (p : nat) : Z := wrap w s (2 ^ Z.of_nat p).

(* The arms of the overflow obligation at an unknown count: max >> p. *)
Definition greatest_shifted (w : nat) (s : bool) (p : nat) : Z :=
  Z.shiftr (max_int w s) (Z.of_nat p).

(* A shift by an unknown count c of a count type, wherever the ShiftCount
   obligation 0 <= c < w holds. *)
Theorem shl_by_count : forall w s cw cs x c, (1 <= w)%nat -> in_range cw cs c ->
  0 <= c < Z.of_nat w ->
  mul_w w s x (by_count w cw cs c (scale w s)) = wrap w s (Z.shiftl x c).
Proof.
  intros w s cw cs x c Hw Hc Hk. rewrite by_count_sound by assumption. unfold scale.
  rewrite Z2Nat.id by lia. apply shl_lowered. lia.
Qed.

Theorem shl_by_count_exact : forall w s cw cs x c, (1 <= w)%nat -> in_range cw cs c ->
  0 <= c < Z.of_nat w -> 0 <= x -> x <= by_count w cw cs c (greatest_shifted w s) ->
  mul_w w s x (by_count w cw cs c (scale w s)) = Z.shiftl x c.
Proof.
  intros w s cw cs x c Hw Hc Hk Hx Hb.
  rewrite by_count_sound in Hb by assumption. rewrite by_count_sound by assumption.
  unfold greatest_shifted, scale in *. rewrite Z2Nat.id in Hb by lia. rewrite Z2Nat.id by lia.
  apply shl_exact; [exact Hw|lia|exact Hx|exact Hb].
Qed.

Theorem shr_by_count : forall w s cw cs x c, (1 <= w)%nat -> in_range cw cs c ->
  0 <= c < Z.of_nat w -> 0 <= x -> in_range w s x ->
  quot_w w s x (by_count w cw cs c (scale w s)) = Z.shiftr x c.
Proof.
  intros w s cw cs x c Hw Hc Hk Hx Hr. rewrite by_count_sound by assumption. unfold scale.
  assert (Hn : (Z.to_nat c < w)%nat) by (apply Nat2Z.inj_lt; rewrite Z2Nat.id; lia).
  rewrite (shr_lowered w s x (Z.to_nat c) Hw Hn Hx Hr). rewrite Z2Nat.id by lia. reflexivity.
Qed.

(* The total rotation selector in computed_library.cpp takes a signed
   distance. Unlike a shift it has no range premise on that distance. *)
Theorem rotation_selector : forall w c arm, (1 <= w)%nat ->
  (Z.of_nat w | modulus w) ->
  by_count w w false (rem_z (wrap w false c) (Z.of_nat w)) arm =
  arm (Z.to_nat (c mod Z.of_nat w)).
Proof.
  intros w c arm Hw [q Hq].
  pose proof (unsigned_of_wrap w c) as Hx.
  pose proof (Z.mod_pos_bound c (Z.of_nat w) ltac:(lia)) as Hr.
  assert (Hq' : 0 < q) by nia.
  unfold rem_z. destruct (Z.eqb_spec (Z.of_nat w) 0); [lia|].
  rewrite Z.rem_mod_nonneg by lia.
  assert (He : c mod Z.of_nat w = wrap w false c mod Z.of_nat w).
  { rewrite wrap_unsigned.
    pose proof (Z.div_mod c (modulus w) ltac:(lia)) as Hd.
    replace c with (c mod modulus w + (c / modulus w * q) * Z.of_nat w) at 1 by nia.
    apply Z.mod_add. lia. }
  rewrite <- He. apply by_count_sound; [lia| |lia].
  unfold in_range. change (min_int w false) with 0.
  change (max_int w false) with (modulus w - 1). nia.
Qed.

(* A nonzero left distance d (w-d for a right rotation) moves the high
   part back into the low d bits. *)
Theorem rotation_arm : forall w d x, (0 < d < w)%nat -> 0 <= x < modulus w ->
  add_w w false (mul_w w false x (modulus d)) (quot_w w false x (modulus (w-d))) =
  (x mod modulus (w-d)) * modulus d + x / modulus (w-d).
Proof.
  intros w d x Hd Hx.
  assert (Hmul : modulus w = modulus (w-d) * modulus d).
  { unfold modulus. rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  pose proof (pow2_pos d) as P. pose proof (pow2_pos (w-d)) as Q.
  change (0 < modulus d) in P. change (0 < modulus (w-d)) in Q.
  pose proof (Z.mod_pos_bound x (modulus (w-d)) Q) as R.
  pose proof (Z.div_mod x (modulus (w-d)) ltac:(lia)) as Hx'.
  assert (D : 0 <= x / modulus (w-d) < modulus d).
  { split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; nia]. }
  unfold add_w, mul_w, quot_w. destruct (Z.eqb_spec (modulus (w-d)) 0); [lia|].
  rewrite Z.quot_div_nonneg by lia. rewrite wrap_unsigned, Z.add_mod, !wrap_mod, <- Z.add_mod by nia.
  replace (x * modulus d + x / modulus (w-d)) with
    (x mod modulus (w-d) * modulus d + x / modulus (w-d) + x / modulus (w-d) * modulus w) by
    (rewrite Hmul; rewrite (Z.mul_comm (x / modulus (w-d)) (modulus (w-d) * modulus d)); nia).
  rewrite Z.mod_add by nia. apply Z.mod_small. nia.
Qed.

(* Fold the descending powers of two. At exponent zero the answer is
   one, including when x is zero. *)
Fixpoint ceiling_power (n : nat) (x : Z) : Z :=
  match n with
  | O => 1
  | S k => if x <=? modulus k then ceiling_power k x else modulus (S k)
  end.

Theorem ceiling_power_least : forall n x, x <= modulus n ->
  (exists i, (i <= n)%nat /\ ceiling_power n x = modulus i) /\
  x <= ceiling_power n x /\
  forall j, x <= modulus j -> ceiling_power n x <= modulus j.
Proof.
  assert (Mono : forall a b, (a <= b)%nat -> modulus a <= modulus b).
  { intros. unfold modulus. apply Z.pow_le_mono_r; lia. }
  intros n x. induction n as [|n IH]; intros H.
  - split; [exists O; auto|]. split; [exact H|]. intros. apply (Mono O). lia.
  - cbn [ceiling_power]. destruct (Z.leb_spec x (modulus n)).
    + destruct (IH ltac:(lia)) as [[i [Hi E]] R]. split; [exists i; split; [lia|exact E]|exact R].
    + split; [exists (S n); auto|]. split; [exact H|]. intros j Hj.
      apply Mono. destruct (Nat.le_gt_cases j n); [pose proof (Mono j n ltac:(lia)); lia|lia].
Qed.

(* Read the first n bytes starting from the low end and place the
   earliest byte at the high end of the resulting n-byte word. *)
Fixpoint reversed_prefix (x : Z) (n : nat) : Z :=
  match n with
  | O => 0
  | S k => reversed_prefix x k * 256 + (x / modulus (8*k)) mod 256
  end.

Fixpoint byte_terms (w : nat) (x : Z) (n : nat) : Z :=
  match n with
  | O => 0
  | S k => add_w w false (mul_w w false (byte_terms w x k) 256)
                     (rem_z (quot_w w false x (modulus (8*k))) 256)
  end.

Theorem byte_terms_exact : forall w x n, (1 <= w)%nat -> in_range w false x ->
  (8*n <= w)%nat ->
  byte_terms w x n = reversed_prefix x n /\ 0 <= reversed_prefix x n < modulus (8*n).
Proof.
  intros w x n Hw Hx. induction n as [|k IH]; intros Hn.
  - change (0 = 0 /\ 0 <= 0 < 1). lia.
  - destruct (IH ltac:(lia)) as [E R].
    assert (P : 0 < modulus (8*k)) by apply pow2_pos.
    assert (Q : 0 <= x) by (destruct Hx; assumption).
    assert (A : modulus (8*S k) = modulus (8*k) * 256).
    { replace (8*S k)%nat with (8*k+8)%nat by lia.
      unfold modulus. rewrite Nat2Z.inj_add, Z.pow_add_r by lia. reflexivity. }
    assert (B : modulus (8*S k) <= modulus w) by (apply Z.pow_le_mono_r; lia).
    pose proof (Z.mod_pos_bound (x / modulus (8*k)) 256 ltac:(lia)) as D.
    cbn [byte_terms reversed_prefix]. rewrite E, quot_pow by assumption.
    unfold rem_z. rewrite Z.rem_mod_nonneg by (try apply Z.div_pos; lia).
    unfold add_w, mul_w. rewrite !wrap_unsigned.
    rewrite (Z.mod_small (reversed_prefix x k * 256)) by lia.
    split; [apply Z.mod_small|]; lia.
Qed.

(* Both operands have already been evaluated. These equalities concern
   only their values and discharge no definedness condition. *)
Theorem xor_cancelled : forall a b,
  Z.lxor a a = 0 /\ Z.lxor (Z.lxor a b) a = b /\ Z.lxor (Z.lxor a b) b = a /\
  Z.lxor a (Z.lxor a b) = b /\ Z.lxor b (Z.lxor a b) = a.
Proof.
  intros a b. repeat split; apply Z.bits_inj'; intros i Hi;
    rewrite ?Z.bits_0, !Z.lxor_spec; destruct (Z.testbit a i), (Z.testbit b i); reflexivity.
Qed.

(* The high endpoint of a run is either x itself or x reduced modulo
   a multiple of the low endpoint's divisor. *)
Lemma reduced_endpoint : forall x u d, 0 < d -> 0 < u -> (d | u) ->
  (x mod u) mod d = x mod d.
Proof.
  intros x u d Hd Hu [q Eq].
  pose proof (Z.div_mod x u ltac:(lia)).
  replace x with (x mod u + (q * (x / u)) * d) at 2 by nia.
  symmetry. apply Z.mod_add. lia.
Qed.

Theorem separate_runs : forall w n x top y, (n <= w)%nat ->
  top mod modulus n = x mod modulus n ->
  let hi := sub_w w false top (x mod modulus n) in
  let lo := y mod modulus n in
  Z.lor lo hi = add_w w false lo hi /\ Z.lor hi lo = add_w w false hi lo.
Proof.
  intros w n x top y Hn E hi lo.
  assert (P : 0 < modulus n) by apply pow2_pos.
  assert (Q : 0 < modulus w) by apply pow2_pos.
  assert (D : (modulus n | modulus w)).
  { exists (modulus (w-n)). unfold modulus. rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  assert (L : 0 <= lo < modulus w).
  { pose proof (Z.mod_pos_bound y _ P).
    assert (modulus n <= modulus w) by (apply Z.pow_le_mono_r; lia). unfold lo. lia. }
  pose proof (unsigned_of_wrap w (top - x mod modulus n)) as H.
  change (0 <= hi < modulus w) in H.
  assert (R : hi mod modulus n = 0).
  { unfold hi, sub_w. rewrite wrap_unsigned, reduced_endpoint by assumption.
    rewrite Zminus_mod, E, Z.mod_mod, Z.sub_diag, Z.mod_0_l by lia. reflexivity. }
  assert (A : Z.land lo hi = 0).
  { apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
    destruct (Z.lt_ge_cases i (Z.of_nat n)).
    - rewrite <- (Z.mod_pow2_bits_low hi (Z.of_nat n) i) by lia.
      unfold modulus in R. rewrite R, Z.bits_0, andb_false_r. reflexivity.
    - unfold lo, modulus. rewrite Z.mod_pow2_bits_high by lia. reflexivity. }
  pose proof (bitwise_range w Z.lor lo hi lor_mod_distr L H) as [_ B].
  rewrite (Z.lor_comm hi lo). rewrite (lor_sum w lo hi L H), A, Z.sub_0_r in B |- *.
  unfold add_w. rewrite !wrap_unsigned, (Z.add_comm hi lo), B. auto.
Qed.
