(* Values, bounds and proof steps for kernel/src/floating.cpp. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import FloatRound.
From CppL Require FloatOps FloatEncode FloatCell FloatKernel Semantics.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelLogic NativeKernelTypes.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope Z_scope.
Unset Lia Cache.

Abbreviation here name := ltac:(function_number "kernel/src/floating.cpp" name 0%nat) (only parsing).

Abbreviation C_Format := ltac:(kernel_symbol "floating::Format") (only parsing).
Abbreviation C_Cell := ltac:(kernel_symbol "floating::Cell") (only parsing).
Abbreviation C_Rounded := ltac:(kernel_symbol "floating::Rounded") (only parsing).
Abbreviation C_Evaluator := ltac:(kernel_symbol "floating::Evaluator") (only parsing).
Abbreviation E_KClass := ltac:(kernel_symbol "floating::KClass") (only parsing).
Abbreviation F_prec := ltac:(kernel_symbol "prec") (only parsing).
Abbreviation F_emin := ltac:(kernel_symbol "emin") (only parsing).
Abbreviation F_gmax := ltac:(kernel_symbol "gmax") (only parsing).
Abbreviation F_n := ltac:(kernel_symbol "n") (only parsing).
Abbreviation F_e := ltac:(kernel_symbol "e") (only parsing).
Abbreviation F_s := ltac:(kernel_symbol "s") (only parsing).
Abbreviation F_m := ltac:(kernel_symbol "m") (only parsing).
Abbreviation F_g := ltac:(kernel_symbol "g") (only parsing).
Abbreviation F_f_ := ltac:(kernel_symbol "f_") (only parsing).
Abbreviation F_format_ := ltac:(kernel_symbol "format_") (only parsing).
Abbreviation F_failed_ := ltac:(kernel_symbol "failed_") (only parsing).

(* The format of float(F) in the model. *)
Abbreviation model F := (Semantics.fformat F).

Definition V_fmt (F : fmt) : value := VEnum E_FloatFormat (Z.of_nat (fmt_number F)).
Definition V_format (F : fmt) : value :=
  match F with
  | Binary32 => VObj C_Format [(F_prec, VInt (KI 64) 24); (F_emin, VInt (KI 64) (-149)); (F_gmax, VInt (KI 64) 253)]
  | Binary64 => VObj C_Format [(F_prec, VInt (KI 64) 53); (F_emin, VInt (KI 64) (-1074)); (F_gmax, VInt (KI 64) 2045)]
  end.
(* An evaluation that has not failed. *)
Definition V_evaluator (F : fmt) : value :=
  VObj C_Evaluator [(F_f_, V_fmt F); (F_format_, V_format F); (F_failed_, VBool false)].
Definition V_cell (c : Z * Z * bool) : value :=
  VObj C_Cell [(F_n, VInt (KU 128) (fst (fst c))); (F_e, VInt (KI 64) (snd (fst c))); (F_s, VBool (snd c))].
Definition V_rounded (r : option (Z * Z)) : value :=
  VOpt (RClass C_Rounded)
    (option_map (fun r => VObj C_Rounded [(F_m, VInt (KU 128) (fst r)); (F_g, VInt (KI 64) (snd r))]) r).
Definition V_result (z : Z) : value := VOpt (RInt (KU 64)) (Some (VInt (KU 64) z)).
Definition class_number (k : FloatKernel.kclass) : Z :=
  match k with FloatKernel.CNaN => 0 | FloatKernel.CInf => 1 | FloatKernel.CZero => 2 | FloatKernel.CFin => 3 end.

(* A cell round_cell takes: the premises of FloatKernel.v's finish_correct, in 128 bits. *)
Definition fine (f : FloatRound.format) (c : Z * Z * bool) : Prop :=
  (0 <= fst (fst c) < 2 ^ 128 /\ 0 <= snd (fst c) <= 2 ^ 16 /\
   (snd (fst c) = 0 \/ 2 ^ prec f <= fst (fst c)))%Z.

(* The bit operations of the source as the model's arithmetic. *)
Lemma log2_high : forall n, (2 ^ 64 <= n)%Z -> Z.log2 n = (64 + (Z.log2 (n / 2 ^ 64) + 1) - 1)%Z.
Proof.
  intros n H. rewrite <- Z.shiftr_div_pow2 by lia. rewrite Z.log2_shiftr by lia.
  assert (64 <= Z.log2 n)%Z by (apply Z.log2_le_pow2; lia). lia.
Qed.

Lemma land_one : forall z, Z.land z 1 = (z mod 2)%Z.
Proof. intros z. change 1%Z with (Z.ones 1) at 1. rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma rne_j_bits : forall J ex, FloatCell.rne_j J ex =
  (if Z.land J 1 =? 0 then J / 2 else if ex then (if Z.land (J / 2) 1 =? 0 then J / 2 else J / 2 + 1) else J / 2 + 1)%Z.
Proof. intros J ex. unfold FloatCell.rne_j. rewrite !land_one, !Zeven_mod. reflexivity. Qed.

Lemma low_mask : forall n k, (0 <= k)%Z -> Z.land n (2 ^ k - 1) = (n mod 2 ^ k)%Z.
Proof.
  intros n k H. replace (2 ^ k - 1)%Z with (Z.ones k) by (rewrite Z.ones_equiv; lia). apply Z.land_ones. exact H.
Qed.

(* The rounding step stays within 128 bits: its shift is below 128. *)
Lemma round_window : forall f n e, (0 <= n < 2 ^ 128)%Z -> (0 <= e)%Z -> (e = 0 \/ 2 ^ prec f <= n)%Z ->
  (0 <= Z.max 0 (FloatCell.log2_cell n e - prec f + 1) - e < 128 /\
   n / 2 ^ (Z.max 0 (FloatCell.log2_cell n e - prec f + 1) - e) < 2 ^ (prec f + 1))%Z.
Proof.
  intros f n e Hn He Hf. pose proof (prec_ge_2 f) as Hp. unfold FloatCell.log2_cell.
  destruct (Z.eqb_spec e 0) as [->|E0].
  - rewrite Z.sub_0_r. set (h := (n / 2)%Z).
    assert (Hh : (0 <= h < 2 ^ 127)%Z) by
      (unfold h; split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; [lia | change (2 * 2 ^ 127)%Z with (2 ^ 128)%Z; lia]]).
    assert (Ln : (2 * h <= n <= 2 * h + 1)%Z) by
      (unfold h; pose proof (Z.div_mod n 2 ltac:(lia)); pose proof (Z.mod_pos_bound n 2 ltac:(lia)); lia).
    clearbody h. destruct (Z.eq_dec h 0) as [H0|H0].
    + subst h. cbn [Z.log2]. replace (Z.max 0 (0 - prec f + 1)) with 0%Z by lia.
      rewrite Z.pow_0_r, Z.div_1_r. split; [lia|]. pose proof (pow2_pos (prec f) ltac:(lia)).
      rewrite pow2_succ by lia. lia.
    + assert (Hl : (Z.log2 h < 127)%Z) by (apply Z.log2_lt_pow2; lia).
      pose proof (Z.log2_nonneg h). pose proof (Z.log2_spec h ltac:(lia)) as [S1 S2].
      split; [lia|].
      destruct (Z.leb_spec (Z.log2 h - prec f + 1) 0) as [Le|Gt].
      * rewrite Z.max_l by lia. rewrite Z.pow_0_r, Z.div_1_r.
        assert (h < 2 ^ prec f)%Z by (apply Z.log2_lt_pow2; lia).
        rewrite pow2_succ by lia. lia.
      * rewrite Z.max_r by lia. apply Z.div_lt_upper_bound; [apply pow2_pos; lia|].
        rewrite <- pow2_add by lia.
        replace (Z.log2 h - prec f + 1 + (prec f + 1))%Z with (Z.succ (Z.log2 h) + 1)%Z by lia.
        rewrite pow2_succ by lia. lia.
  - destruct Hf as [Hf|Hf]; [contradiction|].
    assert (Hn0 : (0 < n)%Z) by (pose proof (pow2_pos (prec f) ltac:(lia)); lia).
    assert (L1 : (prec f <= Z.log2 n)%Z) by (apply Z.log2_le_pow2; lia).
    assert (L2 : (Z.log2 n < 128)%Z) by (apply Z.log2_lt_pow2; lia).
    replace (Z.max 0 (Z.log2 n + e - 1 - prec f + 1) - e)%Z with (Z.log2 n - prec f)%Z by lia.
    split; [lia|].
    pose proof (Z.log2_spec n Hn0) as [_ S]. apply Z.div_lt_upper_bound; [apply pow2_pos; lia|].
    rewrite <- pow2_add by lia. replace (Z.log2 n - prec f + (prec f + 1))%Z with (Z.succ (Z.log2 n)) by lia. exact S.
Qed.

Lemma round_shape : forall f n e s m g, (0 <= n < 2 ^ 128)%Z -> (0 <= e)%Z -> (e = 0 \/ 2 ^ prec f <= n)%Z ->
  FloatCell.round_cell f n e s = Some (m, g) -> (0 <= g <= gmax f /\ 0 <= m <= 2 ^ prec f)%Z.
Proof.
  intros f n e s m g Hn He Hf R. pose proof (round_window f n e Hn He Hf) as [Hk HJ].
  pose proof (prec_ge_2 f). unfold FloatCell.round_cell in R. cbv zeta in R.
  set (G := Z.max 0 (FloatCell.log2_cell n e - prec f + 1)) in *.
  assert (HG : (0 <= G)%Z) by (unfold G; lia).
  set (J := (n / 2 ^ (G - e))%Z) in *.
  assert (J0 : (0 <= J)%Z) by (apply Z.div_pos; [lia | apply pow2_pos; lia]).
  rewrite pow2_succ in HJ by lia.
  assert (Jh : (J / 2 < 2 ^ prec f)%Z) by (apply Z.div_lt_upper_bound; lia).
  assert (Jl : (0 <= J / 2)%Z) by (apply Z.div_pos; lia).
  pose proof (FloatCell.rne_j_range J (negb s && (n mod 2 ^ (G - e) =? 0))) as Q.
  remember (FloatCell.rne_j J (negb s && (n mod 2 ^ (G - e) =? 0))) as Qr.
  pose proof (pow2_pos (prec f - 1) ltac:(lia)). pose proof (pow2_prec f).
  destruct (Z.eqb_spec Qr (2 ^ prec f)).
  - destruct (Z.ltb_spec (gmax f) (G + 1)); [discriminate|]. injection R as <- <-. lia.
  - destruct (Z.ltb_spec (gmax f) G); [discriminate|]. injection R as <- <-. lia.
Qed.

Lemma body_bound : forall f m g, (0 <= g <= gmax f)%Z -> (0 <= m <= 2 ^ prec f)%Z ->
  (0 <= g * FloatEncode.hp f + m < FloatEncode.span f)%Z.
Proof.
  intros f m g Hg Hm. pose proof (FloatEncode.hp_ge_2 f). rewrite (FloatEncode.pow2_prec_hp f) in Hm.
  unfold FloatEncode.span, FloatEncode.top. nia.
Qed.

(* The cells the operations build are fine. *)
Lemma norm_fine : forall f m k, (0 < m < 2 ^ 128)%Z -> (0 < k <= 2 ^ 16)%Z -> (prec f < 127)%Z ->
  fine f (fst (FloatKernel.norm f m k), snd (FloatKernel.norm f m k), false).
Proof.
  intros f m k Hm Hk Hp. pose proof (prec_ge_2 f). unfold fine, FloatKernel.norm. cbn [fst snd].
  destruct ((k =? 0) || (2 ^ prec f <=? m))%Z eqn:B; cbn [fst snd].
  - apply orb_true_iff in B as [B|B]; [apply Z.eqb_eq in B | apply Z.leb_le in B]; lia.
  - apply orb_false_iff in B as [B1 B2]. apply Z.eqb_neq in B1. apply Z.leb_gt in B2.
    assert (Hl : (Z.log2 m < prec f)%Z) by (apply Z.log2_lt_pow2; lia).
    pose proof (Z.log2_nonneg m). pose proof (Z.log2_spec m ltac:(lia)) as [S1 S2].
    set (t := Z.min k (prec f - Z.log2 m)).
    assert (Ht : (0 <= t <= prec f - Z.log2 m)%Z) by (unfold t; lia).
    pose proof (pow2_pos t ltac:(lia)).
    assert (W : (m * 2 ^ t < 2 ^ (prec f + 1))%Z).
    { pose proof (pow2_le t (prec f - Z.log2 m) ltac:(lia)).
      assert (E : (2 ^ (prec f + 1) = 2 ^ Z.succ (Z.log2 m) * 2 ^ (prec f - Z.log2 m))%Z)
        by (rewrite <- pow2_add by lia; f_equal; lia).
      pose proof (pow2_pos (prec f - Z.log2 m) ltac:(lia)). nia. }
    assert (W' : (2 ^ (prec f + 1) <= 2 ^ 128)%Z) by (apply pow2_le; lia).
    split; [split; nia|]. split; [unfold t; lia|].
    destruct (Z.min_spec k (prec f - Z.log2 m)) as [[_ M]|[_ M]]; fold t in M; rewrite M; [left; lia | right].
    assert (E : (2 ^ prec f = 2 ^ Z.log2 m * 2 ^ (prec f - Z.log2 m))%Z) by (rewrite <- pow2_add by lia; f_equal; lia).
    pose proof (pow2_pos (prec f - Z.log2 m) ltac:(lia)). nia.
Qed.

Lemma exact_cell_fine : forall f m k, (0 < m < 2 ^ 128)%Z -> (- 2 ^ 16 <= k <= 2 ^ 16)%Z -> (prec f < 127)%Z ->
  fine f (FloatKernel.exact_cell f m k).
Proof.
  intros f m k Hm Hk Hp. unfold FloatKernel.exact_cell.
  destruct (Z.ltb_spec k 0).
  - unfold fine. cbn [fst snd]. split; [|lia]. split; [apply Z.div_pos; [lia | apply pow2_pos; lia]|].
    apply Z.le_lt_trans with m; [|lia]. apply Z.div_le_upper_bound; [apply pow2_pos; lia|].
    pose proof (pow2_pos (- k) ltac:(lia)). nia.
  - destruct (Z.eqb_spec k 0) as [->|].
    + unfold fine, FloatKernel.norm. cbn [fst snd Z.eqb orb]. lia.
    + apply norm_fine; lia.
Qed.

Lemma sticky_cell_fine : forall f n k s, (0 <= n < 2 ^ 128)%Z -> (- 2 ^ 16 <= k <= 2 ^ 16)%Z ->
  (k < 0 \/ 2 ^ prec f <= n)%Z -> fine f (FloatKernel.sticky_cell n k s).
Proof.
  intros f n k s Hn Hk Hf. unfold FloatKernel.sticky_cell, fine.
  destruct (Z.ltb_spec k 0); cbn [fst snd]; [|lia].
  split; [|lia]. split; [apply Z.div_pos; [lia | apply pow2_pos; lia]|].
  apply Z.le_lt_trans with n; [|lia]. apply Z.div_le_upper_bound; [apply pow2_pos; lia|].
  pose proof (pow2_pos (- k) ltac:(lia)). nia.
Qed.

(* The quotient of the division holds prec + 1 bits at least. *)
Lemma quotient_wide : forall f mx my, (0 < mx < 2 ^ prec f)%Z -> (0 < my < 2 ^ prec f)%Z ->
  (2 ^ prec f <= mx * 2 ^ (prec f + 1 + Z.log2 my - Z.log2 mx) / my)%Z.
Proof.
  intros f mx my Hx Hy. pose proof (prec_ge_2 f) as Hp.
  pose proof (Z.log2_spec mx ltac:(lia)) as [Hmx1 _]. pose proof (Z.log2_spec my ltac:(lia)) as [_ Hmy1].
  assert (Hlx : (Z.log2 mx < prec f)%Z) by (apply Z.log2_lt_pow2; lia).
  pose proof (Z.log2_nonneg mx). pose proof (Z.log2_nonneg my).
  set (K := (prec f + 1 + Z.log2 my - Z.log2 mx)%Z).
  assert (HA : (2 ^ prec f * 2 ^ Z.succ (Z.log2 my) <= mx * 2 ^ K)%Z).
  { rewrite <- pow2_add by lia. replace (prec f + Z.succ (Z.log2 my))%Z with (Z.log2 mx + K)%Z by (unfold K; lia).
    rewrite pow2_add by (unfold K; lia). apply Z.mul_le_mono_nonneg_r; [apply Z.lt_le_incl, pow2_pos; unfold K; lia | lia]. }
  apply Z.div_le_lower_bound; [lia|]. pose proof (pow2_pos (prec f) ltac:(lia)).
  assert (HB : (2 ^ prec f * my <= 2 ^ prec f * 2 ^ Z.succ (Z.log2 my))%Z) by (apply Z.mul_le_mono_nonneg_l; lia).
  lia.
Qed.


Lemma log2_cell_bounds : forall n e, (0 <= n < 2 ^ 128)%Z -> (0 <= e <= 2 ^ 16)%Z ->
  (-1 <= FloatCell.log2_cell n e <= 2 ^ 16 + 127)%Z.
Proof.
  intros n e N E. unfold FloatCell.log2_cell. pose proof (Z.log2_nonneg n). pose proof (Z.log2_nonneg (n / 2)).
  assert (Z.log2 n < 128)%Z by (destruct (Z.eq_dec n 0) as [->|]; [cbn; lia | apply Z.log2_lt_pow2; lia]).
  assert (Z.log2 (n / 2) <= Z.log2 n)%Z by (apply Z.log2_le_mono; apply Z.div_le_upper_bound; lia).
  destruct (e =? 0)%Z; lia.
Qed.

Lemma norm_shift : forall f n e, (prec f <= 64)%Z -> (0 < n < 2 ^ prec f)%Z -> (0 <= e)%Z ->
  (0 <= Z.min e (prec f - Z.log2 n) <= prec f /\
   n * 2 ^ Z.min e (prec f - Z.log2 n) < 2 ^ (prec f + 1) /\
   n * 2 ^ Z.min e (prec f - Z.log2 n) / 2 ^ Z.min e (prec f - Z.log2 n) = n)%Z.
Proof.
  intros f n e Hp N E. pose proof (prec_ge_2 f) as P2.
  assert (L : (Z.log2 n < prec f)%Z) by (apply Z.log2_lt_pow2; lia).
  pose proof (Z.log2_nonneg n) as L0. pose proof (Z.log2_spec n ltac:(lia)) as [_ S2].
  set (t := Z.min e (prec f - Z.log2 n)).
  assert (T : (0 <= t <= prec f - Z.log2 n)%Z) by (unfold t; lia).
  pose proof (pow2_pos t ltac:(lia)) as Pt.
  split; [lia|]. split.
  - assert (M : (n * 2 ^ t < 2 ^ Z.succ (Z.log2 n) * 2 ^ t)%Z) by (apply Z.mul_lt_mono_pos_r; lia).
    rewrite <- pow2_add in M by lia.
    pose proof (pow2_le (Z.succ (Z.log2 n) + t) (prec f + 1) ltac:(lia)). lia.
  - apply Z.div_mul. lia.
Qed.
Lemma pair_equal : forall a b a' b', a = a' -> b = b' -> VPair a b = VPair a' b'.
Proof. congruence. Qed.
Lemma norm_bounds : forall f m k, (0 < m < 2 ^ 128)%Z -> (0 <= k <= 2 ^ 16)%Z -> (prec f < 127)%Z ->
  (0 <= fst (FloatKernel.norm f m k) < 2 ^ 128 /\ 0 <= snd (FloatKernel.norm f m k) <= 2 ^ 16)%Z.
Proof.
  intros f m k Hm Hk Hp. destruct (Z.eq_dec k 0) as [->|Hk0].
  - unfold FloatKernel.norm. rewrite Z.eqb_refl. cbn [orb fst snd]. lia.
  - pose proof (norm_fine f m k Hm ltac:(lia) Hp) as (A & B & _). cbn [fst snd] in A, B. lia.
Qed.
Lemma shift_bounds : forall m j, (0 <= m)%Z -> (0 <= j)%Z -> (0 <= m / 2 ^ j <= m /\ 0 <= m mod 2 ^ j <= m)%Z.
Proof.
  intros m j Hm Hj. pose proof (pow2_pos j Hj).
  split; split; [apply Z.div_pos | apply Z.div_le_upper_bound | apply Z.mod_pos_bound | apply Z.mod_le]; nia.
Qed.

Lemma sbit_bounds : forall f s, (0 <= FloatEncode.sbit f s <= FloatEncode.span f)%Z.
Proof. intros f [|]; unfold FloatEncode.sbit; pose proof (FloatEncode.span_pos f); lia. Qed.

Lemma finish_range : forall f rs c, fine f c -> (0 <= FloatKernel.finish f rs c < 2 * FloatEncode.span f)%Z.
Proof.
  intros f rs [[n e] s] (N & E & Fn). cbn [fst snd] in *. unfold FloatKernel.finish. cbn [fst snd].
  pose proof (sbit_bounds f rs). pose proof (FloatEncode.hp_ge_2 f). pose proof (FloatEncode.span_eq f).
  pose proof (FloatEncode.top_ge_2 f).
  destruct (FloatCell.round_cell f n e s) as [[m g]|] eqn:R.
  - destruct (round_shape f n e s m g N ltac:(lia) Fn R) as [Hg Hm]. pose proof (body_bound f m g Hg Hm).
    destruct (m =? 0)%Z; lia.
  - nia.
Qed.


Lemma kinf_range : forall f s, (0 <= FloatKernel.kinf f s < 2 * FloatEncode.span f)%Z.
Proof.
  intros f s. pose proof (sbit_bounds f s). pose proof (FloatEncode.hp_ge_2 f). pose proof (FloatEncode.span_eq f).
  pose proof (FloatEncode.top_ge_2 f). unfold FloatKernel.kinf. nia.
Qed.
(* Results of the operations on operands lie below 2 span, so within 64 bits. *)
Lemma format_facts : forall F, (2 <= prec (model F) <= 53 /\ -1074 <= emin (model F) <= -149 /\
  0 <= gmax (model F) <= 2045 /\ 2 * FloatEncode.span (model F) <= 2 ^ 64)%Z.
Proof. intros [|]; vm_compute; repeat split; intro H; discriminate H. Qed.

Lemma kadd_ord_range : forall F z sa ma qa sb mb qb,
  FloatKernel.operand (model F) ma qa -> FloatKernel.operand (model F) mb qb -> (qb <= qa)%Z ->
  (0 <= FloatKernel.kadd_ord (model F) z sa ma qa sb mb qb < 2 * FloatEncode.span (model F))%Z.
Proof.
  intros F z sa ma qa sb mb qb (Ma & Qa & Na) (Mb & Qb & Nb) Q. pose proof (format_facts F) as (Hp & He & Hg & Hs).
  pose proof (pow2_le (prec (model F)) 53 ltac:(lia)) as P53. pose proof (FloatEncode.span_pos (model F)).
  unfold FloatKernel.kadd_ord. cbv zeta.
  destruct (Z.leb_spec (qa - qb) (prec (model F) + 2)) as [Near|Far].
  - pose proof (pow2_le (qa - qb) 55 ltac:(lia)) as P55. pose proof (pow2_pos (qa - qb) ltac:(lia)).
    assert (BX : (0 <= ma * 2 ^ (qa - qb) <= 2 ^ 53 * 2 ^ 55)%Z) by nia.
    destruct (Z.eqb_spec (FloatKernel.signed sa ma * 2 ^ (qa - qb) + FloatKernel.signed sb mb) 0) as [X|X].
    + pose proof (sbit_bounds (model F) z). lia.
    + apply finish_range, exact_cell_fine; [| lia | lia].
      change (2 ^ 128)%Z with (2 ^ 53 * 2 ^ 55 * 2 ^ 20)%Z.
      destruct sa, sb; cbn [FloatKernel.signed] in *; nia.
  - assert (0 < qa)%Z by lia. specialize (Na ltac:(lia)).
    pose proof (pow2_succ (prec (model F) - 1) ltac:(lia)) as S. replace (prec (model F) - 1 + 1)%Z with (prec (model F)) in S by lia.
    apply finish_range. unfold fine. cbn [fst snd]. change (2 ^ 128)%Z with (2 ^ 53 * 2 ^ 75)%Z. change (2 ^ 16)%Z with 65536%Z.
    destruct (Bool.eqb sa sb); nia.
Qed.

Lemma kadd_fin_range : forall F sx mx qx sy my qy,
  FloatKernel.operand (model F) mx qx -> FloatKernel.operand (model F) my qy ->
  (0 <= FloatKernel.kadd_fin (model F) sx mx qx sy my qy < 2 * FloatEncode.span (model F))%Z.
Proof.
  intros F sx mx qx sy my qy Ox Oy. unfold FloatKernel.kadd_fin.
  destruct (Z.ltb_spec qx qy); apply kadd_ord_range; auto; lia.
Qed.

Lemma kmul_fin_range : forall F sx mx qx sy my qy,
  FloatKernel.operand (model F) mx qx -> FloatKernel.operand (model F) my qy ->
  (0 <= FloatKernel.kmul_fin (model F) sx mx qx sy my qy < 2 * FloatEncode.span (model F))%Z.
Proof.
  intros F sx mx qx sy my qy (Mx & Qx & _) (My & Qy & _). pose proof (format_facts F) as (Hp & He & Hg & Hs).
  pose proof (pow2_le (prec (model F)) 53 ltac:(lia)) as P53.
  unfold FloatKernel.kmul_fin. apply finish_range, exact_cell_fine; [| lia | lia].
  change (2 ^ 128)%Z with (2 ^ 53 * 2 ^ 53 * 2 ^ 22)%Z. nia.
Qed.

Lemma kdiv_fin_range : forall F sx mx qx sy my qy,
  FloatKernel.operand (model F) mx qx -> FloatKernel.operand (model F) my qy ->
  (0 <= FloatKernel.kdiv_fin (model F) sx mx qx sy my qy < 2 * FloatEncode.span (model F))%Z.
Proof.
  intros F sx mx qx sy my qy (Mx & Qx & _) (My & Qy & _). pose proof (format_facts F) as (Hp & He & Hg & Hs).
  pose proof (quotient_wide (model F) mx my ltac:(lia) ltac:(lia)) as Wq.
  pose proof (FloatKernel.kdiv_width (model F) mx my ltac:(lia) ltac:(lia)) as [W1 W2].
  pose proof (pow2_le (prec (model F) + 2) 128 ltac:(lia)).
  assert (Lx : (Z.log2 mx < prec (model F))%Z) by (apply Z.log2_lt_pow2; lia).
  assert (Ly : (Z.log2 my < prec (model F))%Z) by (apply Z.log2_lt_pow2; lia).
  pose proof (Z.log2_nonneg mx). pose proof (Z.log2_nonneg my).
  unfold FloatKernel.kdiv_fin. cbv zeta. apply finish_range, sticky_cell_fine; [| lia | right; exact Wq].
  split; [apply Z.div_pos; [apply Z.mul_nonneg_nonneg; [lia | apply Z.lt_le_incl, pow2_pos; lia] | lia] | lia].
Qed.

Lemma kof_int_range : forall F z, fits_wide z -> (0 <= FloatKernel.kof_int (model F) z < 2 * FloatEncode.span (model F))%Z.
Proof.
  intros F z R. unfold fits_wide in R. pose proof (format_facts F) as (Hp & He & Hg & Hs).
  unfold FloatKernel.kof_int. destruct (Z.eqb_spec z 0).
  - pose proof (sbit_bounds (model F) false). pose proof (FloatEncode.span_pos (model F)). lia.
  - apply finish_range, exact_cell_fine; [| lia | lia]. change (2 ^ 128)%Z with (2 * 2 ^ 127)%Z. lia.
Qed.

Lemma kconvert_fin_range : forall G F s m q, FloatKernel.operand (model G) m q ->
  (0 <= FloatKernel.kconvert_fin (model G) (model F) s m q < 2 * FloatEncode.span (model F))%Z.
Proof.
  intros G F s m q (Hm & Hq & _). pose proof (format_facts F) as (Hp & He & Hg & Hs).
  pose proof (format_facts G) as (Hp' & He' & Hg' & Hs'). pose proof (pow2_le (prec (model G)) 128 ltac:(lia)).
  unfold FloatKernel.kconvert_fin. apply finish_range, exact_cell_fine; lia.
Qed.
(* The decisions the source takes, stated on the model's numbers. *)
Ltac numeral_of t := let r := eval vm_compute in t in change t with r in *.
Ltac format_constant F := lazymatch F with Binary32 => idtac | Binary64 => idtac end.
Ltac bool_constant s := lazymatch s with true => idtac | false => idtac end.
Ltac format_number h :=
  lazymatch h with prec => idtac | emin => idtac | gmax => idtac | FloatEncode.hp => idtac | FloatEncode.top => idtac
                 | FloatEncode.span => idtac | FloatKernel.knan => idtac end.
Ltac numbers :=
  repeat match goal with
  | |- context [?h (Semantics.fformat ?F)] => format_constant F; format_number h; numeral_of (h (Semantics.fformat F))
  | H : context [?h (Semantics.fformat ?F)] |- _ => format_constant F; format_number h; numeral_of (h (Semantics.fformat F))
  | |- context [FloatEncode.sbit (Semantics.fformat ?F) ?s] =>
      format_constant F; bool_constant s; numeral_of (FloatEncode.sbit (Semantics.fformat F) s)
  end.
Ltac powers :=
  repeat match goal with
  | H : context [(2 ^ ?e)%Z] |- _ => closed_number e; let r := eval vm_compute in (2 ^ e)%Z in change (2 ^ e)%Z with r in H
  | |- context [(2 ^ ?e)%Z] => closed_number e; let r := eval vm_compute in (2 ^ e)%Z in change (2 ^ e)%Z with r
  end.
Ltac known_results :=
  repeat match goal with
  | H : FloatKernel.classify ?f ?x = _ |- context [FloatKernel.classify ?f ?x] => rewrite H
  | H : FloatCell.round_cell ?f ?n ?e ?s = _ |- context [FloatCell.round_cell ?f ?n ?e ?s] => rewrite H
  | H : ?b = true |- context [?b] => lazymatch b with true => fail | _ => rewrite H end
  | H : ?b = false |- context [?b] => lazymatch b with false => fail | _ => rewrite H end
  end; cbn [class_number V_rounded option_map fst snd].
Ltac settle_tests :=
  repeat match goal with
  | |- context [(?x =? ?y)%Z] =>
      first [ replace (x =? y)%Z with true by (symmetry; apply Z.eqb_eq; lia)
            | replace (x =? y)%Z with false by (symmetry; apply Z.eqb_neq; lia) ]
  | |- context [(?x <? ?y)%Z] =>
      first [ replace (x <? y)%Z with true by (symmetry; apply Z.ltb_lt; lia)
            | replace (x <? y)%Z with false by (symmetry; apply Z.ltb_ge; lia) ]
  | |- context [(?x <=? ?y)%Z] =>
      first [ replace (x <=? y)%Z with true by (symmetry; apply Z.leb_le; lia)
            | replace (x <=? y)%Z with false by (symmetry; apply Z.leb_gt; lia) ]
  end.
Lemma convert_bool : forall b, convert KBool (Z.b2z b) = Z.b2z b.
Proof. intros [|]; reflexivity. Qed.
Ltac tidy :=
  rewrite ?convert_bool in *;
  repeat match goal with
  | |- context [VInt KBool (Z.b2z ?b)] => change (VInt KBool (Z.b2z b)) with (VBool b)
  | H : context [VInt KBool (Z.b2z ?b)] |- _ => change (VInt KBool (Z.b2z b)) with (VBool b) in H
  | H : context [Z.b2z ?b] |- _ => bool_constant b; cbn [Z.b2z] in H
  end.
(* U{x}: a braced initializer that does not narrow. *)
Lemma wp_initialize_braced : forall refuse layout k l z (Q : state -> value -> Prop) E s,
  in_kind k z = true -> Q s (VInt k z) -> wp (initialize refuse layout (RInt k) (VInit [VInt l z])) Q E s.
Proof. intros refuse layout k l z Q E s R H. unfold initialize. cbn [coerce conversion_depth]. rewrite R. apply wp_ret, H. Qed.
Ltac braced :=
  lazymatch goal with
  | |- wp (initialize _ _ (RInt _) (VInit [VInt _ _])) _ _ _ => eapply wp_initialize_braced; [solve [range] | cbv beta iota]
  end.
Ltac side :=
  lazymatch goal with
  | |- (_ <= _ <= _)%Z => solve [arithmetic] | |- (_ <= _ < _)%Z => solve [arithmetic] | |- (_ < _ < _)%Z => solve [arithmetic]
  | |- (_ <= _)%Z => solve [arithmetic] | |- (_ < _)%Z => solve [arithmetic] | |- (_ <> _)%Z => solve [arithmetic]
  end.
(* Objects are converted with their integers held abstract, so that the model's functions stay folded. *)
Ltac held_step :=
  lazymatch goal with
  | |- wp (initialize _ _ _ ?v) _ _ _ =>
      match v with
      | context [VInt _ ?z] =>
          tryif first [closed_number z | is_var z] then fail
          else (let x := fresh "x" in let H := fresh "Hx" in remember z as x eqn:H; held_step; subst x)
      | context [VEnum _ ?z] =>
          tryif first [closed_number z | is_var z] then fail
          else (let x := fresh "x" in let H := fresh "Hx" in remember z as x eqn:H; held_step; subst x)
      | context [VOrder ?c] =>
          tryif first [is_var c | lazymatch c with Eq => idtac | Lt => idtac | Gt => idtac end] then fail
          else (let x := fresh "x" in let H := fresh "Hx" in remember c as x eqn:H; held_step; subst x)
      | _ => step
      end
  end.
Ltac aggregate :=
  lazymatch goal with
  | |- wp (initialize _ _ (RInt _) _) _ _ _ => fail
  | |- wp (initialize _ _ _ (V_evaluator _)) _ _ _ => apply wp_initialize_same; [reflexivity | cbv beta iota]
  | |- wp (initialize _ _ _ ?v) _ _ _ => unfold V_result in *; held_step
  end.
(* Conversions of values known to be in range, in the operation at hand. *)
Ltac converts :=
  lazymatch goal with
  | |- wp ?m _ _ _ =>
      lazymatch m with
      | chain _ _ => idtac | then_ _ _ => idtac | (if _ then _ else _) => idtac | (match _ with _ => _ end) => idtac
      | _ => repeat match goal with
             | |- wp ?m' _ _ _ => match m' with context [convert ?k ?z] => rewrite (convert_in_kind k z) by (solve [range]) end
             end
      end
  | |- _ => idtac
  end.
(* A match on a two-case type other than bool, which `step` takes for an `if`. *)
Ltac other_match :=
  lazymatch goal with
  | |- wp ?m ?Q ?E ?s =>
      lazymatch m with
      | (match ?x with _ => _ end) => lazymatch type of x with bool => fail | _ => look_at x m Q E s end
      end
  end.
Ltac plain_test :=
  lazymatch goal with
  | |- wp (if ?b then _ else _) _ _ _ =>
      let c := eval cbn [negb andb orb] in b in lazymatch c with true => idtac | false => idtac end; change b with c
  end.
(* A part of a local object, whose cell is not the newest. *)
Ltac own_part :=
  lazymatch goal with
  | |- wp (part (at_cell _) _) _ _ _ =>
      eapply wp_part_at; [cbn [root memory at_cell]; lookup_tac | unfold current; cbn [version at_cell]; reflexivity
                         | cbv beta iota]
  end.
Ltac rounded_known :=
  match goal with
  | H : FloatKernel.classify ?f ?x = _ |- context [FloatKernel.classify ?f ?x] => rewrite H; cbn [class_number]
  | |- context [FloatCell.round_cell ?f ?a ?b ?c] =>
      let a' := eval cbn [fst snd] in a in let b' := eval cbn [fst snd] in b in let c' := eval cbn [fst snd] in c in
      match goal with
      | H : FloatCell.round_cell f a' b' c' = _ |- _ =>
          change (FloatCell.round_cell f a b c) with (FloatCell.round_cell f a' b' c'); rewrite H;
          cbn [V_rounded option_map fst snd]
      end
  end.
(* A member of the value in an optional, as a place written out. *)
Ltac plain_place p :=
  match p with context [extend _ _ _] => idtac | context [generation _] => idtac end;
  let q := eval cbv [member extend at_cell root version path is_dynamic List.app generation] in p in change p with q.
Ltac places :=
  lazymatch goal with
  | |- wp (load ?p) _ _ _ => plain_place p
  | |- wp (peek ?p) _ _ _ => plain_place p
  end.
(* A test on the sign of an encoding, split rather than computed. *)
Ltac sign_test :=
  lazymatch goal with
  | |- wp (if ?b then _ else _) _ _ _ =>
      match b with context [FloatKernel.fsign _ _] => split_if; try (exfalso; congruence) end
  end.
(* std::strong_ordering of two integers of one kind. *)
Lemma wp_order_wide : forall refuse k x l y c (Q : state -> value -> Prop) E s,
  both k l = Some c -> in_kind c x = true -> in_kind c y = true -> Q s (VOrder (Z.compare x y)) ->
  wp (binary refuse BSpaceship (VInt k x) (VInt l y)) Q E s.
Proof. intros refuse k x l y c Q E s H X Y K. unfold binary, order_int. rewrite H, !convert_in_kind by assumption. apply wp_ret, K. Qed.
Ltac spaceship :=
  lazymatch goal with
  | |- wp (binary _ BSpaceship (VInt _ _) (VInt _ _)) _ _ _ => eapply wp_order_wide; [reflexivity | range | range | cbv beta iota]
  end.
Ltac drive :=
  repeat (repeat (first [braced | aggregate | plain_test | other_match | places | sign_test | spaceship | step | own_part];
                  try converts;
                  try rounded_known; try numbers);
          try tidy; try known_results; try numbers; try powers; try settle_tests;
          try (split_if; try tidy; try (exfalso; first [congruence | lia])));
  try side.
Ltac this_place := repeat match goal with H : gives _ (RLoc _) _ |- _ => cbn [gives] in H end.
Ltac peel :=
  unfold yields, V_result in *;
  repeat match goal with
  | |- RVal _ = RVal _ => apply f_equal
  | |- VOpt ?t _ = VOpt ?t _ => apply f_equal
  | |- Some _ = Some _ => apply f_equal
  | |- VInt ?k _ = VInt ?k _ => apply f_equal
  | |- V_wide _ = V_wide _ => apply f_equal
  | |- VEnum ?e _ = VEnum ?e _ => apply f_equal
  | |- VBool _ = VBool _ => apply f_equal
  | |- VObj _ _ = VPair _ _ => apply pair_equal
  | |- VObj ?c _ = VObj ?c _ => apply f_equal
  | |- cons _ _ = cons _ _ => apply f_equal2
  | |- pair ?f _ = pair ?f _ => apply f_equal
  | |- @nil _ = @nil _ => reflexivity
  end.
Ltac leaf := leave; peel.
Ltac small_mods := repeat match goal with |- context [(?a mod ?m)%Z] => rewrite (Z.mod_small a m) by lia end.
(* Bounds of the rounding step, and remainders by numerals that leave their operand. *)
Ltac rne_facts :=
  repeat match goal with
  | |- context [FloatCell.rne_j ?J ?ex] =>
      lazymatch goal with _ : (J / 2 <= FloatCell.rne_j J ex <= _)%Z |- _ => fail | _ => pose proof (FloatCell.rne_j_range J ex) end
  | H : context [FloatCell.rne_j ?J ?ex] |- _ =>
      lazymatch goal with _ : (J / 2 <= FloatCell.rne_j J ex <= _)%Z |- _ => fail | _ => pose proof (FloatCell.rne_j_range J ex) end
  end.
Ltac numeral_mods :=
  repeat match goal with
  | |- context [(?a mod Zpos ?m)%Z] => rewrite (Z.mod_small a (Zpos m)) by arithmetic
  | H : context [(?a mod Zpos ?m)%Z] |- _ => rewrite (Z.mod_small a (Zpos m)) in H by arithmetic
  end.
(* The model's side of a leaf, by the decisions taken. *)
Ltac model_side := known_results; numbers; powers; try settle_tests; decided; try small_mods; first [reflexivity | lia | idtac].
Ltac cell_side := model_side; peel; numeral_mods; first [reflexivity | lia].
Ltac fold_fields :=
  repeat match goal with
  | |- context [(?b mod FloatEncode.span ?f / FloatEncode.hp ?f)%Z] =>
      change (b mod FloatEncode.span f / FloatEncode.hp f)%Z with (FloatKernel.fexp f b)
  | |- context [(?b mod FloatEncode.span ?f mod FloatEncode.hp ?f)%Z] =>
      change (b mod FloatEncode.span f mod FloatEncode.hp f)%Z with (FloatKernel.ffrac f b)
  end.
Ltac truth :=
  repeat match goal with
  | |- context [(?a =? ?b)%Z] => destruct (Z.eqb_spec a b)
  | |- context [(?a <? ?b)%Z] => destruct (Z.ltb_spec a b)
  | |- context [(?a <=? ?b)%Z] => destruct (Z.leb_spec a b)
  end; cbn [andb orb negb]; first [reflexivity | exfalso; arithmetic].
(* Results of finish and sign bits below 2^64, and equal calls by equal arguments. *)
Ltac finish_mods :=
  repeat match goal with
  | |- context [(?t mod Zpos ?m)%Z] =>
      let H := fresh in
      lazymatch t with
      | FloatKernel.finish ?f ?rs ?c => assert (H := finish_range f rs c ltac:(eauto with kernel_specs))
      | FloatEncode.sbit ?f ?s => assert (H := sbit_bounds f s)
      | FloatKernel.kinf ?f ?s => assert (H := kinf_range f s)
      | FloatKernel.kadd_fin (Semantics.fformat ?F) ?sx ?mx ?qx ?sy ?my ?qy =>
          assert (H := kadd_fin_range F sx mx qx sy my qy ltac:(eassumption) ltac:(eassumption))
      | FloatKernel.kmul_fin (Semantics.fformat ?F) ?sx ?mx ?qx ?sy ?my ?qy =>
          assert (H := kmul_fin_range F sx mx qx sy my qy ltac:(eassumption) ltac:(eassumption))
      | FloatKernel.kdiv_fin (Semantics.fformat ?F) ?sx ?mx ?qx ?sy ?my ?qy =>
          assert (H := kdiv_fin_range F sx mx qx sy my qy ltac:(eassumption) ltac:(eassumption))
      | FloatKernel.kof_int (Semantics.fformat ?F) ?z => assert (H := kof_int_range F z ltac:(eassumption))
      | FloatKernel.kconvert_fin (Semantics.fformat ?G) (Semantics.fformat ?F) ?s ?n ?q =>
          assert (H := kconvert_fin_range G F s n q ltac:(eassumption))
      end;
      rewrite (Z.mod_small t (Zpos m)) by (numbers; lia); clear H
  end.
Ltac same_args := first [reflexivity | lia | f_equal; same_args].

Module FloatingHints.
(* Arithmetic premises of the specifications below. *)
#[export] Hint Extern 4 (_ <= _ < _)%Z => first [lia | numbers; powers; lia] : kernel_specs.
#[export] Hint Extern 4 (_ < _ < _)%Z => first [lia | numbers; powers; lia] : kernel_specs.
#[export] Hint Extern 4 (_ <= _ <= _)%Z => first [lia | numbers; powers; lia] : kernel_specs.
#[export] Hint Extern 4 (_ <= _)%Z => first [lia | numbers; powers; lia] : kernel_specs.
#[export] Hint Extern 4 (_ < _)%Z => first [lia | numbers; powers; lia] : kernel_specs.
#[export] Hint Extern 4 (_ <> _)%Z => first [lia | numbers; powers; lia] : kernel_specs.
#[export] Hint Extern 4 (fits_wide _) => unfold fits_wide; first [lia | numbers; powers; lia] : kernel_specs.
#[export] Hint Extern 4 (fine _ (FloatKernel.exact_cell _ _ _)) =>
  apply exact_cell_fine; first [lia | numbers; powers; lia] : kernel_specs.
#[export] Hint Extern 4 (fine _ (FloatKernel.sticky_cell _ _ _)) =>
  apply sticky_cell_fine; first [lia | numbers; powers; lia] : kernel_specs.
#[export] Hint Extern 4 (fine _ (_, _, _)) => unfold fine; cbn [fst snd]; numbers; powers; lia : kernel_specs.
(* The value in a local optional. *)
#[export] Hint Extern 2 (gives _ (RLoc (extend _ _ _)) _) =>
  cbn [gives]; unfold extend, at_cell; cbn [root version path List.app is_dynamic]; fetch_tac : kernel_specs.
End FloatingHints.
