(* Bounded integer execution of the finite IEEE-754 evaluation paths.
   Reuses the existing FloatKernel algorithms and FloatCell proof. Every
   intermediate represented below is range-checked before being returned.
   The checked-left shift models the native no-loss shift contract; the
   remaining source-to-semantics proof is not replaced by these lemmas. *)
From Stdlib Require Import ZArith Bool Lia.
From CppL Require Import FloatRound FloatCell FloatEncode FloatKernel NativeFloatBits.
Open Scope Z_scope.

Definition float_u128b z := (0 <=? z) && (z <? 2^128).
Definition float_i128b z := (- (2^127) <=? z) && (z <? 2^127).
Definition float_u64b z := (0 <=? z) && (z <? 2^64).
Lemma float_u128b_range : forall z, float_u128b z = true -> uint128 z.
Proof. intros z E. unfold float_u128b in E. apply andb_true_iff in E as [L H].
  apply Z.leb_le in L. apply Z.ltb_lt in H. exact (conj L H). Qed.
Definition guard_value {A} (b : bool) (x : A) : option A := if b then Some x else None.
Definition bind_option {A B} (x : option A) (f : A -> option B) : option B :=
  match x with Some a => f a | None => None end.
Lemma guard_value_exact : forall A b (x y : A), guard_value b x = Some y -> b = true /\ y = x.
Proof. intros A [] x y E; inversion E; auto. Qed.
Lemma bind_option_exact : forall A B (x : option A) (f : A -> option B) y,
  bind_option x f = Some y -> exists a, x = Some a /\ f a = Some y.
Proof. intros A B [a|] f y E; [exists a; auto|discriminate]. Qed.

Definition checked_float_left (n k : Z) : option Z :=
  guard_value (float_u128b n && (0 <=? k) && (k <? 128) && float_u128b (n*2^k)) (n*2^k).
Lemma checked_float_left_exact : forall n k r,
  checked_float_left n k = Some r -> r = n*2^k /\ uint128 r.
Proof.
  intros n k r E. apply guard_value_exact in E as [B R]. subst r.
  apply andb_true_iff in B as [_ R]. split; [reflexivity|now apply float_u128b_range].
Qed.

Definition execute_float_norm (f : format) (n e : Z) : option (Z*Z) :=
  if (e =? 0) || (2^prec f <=? n) then guard_value (float_u128b n) (n,e)
  else let t := Z.min e (prec f - Z.log2 n) in
       bind_option (checked_float_left n t) (fun u => Some (u,e-t)).
Theorem execute_float_norm_refines : forall f n e r,
  execute_float_norm f n e = Some r -> r = FloatKernel.norm f n e.
Proof.
  intros f n e r E. unfold execute_float_norm, FloatKernel.norm in *.
  destruct ((e =? 0) || (2^prec f <=? n)); [now apply guard_value_exact in E as [_ E]|].
  apply bind_option_exact in E as [u [L E]]. apply checked_float_left_exact in L as [L _].
  inversion E; subst. reflexivity.
Qed.
Theorem execute_float_norm_fits : forall f n e r,
  execute_float_norm f n e = Some r -> uint128 (fst r).
Proof.
  intros f n e r E. unfold execute_float_norm in E.
  destruct ((e =? 0) || (2^prec f <=? n)).
  - apply guard_value_exact in E as [B E]. subst r. simpl. now apply float_u128b_range.
  - apply bind_option_exact in E as [u [L E]]. apply checked_float_left_exact in L as [_ L].
    inversion E; subst r. exact L.
Qed.
Definition float_cell := (Z*Z*bool)%type.
Definition execute_exact_cell (f : format) (m k : Z) : option float_cell :=
  if float_u128b m then
    if k <? 0 then Some (native_shifted_down m (-k),0,negb (native_low_bits m (-k) =? 0))
    else bind_option (execute_float_norm f m k) (fun r => Some (fst r,snd r,false))
  else None.
Definition execute_sticky_cell (n k : Z) (s : bool) : option float_cell :=
  if float_u128b n then
    if k <? 0 then Some (native_shifted_down n (-k),0,s || negb (native_low_bits n (-k) =? 0))
    else Some (n,k,s)
  else None.
Theorem execute_exact_cell_refines : forall f m k r,
  execute_exact_cell f m k = Some r -> r = FloatKernel.exact_cell f m k.
Proof.
  intros f m k r E. unfold execute_exact_cell, FloatKernel.exact_cell in *.
  destruct (float_u128b m) eqn:M; [|discriminate]. apply float_u128b_range in M.
  destruct (k <? 0) eqn:K.
  - apply Z.ltb_lt in K. inversion E; subst r. rewrite native_shifted_down_correct, native_low_bits_correct by (exact M || lia). reflexivity.
  - apply bind_option_exact in E as [p [N E]]. apply execute_float_norm_refines in N.
    inversion E; subst r p. reflexivity.
Qed.
Theorem execute_sticky_cell_refines : forall n k s r,
  execute_sticky_cell n k s = Some r -> r = FloatKernel.sticky_cell n k s.
Proof.
  intros n k s r E. unfold execute_sticky_cell, FloatKernel.sticky_cell in *.
  destruct (float_u128b n) eqn:N; [|discriminate]. apply float_u128b_range in N.
  destruct (k <? 0) eqn:K; inversion E; subst r; [|reflexivity].
  apply Z.ltb_lt in K. rewrite native_shifted_down_correct, native_low_bits_correct by (exact N || lia). reflexivity.
Qed.
Definition execute_finish (f : format) (rs : bool) (c : float_cell) : option Z :=
  let n := fst (fst c) in let e := snd (fst c) in let s := snd c in
  if float_u128b n then
    bind_option (bounded_round_cell f n e s) (fun rounded =>
      match rounded with
      | None => guard_value (float_u64b (sbit f rs + top f * hp f)) (sbit f rs + top f * hp f)
      | Some (m,g) =>
        if m =? 0 then guard_value (float_u64b (sbit f rs)) (sbit f rs)
        else let body := g*hp f+m in
          guard_value ((0 <=? g) && (0 <=? body) && (body <? span f) && float_u64b (sbit f rs+body))
            (sbit f rs+body)
      end)
  else None.
Theorem execute_finish_refines : forall f rs c r,
  execute_finish f rs c = Some r -> r = FloatKernel.finish f rs c.
Proof.
  intros f rs [[n e] s] r E. unfold execute_finish, FloatKernel.finish in *. cbn [fst snd] in *.
  destruct (float_u128b n) eqn:N; [|discriminate]. apply float_u128b_range in N.
  apply bind_option_exact in E as [rounded [R E]]. apply bounded_round_cell_refines in R; [|exact N].
  rewrite <- R. destruct rounded as [[m g]|].
  - destruct (m =? 0); now apply guard_value_exact in E as [_ E].
  - now apply guard_value_exact in E as [_ E].
Qed.

Definition execute_float_add_ordered (f : format) (z sa : bool) (ma qa : Z) (sb : bool) (mb qb : Z) : option Z :=
  let d := qa-qb in
  if d <=? prec f+2 then
    if (0 <=? d) && (0 <=? ma) && (ma <? 2^prec f) && (0 <=? mb) && (mb <? 2^prec f) then
      bind_option (checked_float_left ma d) (fun a =>
        let X := signed sa a + signed sb mb in
        if float_i128b a && float_i128b mb && float_i128b X && (- (2^127) <? X) then
          if X =? 0 then Some (sbit f z)
          else bind_option (execute_exact_cell f (Z.abs X) (qb+1)) (execute_finish f (X <? 0))
        else None)
    else None
  else let n := 8*ma-(if Bool.eqb sa sb then 0 else 1) in
       bind_option (guard_value (float_u128b n) (n,qa-2,true)) (execute_finish f sa).
Theorem execute_float_add_ordered_refines : forall f z sa ma qa sb mb qb r,
  execute_float_add_ordered f z sa ma qa sb mb qb = Some r ->
  r = FloatKernel.kadd_ord f z sa ma qa sb mb qb.
Proof.
  intros f z sa ma qa sb mb qb r E. unfold execute_float_add_ordered, FloatKernel.kadd_ord in *.
  destruct (qa-qb <=? prec f+2).
  - destruct ((0 <=? qa-qb) && (0 <=? ma) && (ma <? 2^prec f) && (0 <=? mb) && (mb <? 2^prec f)); [|discriminate].
    apply bind_option_exact in E as [a [A E]]. apply checked_float_left_exact in A as [A _]. subst a.
    assert (X : signed sa (ma*2^(qa-qb)) + signed sb mb = signed sa ma*2^(qa-qb) + signed sb mb).
    { destruct sa; cbn [signed]; ring. }
    rewrite X in E.
    destruct (float_i128b (ma*2^(qa-qb)) && float_i128b mb &&
      float_i128b (signed sa ma*2^(qa-qb)+signed sb mb) && (- (2^127) <? signed sa ma*2^(qa-qb)+signed sb mb)); [|discriminate].
    destruct (signed sa ma*2^(qa-qb)+signed sb mb =? 0); [now inversion E|].
    apply bind_option_exact in E as [c [C E]]. apply execute_exact_cell_refines in C. subst c.
    now apply execute_finish_refines in E.
  - apply bind_option_exact in E as [c [C E]]. apply guard_value_exact in C as [_ C]. subst c.
    now apply execute_finish_refines in E.
Qed.
Definition execute_float_add_fin (f : format) (sx : bool) (mx qx : Z) (sy : bool) (my qy : Z) : option Z :=
  if qx <? qy then execute_float_add_ordered f (sx && sy) sy my qy sx mx qx
  else execute_float_add_ordered f (sx && sy) sx mx qx sy my qy.
Theorem execute_float_add_fin_refines : forall f sx mx qx sy my qy r,
  execute_float_add_fin f sx mx qx sy my qy = Some r -> r = FloatKernel.kadd_fin f sx mx qx sy my qy.
Proof.
  intros. unfold execute_float_add_fin, FloatKernel.kadd_fin in *. destruct (qx <? qy);
    eapply execute_float_add_ordered_refines; eauto.
Qed.
Definition execute_float_mul_fin (f : format) (sx : bool) (mx qx : Z) (sy : bool) (my qy : Z) : option Z :=
  bind_option (guard_value (float_u128b mx && float_u128b my && float_u128b (mx*my)) (mx*my))
    (fun p => bind_option (execute_exact_cell f p (qx+qy+1+emin f)) (execute_finish f (xorb sx sy))).
Theorem execute_float_mul_fin_refines : forall f sx mx qx sy my qy r,
  execute_float_mul_fin f sx mx qx sy my qy = Some r -> r = FloatKernel.kmul_fin f sx mx qx sy my qy.
Proof.
  intros f sx mx qx sy my qy r E. unfold execute_float_mul_fin, FloatKernel.kmul_fin in *.
  apply bind_option_exact in E as [p [P E]]. apply guard_value_exact in P as [_ P]. subst p.
  apply bind_option_exact in E as [c [C E]]. apply execute_exact_cell_refines in C. subst c.
  now apply execute_finish_refines in E.
Qed.
(* Positive significands make truncating machine division agree with the
   exact Euclidean quotient. The restoring-division implementation's bit
   representation theorem remains a separate source obligation. *)
Definition execute_float_div_fin (f : format) (sx : bool) (mx qx : Z) (sy : bool) (my qy : Z) : option Z :=
  let K := prec f+1+Z.log2 my-Z.log2 mx in
  bind_option (checked_float_left mx K) (fun A =>
    if (0 <? my) && float_i128b my && float_i128b A then
      bind_option (execute_sticky_cell (A/my) (qx-emin f+1-qy-K) (negb (A mod my =? 0)))
        (execute_finish f (xorb sx sy))
    else None).
Theorem execute_float_div_fin_refines : forall f sx mx qx sy my qy r,
  execute_float_div_fin f sx mx qx sy my qy = Some r -> r = FloatKernel.kdiv_fin f sx mx qx sy my qy.
Proof.
  intros f sx mx qx sy my qy r E. unfold execute_float_div_fin, FloatKernel.kdiv_fin in *.
  set (K := prec f+1+Z.log2 my-Z.log2 mx) in *.
  apply bind_option_exact in E as [A [L E]]. apply checked_float_left_exact in L as [L _]. subst A.
  destruct ((0 <? my) && float_i128b my && float_i128b (mx*2^K)); [|discriminate].
  apply bind_option_exact in E as [c [C E]]. apply execute_sticky_cell_refines in C. subst c.
  now apply execute_finish_refines in E.
Qed.
Definition execute_float_of_int (f : format) (n : Z) : option Z :=
  if float_i128b n then if n =? 0 then Some (sbit f false)
    else bind_option (execute_exact_cell f (Z.abs n) (1-emin f)) (execute_finish f (n <? 0))
  else None.
Theorem execute_float_of_int_refines : forall f n r,
  execute_float_of_int f n = Some r -> r = FloatKernel.kof_int f n.
Proof.
  intros f n r E. unfold execute_float_of_int, FloatKernel.kof_int in *.
  destruct (float_i128b n); [|discriminate]. destruct (n =? 0); [now inversion E|].
  apply bind_option_exact in E as [c [C E]]. apply execute_exact_cell_refines in C. subst c.
  now apply execute_finish_refines in E.
Qed.
Definition execute_float_convert_fin (g f : format) (s : bool) (m q : Z) : option Z :=
  bind_option (execute_exact_cell f m (q+1+emin g-emin f)) (execute_finish f s).
Theorem execute_float_convert_fin_refines : forall g f s m q r,
  execute_float_convert_fin g f s m q = Some r -> r = FloatKernel.kconvert_fin g f s m q.
Proof.
  intros g f s m q r E. unfold execute_float_convert_fin, FloatKernel.kconvert_fin in *.
  apply bind_option_exact in E as [c [C E]]. apply execute_exact_cell_refines in C. subst c.
  now apply execute_finish_refines in E.
Qed.
Example execute_float_shift_refuses_128 : checked_float_left 1 128 = None.
Proof. vm_compute. reflexivity. Qed.
Example execute_float_shift_refuses_loss : checked_float_left (2^127) 1 = None.
Proof. vm_compute. reflexivity. Qed.
Example execute_float_shift_accepts_top : checked_float_left 1 127 = Some (2^127).
Proof. vm_compute. reflexivity. Qed.
