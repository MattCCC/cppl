From Stdlib Require Import ZArith Lia Bool.
From CppL Require Import Syntax Semantics NativeKernelLinear.
Local Open Scope Z_scope.
#[local] Unset Lia Cache.

(* Both arguments to Builder::floor_divide are differences from the
   endpoints of the two integer ranges. The lower bound is negated. *)
Definition wrap_interval a b c d m q :=
  - ((d - a) / m) <= q <= (b - c) / m.
Definition realized_wrap a b c d m q :=
  exists x y, a <= x <= b /\ c <= y <= d /\ x = y + q * m.

Lemma floor_meets : forall x m q, 0 < m -> (q <= x / m <-> q * m <= x).
Proof.
  intros * Pos. split.
  - intros H. pose proof (Z.mul_div_le x m Pos). nia.
  - intros H. apply Z.div_le_lower_bound;nia.
Qed.

Lemma wrap_crossings : forall a b c d m q, 0 < m ->
  (wrap_interval a b c d m q <-> a <= d + q*m /\ c + q*m <= b).
Proof.
  intros * Pos. unfold wrap_interval.
  pose proof (floor_meets (d-a) m (-q) Pos) as Lo.
  pose proof (floor_meets (b-c) m q Pos) as Hi.
  rewrite Z.mul_opp_l in Lo. lia.
Qed.

Lemma wrap_necessary : forall a b c d m q, 0 < m ->
  realized_wrap a b c d m q -> wrap_interval a b c d m q.
Proof.
  intros * Pos (x & y & Left & Right & Eq). apply (wrap_crossings _ _ _ _ _ _ Pos). lia.
Qed.

Lemma wrap_witness : forall a b c d m q, a <= b -> c <= d -> 0 < m ->
  wrap_interval a b c d m q ->
  let x := Z.max a (c + q*m) in a <= x <= b /\ c <= x - q*m <= d.
Proof.
  intros * Left Right Pos I. apply (wrap_crossings _ _ _ _ _ _ Pos) in I.
  cbv zeta. lia.
Qed.

Theorem wrap_complete : forall a b c d m q, a <= b -> c <= d -> 0 < m ->
  (wrap_interval a b c d m q <-> realized_wrap a b c d m q).
Proof.
  intros * Left Right Pos. split;[|now apply wrap_necessary].
  intros I. pose proof (wrap_witness a b c d m q Left Right Pos I) as [L R].
  exists (Z.max a (c+q*m)),(Z.max a (c+q*m)-q*m). split;[exact L|]. split;[exact R|lia].
Qed.

Theorem realized_unique : forall x y m q r, 0 < m ->
  x = y + q*m -> x = y + r*m -> q = r.
Proof. intros. nia. Qed.
