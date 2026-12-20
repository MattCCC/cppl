From Stdlib Require Import ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeWideSubtract.
Local Open Scope Z_scope.

(* A wrapped value on the error edge describes the register contents.
   The source does not return it as a valid subtraction result. *)
Definition fits_i128 z := -(2^127) <= z < 2^127.
Definition below_i128 z := z < -(2^127).
Definition above_i128 z := 2^127 <= z.

Theorem fits_i128_exact : forall z, in_kind (KI 128) z = true <-> fits_i128 z.
Proof. intros. cbn [in_kind]. rewrite andb_true_iff,Z.leb_le,Z.ltb_lt. reflexivity. Qed.

Theorem outside_i128 : forall z, in_kind (KI 128) z = false <-> below_i128 z \/ above_i128 z.
Proof.
  intro. rewrite <- not_true_iff_false,fits_i128_exact. unfold fits_i128,below_i128,above_i128. lia.
Qed.

Theorem difference_range : forall x y, fits_i128 x -> fits_i128 y ->
  -(2^128) < x-y < 2^128.
Proof. unfold fits_i128. intros. lia. Qed.

Theorem negative_edge : forall x y, fits_i128 x -> fits_i128 y -> below_i128 (x-y) ->
  x < 0 /\ 0 < y /\ convert (KI 128) (x-y) = x-y + 2^128 /\ 0 < x-y+2^128 < 2^127.
Proof.
  intros * X Y Below. pose proof (difference_range _ _ X Y) as Bound.
  pose proof (proj2 (outside_i128 _) (or_introl Below)) as F.
  unfold convert. rewrite F. unfold centered.
  unfold fits_i128,below_i128 in *.
  assert (Mod : (x-y) mod 2^128 = x-y+2^128).
  { pose proof (Z.div_mod (x-y) (2^128) ltac:(lia)).
    pose proof (Z.mod_pos_bound (x-y) (2^128) ltac:(lia)). lia. }
  rewrite Mod. destruct (Z.ltb_spec (x-y+2^128) (2^(128-1)));lia.
Qed.

Theorem positive_edge : forall x y, fits_i128 x -> fits_i128 y -> above_i128 (x-y) ->
  0 <= x /\ y < 0 /\ convert (KI 128) (x-y) = x-y - 2^128 /\ -(2^127) <= x-y-2^128 < 0.
Proof.
  intros * X Y Above. pose proof (difference_range _ _ X Y) as Bound.
  pose proof (proj2 (outside_i128 _) (or_intror Above)) as F.
  unfold convert. rewrite F. unfold centered.
  unfold fits_i128,above_i128 in *. rewrite Z.mod_small by lia.
  destruct (Z.ltb_spec (x-y) (2^(128-1)));lia.
Qed.

Theorem negative_from_result : forall x y, fits_i128 x -> fits_i128 y ->
  in_kind (KI 128) (x-y) = false ->
  (below_i128 (x-y) <-> 0 < convert (KI 128) (x-y)).
Proof.
  intros * X Y Bad. split.
  - intro Low. pose proof (negative_edge _ _ X Y Low). lia.
  - intro Pos. apply outside_i128 in Bad as [Low|High];[exact Low|].
    pose proof (positive_edge _ _ X Y High). lia.
Qed.

Theorem positive_from_result : forall x y, fits_i128 x -> fits_i128 y ->
  in_kind (KI 128) (x-y) = false ->
  (above_i128 (x-y) <-> convert (KI 128) (x-y) < 0).
Proof.
  intros * X Y Bad. split.
  - intro High. pose proof (positive_edge _ _ X Y High). lia.
  - intro Neg. apply outside_i128 in Bad as [Low|High];[|exact High].
    pose proof (negative_edge _ _ X Y Low). lia.
Qed.

Theorem recover_difference : forall x y, fits_i128 x -> fits_i128 y ->
  let d := x-y in let z := convert (KI 128) d in
  d = if in_kind (KI 128) d then z else if z <? 0 then z+2^128 else z-2^128.
Proof.
  intros * X Y. cbv zeta. destruct (in_kind (KI 128) (x-y)) eqn:Test.
  - now rewrite (convert_in_kind _ _ Test).
  - apply outside_i128 in Test as [Low|High].
    + pose proof (negative_edge _ _ X Y Low). destruct (Z.ltb_spec (convert (KI 128) (x-y)) 0);lia.
    + pose proof (positive_edge _ _ X Y High). destruct (Z.ltb_spec (convert (KI 128) (x-y)) 0);lia.
Qed.
