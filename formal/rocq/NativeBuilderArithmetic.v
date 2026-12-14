(* Successful executions of the checked Expression helpers in linear.cpp.
   The model's coefficient list can contain repeated keys; the native map
   cannot. Compare linear functionals, not the shape of the lists. This
   module does not claim that the complete Builder has been refined. *)
From Stdlib Require Import ZArith List Bool Lia.
From CppL Require Import Certificate Linear NativeArithmeticCertificate NativeLinearSafety.
Import ListNotations.
Local Open Scope Z_scope.

Definition expr_equiv (a b : expr) : Prop := forall sg, eval_e sg a = eval_e sg b.
Definition constraint_equiv (a b : constraint) : Prop :=
  forall sg, Certificate.value sg a = Certificate.value sg b.

Definition erase_zero (xs : coeffs) : coeffs :=
  filter (fun vc => negb (Z.eqb (snd vc) 0)) xs.
Lemma erase_zero_value : forall xs sg,
  linear sg (erase_zero xs) = linear sg xs.
Proof.
  induction xs as [|[v a] xs IH]; intros sg; [reflexivity|].
  change (linear sg (if negb (a =? 0) then (v,a)::erase_zero xs else erase_zero xs)
          = a * sg v + linear sg xs).
  destruct (a =? 0) eqn:E; cbn [negb].
  - apply Z.eqb_eq in E. subst a. rewrite IH. ring.
  - change (a * sg v + linear sg (erase_zero xs) = a * sg v + linear sg xs).
    rewrite IH. reflexivity.
Qed.

Fixpoint builder_scale_terms (k : Z) (xs : coeffs) : option coeffs :=
  match xs with
  | [] => Some []
  | (v,a)::rest =>
      match checked_wide (a*k), builder_scale_terms k rest with
      | Some z, Some ys => Some (if z =? 0 then ys else (v,z)::ys)
      | _, _ => None
      end
  end.
Lemma builder_scale_terms_value : forall k xs ys sg,
  builder_scale_terms k xs = Some ys -> linear sg ys = k * linear sg xs.
Proof.
  intros k xs. induction xs as [|[v a] xs IH]; intros ys sg E.
  - inversion E; subst. simpl. ring.
  - cbn [builder_scale_terms] in E.
    destruct (checked_wide (a*k)) as [z|] eqn:C; [|discriminate].
    destruct (builder_scale_terms k xs) as [rest|] eqn:R; [|discriminate].
    pose proof (IH rest sg ltac:(first [exact R | reflexivity])) as V.
    apply checked_wide_exact in C as [C _].
    destruct (z =? 0) eqn:Z0; inversion E; subst ys.
    + apply Z.eqb_eq in Z0. change (linear sg rest = k * (a * sg v + linear sg xs)).
      rewrite V, Z.mul_add_distr_l, Z.mul_assoc, (Z.mul_comm k a), <- C, Z0. ring.
    + change (z * sg v + linear sg rest = k * (a * sg v + linear sg xs)).
      rewrite C, V. ring.
Qed.
Definition builder_scaled (e : expr) (k : Z) : option expr :=
  match builder_scale_terms k (eterms e), checked_wide (econst e*k) with
  | Some ts, Some c => Some (mkE ts c)
  | _, _ => None end.
Theorem builder_scaled_refines : forall e k r,
  builder_scaled e k = Some r -> expr_equiv r (escale e k).
Proof.
  intros e k r E sg. unfold builder_scaled in E.
  destruct (builder_scale_terms k (eterms e)) as [ts|] eqn:T; [|discriminate].
  destruct (checked_wide (econst e*k)) as [c|] eqn:C; [|discriminate].
  inversion E; subst r. rewrite eval_escale.
  apply checked_wide_exact in C as [C _].
  unfold eval_e. cbn [eterms econst]. rewrite (builder_scale_terms_value _ _ _ sg T), C. ring.
Qed.

(* Direct subtraction, not addition of a potentially unrepresentable negated
   operand. Zero entries are removed after the update, as in the native map. *)
Fixpoint builder_sub_terms (acc xs : coeffs) {struct xs} : option coeffs :=
  match xs with
  | [] => Some acc
  | (v,a)::rest =>
      match checked_subtract (coeff_at v acc) a with
      | Some _ => builder_sub_terms (erase_zero (add_coeff v (-a) acc)) rest
      | None => None end
  end.
Lemma builder_sub_terms_value : forall xs acc out sg,
  builder_sub_terms acc xs = Some out -> linear sg out = linear sg acc - linear sg xs.
Proof.
  induction xs as [|[v a] xs IH]; intros acc out sg E.
  - inversion E; subst. simpl. ring.
  - cbn [builder_sub_terms] in E.
    destruct (checked_subtract (coeff_at v acc) a); [|discriminate].
    rewrite (IH _ _ sg E), erase_zero_value, linear_add_coeff.
    change ((-a) * sg v + linear sg acc - linear sg xs =
      linear sg acc - (a * sg v + linear sg xs)). ring.
Qed.
Definition builder_subtract (a b : expr) : option expr :=
  match builder_sub_terms (eterms a) (eterms b), checked_subtract (econst a) (econst b) with
  | Some ts, Some c => Some (mkE ts c)
  | _, _ => None end.
Theorem builder_subtract_refines : forall a b r,
  builder_subtract a b = Some r -> expr_equiv r (esub a b).
Proof.
  intros a b r E sg. unfold builder_subtract in E.
  destruct (builder_sub_terms (eterms a) (eterms b)) as [ts|] eqn:T; [|discriminate].
  destruct (checked_subtract (econst a) (econst b)) as [c|] eqn:C; [|discriminate].
  inversion E; subst r. rewrite eval_esub.
  apply checked_subtract_exact in C as [C _].
  unfold eval_e. cbn [eterms econst]. rewrite (builder_sub_terms_value _ _ _ sg T), C. ring.
Qed.
Definition builder_finish (e : expr) (extra : Z) : option constraint :=
  match checked_wide (econst e+extra) with
  | Some c => Some {| terms := erase_zero (eterms e); constant := c |}
  | None => None end.
Theorem builder_finish_refines : forall e extra c,
  builder_finish e extra = Some c -> constraint_equiv c (finish e extra).
Proof.
  intros e extra c E sg. unfold builder_finish in E.
  destruct (checked_wide (econst e+extra)) as [z|] eqn:C; [|discriminate].
  inversion E; subst c. apply checked_wide_exact in C as [C _].
  unfold Certificate.value, finish. cbn [terms constant]. rewrite erase_zero_value, C. reflexivity.
Qed.
Definition builder_linear (a b : expr) (margin : Z) : option constraint :=
  match builder_subtract a b with Some d => builder_finish d margin | None => None end.
Theorem builder_linear_refines : forall a b margin c,
  builder_linear a b margin = Some c -> constraint_equiv c (finish (esub a b) margin).
Proof.
  intros a b margin c E sg. unfold builder_linear in E.
  destruct (builder_subtract a b) as [d|] eqn:D; [|discriminate].
  pose proof (builder_finish_refines _ _ _ E sg) as F.
  pose proof (builder_subtract_refines _ _ _ D sg) as S.
  rewrite F. unfold Certificate.value, finish; cbn [terms constant]. unfold eval_e in S. lia.
Qed.
Theorem builder_linear_sat : forall a b margin c sg,
  builder_linear a b margin = Some c ->
  (sat sg c <-> eval_e sg a + margin <= eval_e sg b).
Proof.
  intros a b margin c sg E. pose proof (builder_linear_refines _ _ _ _ E sg) as R.
  unfold sat. rewrite R. fold (sat sg (finish (esub a b) margin)).
  rewrite sat_finish, eval_esub. lia.
Qed.
Definition builder_pair (a b : expr) (margin : Z) : option (constraint * constraint) :=
  match builder_linear a b margin, builder_linear b a margin with
  | Some c, Some d => Some (c,d) | _, _ => None end.
Theorem builder_equal_sat : forall a b c d sg,
  builder_pair a b 0 = Some (c,d) ->
  (sat sg c /\ sat sg d <-> eval_e sg a = eval_e sg b).
Proof.
  intros a b c d sg E. unfold builder_pair in E.
  destruct (builder_linear a b 0) as [x|] eqn:X; [|discriminate].
  destruct (builder_linear b a 0) as [y|] eqn:Y; [|discriminate].
  inversion E; subst c d. rewrite (builder_linear_sat _ _ _ _ sg X), (builder_linear_sat _ _ _ _ sg Y). lia.
Qed.
Theorem builder_differ_sat : forall a b c d sg,
  builder_pair a b 1 = Some (c,d) ->
  (sat sg c \/ sat sg d <-> eval_e sg a <> eval_e sg b).
Proof.
  intros a b c d sg E. unfold builder_pair in E.
  destruct (builder_linear a b 1) as [x|] eqn:X; [|discriminate].
  destruct (builder_linear b a 1) as [y|] eqn:Y; [|discriminate].
  inversion E; subst c d. rewrite (builder_linear_sat _ _ _ _ sg X), (builder_linear_sat _ _ _ _ sg Y). lia.
Qed.

(* Bounds from actual variable ranges, used by static_range. A wrap variable
   or a missing range supplies None, not an arbitrary range. *)
Definition interval := (Z*Z)%type.
Definition range_valid (ranges : nat -> option interval) (sg : nat -> Z) : Prop :=
  forall v lo hi, ranges v = Some (lo,hi) -> lo <= sg v <= hi.
Fixpoint builder_range_terms (ranges : nat -> option interval) (xs : coeffs)
    (lo hi : Z) : option interval :=
  match xs with
  | [] => Some (lo,hi)
  | (v,a)::rest =>
      match ranges v with
      | None => None
      | Some (l,h) =>
          let first := if 0 <=? a then l else h in
          let second := if 0 <=? a then h else l in
          match checked_madd lo first a, checked_madd hi second a with
          | Some l', Some h' => builder_range_terms ranges rest l' h'
          | _, _ => None end
      end end.
Theorem builder_range_terms_sound : forall ranges xs lo hi l h sg z,
  range_valid ranges sg -> lo <= z <= hi ->
  builder_range_terms ranges xs lo hi = Some (l,h) ->
  l <= z + linear sg xs <= h.
Proof.
  intros ranges xs. induction xs as [|[v a] xs IH]; intros lo hi l h sg z R B E.
  - inversion E; subst l h. simpl. lia.
  - cbn [builder_range_terms] in E.
    destruct (ranges v) as [[vl vh]|] eqn:V; [|discriminate].
    pose proof (R v vl vh V) as VB.
    destruct (0 <=? a) eqn:S.
    + destruct (checked_madd lo vl a) as [l'|] eqn:L; [|discriminate].
      destruct (checked_madd hi vh a) as [h'|] eqn:H; [|discriminate].
      pose proof (checked_madd_exact _ _ _ _ L) as LE.
      pose proof (checked_madd_exact _ _ _ _ H) as HE. apply Z.leb_le in S.
      assert (B' : l' <= z+a*sg v <= h') by nia.
      pose proof (IH _ _ _ _ sg _ R B' E) as P.
      change (l <= z + (a*sg v + linear sg xs) <= h). lia.
    + destruct (checked_madd lo vh a) as [l'|] eqn:L; [|discriminate].
      destruct (checked_madd hi vl a) as [h'|] eqn:H; [|discriminate].
      pose proof (checked_madd_exact _ _ _ _ L) as LE.
      pose proof (checked_madd_exact _ _ _ _ H) as HE. apply Z.leb_gt in S.
      assert (B' : l' <= z+a*sg v <= h') by nia.
      pose proof (IH _ _ _ _ sg _ R B' E) as P.
      change (l <= z + (a*sg v + linear sg xs) <= h). lia.
Qed.
Definition builder_static_range (ranges : nat -> option interval) (e : expr) : option interval :=
  builder_range_terms ranges (eterms e) (econst e) (econst e).
Theorem builder_static_range_sound : forall ranges e lo hi sg,
  range_valid ranges sg -> builder_static_range ranges e = Some (lo,hi) ->
  lo <= eval_e sg e <= hi.
Proof.
  intros ranges e lo hi sg R E. unfold builder_static_range in E.
  pose proof (builder_range_terms_sound ranges (eterms e) (econst e) (econst e) lo hi sg (econst e) R ltac:(lia) E) as B.
  unfold eval_e. lia.
Qed.

Example builder_minimum_subtraction :
  builder_subtract (mkE [(0%nat,-wide_limit)] 0) (mkE [(0%nat,-wide_limit)] 0)
  = Some (mkE [] 0).
Proof. vm_compute. reflexivity. Qed.
Example builder_scale_minimum_refused : builder_scaled (mkE [] (-wide_limit)) (-1) = None.
Proof. vm_compute. reflexivity. Qed.
Example builder_finish_overflow : builder_finish (mkE [] (wide_limit-1)) 1 = None.
Proof. vm_compute. reflexivity. Qed.
