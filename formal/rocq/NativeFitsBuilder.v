(* Checked Builder operations for representability. The optional expression
   distinguishes a genuinely nonlinear product from failure of checked Wide
   arithmetic. All successful rows retain their positions. *)
From Stdlib Require Import ZArith List Bool Lia.
From CppL Require Import Syntax Semantics Linear Certificate
  NativeBuilderArithmetic NativeBuilderMachine NativeBuilderRows NativeAtomicBuilder
  NativeSystemTransport NativeArithmeticCertificate.
Import ListNotations.
Local Open Scope Z_scope.

Lemma negated_expression_equiv : forall e e' neg,
  expr_equiv e e' -> machine_scaled e (-1) = Some neg -> expr_equiv neg (eneg e').
Proof.
  intros e e' neg V N sg. rewrite (machine_scaled_refines _ _ _ N sg), eval_escale, eval_eneg, (V sg). ring.
Qed.
Theorem native_bound_equiv : forall a b e e' w s out,
  builder_state_equiv a b -> expr_equiv e e' -> native_bound_rows a e w s = Some out ->
  builder_state_equiv out (bound b e' w s).
Proof.
  intros a b e e' [|w] s out R V E; cbn [native_bound_rows bound] in *.
  - inversion E; subst; exact R.
  - destruct (machine_scaled e (-1)) as [neg|] eqn:N; [|discriminate].
    destruct (native_constrain_row a neg (min_int (S w) s)) as [next|] eqn:C; [|discriminate].
    pose proof (negated_expression_equiv _ _ _ V N) as V'.
    pose proof (native_constrain_row_refines _ _ _ _ _ _ R V' C) as R'.
    eapply native_constrain_row_refines; [exact R'|exact V|exact E].
Qed.
Lemma finish_expression_equiv : forall e e' extra c,
  expr_equiv e e' -> machine_finish e extra = Some c -> constraint_equiv c (finish e' extra).
Proof.
  intros e e' extra c V E sg. rewrite (machine_finish_refines _ _ _ E sg).
  specialize (V sg). unfold Certificate.value, finish, eval_e in *. cbn [terms constant]. lia.
Qed.
Definition native_outside_rows (a : state) (e : expr) (w : nat) (s : bool) : option state :=
  match w with
  | O => native_constrain_row a (enone 0) 1
  | S _ => match machine_finish e (1-min_int w s) with
    | Some below => match machine_scaled e (-1) with
      | Some neg => option_map (fun above => with_disj a (below,above)) (machine_finish neg (max_int w s+1))
      | None => None end
    | None => None end end.
Theorem native_outside_equiv : forall a b e e' w s out,
  builder_state_equiv a b -> expr_equiv e e' -> native_outside_rows a e w s = Some out ->
  builder_state_equiv out (outside b e' w s).
Proof.
  intros a b e e' [|w] s out R V E; cbn [native_outside_rows outside] in *.
  - eapply native_constrain_row_refines; [exact R|intros sg; reflexivity|exact E].
  - destruct (machine_finish e (1-min_int (S w) s)) as [below|] eqn:B; [|discriminate].
    destruct (machine_scaled e (-1)) as [neg|] eqn:N; [|discriminate].
    destruct (machine_finish neg (max_int (S w) s+1)) as [above|] eqn:A; cbn [option_map] in E; [|discriminate].
    inversion E; subst out. apply builder_state_disjunction; [exact R|]. split; cbn [fst snd].
    + eapply finish_expression_equiv; eauto.
    + eapply finish_expression_equiv; [eapply negated_expression_equiv; eauto|exact A].
Qed.

Definition exact_expression_run (o : op) (l r : expr) : option (option expr) :=
  match o with
  | AddFits => match machine_scaled r (-1) with
    | Some neg => option_map (@Some expr) (machine_subtract l neg)
    | None => None end
  | SubFits => option_map (@Some expr) (machine_subtract l r)
  | _ => match eterms l,eterms r with
    | [],_ => option_map (@Some expr) (machine_scaled r (econst l))
    | _,[] => option_map (@Some expr) (machine_scaled l (econst r))
    | _,_ => Some None end end.
Definition optional_expr_equiv (x y : option expr) : Prop :=
  match x,y with Some a,Some b => expr_equiv a b | None,None => True | _,_ => False end.
Theorem exact_expression_refines : forall o l r result,
  exact_expression_run o l r = Some result -> optional_expr_equiv result (Linear.exact o l r).
Proof.
  intros o l r result E. destruct o; cbn [exact_expression_run Linear.exact] in *;
    try solve [destruct (eterms l), (eterms r);
      try solve [inversion E; exact I];
      match type of E with context [machine_scaled ?x ?k] =>
        destruct (machine_scaled x k) as [v|] eqn:V; cbn [option_map] in E; [|discriminate];
        inversion E; subst result; cbn [optional_expr_equiv]; now apply machine_scaled_refines
      end].
  - destruct (machine_scaled r (-1)) as [neg|] eqn:N; [|discriminate].
    destruct (machine_subtract l neg) as [v|] eqn:V; cbn [option_map] in E; [|discriminate].
    inversion E; subst result. intros sg. rewrite (machine_subtract_refines _ _ _ V sg), !eval_esub.
    rewrite (machine_scaled_refines _ _ _ N sg), eval_escale, eval_eneg. ring.
  - destruct (machine_subtract l r) as [v|] eqn:V; cbn [option_map] in E; [|discriminate].
    inversion E; subst result. now apply machine_subtract_refines.
Qed.

(* Relate static ranges of states with identical variable/range metadata. *)
Lemma equivalent_range_lookup : forall a b v,
  builder_state_equiv a b -> native_range_lookup a v = native_range_lookup b v.
Proof.
  intros a b v R. unfold native_range_lookup. rewrite (bs_vars a b R), (bs_ranges a b R). reflexivity.
Qed.
Lemma equivalent_range_fold : forall a b rows lohi,
  builder_state_equiv a b -> run_rows (range_step (native_range_lookup a)) rows lohi =
  run_rows (range_step (native_range_lookup b)) rows lohi.
Proof.
  intros a b rows. induction rows as [|[v k] rows IH]; intros [lo hi] R; cbn [run_rows]; [reflexivity|].
  assert (E : range_step (native_range_lookup a) (lo,hi) (v,k) =
              range_step (native_range_lookup b) (lo,hi) (v,k)).
  { cbn [range_step]. rewrite (equivalent_range_lookup a b v R). reflexivity. }
  rewrite E. destruct (range_step (native_range_lookup b) (lo,hi) (v,k)); [now apply IH|reflexivity].
Qed.
Lemma equivalent_static_range : forall a b e lo hi,
  builder_state_equiv a b -> machine_static_range (native_range_lookup a) e = Some (lo,hi) ->
  static_range b e = Some (lo,hi).
Proof.
  intros a b e lo hi R E. unfold machine_static_range in E.
  rewrite (equivalent_range_fold a b _ _ R) in E. eapply machine_static_range_refines; exact E.
Qed.
Fixpoint checked_extremes w s (xs : list (Z*Z)) : option bool :=
  match xs with [] => Some true | (x,y)::rest =>
    match checked_wide (x*y) with
    | Some z => if (min_int w s <=? z) && (z <=? max_int w s) then checked_extremes w s rest else Some false
    | None => if (w <=? 64)%nat then Some false else None end end.
(* A product checked Wide cannot hold lies outside every machine type. *)
Lemma unchecked_product_outside : forall w s z,
  (w <= 64)%nat -> checked_wide z = None -> (min_int w s <=? z) && (z <=? max_int w s) = false.
Proof.
  intros w s z W C. unfold checked_wide, fits_wide, ReplayLimits.wide in C.
  destruct ((- (2 ^ 127) <=? z) && (z <? 2 ^ 127)) eqn:F; [discriminate|].
  assert (Out : z < - 2 ^ 127 \/ 2 ^ 127 <= z).
  { apply andb_false_iff in F as [F|F]; [apply Z.leb_gt in F|apply Z.ltb_ge in F]; lia. }
  assert (P : 2 ^ Z.of_nat w <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia).
  assert (Q : 0 <= 2 ^ (Z.of_nat w - 1) <= 2 ^ 64).
  { split; [apply Z.pow_nonneg; lia|].
    destruct (Z.ltb_spec (Z.of_nat w - 1) 0) as [N|N].
    - rewrite Z.pow_neg_r by exact N. apply Z.pow_nonneg. lia.
    - apply Z.pow_le_mono_r; lia. }
  assert (B : 2 ^ 64 < 2 ^ 127) by (apply Z.pow_lt_mono_r; lia).
  assert (Lo : - 2 ^ 127 < min_int w s) by (unfold min_int; destruct s; cbv beta iota; lia).
  assert (Hi : max_int w s < 2 ^ 127) by (unfold max_int; destruct s; cbv beta iota; lia).
  destruct (Z.leb_spec (min_int w s) z), (Z.leb_spec z (max_int w s)); cbn [andb];
    first [reflexivity | exfalso; lia].
Qed.
Lemma checked_extremes_exact : forall w s xs r,
  checked_extremes w s xs = Some r ->
  r = forallb (fun xy => (min_int w s <=? fst xy * snd xy) && (fst xy * snd xy <=? max_int w s)) xs.
Proof.
  intros w s xs. induction xs as [|[x y] xs IH]; intros r E; cbn [checked_extremes forallb fst snd] in *.
  - congruence.
  - destruct (checked_wide (x*y)) as [z|] eqn:Z0.
    + apply checked_wide_exact in Z0 as [Z0 _]. subst z.
      destruct ((min_int w s <=? x*y) && (x*y <=? max_int w s)); [now apply IH|now inversion E].
    + destruct (Nat.leb_spec w 64) as [W|W]; [|discriminate].
      injection E as <-. now rewrite (unchecked_product_outside _ _ _ W Z0).
Qed.
(* Whether a variable of the expression is in no range by its construction: a
   multiple of 2^width, or a value of z no conversion recorded one. The native
   static_range() has no range for it, and product_always_fits() answers false. *)
Definition unranged a (e : expr) : bool :=
  existsb (fun row => match native_range_lookup a (fst row) with None => true | Some _ => false end) (eterms e).
Lemma unranged_no_range : forall a b ts lo hi, builder_state_equiv a b ->
  existsb (fun row => match native_range_lookup a (fst row) with None => true | Some _ => false end) ts = true ->
  range_terms b ts lo hi = None.
Proof.
  intros a b ts. induction ts as [|[v c] ts IH]; intros lo hi R E; cbn [existsb fst range_terms] in *; [discriminate|].
  rewrite (equivalent_range_lookup a b v R) in E.
  destruct (nth_error (svars b) v) as [x|] eqn:N; [|reflexivity].
  destruct (arole x) eqn:Role; [|reflexivity].
  destruct (var_range b v x) as [rg|] eqn:V; [|reflexivity].
  rewrite (native_range_lookup_refines _ _ _ N Role), V in E. cbn [orb] in E. now apply (IH _ _ R).
Qed.
Lemma unranged_product_fits : forall a b l r w s,
  builder_state_equiv a b -> unranged a l || unranged a r = true -> product_fits b l r w s = false.
Proof.
  intros a b l r w s R U. unfold product_fits, static_range. apply orb_true_iff in U as [U|U].
  - now rewrite (unranged_no_range _ _ _ _ _ R U).
  - rewrite (unranged_no_range _ _ _ _ _ R U). now destruct (range_terms b (eterms l) (econst l) (econst l)) as [[? ?]|].
Qed.
Definition product_fits_run a l r w s : option bool :=
  match machine_static_range (native_range_lookup a) l, machine_static_range (native_range_lookup a) r with
  | Some (l0,l1),Some (r0,r1) => checked_extremes w s [(l0,r0);(l0,r1);(l1,r0);(l1,r1)]
  | _,_ => if unranged a l || unranged a r then Some false else None end.
Theorem product_fits_run_refines : forall a b l r w s result,
  builder_state_equiv a b -> product_fits_run a l r w s = Some result -> result = product_fits b l r w s.
Proof.
  intros a b l r w s result R E. unfold product_fits_run in E.
  destruct (machine_static_range (native_range_lookup a) l) as [[l0 l1]|] eqn:L;
    [destruct (machine_static_range (native_range_lookup a) r) as [[r0 r1]|] eqn:RR|].
  - unfold product_fits. rewrite (equivalent_static_range _ _ _ _ _ R L), (equivalent_static_range _ _ _ _ _ R RR).
    apply checked_extremes_exact in E. exact E.
  - destruct (unranged a l || unranged a r) eqn:U; [|discriminate E].
    injection E as <-. symmetry. exact (unranged_product_fits _ _ _ _ w s R U).
  - destruct (unranged a l || unranged a r) eqn:U; [|discriminate E].
    injection E as <-. symmetry. exact (unranged_product_fits _ _ _ _ w s R U).
Qed.

Example unranged_product_does_not_fit :
  product_fits_run Linear.empty (evar 0) (evar 0) 8 false = Some false.
Proof. vm_compute. reflexivity. Qed.
Example overflowing_extremes_do_not_fit :
  checked_extremes 64 false [(0, 2^64-1); (2^64-1, 2^64-1)] = Some false.
Proof. vm_compute. reflexivity. Qed.
Example exact_sum_overflow_refused :
  exact_expression_run AddFits (enone (wide_limit-1)) (enone 1) = None.
Proof. vm_compute. reflexivity. Qed.
Example native_outside_add_rows :
  match native_outside_rows Linear.empty (evar 0) 8 true with
  | Some out => sdisj out = [({| terms := [(0%nat,1)]; constant := 129 |},
                              {| terms := [(0%nat,-1)]; constant := 128 |})]
  | None => False end.
Proof. vm_compute. reflexivity. Qed.
