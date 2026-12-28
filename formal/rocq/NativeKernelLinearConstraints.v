(* The members of the Builder in kernel/src/linear.cpp that add constraints. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Normalize Certificate Linear NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinearState NativeKernelLinear.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope exec_scope.

Abbreviation here name nth := ltac:(function_number "kernel/src/linear.cpp" name nth) (only parsing).
Abbreviation F_constraints := ltac:(kernel_symbol "constraints") (only parsing).
Abbreviation F_disjunctions := ltac:(kernel_symbol "disjunctions") (only parsing).

(* ------------------------------------------------------------------------ *)
(* The kernel's expressions against the model's.                            *)

Lemma coeff_scaled : forall l f w, coeff (map (fun r => (fst r, (snd r * f)%Z)) l) w = (coeff l w * f)%Z.
Proof.
  induction l as [|r l IH]; intros f w; cbn [map]; [reflexivity|].
  rewrite !coeff_cons, IH. cbn [fst snd]. destruct (Nat.eqb (fst r) w); ring.
Qed.

Lemma equiv_finish : forall rows k e x, expr_equiv rows k e ->
  {| terms := filter (fun r => negb (Z.eqb (snd r) 0)) rows; constant := (k + x)%Z |} = canonical (Linear.finish e x).
Proof.
  intros rows k e x (I & C & ->). unfold canonical, Linear.finish. cbn [terms constant]. f_equal.
  apply canon_of_totals; assumption.
Qed.

Lemma equiv_negated : forall rows k e, expr_equiv rows k e ->
  expr_equiv (filter (fun r => negb (Z.eqb (snd r) 0)) (map (fun r => (fst r, (snd r * -1)%Z)) rows)) (k * -1)%Z (eneg e).
Proof.
  intros rows k e (I & C & ->). split; [apply increasing_scale; exact I|]. split; [|unfold eneg; cbn [econst]; lia].
  intros w. rewrite coeff_filter, coeff_scaled. unfold eneg. cbn [eterms]. rewrite coeff_negated, C. lia.
Qed.

Lemma equiv_subtract : forall rows1 k1 e1 rows2 k2 e2, expr_equiv rows1 k1 e1 -> expr_equiv rows2 k2 e2 ->
  expr_equiv (subtract_rows rows2 rows1) (k1 - k2)%Z (esub e1 e2).
Proof.
  intros rows1 k1 e1 rows2 k2 e2 (I1 & C1 & ->) (I2 & C2 & ->).
  split; [apply increasing_subtract_rows; exact I1|]. split; [|reflexivity].
  intros w. rewrite coeff_subtract_rows, C1, C2, coeff_esub. reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* The Builder's cell, with one more constraint or disjunction.             *)

Lemma fetch_update_away : forall a c d p M, lookup a M = Some d -> root p <> a -> fetch (update a c M) p = fetch M p.
Proof.
  intros a c d p M Lk Ne. unfold fetch. rewrite (lookup_update a c (root p) M d Lk).
  destruct (Nat.eqb_spec (root p) a); [contradiction | reflexivity].
Qed.

Section Frames.
Variables (ds : list definition) (L : core_limits) (G : list ty).

(* builder_at, with the Builder's object written out. *)
Lemma builder_at_open : forall N c0 r St, builder_at N c0 ds L G r St ->
  exists g pc pl lv vars vt xt dt rt, lookup c0 N = Some (Cell g (enc_builder pc pl lv r vars St vt xt dt rt)) /\
    forall St' g', svars St' = svars St -> svarmap St' = svarmap St -> svalues St' = svalues St -> sdivs St' = sdivs St ->
      sranges St' = sranges St -> state_fits St' ->
      builder_at (update c0 (Cell g' (enc_builder pc pl lv r vars St' vt xt dt rt)) N) c0 ds L G r St'.
Proof.
  intros N c0 r St (g & b & pc & pl & lv & revision & q & first & t & before & after & Lk & Bo & Npc & Fpc & Cf & Npl & Fpl & Lf &
    Elv & Nq & Lb & Fq & Gs & Gf).
  destruct Bo as (hints & vt & xt & dt & rt & Hl & Eb & Vt & Xt & Dt & Rt & SF & TF & HF & Fb). subst b.
  do 9 eexists. split; [exact Lk|]. intros St' g' Ev Em Ex Ed Er SF'.
  exists g', (enc_builder pc pl lv r (map (fun p => enc_avar (fst p) (snd p)) (combine (svars St) hints)) St' vt xt dt rt),
    pc, pl, lv, revision, q, first, t, before, after.
  rewrite (lookup_update c0 _ c0 N _ Lk), Nat.eqb_refl.
  rewrite !(fetch_update_away c0 _ _ _ N Lk) by lia.
  split; [reflexivity|]. split; [|tauto].
  exists hints, vt, xt, dt, rt. rewrite Ev.
  unfold var_table, value_table, division_table, range_table in *. rewrite Em, Ex, Ed, Er. tauto.
Qed.

Lemma state_fits_cons : forall St c, state_fits St -> constraint_fits (canonical c) -> fits_size (S (List.length (scons St))) ->
  state_fits (with_cons St c).
Proof.
  intros St c (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9) Fc Room. unfold state_fits. cbn [with_cons svars scons sdisj].
  rewrite length_app. cbn [List.length]. rewrite Nat.add_comm.
  split; [exact A1 | split; [exact A2 | split; [apply every_app; assumption | split; [exact A4 | split; [exact Room | split; [exact A6 | split; [exact A7 | split; [apply (consistent_same St); auto | exact A9]]]]]]]].
Qed.

Lemma state_fits_disj : forall St d, state_fits St ->
  constraint_fits (canonical (fst d)) -> constraint_fits (canonical (snd d)) -> fits_size (S (List.length (sdisj St))) ->
  state_fits (with_disj St d).
Proof.
  intros St d (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9) F1 F2 Room. unfold state_fits. cbn [with_disj svars scons sdisj].
  rewrite length_app. cbn [List.length]. rewrite Nat.add_comm.
  split; [exact A1 | split; [exact A2 | split; [exact A3 | split; [apply every_app; [exact A4 | split; assumption] | split; [exact A5 | split; [exact Room | split; [exact A7 | split; [apply (consistent_same St); auto | exact A9]]]]]]]].
Qed.

Lemma builder_state_fits : forall N c0 r St, builder_at N c0 ds L G r St -> state_fits St.
Proof. intros N c0 r St (g & b & pc & pl & lv & _ & _ & _ & _ & _ & _ & _ & (hints & vt & xt & dt & rt & _ & _ & _ & _ & _ & _ & SF & _) & _). exact SF. Qed.

Lemma builder_at_cons : forall N c0 r St c, builder_at N c0 ds L G r St -> constraint_fits (canonical c) ->
  exists g pc pl lv vars vt xt dt rt, lookup c0 N = Some (Cell g (enc_builder pc pl lv r vars St vt xt dt rt)) /\
    forall g', fits_size (S (List.length (scons St))) ->
      builder_at (update c0 (Cell g' (enc_builder pc pl lv r vars (with_cons St c) vt xt dt rt)) N) c0 ds L G r (with_cons St c).
Proof.
  intros N c0 r St c B Fc. pose proof (builder_state_fits _ _ _ _ B) as SF.
  destruct (builder_at_open _ _ _ _ B) as (g & pc & pl & lv & vars & vt & xt & dt & rt & Lk & K).
  do 9 eexists. split; [exact Lk|]. intros g' Room. apply K; try reflexivity. apply state_fits_cons; assumption.
Qed.

Lemma builder_at_disj : forall N c0 r St d, builder_at N c0 ds L G r St ->
  constraint_fits (canonical (fst d)) -> constraint_fits (canonical (snd d)) ->
  exists g pc pl lv vars vt xt dt rt, lookup c0 N = Some (Cell g (enc_builder pc pl lv r vars St vt xt dt rt)) /\
    forall g', fits_size (S (List.length (sdisj St))) ->
      builder_at (update c0 (Cell g' (enc_builder pc pl lv r vars (with_disj St d) vt xt dt rt)) N) c0 ds L G r (with_disj St d).
Proof.
  intros N c0 r St d B F1 F2. pose proof (builder_state_fits _ _ _ _ B) as SF.
  destruct (builder_at_open _ _ _ _ B) as (g & pc & pl & lv & vars & vt & xt & dt & rt & Lk & K).
  do 9 eexists. split; [exact Lk|]. intros g' Room. apply K; try reflexivity. apply state_fits_disj; assumption.
Qed.

Lemma builder_at_extends : forall N M c0 r St, builder_at N c0 ds L G r St -> extends N M -> builder_at M c0 ds L G r St.
Proof.
  intros N M c0 r St (g & b & pc & pl & lv & revision & q & first & t & before & after & Lk & Bo & Npc & Fpc & Cf & Npl & Fpl & Lf &
    Elv & Nq & Lb & Fq & Gs & Gf) X.
  exists g, b, pc, pl, lv, revision, q, first, t, before, after. split; [apply X, Lk|].
  split; [exact Bo|]. split; [exact Npc|]. split; [eapply fetch_extends; eassumption|]. split; [exact Cf|].
  split; [exact Npl|]. split; [eapply fetch_extends; eassumption|]. split; [exact Lf|]. split; [exact Elv|].
  split; [exact Nq|]. split; [exact Lb|]. split; [eapply fetch_extends; eassumption|]. tauto.
Qed.

(* The cells of a callee, above the Builder's, are gone. *)
Lemma builder_at_pop : forall a c M c0 r St, builder_at ((a, c) :: M) c0 ds L G r St -> c0 < a -> builder_at M c0 ds L G r St.
Proof.
  intros a c M c0 r St (g & b & pc & pl & lv & revision & q & first & t & before & after & Lk & Bo & Npc & Fpc & Cf & Npl & Fpl & Lf &
    Elv & Nq & Lb & Fq & Gs & Gf) Ha.
  cbn [lookup] in Lk. destruct (Nat.eqb_spec c0 a); [lia|].
  rewrite fetch_there in Fpc, Fpl, Fq by lia.
  exists g, b, pc, pl, lv, revision, q, first, t, before, after. tauto.
Qed.

(* The Builder's level. *)
Lemma builder_level : forall N c0 r St, builder_at N c0 ds L G r St -> level_at N c0 r.
Proof.
  intros N c0 r St (g & b & pc & pl & lv & _ & _ & _ & _ & _ & _ & Lk & (hints & vt & xt & dt & rt & _ & -> & _) & _).
  unfold level_at. rewrite (fetch_cell_path _ _ _ _ _ Lk). reflexivity.
Qed.
Lemma level_there : forall a c M c0 r, c0 <> a -> level_at ((a, c) :: M) c0 r <-> level_at M c0 r.
Proof. intros a c M c0 r H. unfold level_at. rewrite fetch_there by exact H. reflexivity. Qed.
Lemma level_of_cell : forall M c0 g v r, lookup c0 M = Some (Cell g v) ->
  path_get [PField F_fuel_; PField F_remaining_] v = Some (VInt (KU 32) (Z.of_nat r)) -> level_at M c0 r.
Proof. intros M c0 g v r Lk H. unfold level_at. rewrite (fetch_cell_path _ _ _ _ _ Lk). exact H. Qed.

(* A call of a member, by its specification. *)
Lemma wp_member : forall refuse i args M m c0 r t good (Q : state -> rv -> Prop) (E : state -> exception_kind -> Prop),
  member_call_at ds L G refuse i args M m c0 r t good ->
  (forall cell u v St', memory u = update c0 cell M -> m <= next u -> builder_at (memory u) c0 ds L G r St' -> good v St' ->
     Q u (RVal (VExp t (RClass C_CoreError) true v))) ->
  (forall cell u v, memory u = update c0 cell M -> m <= next u -> core_error v -> level_at (memory u) c0 r ->
     Q u (RVal (VExp t (RClass C_CoreError) false v))) ->
  (forall cell u e, memory u = update c0 cell M -> m <= next u -> only_allocation e -> level_at (memory u) c0 r -> E u e) ->
  wp (kernel refuse i (RLoc (at_cell c0) :: args)) Q E (State M m).
Proof.
  intros refuse i args M m c0 r t good Q E W HQ HR HE. eapply wp_mono; [exact W | |]; cbv beta.
  - intros u res (cell & Em & Hn & [(v & St' & -> & B & Gd) | (v & -> & Ce & Lv)]); eauto.
  - intros u e (cell & Em & Hn & X & Lv). eauto.
Qed.

End Frames.

Lemma wide_wrap : forall x, fits_wide x ->
  ((x + 170141183460469231731687303715884105728) mod 340282366920938463463374607431768211456 -
   170141183460469231731687303715884105728)%Z = x.
Proof.
  intros x H. unfold fits_wide in H. change (2 ^ 127)%Z with 170141183460469231731687303715884105728%Z in H.
  rewrite Z.mod_small by lia. lia.
Qed.

(* The ends of a member: the Builder as it was, with an error; or the Builder
   with the model's next state. *)
Ltac same_cell := first [reflexivity | symmetry; apply update_self; eassumption].
(* The Builder's level, by its cell or by what is known of the store below the newest cells. *)
Ltac level_here := cbn [memory]; repeat rewrite level_there by lia; repeat rewrite level_there in * by lia; first
  [ assumption
  | match goal with H : builder_at ?M ?c0 _ _ _ ?r _ |- level_at _ ?c0 ?r =>
      let X := fresh "X" in pose proof (builder_level _ _ _ _ _ _ _ H) as X; repeat rewrite level_there in X by lia; exact X end
  | eapply level_of_cell; [lookup_tac | reflexivity] ].
Ltac unchanged := cbn [memory next] in *; rewrite ?update_update in *; lazymatch goal with |- exists c, _ = update _ c _ /\ _ /\ only_allocation _ /\ _ =>
  eexists; split; [same_cell | split; [lia | split; [first [reflexivity | assumption] | level_here]]] end.
Ltac failed := cbn [memory next] in *; rewrite ?update_update in *; lazymatch goal with |- exists c, _ = update _ c _ /\ _ /\ (_ \/ _) =>
  eexists; split; [same_cell | split; [lia | right; eexists; split; [reflexivity | split; [
    eexists _, _; refine (conj _ eq_refl); first [eassumption | lia] | level_here]]]] end.

(* The new object, written as the step tactic computes it. *)
Lemma enc_builder_cons : forall pc pl lv r vars St c vt xt dt rt,
  enc_builder pc pl lv r vars (with_cons St c) vt xt dt rt =
  VObj C_Builder
    [(F_context_, VRef pc); (F_locals_, lv); (F_limits_, VRef pl); (F_fuel_, enc_fuel r);
     (F_system_, VObj C_ArithmeticSystem
        [(F_variables, VVec (RClass C_ArithmeticVariable) vars);
         (F_constraints, VVec (RClass C_LinearConstraint) (map enc_constraint (map canonical (scons St)) ++ [enc_constraint (canonical c)]));
         (F_disjunctions, VVec (RVec (RClass C_LinearConstraint)) (map enc_disjunction (map canonical_pair (sdisj St))))]);
     (F_variables_, VMap (Some C_TypedTermOrder) (RClass C_TypedTerm) (RInt (KU 32)) (map var_row vt));
     (F_values_, VMap (Some C_TypedTermOrder) (RClass C_TypedTerm) (RClass C_Expression) (map value_row xt));
     (F_divisions_, VMap (Some C_TypedTermOrder) (RClass C_TypedTerm) (RInt KBool) (map division_row dt));
     (F_ranges_, VMap None (RInt (KU 32)) (RPair (RInt (KI 128)) (RInt (KI 128))) (map range_row rt))].
Proof. intros. unfold enc_builder, enc_system. cbn [with_cons scons sdisj]. rewrite !map_app. reflexivity. Qed.
Lemma enc_builder_disj : forall pc pl lv r vars St d vt xt dt rt,
  enc_builder pc pl lv r vars (with_disj St d) vt xt dt rt =
  VObj C_Builder
    [(F_context_, VRef pc); (F_locals_, lv); (F_limits_, VRef pl); (F_fuel_, enc_fuel r);
     (F_system_, VObj C_ArithmeticSystem
        [(F_variables, VVec (RClass C_ArithmeticVariable) vars);
         (F_constraints, VVec (RClass C_LinearConstraint) (map enc_constraint (map canonical (scons St))));
         (F_disjunctions, VVec (RVec (RClass C_LinearConstraint))
            (map enc_disjunction (map canonical_pair (sdisj St)) ++
             [VVec (RClass C_LinearConstraint) [enc_constraint (canonical (fst d)); enc_constraint (canonical (snd d))]]))]);
     (F_variables_, VMap (Some C_TypedTermOrder) (RClass C_TypedTerm) (RInt (KU 32)) (map var_row vt));
     (F_values_, VMap (Some C_TypedTermOrder) (RClass C_TypedTerm) (RClass C_Expression) (map value_row xt));
     (F_divisions_, VMap (Some C_TypedTermOrder) (RClass C_TypedTerm) (RInt KBool) (map division_row dt));
     (F_ranges_, VMap None (RInt (KU 32)) (RPair (RInt (KI 128)) (RInt (KI 128))) (map range_row rt))].
Proof. intros. unfold enc_builder, enc_system. cbn [with_disj scons sdisj]. rewrite !map_app. reflexivity. Qed.

(* ------------------------------------------------------------------------ *)
(* constrain.                                                               *)

Lemma constrain_at : forall ds L G N n c0 r St a e b l x refuse,
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> expression_at N c0 a e -> gives N b (VInt l x) -> apart c0 b ->
  fits_wide x ->
  member_call_at ds L G refuse (here "Builder::constrain" 0) [a; b] N n c0 r RUnit
    (fun v S2 => v = VUnit /\ S2 = Linear.constrain St e x).
Proof.
  intros ds L G N n c0 r St a e b l x refuse B C0 BA (rows & k & A & Ap & E & R & K) Bb Abb Kx.
  pose proof (builder_state_fits ds L G _ _ _ _ BA) as SF.
  destruct (builder_at_open ds L G _ _ _ _ BA) as (g & pc & pl & lv & vars & vt & xt & dt & rt & Lk & Kb).
  unfold enc_builder, enc_system in Lk.
  unfold member_call_at. enter. unfold located. cbv beta iota.
  destruct a as [va|pa|pa]; cbn [gives apart] in A, Ap; [subst va | | destruct A].
  all: destruct b as [vb|pb|pb]; cbn [gives apart] in Bb, Abb; [subst vb | | destruct Bb].
  all: go.
  all: rewrite ?wide_wrap by exact Kx.
  all: go.
  all: try unchanged.
  all: destruct Y as [(cc & -> & (Ec & Fc)) | (ee & -> & (kk & ss & Hk & ->))]; go.
  all: try unchanged.
  all: try failed.
  all: rewrite (equiv_finish rows k e x E) in Ec; subst cc.
  all: assert (Cf : constraint_fits (canonical (Linear.finish e x)))
         by (rewrite <- (equiv_finish rows k e x E); apply canonical_fits; [apply E | exact R | exact Fc]).
  all: pose proof (Kb (with_cons St (Linear.finish e x)) (S g) eq_refl eq_refl eq_refl eq_refl eq_refl
         (state_fits_cons St _ SF Cf ltac:(assumption))) as Kc; rewrite enc_builder_cons in Kc.
  all: eexists; split; [reflexivity | split; [lia | left; exists VUnit, (with_cons St (Linear.finish e x))]].
  all: split; [reflexivity | split; [exact Kc | split; reflexivity]].
Qed.

(* ------------------------------------------------------------------------ *)
(* before.                                                                  *)

(* After the last member call: the Builder it left, with its result. *)
Ltac settled :=
  repeat match goal with Hb : builder_at ((?a, _) :: _) ?c0 _ _ _ _ _ |- _ => apply builder_at_pop in Hb; [|lia] end;
  cbn [memory next] in *; rewrite ?update_update in *; first
  [ match goal with Hb : builder_at _ _ _ _ _ _ ?S2, Hg : ?v = VUnit /\ ?S2 = _ |- _ =>
      destruct Hg as [-> ->]; eexists; split; [reflexivity | split; [lia | left; do 2 eexists;
        split; [reflexivity | split; [exact Hb | split; reflexivity]]]] end
  | match goal with Hc : core_error ?v |- _ => let k := fresh "k" in let s := fresh "s" in let Hk := fresh "Hk" in
      destruct Hc as (k & s & Hk & ->); failed end ].

Lemma before_at : forall ds L G N n c0 r St a b c e1 e2 l m refuse,
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> expression_at N c0 a e1 -> expression_at N c0 b e2 ->
  gives N c (VInt l m) -> apart c0 c -> fits_wide m ->
  member_call_at ds L G refuse (here "Builder::before" 0) [a; b; c] N n c0 r RUnit
    (fun v S2 => v = VUnit /\ S2 = Linear.before St e1 e2 m).
Proof.
  intros ds L G N n c0 r St a b c e1 e2 l m refuse B C0 BA (rows1 & k1 & A & Ap & E1 & R1 & K1)
    (rows2 & k2 & Bb & Abb & E2 & R2 & K2) Cc Acc Km.
  destruct (builder_at_open ds L G _ _ _ _ BA) as (g & pc & pl & lv & vars & vt & xt & dt & rt & Lk & _).
  pose proof E1 as [I1 _]. pose proof E2 as [I2 _].
  unfold member_call_at. enter. unfold located. cbv beta iota.
  destruct a as [va|pa|pa]; cbn [gives apart] in A, Ap; [subst va | | destruct A].
  all: destruct b as [vb|pb|pb]; cbn [gives apart] in Bb, Abb; [subst vb | | destruct Bb].
  all: destruct c as [vc|pc'|pc']; cbn [gives apart] in Cc, Acc; [subst vc | | destruct Cc].
  all: go.
  all: rewrite ?wide_wrap by exact Km.
  all: go.
  all: try unchanged.
  all: destruct Y as [(d & -> & (Ed & Ek & ID & RD & KD)) | (ee & -> & (kk & ss & Hk & ->))]; go.
  all: try unchanged.
  all: try failed.
  all: eapply (wp_member ds L G); [eapply (constrain_at ds L G _ _ c0 r St _ (esub e1 e2) _ _ m); [below_tac | lia
         | eapply builder_at_extends; [exact BA | extends_tac] | | | | exact Km] | | |].
  all: try (unfold expression_at; exists (fst d), (snd d);
    split; [cbn [gives]; unfold extend, at_cell; cbn [root version path List.app is_dynamic]; fetch_tac|];
    split; [unfold extend, at_cell; cbn [apart root version path List.app is_dynamic]; lia|];
    split; [rewrite Ed, Ek; apply equiv_subtract; assumption | split; assumption]).
  all: rewrite ?wide_wrap by exact Km.
  all: try gives_tac.
  all: try (cbn [apart root at_cell]; first [lia | exact I]).
  all: intros cell [Mu nu]; cbn [memory next]; intros.
  all: subst Mu; rewrite !update_cons in * by lia.
  all: go.
  all: try unchanged.
  all: settled.
Qed.

(* ------------------------------------------------------------------------ *)
(* equal.                                                                   *)

Lemma fetch_root_below : forall n M p v, below n M -> fetch M p = Some v -> root p < n.
Proof. intros n M p v B F. unfold fetch in F. destruct (lookup (root p) M) as [c|] eqn:E; [exact (B _ _ E) | discriminate]. Qed.

(* Premises of a member call made from a member. *)
Ltac builder_here := match goal with H : builder_at _ ?c0 _ _ _ _ _ |- builder_at _ ?c0 _ _ _ _ _ =>
  first [exact H | eapply builder_at_extends; [exact H | extends_tac]] end.
Ltac apart_here := cbn [apart root at_cell extend is_dynamic version path List.app]; first [exact Logic.I | assumption | lia].
(* A caller's object, read past the cells above it and the Builder's update. *)
Ltac fetch_away := match goal with Lk : lookup ?c0 ?N = Some _ |- fetch _ ?p = Some _ =>
  repeat rewrite fetch_there by (cbn [root at_cell]; lia); rewrite (fetch_update_away _ _ _ _ _ Lk) by (first [assumption | lia]);
  first [eassumption | fetch_tac] end.
Ltac gives_arg := first [gives_tac | cbn [gives]; unfold extend, at_cell; cbn [root version path List.app is_dynamic]; fetch_tac
  | cbn [gives]; fetch_away].
Ltac expression_here := unfold expression_at; do 2 eexists;
  split; [gives_arg|];
  split; [apart_here|]; split; [eassumption | split; eassumption].
Ltac call_side := first [below_tac | lia | builder_here | expression_here | gives_arg | apart_here
  | unfold fits_wide; lia | assumption].
(* After a member call: the callee's Builder, the caller's cells above it. *)
Ltac after_call := let Mu := fresh "Mu" in let nu := fresh "nu" in
  intros ? [Mu nu]; cbn [memory next]; intros; subst Mu; rewrite ?update_cons in * by lia; rewrite ?update_update in *.

Lemma equal_at : forall ds L G N n c0 r St a b e1 e2 refuse,
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> expression_at N c0 a e1 -> expression_at N c0 b e2 ->
  member_call_at ds L G refuse (here "Builder::equal" 0) [a; b] N n c0 r RUnit
    (fun v S2 => v = VUnit /\ S2 = Linear.equal St e1 e2).
Proof.
  intros ds L G N n c0 r St a b e1 e2 refuse B C0 BA X1 X2.
  pose proof X1 as (rows1 & k1 & A & Ap & E1 & R1 & K1). pose proof X2 as (rows2 & k2 & Bb & Abb & E2 & R2 & K2).
  destruct (builder_at_open ds L G _ _ _ _ BA) as (g & pc & pl & lv & vars & vt & xt & dt & rt & Lk & _).
  unfold member_call_at. enter. unfold located. cbv beta iota.
  destruct a as [va|pa|pa]; cbn [gives apart] in A, Ap; [subst va | | destruct A].
  all: destruct b as [vb|pb|pb]; cbn [gives apart] in Bb, Abb; [subst vb | | destruct Bb].
  all: clear X1 X2.
  all: try pose proof (fetch_root_below _ _ _ _ B A). all: try pose proof (fetch_root_below _ _ _ _ B Bb).
  all: go.
  all: eapply (wp_member ds L G); [eapply (before_at ds L G _ _ c0 r St _ _ _ e1 e2 _ 0%Z); call_side | | |].
  all: after_call.
  all: go.
  all: try unchanged.
  all: try settled.
  all: lazymatch goal with H : _ = VUnit /\ ?S = _ |- _ => destruct H as [-> ->] end.
  all: eapply (wp_member ds L G); [eapply (before_at ds L G _ _ c0 r (Linear.before St e1 e2 0) _ _ _ e2 e1 _ 0%Z); call_side | | |].
  all: after_call.
  all: go.
  all: try unchanged.
  all: try settled.
  all: idtac.
Qed.

(* A part of a local below the top cell. *)
Ltac part_below := lazymatch goal with |- wp (part _ _) _ _ _ =>
  eapply wp_part_at; [cbn [root memory at_cell]; lookup_tac | reflexivity
                     | cbn [extend is_dynamic root version path at_cell generation List.app]; cbv beta iota] end.
Ltac deep := repeat first [step | part_below].

Lemma differ_at : forall ds L G N n c0 r St a b e1 e2 refuse,
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> expression_at N c0 a e1 -> expression_at N c0 b e2 ->
  member_call_at ds L G refuse (here "Builder::differ" 0) [a; b] N n c0 r RUnit
    (fun v S2 => v = VUnit /\ S2 = Linear.differ St e1 e2).
Proof.
  intros ds L G N n c0 r St a b e1 e2 refuse B C0 BA X1 X2.
  pose proof X1 as (rows1 & k1 & A & Ap & E1 & R1 & K1). pose proof X2 as (rows2 & k2 & Bb & Abb & E2 & R2 & K2).
  pose proof (builder_state_fits ds L G _ _ _ _ BA) as SF.
  destruct (builder_at_open ds L G _ _ _ _ BA) as (g & pc & pl & lv & vars & vt & xt & dt & rt & Lk & Kb).
  unfold enc_builder, enc_system in Lk.
  unfold member_call_at. enter. unfold located. cbv beta iota.
  destruct a as [va|pa|pa]; cbn [gives apart] in A, Ap; [subst va | | destruct A].
  all: destruct b as [vb|pb|pb]; cbn [gives apart] in Bb, Abb; [subst vb | | destruct Bb].
  all: clear X1 X2.
  all: go.
  all: try unchanged.
  all: destruct Y as [(d1 & -> & (Ed1 & Fd1)) | (ee & -> & (kk & ss & Hk & ->))]; go.
  all: try unchanged.
  all: try failed.
  all: destruct Y as [(d2 & -> & (Ed2 & Fd2)) | (ee & -> & (kk & ss & Hk & ->))]; go.
  all: try unchanged.
  all: try failed.
  all: deep.
  all: try unchanged.
  all: subst d1 d2.
  all: pose proof (Kb (Linear.differ St e1 e2) (S g) eq_refl eq_refl eq_refl eq_refl eq_refl
         (state_fits_disj St (Linear.finish (esub e1 e2) 1, Linear.finish (esub e2 e1) 1) SF Fd1 Fd2 ltac:(assumption))) as Kc; unfold Linear.differ in Kc; rewrite enc_builder_disj in Kc.
  all: cbn [memory next] in *; rewrite ?update_update in *.
  all: eexists; split; [reflexivity | split; [lia | left; exists VUnit, (Linear.differ St e1 e2)]].
  all: split; [reflexivity | split; [exact Kc | split; reflexivity]].
Qed.

(* ------------------------------------------------------------------------ *)
(* bound and outside.                                                       *)

Lemma type_width : forall w s, int_ty_ok w s = true -> fits_width w.
Proof.
  intros w s Ok. unfold int_ty_ok, int_ok in Ok. unfold fits_width.
  apply orb_true_iff in Ok. destruct Ok as [Ok|Ok]; apply andb_true_iff in Ok; destruct Ok as [O1 O2].
  - apply Nat.leb_le in O2. lia.
  - apply Nat.eqb_eq in O1. subst w. cbn. lia.
Qed.

Lemma type_machine : forall w s, int_ty_ok w (s : bool) = true -> w <> 0 -> machine_width w.
Proof.
  intros w s Ok Nz. unfold int_ty_ok, int_ok in Ok. unfold machine_width.
  apply orb_true_iff in Ok. destruct Ok as [Ok|Ok]; apply andb_true_iff in Ok; destruct Ok as [O1 O2].
  - apply Nat.leb_le in O1, O2. lia.
  - apply Nat.eqb_eq in O1. contradiction.
Qed.

Lemma bounds_wide : forall w s, machine_width w ->
  (-9223372036854775808 <= min_int w s <= 0 /\ 0 <= max_int w s < 18446744073709551616)%Z.
Proof.
  intros w s W. pose proof (machine_powers w W) as (P1 & P2). unfold min_int, max_int. destruct s; lia.
Qed.

(* A call that leaves the Builder as it was. *)
Ltac kept Hb := cbn [memory next] in *; eexists; split; [same_cell | split;
  [lia | left; do 2 eexists; split; [reflexivity | split; [exact Hb | split; reflexivity]]]].
(* The result of a member call, opened so that it can be copied. *)
Ltac opened := first
  [ lazymatch goal with H : _ = VUnit /\ _ = _ |- _ => destruct H as [-> ->] end
  | lazymatch goal with Hc : core_error _ |- _ =>
      let k := fresh "k" in let s := fresh "s" in let Hk := fresh "Hk" in destruct Hc as (k & s & Hk & ->) end
  | idtac ].
(* An argument of the caller, read past the Builder's update. *)
Ltac fetch_kept := match goal with
  Lk : lookup ?c0 ?N = Some _, Ne : root ?p <> ?c0, F : fetch ?N ?p = Some _ |- context [update ?c0 ?c ?N] =>
    let F' := fresh F in pose proof (eq_trans (fetch_update_away c0 c _ p N Lk Ne) F) as F'; clear F end.
Ltac below_kept := match goal with
  B : below ?n ?N, Lk : lookup ?c0 ?N = Some _ |- context [update ?c0 ?c ?N] =>
    let B' := fresh B in pose proof (below_update n c0 c N B) as B' end.
(* Arguments of the caller after a member call. *)
Ltac kept_args := repeat fetch_kept; try below_kept.
(* The Builder, under cells pushed since the call that left it. *)
Ltac builder_on := match goal with H : builder_at ?M ?c0 _ _ _ _ _ |- builder_at ((?a, _) :: ?M) ?c0 _ _ _ _ _ =>
  eapply builder_at_extends; [exact H | apply (extends_cons M M a _ a); [apply extends_refl | below_tac | lia]] end.
Ltac call_here := first [builder_on | call_side].

Lemma bound_at : forall ds L G N n c0 r St a e b w s refuse,
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> expression_at N c0 a e ->
  gives N b (enc_int w (sign_number s)) -> apart c0 b -> int_ty_ok w s = true ->
  member_call_at ds L G refuse (here "Builder::bound" 0) [a; b] N n c0 r RUnit
    (fun v S2 => v = VUnit /\ S2 = Linear.bound St e w s).
Proof.
  intros ds L G N n c0 r St a e b w s refuse B C0 BA X Bb Abb Ok.
  pose proof X as (rows & k & A & Ap & E & R & K).
  pose proof (proj1 E) as Inc.
  pose proof (type_width w s Ok) as Fw.
  destruct (builder_at_open ds L G _ _ _ _ BA) as (g & pc & pl & lv & vars & vt & xt & dt & rt & Lk & _).
  destruct w as [|w'].
  - unfold member_call_at. enter. unfold located. cbv beta iota.
    destruct a as [va|pa|pa]; cbn [gives apart] in A, Ap; [subst va | | destruct A].
    all: destruct b as [vb|pb|pb]; cbn [gives apart] in Bb, Abb; [subst vb | | destruct Bb].
    all: clear X.
    all: go.
    all: try unchanged.
    all: kept BA.
  - pose proof (type_machine (S w') s Ok ltac:(lia)) as W.
    pose proof (bounds_wide (S w') s W) as Bw.
    assert (Mt : machine (S w') (sign_number s) = true).
    { unfold machine_width in W. unfold machine, int_ok. apply andb_true_iff. split; [|destruct s; reflexivity].
      apply andb_true_iff. split; apply Nat.leb_le; lia. }
    unfold member_call_at. enter. unfold located. cbv beta iota.
    destruct a as [va|pa|pa]; cbn [gives apart] in A, Ap; [subst va | | destruct A].
    all: destruct b as [vb|pb|pb]; cbn [gives apart] in Bb, Abb; [subst vb | | destruct Bb].
    all: clear X.
    all: try pose proof (fetch_root_below _ _ _ _ B A).
    all: try pose proof (fetch_root_below _ _ _ _ B Bb).
    all: go.
    all: try unchanged.
    all: rewrite Mt.
    all: go.
    all: try unchanged.
    all: destruct Y as [(d & -> & (Ed & Ek & RD & KD)) | (ee & -> & (kk & ss & Hk & ->))]; go.
    all: try unchanged.
    all: try failed.
    all: assert (En : expr_equiv (fst d) (snd d) (eneg e)) by (rewrite Ed, Ek; apply equiv_negated; exact E).
    all: eapply (wp_member ds L G); [eapply (constrain_at ds L G _ _ c0 r St _ (eneg e) _ _ (min_int (S w') s)); call_side | | |].
    all: after_call.
    all: try unchanged.
    all: opened.
    all: kept_args.
    all: assert (Tf : in_kind (KI 128) (max_int (S w') s * -1) = true) by (apply wide_in_kind; unfold fits_wide; lia).
    all: repeat (rewrite ?Tf, ?(convert_in_kind _ _ Tf); step).
    all: try unchanged.
    all: try failed.
    all: replace (max_int (S w') s * -1)%Z with (- max_int (S w') s)%Z by lia.
    all: eapply (wp_member ds L G);
      [eapply (constrain_at ds L G _ _ c0 r (Linear.constrain St (eneg e) (min_int (S w') s)) _ e _ _ (- max_int (S w') s));
       call_here | | |].
    all: after_call.
    all: go.
    all: try unchanged.
    all: settled.
Qed.

Lemma equiv_none : expr_equiv [] 0 (enone 0).
Proof. split; [constructor | split; reflexivity]. Qed.

(* Places of parts, written out for the kernel's specifications. *)
Ltac flat_places := repeat match goal with |- context [extend ?g ?p ?st] =>
  let q := eval unfold extend, is_dynamic, at_cell in (extend g p st) in
  let q := eval cbn [root version path List.app] in q in progress change (extend g p st) with q end.

Lemma outside_at : forall ds L G N n c0 r St a e b w s refuse,
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> expression_at N c0 a e ->
  gives N b (enc_int w (sign_number s)) -> apart c0 b -> int_ty_ok w s = true ->
  member_call_at ds L G refuse (here "Builder::outside" 0) [a; b] N n c0 r RUnit
    (fun v S2 => v = VUnit /\ S2 = Linear.outside St e w s).
Proof.
  intros ds L G N n c0 r St a e b w s refuse B C0 BA X Bb Abb Ok.
  pose proof X as (rows & k & A & Ap & E & R & K).
  pose proof (proj1 E) as Inc.
  pose proof (type_width w s Ok) as Fw.
  pose proof (builder_state_fits ds L G _ _ _ _ BA) as SF.
  destruct (builder_at_open ds L G _ _ _ _ BA) as (g & pc & pl & lv & vars & vt & xt & dt & rt & Lk & Kb).
  destruct w as [|w'].
  - destruct s; [|discriminate Ok].
    pose proof equiv_none as En.
    unfold member_call_at. enter. unfold located. cbv beta iota.
    destruct a as [va|pa|pa]; cbn [gives apart] in A, Ap; [subst va | | destruct A].
    all: destruct b as [vb|pb|pb]; cbn [gives apart] in Bb, Abb; [subst vb | | destruct Bb].
    all: clear X.
    all: try pose proof (fetch_root_below _ _ _ _ B A).
    all: try pose proof (fetch_root_below _ _ _ _ B Bb).
    all: go.
    all: try unchanged.
    all: eapply (wp_member ds L G); [eapply (constrain_at ds L G _ _ c0 r St _ (enone 0) _ _ 1%Z) | | |].
    all: try (exists [], 0%Z; split; [reflexivity | split; [exact Logic.I | split; [exact En | split;
           [first [exact Logic.I | constructor | cbn; tauto] | unfold fits_wide; lia]]]]).
    all: try call_here.
    all: after_call.
    all: go.
    all: try unchanged.
    all: settled.
  - pose proof (type_machine (S w') s Ok ltac:(lia)) as W.
    pose proof (bounds_wide (S w') s W) as Bw.
    assert (T1 : in_kind (KI 128) (1 - min_int (S w') s) = true) by (apply wide_in_kind; unfold fits_wide; lia).
    assert (T2 : in_kind (KI 128) (max_int (S w') s + 1) = true) by (apply wide_in_kind; unfold fits_wide; lia).
    assert (F1 : fits_wide (1 - min_int (S w') s)) by (unfold fits_wide; lia).
    assert (F2 : fits_wide (max_int (S w') s + 1)) by (unfold fits_wide; lia).
    unfold member_call_at. enter. unfold located. cbv beta iota.
    destruct a as [va|pa|pa]; cbn [gives apart] in A, Ap; [subst va | | destruct A].
    all: destruct b as [vb|pb|pb]; cbn [gives apart] in Bb, Abb; [subst vb | | destruct Bb].
    all: clear X.
    all: try pose proof (fetch_root_below _ _ _ _ B A).
    all: try pose proof (fetch_root_below _ _ _ _ B Bb).
    all: repeat (rewrite ?T1, ?T2, ?(convert_in_kind _ _ T1), ?(convert_in_kind _ _ T2); flat_places; step).
    all: try unchanged.
    all: destruct Y as [(c1 & -> & (Ec1 & Fc1)) | (ee & -> & (kk & ss & Hk & ->))].
    all: repeat (rewrite ?T1, ?T2, ?(convert_in_kind _ _ T1), ?(convert_in_kind _ _ T2); flat_places; step).
    all: try unchanged.
    all: try failed.
    all: destruct Y as [(d & -> & (Ed & Ek & RD & KD)) | (ee & -> & (kk & ss & Hk & ->))].
    all: repeat (rewrite ?T1, ?T2, ?(convert_in_kind _ _ T1), ?(convert_in_kind _ _ T2); flat_places; step).
    all: try unchanged.
    all: try failed.
    all: destruct Y as [(c2 & -> & (Ec2 & Fc2)) | (ee & -> & (kk & ss & Hk & ->))].
    all: repeat (rewrite ?T1, ?T2, ?(convert_in_kind _ _ T1), ?(convert_in_kind _ _ T2); flat_places; step).
    all: try unchanged.
    all: try failed.
    all: deep.
    all: try unchanged.
    all: rewrite (equiv_finish rows k e _ E) in Ec1; subst c1.
    all: assert (En : expr_equiv (fst d) (snd d) (eneg e)) by (rewrite Ed, Ek; apply equiv_negated; exact E).
    all: rewrite (equiv_finish (fst d) (snd d) (eneg e) _ En) in Ec2; subst c2.
    all: assert (Cf1 : constraint_fits (canonical (Linear.finish e (1 - min_int (S w') s))))
           by (rewrite <- (equiv_finish rows k e _ E); apply canonical_fits; [exact Inc | exact R | exact Fc1]).
    all: assert (Cf2 : constraint_fits (canonical (Linear.finish (eneg e) (max_int (S w') s + 1))))
           by (rewrite <- (equiv_finish (fst d) (snd d) (eneg e) _ En); apply canonical_fits; [apply En | exact RD | exact Fc2]).
    all: pose proof (Kb (with_disj St (Linear.finish e (1 - min_int (S w') s), Linear.finish (eneg e) (max_int (S w') s + 1)))
           (S g) eq_refl eq_refl eq_refl eq_refl eq_refl
           (state_fits_disj St (Linear.finish e (1 - min_int (S w') s), Linear.finish (eneg e) (max_int (S w') s + 1))
              SF Cf1 Cf2 ltac:(assumption))) as Kc.
    all: rewrite enc_builder_disj in Kc.
    all: cbn [memory next] in *; rewrite ?update_update in *.
    all: eexists; split; [reflexivity | split; [lia | left; exists VUnit, (Linear.outside St e (S w') s)]].
    all: split; [reflexivity | split; [exact Kc | split; reflexivity]].
Qed.

(* ------------------------------------------------------------------------ *)
(* The specifications, at every fuel.                                       *)

Lemma constrain_refines_holds : forall ds L G, constrain_refines ds L G.
Proof. intros. unfold constrain_refines, adds, member_call. intros. eapply constrain_at; eassumption. Qed.
Lemma before_refines_holds : forall ds L G, before_refines ds L G.
Proof. intros. unfold before_refines, adds, member_call. intros. eapply before_at; eassumption. Qed.
Lemma equal_refines_holds : forall ds L G, equal_refines ds L G.
Proof. intros. unfold equal_refines, adds, member_call. intros. eapply equal_at; eassumption. Qed.
Lemma differ_refines_holds : forall ds L G, differ_refines ds L G.
Proof. intros. unfold differ_refines, adds, member_call. intros. eapply differ_at; eassumption. Qed.
Lemma bound_refines_holds : forall ds L G, bound_refines ds L G.
Proof. intros. unfold bound_refines, adds, member_call. intros. eapply bound_at; eassumption. Qed.
Lemma outside_refines_holds : forall ds L G, outside_refines ds L G.
Proof. intros. unfold outside_refines, adds, member_call. intros. eapply outside_at; eassumption. Qed.
