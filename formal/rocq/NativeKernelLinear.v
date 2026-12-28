(* The functions of kernel/src/linear.cpp, run from their source. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Normalize Certificate Linear NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinearState.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope exec_scope.

Abbreviation here name nth := ltac:(function_number "kernel/src/linear.cpp" name nth) (only parsing).

(* The checked operations and fail() are run where they are called. *)
Lemma inlined_add : inlined (here "detail::add" 0). Proof. constructor. Qed.
Lemma inlined_multiply : inlined (here "detail::multiply" 0). Proof. constructor. Qed.
Lemma inlined_subtract_wide : inlined (here "subtract_wide" 0). Proof. constructor. Qed.
Lemma inlined_fail : inlined (here "fail" 0). Proof. constructor. Qed.
#[export] Hint Resolve inlined_add inlined_multiply inlined_subtract_wide inlined_fail : inlined_functions.

(* ------------------------------------------------------------------------ *)
(* The bounds of machine types.                                             *)

Definition machine_width (w : nat) : Prop := 1 <= w <= 64.

Lemma machine_powers : forall w, machine_width w ->
  (0 < 2 ^ (Z.of_nat w - 1) <= 9223372036854775808 /\ 2 ^ Z.of_nat w = 2 * 2 ^ (Z.of_nat w - 1))%Z.
Proof.
  intros w H. unfold machine_width in H. split; [split|].
  - apply Z.pow_pos_nonneg; lia.
  - apply (Z.pow_le_mono_r 2 (Z.of_nat w - 1) 63); lia.
  - rewrite <- Z.pow_succ_r by lia. f_equal. lia.
Qed.

Lemma mask_spec : forall refuse a w s M n,
  below n M -> gives M a (enc_int w s) -> machine_width w ->
  pure (kernel refuse (here "mask" 0) [a]) M n (yields (VInt (KU 64) (2 ^ Z.of_nat w - 1)%Z)) only_allocation.
Proof.
  intros refuse a w s M n B A W. pose proof (machine_powers w W) as P. unfold machine_width in W.
  enter. repeat bind. shapes. run.
  - assert (w = 64) as -> by lia. leave. reflexivity.
  - assert (Hw : (2 ^ Z.of_nat w <= 2 ^ 63)%Z) by (apply Z.pow_le_mono_r; lia).
    leave. f_equal. f_equal. rewrite Z.mul_1_l, (Z.mod_small (2 ^ Z.of_nat w)) by lia. rewrite Z.mod_small by lia. reflexivity.
Qed.

Lemma modulus_spec : forall refuse a w s M n,
  below n M -> gives M a (enc_int w s) -> machine_width w ->
  pure (kernel refuse (here "modulus" 0) [a]) M n (yields (V_wide (2 ^ Z.of_nat w)%Z)) only_allocation.
Proof.
  intros refuse a w s M n B A W. pose proof (machine_powers w W) as P. unfold machine_width in W.
  enter. repeat bind. shapes. go. leave. rewrite Z.mul_1_l. reflexivity.
Qed.
#[export] Hint Resolve mask_spec modulus_spec : kernel_specs.

(* 2^w / 2 by C++'s truncating division. *)
Lemma half_modulus : forall w, machine_width w -> (2 ^ Z.of_nat w ÷ 2 = 2 ^ (Z.of_nat w - 1))%Z.
Proof.
  intros w W. pose proof (machine_powers w W) as [P E]. rewrite E, Z.mul_comm, Z.quot_mul; lia.
Qed.
Ltac wide_result :=
  leave; f_equal; f_equal; try reflexivity; try (rewrite Z.mod_small; [lia | power_numeral; lia]); lia.

Lemma lowest_spec : forall refuse a w s M n,
  below n M -> gives M a (enc_int w (sign_number s)) -> machine_width w ->
  pure (kernel refuse (here "lowest" 0) [a]) M n (yields (V_wide (min_int w s))) only_allocation.
Proof.
  intros refuse a w s M n B A W. pose proof (machine_powers w W) as P. pose proof (half_modulus w W) as H.
  enter. repeat bind. shapes. destruct s; cbn [sign_number] in *; run.
  all: unfold min_int; rewrite ?H in *; try (power_numeral; lia).
  all: wide_result.
Qed.

Lemma highest_spec : forall refuse a w s M n,
  below n M -> gives M a (enc_int w (sign_number s)) -> machine_width w ->
  pure (kernel refuse (here "highest" 0) [a]) M n (yields (V_wide (max_int w s))) only_allocation.
Proof.
  intros refuse a w s M n B A W. pose proof (machine_powers w W) as P. pose proof (half_modulus w W) as H.
  enter. repeat bind. shapes. destruct s; cbn [sign_number] in *; run.
  all: unfold max_int; rewrite ?H in *; try (power_numeral; lia).
  all: wide_result.
Qed.
#[export] Hint Resolve lowest_spec highest_spec : kernel_specs.

Lemma pow_divides : forall a b, (0 <= a <= b)%Z -> (2 ^ a | 2 ^ b)%Z.
Proof. intros a b H. exists (2 ^ (b - a))%Z. rewrite <- Z.pow_add_r by lia. f_equal. lia. Qed.
(* The low bits of a Wide's two's complement image. *)
Lemma land_mask : forall c w, (0 <= w <= 64)%Z -> Z.land ((c mod 2 ^ 128) mod 2 ^ 64) (2 ^ w - 1) = (c mod 2 ^ w)%Z.
Proof.
  intros c w H. replace (2 ^ w - 1)%Z with (Z.ones w) by (rewrite Z.ones_equiv; lia).
  rewrite Z.land_ones by lia. rewrite !Z.mod_mod_divide; [reflexivity | | ].
  all: apply pow_divides; lia.
Qed.
(* Brace initialization of an integer: a narrowing conversion is refused. *)
Lemma wp_initialize_brace : forall refuse k l z (Q : state -> value -> Prop) E s,
  in_kind k z = true -> Q s (VInt k z) -> wp (initialize refuse kernel_layout (RInt k) (VInit [VInt l z])) Q E s.
Proof. intros refuse k l z Q E s I K. apply wp_of_option with (a := VInt k z); [cbn; rewrite I; reflexivity | exact K]. Qed.
Ltac braced :=
  lazymatch goal with |- wp (initialize _ _ (RInt _) (VInit [VInt _ _])) _ _ _ => apply wp_initialize_brace; [assumption | cbv beta iota] end.
Ltac lstep := first [braced | step].

Lemma machine_type : forall w s, int_ty_ok w s = true -> unbounded w (sign_number s) = false -> machine_width w.
Proof.
  intros w s T U. unfold int_ty_ok, int_ok in T. unfold machine_width.
  destruct w as [|w']; [destruct s; unfold unbounded, sign_number in U; cbn in T, U; congruence|].
  apply orb_true_iff in T as [T|T]; [apply andb_true_iff in T as [T1 T2]; apply Nat.leb_le in T1, T2; lia
                                    | apply andb_true_iff in T as [T1 _]; discriminate].
Qed.

Lemma centered_machine : forall w c, machine_width w -> Linear.centered w c =
  (if 2 ^ (Z.of_nat w - 1) <? c mod 2 ^ Z.of_nat w then c mod 2 ^ Z.of_nat w - 2 ^ Z.of_nat w else c mod 2 ^ Z.of_nat w)%Z.
Proof.
  intros w c Mw. destruct w as [|w']; [unfold machine_width in Mw; lia|]. unfold Linear.centered, modulus. cbv zeta.
  replace (2 ^ Z.of_nat (S w') / 2)%Z with (2 ^ (Z.of_nat (S w') - 1))%Z; [reflexivity|].
  rewrite Nat2Z.inj_succ, Z.pow_succ_r, Z.mul_comm, Z.div_mul by lia. f_equal. lia.
Qed.

Lemma centered_spec : forall refuse a b w s c M n,
  below n M -> gives M a (enc_int w (sign_number s)) -> gives M b (V_wide c) -> int_ty_ok w s = true -> fits_wide c ->
  pure (kernel refuse (here "centered" 0) [a; b]) M n (yields (V_wide (Linear.centered w c))) only_allocation.
Proof.
  intros refuse a b w s c M n B A C T Wc.
  assert (Fw : fits_width w) by (unfold fits_width, int_ty_ok, int_ok in *; autorewrite with truths in T; numerals; lia).
  numerals. enter. repeat bind. shapes. go. destruct (unbounded w (sign_number s)) eqn:U.
  { run. leave. destruct w; [reflexivity | unfold unbounded in U; cbn in U; discriminate]. }
  pose proof (machine_type w s T U) as Mw. pose proof (machine_powers w Mw) as [P1 P2]. pose proof (half_modulus w Mw) as H.
  assert (Hw : (2 ^ Z.of_nat w <= 2 ^ 64)%Z) by (apply Z.pow_le_mono_r; unfold machine_width in Mw; lia).
  pose proof (Z.mod_pos_bound c (2 ^ 128) ltac:(lia)) as Hpos.
  pose proof (Z.mod_pos_bound c (2 ^ Z.of_nat w) ltac:(lia)) as Hw2.
  numerals. do 53 lstep.
  do 35 (tryif match goal with |- context [Z.land _ (2 ^ _ - 1)] => idtac end then idtac else lstep).
  rewrite land_mask by (unfold machine_width in Mw; lia). clear R Hpos Wc T.
  assert (I1 : in_kind (KI 128) (c mod 2 ^ Z.of_nat w) = true) by (apply in_range; cbn [lowest highest]; numerals; lia).
  repeat lstep. rewrite H.
  destruct (Z.ltb_spec (2 ^ (Z.of_nat w - 1)) (c mod 2 ^ Z.of_nat w)) as [Hlt|Hge].
  all: repeat lstep. all: leave. all: rewrite (centered_machine w c Mw).
  - rewrite (proj2 (Z.ltb_lt _ _) Hlt). reflexivity.
  - rewrite (proj2 (Z.ltb_ge _ _) Hge). reflexivity.
Qed.
#[export] Hint Resolve centered_spec : kernel_specs.

(* Floor division from truncating division. *)
Lemma floor_of_quot : forall x y, y <> 0%Z ->
  (x / y = if (Z.rem x y =? 0) || Bool.eqb (x <? 0) (y <? 0) then Z.quot x y else Z.quot x y - 1)%Z.
Proof.
  intros x y H. pose proof (Z.quot_rem' x y) as E. pose proof (Z.rem_bound_abs x y H) as Bd.
  assert (Sg : ((0 <= x -> 0 <= Z.rem x y) /\ (x <= 0 -> Z.rem x y <= 0))%Z)
    by (split; intros; [apply Z.rem_nonneg | apply Z.rem_nonpos]; auto).
  destruct (Z.eqb_spec (Z.rem x y) 0), (Z.ltb_spec x 0), (Z.ltb_spec y 0); cbn [orb Bool.eqb].
  all: symmetry; first [apply Z.div_unique with (r := Z.rem x y); lia | apply Z.div_unique with (r := (Z.rem x y + y)%Z); lia].
Qed.

Lemma floor_divide_spec : forall refuse a b x y M n,
  below n M -> gives M a (V_wide x) -> gives M b (V_wide y) -> fits_wide x -> fits_wide y -> y <> 0%Z ->
  fits_wide (Z.quot x y) -> fits_wide (x / y) ->
  pure (kernel refuse (here "Builder::floor_divide" 0) [a; b]) M n (yields (V_wide (x / y))) only_allocation.
Proof.
  intros refuse a b x y M n B A C X Y Y0 Q D. pose proof (floor_of_quot x y Y0) as Fl.
  pose proof (Z.rem_bound_abs x y Y0) as Bd.
  destruct (Z.eqb_spec (Z.rem x y) 0), (Z.ltb_spec x 0), (Z.ltb_spec y 0); cbn [orb Bool.eqb] in Fl; rewrite Fl in *.
  all: numerals. all: enter. all: repeat bind. all: shapes. all: run. all: leave. all: try reflexivity. all: try (exfalso; lia).
  all: exfalso; match goal with Hx : xorb _ _ = _ |- _ => revert Hx end.
  all: destruct (Z.ltb_spec x 0), (Z.ltb_spec y 0); cbn; intros; first [discriminate | lia].
Qed.
#[export] Hint Resolve floor_divide_spec : kernel_specs.

(* ------------------------------------------------------------------------ *)
(* Expressions and constraints.                                             *)

Lemma firstn_snoc : forall A (l : list A) i x, nth_error l i = Some x -> firstn (S i) l = (firstn i l ++ [x])%list.
Proof.
  induction l as [|y l IH]; intros [|i] x H; cbn in *; try discriminate.
  - injection H as ->. reflexivity.
  - rewrite (IH i x H). reflexivity.
Qed.

Lemma wide_in_kind : forall z, in_kind (KI 128) z = true <-> fits_wide z.
Proof.
  intros z. unfold in_kind, fits_wide. replace (128 - 1)%Z with 127%Z by reflexivity.
  rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. tauto.
Qed.


(* The rows with a coefficient, and the constant plus the extra. *)
Lemma finish_spec : forall refuse a b rows k x M n,
  below n M -> gives M a (enc_expression rows k) -> gives M b (V_wide x) -> rows_fit rows -> fits_wide k -> fits_wide x ->
  pure (kernel refuse (here "Builder::finish" 0) [a; b]) M n
    (expects (RClass C_LinearConstraint) enc_constraint
       (fun c => c = {| terms := filter (fun r => negb (Z.eqb (snd r) 0)) rows; constant := (k + x)%Z |} /\ fits_wide (k + x))) only_allocation.
Proof.
  intros refuse a b rows k x M n B A C R K X. numerals.
  enter. repeat bind. shapes. go.
  eapply (wp_each_row (fun i s => exists g' n', S n1 <= n' /\ s = State ((n1, Cell g' (VObj C_LinearConstraint
      [(F_terms, VVec (RPair (RInt (KU 32)) (RInt (KI 128))) (map (enc_row (KI 128)) (filter (fun r => negb (Z.eqb (snd r) 0)) (firstn i rows))));
       (F_constant, V_wide 0)])) :: M1) n') M0).
  - eapply fetch_member; [exact F | reflexivity].
  - cbn [memory]. extends_tac.
  - exists 0, (S n1). split; [lia | reflexivity].
  - intros i r q s Hi Fq Rq (g' & n' & Ln & ->). unfold enc_terms in Hi. rewrite nth_error_map in Hi.
    destruct (nth_error rows i) as [[v c]|] eqn:E; [|discriminate]. injection Hi as <-. cbn [fst snd] in Fq.
    pose proof (every_nth _ _ _ _ _ R E) as [Iv Wc]. cbn [fst snd] in Iv, Wc. numerals.
    go. cbn [map fst]. go. destruct (Z.eqb_spec c 0) as [Hc|Hc]; cbn [negb]; go.
    all: do 2 eexists; split; [ | rewrite (firstn_snoc _ _ _ _ E), filter_app; cbn [filter snd];
      destruct (Z.eqb_spec c 0); try contradiction; cbn [negb];
      rewrite ?app_nil_r, ?map_app; reflexivity].
    all: lia.
  - intros s (g' & n' & Ln & ->). unfold enc_terms. rewrite length_map, firstn_all.
    repeat (lazymatch goal with |- wp (overflowing _ _ _ _) _ _ _ => fail | _ => step end). unfold overflowing. do 4 step.
    destruct (in_kind (KI 128) (k + x)) eqn:Fit; [rewrite (convert_in_kind _ _ Fit)|]. all: run.
    + leave. left. exists {| terms := filter (fun r => negb (Z.eqb (snd r) 0)) rows; constant := (k + x)%Z |}. split; [reflexivity|].
      split; [reflexivity | apply wide_in_kind; exact Fit].
    + leave. right. eexists. split; [reflexivity | eexists _, _; split; [|reflexivity]; lia].
Qed.
#[export] Hint Resolve finish_spec : kernel_specs.

(* A key above every key of the map goes at its end. *)
Lemma wp_position_after : forall rows v i (Q : state -> nat * bool -> Prop) E s,
  every (fun r => fst r < v) rows -> Q s (i + List.length rows, false) ->
  wp (position natural_order (V_index v) (enc_terms rows) i) Q E s.
Proof.
  induction rows as [|[u c] rows IH]; intros v i Q E s Hlt HQ.
  - cbn [position enc_terms map]. apply wp_ret. rewrite Nat.add_0_r in HQ. exact HQ.
  - cbn [position enc_terms map every fst snd] in *. destruct Hlt as [H1 H2].
    apply wp_chain. unfold natural_order. cbn [ikind_eqb]. rewrite Z.eqb_refl. apply wp_ret.
    replace (Z.of_nat u <? Z.of_nat v)%Z with true by (symmetry; apply Z.ltb_lt; lia).
    apply IH; [exact H2 | replace (S i + length rows) with (i + S (length rows)) by lia; exact HQ].
Qed.
Lemma increasing_before : forall rows i v c, increasing rows -> nth_error rows i = Some (v, c) ->
  every (fun r => fst r < v) (firstn i rows).
Proof.
  induction rows as [|r rows IH]; intros [|i] v c I E; cbn [firstn every nth_error] in *; try discriminate; [trivial|].
  apply StronglySorted_inv in I as [I F]. split; [|exact (IH i v c I E)].
  rewrite Forall_forall in F. exact (F (v, c) (nth_error_In _ _ E)).
Qed.
Lemma every_filter : forall A (P : A -> Prop) g l, every P l -> every P (filter g l).
Proof. induction l as [|x l IH]; intros H; cbn [filter every] in *; [exact I|]. destruct (g x); cbn [every]; tauto. Qed.
Lemma every_map_key : forall (l : list (nat * Z)) v (h : nat * Z -> Z),
  every (fun r => fst r < v) l -> every (fun r => fst r < v) (map (fun r => (fst r, h r)) l).
Proof. induction l as [|x l IH]; intros v h H; cbn [map every fst] in *; [exact I|]. split; [tauto | apply IH; tauto]. Qed.
Lemma every_concat : forall A (P : A -> Prop) l1 l2, every P l1 -> every P l2 -> every P (l1 ++ l2)%list.
Proof. induction l1; intros l2 H1 H2; cbn [app every] in *; [exact H2 | split; [tauto | apply IHl1; tauto]]. Qed.
Lemma insert_at_terms : forall L x, insert_at (List.length L) x (enc_terms L) = (enc_terms L ++ [x])%list.
Proof. intros. unfold insert_at, enc_terms. rewrite firstn_all2, skipn_all2 by (rewrite length_map; lia). reflexivity. Qed.
Lemma length_terms : forall L, List.length (enc_terms L) = List.length L.
Proof. intros. unfold enc_terms. apply length_map. Qed.
Lemma increasing_scale : forall rows (h : nat * Z -> Z) g,
  increasing rows -> increasing (filter g (map (fun r => (fst r, h r)) rows)).
Proof.
  induction rows as [|r rows IH]; intros h g Hr; cbn [map filter]; [constructor|].
  apply StronglySorted_inv in Hr as [Hr F]. destruct (g (fst r, h r)); [constructor|]; try apply IH; try exact Hr.
  rewrite Forall_forall in *. intros x Hx. apply filter_In in Hx as [Hx _]. apply in_map_iff in Hx as [y [<- Hy]].
  exact (F y Hy).
Qed.

(* Every coefficient and the constant times the factor, the zero products dropped. *)
Lemma scaled_spec : forall refuse a b rows k l f M n,
  below n M -> gives M a (enc_expression rows k) -> gives M b (VInt l f) -> rows_fit rows -> increasing rows ->
  fits_wide k -> fits_wide f ->
  pure (kernel refuse (here "Builder::scaled" 0) [a; b]) M n
    (expects (RClass C_Expression) (fun e => enc_expression (fst e) (snd e))
       (fun e => fst e = filter (fun r => negb (Z.eqb (snd r) 0)) (map (fun r => (fst r, snd r * f)%Z) rows) /\
                 snd e = (k * f)%Z /\ rows_fit (fst e) /\ fits_wide (snd e))) only_allocation.
Proof.
  intros refuse a b rows k l f M n B A C R I K X. numerals.
  enter. repeat bind. shapes. go.
  eapply (wp_each_row (fun i s => exists g' n', S n1 <= n' /\
      rows_fit (filter (fun r => negb (Z.eqb (snd r) 0)) (map (fun r => (fst r, snd r * f)%Z) (firstn i rows))) /\
      s = State ((n1, Cell g' (VObj C_Expression
      [(F_terms, VMap None (RInt (KU 32)) (RInt (KI 128))
                   (enc_terms (filter (fun r => negb (Z.eqb (snd r) 0)) (map (fun r => (fst r, snd r * f)%Z) (firstn i rows)))));
       (F_constant, V_wide 0)])) :: M1) n') M0).
  - eapply fetch_member; [exact F | reflexivity].
  - cbn [memory]. extends_tac.
  - exists 0, (S n1). split; [lia | split; [exact Logic.I | reflexivity]].
  - intros i r q s Hi Fq Rq (g' & n' & Ln & RF & ->). unfold enc_terms in Hi. rewrite nth_error_map in Hi.
    destruct (nth_error rows i) as [[v c]|] eqn:E; [|discriminate]. injection Hi as <-. cbn [fst snd] in Fq.
    pose proof (every_nth _ _ _ _ _ R E) as [Iv Wc]. cbn [fst snd] in Iv, Wc. numerals.
    cbn [map fst].
    repeat (lazymatch goal with |- wp (overflowing _ _ _ _) _ _ _ => fail | _ => step end). unfold overflowing. do 4 step.
    destruct (in_kind (KI 128) (c * f)) eqn:Fit; [rewrite (convert_in_kind _ _ Fit)|].
    + assert (Fw : fits_wide (c * f)) by (apply wide_in_kind; exact Fit). numerals. go.
      destruct (Z.eqb_spec (c * f) 0) as [Hc|Hc]; cbn [negb]; go.
      2: cbn [fst map_order]; rewrite (convert_in_kind (KU 32)) by (apply in_range; cbn; lia); eapply wp_position_after;
         [apply every_filter, every_map_key, (increasing_before _ _ _ _ I E) | cbv beta iota]; go.
      2: rewrite (convert_in_kind (KU 32)) by (apply in_range; cbn; lia); rewrite (convert_in_kind (KI 128) _ Fit);
         eapply wp_anchor_at; [cbn [root member at_cell memory]; lookup_tac | reflexivity | cbv beta iota]; go.
      all: do 2 eexists; split; [ | split; [ | rewrite ?Nat.add_0_l; cbn [fst]; rewrite ?insert_at_terms;
        rewrite (firstn_snoc _ _ _ _ E), map_app, filter_app; unfold enc_terms; rewrite ?map_app; cbn [map filter fst snd];
        destruct (Z.eqb_spec (c * f) 0); try contradiction; cbn [negb]; rewrite ?app_nil_r; reflexivity]].
      all: try lia. all: rewrite (firstn_snoc _ _ _ _ E), map_app, filter_app; unfold rows_fit; apply every_concat; [exact RF|].
      all: cbn [map filter fst snd]; destruct (Z.eqb_spec (c * f) 0); try contradiction; cbn [negb every fst snd];
        first [exact Logic.I | unfold fits_index; repeat split; numerals; lia].
    + go. leave. right. eexists. split; [reflexivity | eexists _, _; split; [|reflexivity]; lia].
  - intros s (g' & n' & Ln & RF & ->). rewrite length_terms, firstn_all in *.
    repeat (lazymatch goal with |- wp (overflowing _ _ _ _) _ _ _ => fail | _ => step end). unfold overflowing. do 4 step.
    destruct (in_kind (KI 128) (k * f)) eqn:Fit; [rewrite (convert_in_kind _ _ Fit)|]. all: go.
    + leave. left. exists (filter (fun r => negb (Z.eqb (snd r) 0)) (map (fun r => (fst r, snd r * f)%Z) rows), (k * f)%Z).
      split; [reflexivity|]. cbn [fst snd].
      split; [reflexivity | split; [reflexivity | split; [exact RF | apply wide_in_kind; exact Fit]]].
    + leave. right. eexists. split; [reflexivity | eexists _, _; split; [|reflexivity]; lia].
Qed.
#[export] Hint Resolve scaled_spec : kernel_specs.

Lemma negated_spec : forall refuse a rows k M n,
  below n M -> gives M a (enc_expression rows k) -> rows_fit rows -> increasing rows -> fits_wide k ->
  pure (kernel refuse (here "Builder::negated" 0) [a]) M n
    (expects (RClass C_Expression) (fun e => enc_expression (fst e) (snd e))
       (fun e => fst e = filter (fun r => negb (Z.eqb (snd r) 0)) (map (fun r => (fst r, snd r * -1)%Z) rows) /\
                 snd e = (k * -1)%Z /\ rows_fit (fst e) /\ fits_wide (snd e))) only_allocation.
Proof.
  intros refuse a rows k M n B A R I K.
  enter. repeat bind. shapes. go.
  destruct Y as [(e & -> & H) | (e & -> & H)]; go; leave; [left | right]; eexists; split; try reflexivity; exact H.
Qed.
#[export] Hint Resolve negated_spec : kernel_specs.

(* Maps of expressions: rows found, inserted, replaced and removed. *)
#[export] Hint Resolve rows_copy : copies.
Lemma expression_copies : forall rows k, copying (enc_expression rows k) = CopyOk.
Proof. induction rows as [|[u c] rows IH]; intros k; [reflexivity|]. specialize (IH k). cbn in *. exact IH. Qed.
#[export] Hint Resolve expression_copies : copies.

Fixpoint subtract_row (v : nat) (c : Z) (R : list (nat * Z)) : list (nat * Z) :=
  match R with
  | [] => if (c =? 0)%Z then [] else [(v, (- c)%Z)]
  | (u, d) :: R' =>
      if Nat.ltb u v then (u, d) :: subtract_row v c R'
      else if Nat.eqb u v then (if (d - c =? 0)%Z then R' else (u, (d - c)%Z) :: R')
      else if (c =? 0)%Z then R else (v, (- c)%Z) :: R
  end.
Definition subtract_rows (rows2 rows1 : list (nat * Z)) : list (nat * Z) :=
  fold_left (fun R r => subtract_row (fst r) (snd r) R) rows2 rows1.

Definition below_count (v : nat) (R : list (nat * Z)) : nat := List.length (filter (fun r => Nat.ltb (fst r) v) R).
Definition has_key (v : nat) (R : list (nat * Z)) : bool := existsb (fun r => Nat.eqb (fst r) v) R.
Lemma keys_above : forall R v, Forall (fun r => v <= fst r) R -> below_count v R = 0.
Proof.
  induction R as [|r R IH]; intros v H; [reflexivity|]. apply Forall_cons_iff in H as [H1 H2].
  unfold below_count in *. cbn [filter]. destruct (Nat.ltb_spec (fst r) v); [lia|]. apply IH, H2.
Qed.
Lemma keys_missing : forall R v, Forall (fun r => v < fst r) R -> has_key v R = false.
Proof.
  induction R as [|r R IH]; intros v H; [reflexivity|]. apply Forall_cons_iff in H as [H1 H2].
  unfold has_key in *. cbn [existsb]. destruct (Nat.eqb_spec (fst r) v); [lia|]. apply IH, H2.
Qed.
Lemma wp_position_increasing : forall R v i (Q : state -> nat * bool -> Prop) E s,
  increasing R -> Q s (i + below_count v R, has_key v R) ->
  wp (position natural_order (V_index v) (enc_terms R) i) Q E s.
Proof.
  induction R as [|[u d] R IH]; intros v i Q E s Hr HQ.
  - cbn [position enc_terms map]. apply wp_ret. rewrite Nat.add_0_r in HQ. exact HQ.
  - apply StronglySorted_inv in Hr as [Hr F]. cbn [position enc_terms map].
    apply wp_chain. unfold natural_order. cbn [ikind_eqb]. rewrite Z.eqb_refl. apply wp_ret. cbn [fst snd].
    unfold below_count, has_key in HQ. cbn [filter existsb fst] in HQ.
    destruct (Nat.ltb_spec u v).
    + replace (Z.of_nat u <? Z.of_nat v)%Z with true by (symmetry; apply Z.ltb_lt; lia).
      replace (Nat.eqb u v) with false in HQ by (symmetry; apply Nat.eqb_neq; lia). cbn [orb length] in HQ.
      apply IH; [exact Hr | replace (S i + below_count v R) with (i + S (below_count v R)) by lia; exact HQ].
    + replace (Z.of_nat u <? Z.of_nat v)%Z with false by (symmetry; apply Z.ltb_ge; lia).
      apply wp_chain. apply wp_ret. apply wp_ret.
      assert (F' : Forall (fun r => v < fst r) R) by (rewrite Forall_forall in *; intros x Hx; specialize (F x Hx); cbn in F; lia).
      pose proof (keys_above R v (Forall_impl _ (fun x (H : v < fst x) => Nat.lt_le_incl _ _ H) F')) as K0.
      pose proof (keys_missing R v F') as K1. unfold below_count, has_key in K0, K1. rewrite K0, K1, Nat.add_0_r, orb_false_r in HQ.
      replace (negb (Z.of_nat v <? Z.of_nat u)%Z) with (Nat.eqb u v); [exact HQ|].
      destruct (Nat.eqb_spec u v), (Z.ltb_spec (Z.of_nat v) (Z.of_nat u)); cbn; reflexivity || lia.
Qed.

Lemma nth_terms : forall R j r, nth_error R j = Some r -> nth_error (enc_terms R) j = Some (V_index (fst r), V_wide (snd r)).
Proof. intros R j r H. unfold enc_terms. rewrite nth_error_map, H. reflexivity. Qed.
Lemma replace_terms : forall R j v x, replace_at j (V_index v, V_wide x) (enc_terms R) = enc_terms (replace_at j (v, x) R).
Proof. intros. unfold replace_at, enc_terms. rewrite map_app, firstn_map, skipn_map. reflexivity. Qed.
Lemma insert_terms : forall R j v x, insert_at j (V_index v, V_wide x) (enc_terms R) = enc_terms (insert_at j (v, x) R).
Proof. intros. unfold insert_at, enc_terms. rewrite map_app, firstn_map, skipn_map. reflexivity. Qed.
Lemma remove_terms : forall R j, remove_at j (enc_terms R) = enc_terms (remove_at j R).
Proof. intros. unfold remove_at, enc_terms. rewrite map_app, firstn_map, skipn_map. reflexivity. Qed.
Lemma below_count_le : forall v R, below_count v R <= List.length R.
Proof. intros. unfold below_count. apply filter_length_le. Qed.
Lemma found_row : forall R v, increasing R -> has_key v R = true -> exists d, nth_error R (below_count v R) = Some (v, d).
Proof.
  induction R as [|[u d] R IH]; intros v Hr Hk; [discriminate|]. apply StronglySorted_inv in Hr as [Hr F].
  unfold has_key, below_count in *. cbn [existsb filter fst] in *. destruct (Nat.ltb_spec u v).
  - replace (Nat.eqb u v) with false in Hk by (symmetry; apply Nat.eqb_neq; lia). cbn [orb List.length nth_error] in *. apply IH; assumption.
  - destruct (Nat.eqb_spec u v); [subst u|].
    + exists d. pose proof (keys_above R v (Forall_impl _ (fun x (H : v < fst x) => Nat.lt_le_incl _ _ H) F)) as K0. unfold below_count in K0. rewrite K0. reflexivity.
    + exfalso. cbn [orb] in Hk. assert (F2 : Forall (fun r => v < fst r) R) by (rewrite Forall_forall in *; intros x Hx; specialize (F x Hx); cbn in F; lia).
      pose proof (keys_missing R v F2) as K1. unfold has_key in K1. congruence.
Qed.


Ltac row_fetch NJ := cbn [memory]; unfold member, extend, at_cell; cbn [root version path app is_dynamic];
  repeat (rewrite fetch_there by (cbn [root]; lia)); rewrite fetch_here_at;
  cbn [fst Nat.add path_get step_get field_get Pos.eqb]; rewrite (nth_terms _ _ _ NJ); reflexivity.
Ltac row_load NJ :=
  lazymatch goal with
  | |- wp (peek _) _ _ _ => eapply wp_peek; [row_fetch NJ | cbv beta iota; cbn [fst snd]]
  | |- wp (load _) _ _ _ => eapply wp_load; [row_fetch NJ | reflexivity | cbv beta iota; cbn [fst snd]]
  end.
Ltac row_step NJ := lazymatch goal with |- wp (store _ _ _) _ _ _ => fail | _ => first [row_load NJ | step] end.

Ltac row_store NJ Lj := eapply wp_store; [cbn [memory]; unfold member, extend, at_cell; cbn [root version path app is_dynamic fst Nat.add];
  repeat (apply assign_there; [cbn [root]; lia | ]); apply assign_here_at;
  cbn [path_set step_get field_get Pos.eqb]; rewrite (nth_terms _ _ _ NJ);
  unfold VPair; cbn [option_map fst snd path_set step_set field_set field_get Pos.eqb]; rewrite Pos.eqb_refl;
  replace (s_second =? s_first)%positive with false by reflexivity; cbn [option_map]; rewrite (list_set_replace _ _ _ _ Lj); reflexivity
  | cbv beta iota].


Lemma keys_replace : forall (R : list (nat * Z)) j v d d', nth_error R j = Some (v, d) -> map fst (replace_at j (v, d') R) = map fst R.
Proof.
  unfold replace_at. induction R as [|x R IH]; intros [|j] v d d' H; cbn [nth_error] in H; try discriminate.
  - injection H as ->. reflexivity.
  - cbn [firstn skipn app map]. f_equal. exact (IH j v d d' H).
Qed.
Lemma sorted_keys : forall (R R' : list (nat * Z)), map fst R = map fst R' -> increasing R -> increasing R'.
Proof.
  induction R as [|r R IH]; intros [|r' R'] Hk Hr; cbn [map] in Hk; try discriminate; [constructor|].
  injection Hk as H1 H2. apply StronglySorted_inv in Hr as [Hr F]. constructor; [exact (IH R' H2 Hr)|].
  rewrite Forall_forall in *. intros x Hx. assert (Hy : In (fst x) (map fst R)) by (rewrite H2; apply in_map, Hx).
  apply in_map_iff in Hy as [y [Ey Hy]]. specialize (F y Hy). cbn beta in F. lia.
Qed.
Lemma below_keys : forall (R R' : list (nat * Z)) v, map fst R = map fst R' -> below_count v R = below_count v R'.
Proof.
  unfold below_count. induction R as [|r R IH]; intros [|r' R'] v Hk; cbn [map] in Hk; try discriminate; [reflexivity|].
  injection Hk as H1 H2. cbn [filter]. rewrite H1. destruct (Nat.ltb (fst r') v); cbn [List.length]; rewrite (IH R' v H2); reflexivity.
Qed.
Lemma has_keys : forall (R R' : list (nat * Z)) v, map fst R = map fst R' -> has_key v R = has_key v R'.
Proof.
  unfold has_key. induction R as [|r R IH]; intros [|r' R'] v Hk; cbn [map] in Hk; try discriminate; [reflexivity|].
  injection Hk as H1 H2. cbn [existsb]. rewrite H1, (IH R' v H2). reflexivity.
Qed.

Lemma in_firstn : forall A j (l : list A) x, In x (firstn j l) -> In x l.
Proof. intros A j l x H. rewrite <- (firstn_skipn j l). apply in_or_app. left. exact H. Qed.
Lemma in_skipn : forall A j (l : list A) x, In x (skipn j l) -> In x l.
Proof. intros A j l x H. rewrite <- (firstn_skipn j l). apply in_or_app. right. exact H. Qed.


Lemma subtract_rows_snoc : forall l v c R, subtract_rows (l ++ [(v, c)])%list R = subtract_row v c (subtract_rows l R).
Proof. intros. unfold subtract_rows. rewrite fold_left_app. reflexivity. Qed.

Lemma coeff_subtract_row : forall R v c w,
  coeff (subtract_row v c R) w = (coeff R w - (if Nat.eqb v w then c else 0))%Z.
Proof.
  induction R as [|[u d] R IH]; intros v c w; cbn [subtract_row].
  - destruct (Z.eqb_spec c 0); rewrite ?coeff_cons, ?coeff_nil; cbn [fst snd]; destruct (Nat.eqb v w); lia.
  - destruct (Nat.ltb_spec u v); [rewrite !coeff_cons, IH; cbn [fst snd]; lia|].
    destruct (Nat.eqb_spec u v).
    + subst u. destruct (Z.eqb_spec (d - c) 0); rewrite ?coeff_cons; cbn [fst snd]; destruct (Nat.eqb v w); lia.
    + destruct (Z.eqb_spec c 0); rewrite ?coeff_cons; cbn [fst snd]; destruct (Nat.eqb v w), (Nat.eqb u w); lia.
Qed.

Lemma coeff_subtract_rows : forall rows2 rows1 w,
  coeff (subtract_rows rows2 rows1) w = (coeff rows1 w - coeff rows2 w)%Z.
Proof.
  unfold subtract_rows. induction rows2 as [|[v c] rows2 IH]; intros rows1 w; cbn [fold_left fst snd].
  - rewrite coeff_nil. lia.
  - rewrite IH, coeff_subtract_row, coeff_cons. cbn [fst snd]. lia.
Qed.

Lemma subtract_row_keys : forall R v c x, In x (subtract_row v c R) -> In x R \/ fst x = v.
Proof.
  induction R as [|[u d] R IH]; intros v c x H; cbn [subtract_row] in H.
  - destruct (Z.eqb_spec c 0); cbn in H; [contradiction|]. destruct H as [<-|[]]. right. reflexivity.
  - destruct (Nat.ltb_spec u v).
    + destruct H as [<-|H]; [left; left; reflexivity|]. destruct (IH v c x H); [left; right|right]; assumption.
    + destruct (Nat.eqb_spec u v).
      * subst u. destruct (Z.eqb_spec (d - c) 0); [left; right; exact H|].
        destruct H as [<-|H]; [right; reflexivity | left; right; exact H].
      * destruct (Z.eqb_spec c 0); [left; exact H|]. destruct H as [<-|H]; [right; reflexivity | left; exact H].
Qed.

Lemma increasing_subtract_row : forall R v c, increasing R -> increasing (subtract_row v c R).
Proof.
  induction R as [|[u d] R IH]; intros v c Hr; cbn [subtract_row].
  - destruct (Z.eqb_spec c 0); repeat constructor.
  - apply StronglySorted_inv in Hr as [Hr F]. rewrite Forall_forall in F. destruct (Nat.ltb_spec u v).
    + constructor; [apply IH, Hr|]. rewrite Forall_forall. intros x Hx.
      destruct (subtract_row_keys R v c x Hx) as [Hx'|Hx']; [exact (F x Hx') | cbn; lia].
    + destruct (Nat.eqb_spec u v).
      * destruct (Z.eqb_spec (d - c) 0); [exact Hr|]. constructor; [exact Hr | rewrite Forall_forall; exact F].
      * destruct (Z.eqb_spec c 0); [constructor; [exact Hr | rewrite Forall_forall; exact F]|].
        constructor; [constructor; [exact Hr | rewrite Forall_forall; exact F]|].
        constructor; [cbn; lia|]. rewrite Forall_forall. intros x Hx. specialize (F x Hx). cbn in *. lia.
Qed.

Lemma below_zero : forall R u v, Forall (fun b => u < fst b) R -> v <= u -> below_count v R = 0.
Proof.
  intros R u v F H. apply keys_above. rewrite Forall_forall in *. intros x Hx. specialize (F x Hx). cbn in *. lia.
Qed.

Lemma subtract_row_found : forall R v c d, increasing R -> nth_error R (below_count v R) = Some (v, d) ->
  subtract_row v c R =
    if (d - c =? 0)%Z then remove_at (below_count v R) (replace_at (below_count v R) (v, (d - c)%Z) R)
    else replace_at (below_count v R) (v, (d - c)%Z) R.
Proof.
  induction R as [|[u e] R IH]; intros v c d Hr N; [discriminate|].
  apply StronglySorted_inv in Hr as [Hr F]. unfold below_count in *. cbn [filter fst] in *.
  destruct (Nat.ltb_spec u v).
  - cbn [subtract_row List.length nth_error] in *. replace (Nat.ltb u v) with true by (symmetry; apply Nat.ltb_lt; lia).
    rewrite (IH v c d Hr N). unfold replace_at, remove_at. destruct (d - c =? 0)%Z; reflexivity.
  - assert (B0 : List.length (filter (fun r => Nat.ltb (fst r) v) R) = 0)
      by (apply (below_zero R u v); [exact F | lia]).
    rewrite B0 in *. cbn [nth_error] in N. injection N as -> ->. cbn [subtract_row].
    rewrite Nat.ltb_irrefl, Nat.eqb_refl. unfold replace_at, remove_at. cbn. destruct (d - c =? 0)%Z; reflexivity.
Qed.

Lemma insert_missing : forall R v d, increasing R -> has_key v R = false ->
  increasing (insert_at (below_count v R) (v, d) R) /\ has_key v (insert_at (below_count v R) (v, d) R) = true /\
  below_count v (insert_at (below_count v R) (v, d) R) = below_count v R.
Proof.
  induction R as [|[u e] R IH]; intros v d Hr Hk.
  - unfold insert_at, below_count, has_key. cbn [firstn skipn app filter existsb fst List.length].
    rewrite Nat.eqb_refl, Nat.ltb_irrefl. cbn [List.length orb]. split; [repeat constructor | split; reflexivity].
  - apply StronglySorted_inv in Hr as [Hr F]. unfold below_count, has_key in *. cbn [filter existsb fst] in *.
    destruct (Nat.ltb_spec u v).
    + replace (Nat.eqb u v) with false in Hk by (symmetry; apply Nat.eqb_neq; lia). cbn [orb List.length] in *.
      destruct (IH v d Hr Hk) as (I' & H' & B'). unfold insert_at in *. cbn [firstn skipn app filter existsb fst].
      replace (Nat.ltb u v) with true by (symmetry; apply Nat.ltb_lt; lia). rewrite Nat.eqb_sym.
      replace (Nat.eqb v u) with false by (symmetry; apply Nat.eqb_neq; lia). cbn [orb List.length].
      split; [|split; [exact H' | rewrite B'; reflexivity]].
      constructor; [exact I'|]. rewrite Forall_forall in *. intros x Hx. apply in_app_or in Hx as [Hx|[<-|Hx]].
      * apply F. exact (in_firstn _ _ _ _ Hx).
      * cbn. lia.
      * apply F. exact (in_skipn _ _ _ _ Hx).
    + destruct (Nat.eqb_spec u v); [discriminate|]. cbn [orb] in Hk.
      assert (B0 : List.length (filter (fun r => Nat.ltb (fst r) v) R) = 0) by (apply (below_zero R u v); [exact F | lia]).
      rewrite B0. unfold insert_at. cbn [firstn skipn app filter existsb fst List.length].
      rewrite Nat.eqb_refl, Nat.ltb_irrefl. replace (Nat.ltb u v) with false by (symmetry; apply Nat.ltb_ge; lia).
      cbn [orb List.length]. rewrite B0. split; [|split; reflexivity].
      constructor; [constructor; [exact Hr | exact F]|]. constructor; [cbn; lia|].
      rewrite Forall_forall in *. intros x Hx. specialize (F x Hx). cbn in *. lia.
Qed.

Lemma subtract_row_missing : forall R v c, increasing R -> has_key v R = false ->
  subtract_row v c R =
    if (0 - c =? 0)%Z then remove_at (below_count v R) (replace_at (below_count v R) (v, (0 - c)%Z) (insert_at (below_count v R) (v, 0%Z) R))
    else replace_at (below_count v R) (v, (0 - c)%Z) (insert_at (below_count v R) (v, 0%Z) R).
Proof.
  induction R as [|[u e] R IH]; intros v c Hr Hk.
  - unfold below_count, insert_at, replace_at, remove_at. cbn [subtract_row filter List.length firstn skipn app].
    destruct (Z.eqb_spec c 0), (Z.eqb_spec (0 - c) 0); try lia; f_equal; f_equal; lia.
  - apply StronglySorted_inv in Hr as [Hr F]. unfold below_count, has_key in *. cbn [filter existsb fst] in *.
    destruct (Nat.ltb_spec u v).
    + replace (Nat.eqb u v) with false in Hk by (symmetry; apply Nat.eqb_neq; lia). cbn [orb List.length subtract_row] in *.
      replace (Nat.ltb u v) with true by (symmetry; apply Nat.ltb_lt; lia). rewrite (IH v c Hr Hk).
      unfold insert_at, replace_at, remove_at. destruct (0 - c =? 0)%Z; reflexivity.
    + destruct (Nat.eqb_spec u v); [discriminate|]. cbn [subtract_row].
      replace (Nat.ltb u v) with false by (symmetry; apply Nat.ltb_ge; lia).
      replace (Nat.eqb u v) with false by (symmetry; apply Nat.eqb_neq; lia).
      assert (B0 : List.length (filter (fun r => Nat.ltb (fst r) v) R) = 0) by (apply (below_zero R u v); [exact F | lia]).
      rewrite B0. unfold insert_at, replace_at, remove_at. cbn [firstn skipn app].
      destruct (Z.eqb_spec c 0), (Z.eqb_spec (0 - c) 0); try lia; try reflexivity; f_equal; f_equal; lia.
Qed.

Lemma every_firstn : forall A (P : A -> Prop) j l, every P l -> every P (firstn j l).
Proof. induction j; intros [|x l] H; cbn [firstn every] in *; tauto || (split; [tauto | apply IHj; tauto]). Qed.
Lemma every_skipn : forall A (P : A -> Prop) j l, every P l -> every P (skipn j l).
Proof. induction j; intros [|x l] H; cbn [skipn every] in *; try tauto. apply IHj; tauto. Qed.
Lemma every_replace : forall A (P : A -> Prop) j a l, every P l -> P a -> every P (replace_at j a l).
Proof. intros. unfold replace_at. apply every_concat; [apply every_firstn; exact H|]. cbn [every]. split; [exact H0 | apply every_skipn; exact H]. Qed.
Lemma every_remove : forall A (P : A -> Prop) j l, every P l -> every P (remove_at j l).
Proof. intros. unfold remove_at. apply every_concat; [apply every_firstn | apply every_skipn]; exact H. Qed.
Lemma every_insert : forall A (P : A -> Prop) j a l, every P l -> P a -> every P (insert_at j a l).
Proof. intros. unfold insert_at. apply every_concat; [apply every_firstn; exact H|]. cbn [every]. split; [exact H0 | apply every_skipn; exact H]. Qed.

(* The difference, entry by entry; a zero entry is erased. *)
Lemma subtract_spec : forall refuse a b rows1 k1 rows2 k2 M n,
  below n M -> gives M a (enc_expression rows1 k1) -> gives M b (enc_expression rows2 k2) ->
  rows_fit rows1 -> increasing rows1 -> fits_wide k1 -> rows_fit rows2 -> increasing rows2 -> fits_wide k2 ->
  pure (kernel refuse (here "Builder::subtract" 0) [a; b]) M n
    (expects (RClass C_Expression) (fun e => enc_expression (fst e) (snd e))
       (fun e => fst e = subtract_rows rows2 rows1 /\ snd e = (k1 - k2)%Z /\
                 increasing (fst e) /\ rows_fit (fst e) /\ fits_wide (snd e))) only_allocation.
Proof.
  intros refuse a b rows1 k1 rows2 k2 M n B A C R1 I1 K1 R2 I2 K2. numerals.
  enter. repeat bind. shapes.
  repeat (lazymatch goal with |- wp (copy _ _) _ _ _ => fail | _ => step end).
  lazymatch goal with |- wp (copy _ ?v) ?Q _ (State ?Mc ?m) =>
    assert (Hc : forall m', m <= m' -> Q (State Mc m') v); [|apply wp_copy; [copying_tac | apply Hc; lia | apply Hc; lia | failing; go]] end.
  intros m' Lm. cbv beta. go.
  eapply (wp_each_row (fun i s => exists g' n', S m' <= n' /\
      increasing (subtract_rows (firstn i rows2) rows1) /\ rows_fit (subtract_rows (firstn i rows2) rows1) /\
      s = State ((m', Cell g' (VObj C_Expression
      [(F_terms, VMap None (RInt (KU 32)) (RInt (KI 128)) (enc_terms (subtract_rows (firstn i rows2) rows1)));
       (F_constant, V_wide k1)])) :: M1) n') M1).
  - eapply fetch_member; [exact F0 | reflexivity].
  - cbn [memory]. extends_tac.
  - exists 0, (S m'). split; [lia | split; [exact I1 | split; [exact R1 | reflexivity]]].
  - intros i r q s Hi Fq Rq (g' & n' & Ln & IR & FR & ->). unfold enc_terms in Hi. rewrite nth_error_map in Hi.
    destruct (nth_error rows2 i) as [[v c]|] eqn:E; [|discriminate]. injection Hi as <-. cbn [fst snd] in Fq.
    pose proof (every_nth _ _ _ _ _ R2 E) as [Iv Wc]. cbn [fst snd] in Iv, Wc.
    assert (Next : subtract_rows (firstn (S i) rows2) rows1 = subtract_row v c (subtract_rows (firstn i rows2) rows1))
      by (rewrite (firstn_snoc _ _ _ _ E); apply subtract_rows_snoc).
    rewrite Next. clear Next.
    remember (subtract_rows (firstn i rows2) rows1) as Rr eqn:ER. clear ER.
    numerals. go. cbn [map fst]. go.
    cbn [fst map_order]. rewrite (convert_in_kind (KU 32)) by (apply in_range; cbn; lia).
    eapply wp_position_increasing; [exact IR | cbv beta iota]. destruct (has_key v Rr) eqn:Hk; cbn [snd fst]; go.
    + destruct (found_row Rr v IR Hk) as [old NJ]. pose proof (subtract_row_found Rr v c old IR NJ) as SR.
      repeat row_step NJ. cbn [snd].
      assert (Lj : below_count v Rr < List.length (enc_terms Rr)) by (rewrite length_terms; apply nth_error_Some; congruence).
      destruct (in_kind (KI 128) (old - c)) eqn:Fit; [rewrite (convert_in_kind _ _ Fit)|].
      all: row_store NJ Lj. all: rewrite replace_terms.
      all: match goal with |- context [replace_at ?j (?v, ?z) ?R] =>
        assert (NJ2 : nth_error (replace_at j (v, z) R) j = Some (v, z)) by (apply nth_replace_at; rewrite length_terms in Lj; exact Lj) end.
      all: do 3 row_step NJ2. all: cbn [snd]; rewrite ?Fit; cbn [negb].
      2: go; leave; right; eexists; split; [reflexivity | eexists _, _; split; [|reflexivity]; lia].
      assert (Fw : fits_wide (old - c)) by (apply wide_in_kind; exact Fit).
      assert (FR' : rows_fit (replace_at (below_count v Rr) (v, (old - c)%Z) Rr))
        by (apply every_replace; [exact FR | cbn [fst snd]; split; [unfold fits_index; numerals; lia | exact Fw]]).
      pose proof (increasing_subtract_row Rr v c IR) as IS. rewrite SR in IS. numerals.
      do 40 row_step NJ2.
      repeat row_step NJ2.
      pose proof (keys_replace _ _ _ _ (old - c)%Z NJ) as KR.
      destruct (Z.eqb_spec (old - c) 0) as [Hz|Hz]; go.
      * cbn [fst map_order]. rewrite (convert_in_kind (KU 32)) by (apply in_range; cbn; lia).
        eapply wp_position_increasing; [exact (sorted_keys _ _ (eq_sym KR) IR) | cbv beta iota].
        rewrite (below_keys _ _ v KR), (has_keys _ _ v KR), Hk. cbn [fst snd Nat.add]. go.
        rewrite remove_terms. rewrite SR. replace (old - c =? 0)%Z with true by (symmetry; apply Z.eqb_eq; exact Hz).
        replace (old - c =? 0)%Z with true in IS by (symmetry; apply Z.eqb_eq; exact Hz).
        do 2 eexists. split; [|split; [exact IS | split; [apply every_remove; exact FR' | reflexivity]]]. lia.
      * rewrite SR. replace (old - c =? 0)%Z with false by (symmetry; apply Z.eqb_neq; exact Hz).
        replace (old - c =? 0)%Z with false in IS by (symmetry; apply Z.eqb_neq; exact Hz).
        do 2 eexists. split; [|split; [exact IS | split; [exact FR' | reflexivity]]]. lia.
    + pose proof (subtract_row_missing Rr v c IR Hk) as SR. destruct (insert_missing Rr v 0%Z IR Hk) as (IR' & Hk' & Bj).
      assert (NJ : nth_error (insert_at (below_count v Rr) (v, 0%Z) Rr) (below_count v Rr) = Some (v, 0%Z))
        by (apply nth_insert_at, below_count_le).
      assert (Lj : below_count v Rr < List.length (enc_terms (insert_at (below_count v Rr) (v, 0%Z) Rr)))
        by (rewrite length_terms; apply nth_error_Some; congruence).
      assert (FR0 : rows_fit (insert_at (below_count v Rr) (v, 0%Z) Rr))
        by (apply every_insert; [exact FR | cbn [fst snd]; split; [unfold fits_index; numerals; lia | unfold fits_wide; numerals; lia]]).
      cbn [fst Nat.add]. rewrite (convert_in_kind (KU 32)) by (apply in_range; cbn; lia). rewrite insert_terms.
      remember (insert_at (below_count v Rr) (v, 0%Z) Rr) as R' eqn:ER'.
      repeat row_step NJ. cbn [snd].
      destruct (in_kind (KI 128) (0 - c)) eqn:Fit; [rewrite (convert_in_kind _ _ Fit)|].
      all: row_store NJ Lj. all: rewrite replace_terms.
      all: match goal with |- context [replace_at ?j (?v, ?z) ?R] =>
        assert (NJ2 : nth_error (replace_at j (v, z) R) j = Some (v, z)) by (apply nth_replace_at; rewrite length_terms in Lj; exact Lj) end.
      all: do 3 row_step NJ2. all: cbn [snd]; rewrite ?Fit; cbn [negb].
      2: go; leave; right; eexists; split; [reflexivity | eexists _, _; split; [|reflexivity]; lia].
      assert (Fw : fits_wide (0 - c)) by (apply wide_in_kind; exact Fit).
      assert (FR' : rows_fit (replace_at (below_count v Rr) (v, (0 - c)%Z) R'))
        by (apply every_replace; [exact FR0 | cbn [fst snd]; split; [unfold fits_index; numerals; lia | exact Fw]]).
      pose proof (increasing_subtract_row Rr v c IR) as IS. rewrite SR in IS. rewrite <- ?ER' in IS. numerals.
      do 40 row_step NJ2.
      repeat row_step NJ2.
      pose proof (keys_replace _ _ _ _ (0 - c)%Z NJ) as KR.
      destruct (Z.eqb_spec (0 - c) 0) as [Hz|Hz]; go.
      * cbn [fst map_order]. rewrite (convert_in_kind (KU 32)) by (apply in_range; cbn; lia).
        eapply wp_position_increasing; [exact (sorted_keys _ _ (eq_sym KR) IR') | cbv beta iota].
        rewrite (below_keys _ _ v KR), (has_keys _ _ v KR), Hk', Bj. cbn [fst snd Nat.add]. go.
        rewrite remove_terms. rewrite SR. rewrite <- ?ER'. replace (0 - c =? 0)%Z with true by (symmetry; apply Z.eqb_eq; exact Hz).
        replace (0 - c =? 0)%Z with true in IS by (symmetry; apply Z.eqb_eq; exact Hz).
        do 2 eexists. split; [|split; [exact IS | split; [apply every_remove; exact FR' | reflexivity]]]. lia.
      * rewrite SR. rewrite <- ?ER'. replace (0 - c =? 0)%Z with false by (symmetry; apply Z.eqb_neq; exact Hz).
        replace (0 - c =? 0)%Z with false in IS by (symmetry; apply Z.eqb_neq; exact Hz).
        do 2 eexists. split; [|split; [exact IS | split; [exact FR' | reflexivity]]]. lia.
  - intros s (g' & n' & Ln & IR & FR & ->). rewrite length_terms, firstn_all in *.
    repeat (lazymatch goal with |- wp (overflowing _ _ _ _) _ _ _ => fail | _ => step end). unfold overflowing. do 4 step.
    destruct (in_kind (KI 128) (k1 - k2)) eqn:Fit; [rewrite (convert_in_kind _ _ Fit)|]. all: go.
    + leave. left. exists (subtract_rows rows2 rows1, (k1 - k2)%Z). split; [reflexivity|]. cbn [fst snd].
      split; [reflexivity | split; [reflexivity | split; [exact IR | split; [exact FR | apply wide_in_kind; exact Fit]]]].
    + leave. right. eexists. split; [reflexivity | eexists _, _; split; [|reflexivity]; lia].
Qed.
#[export] Hint Resolve subtract_spec : kernel_specs.

(* ------------------------------------------------------------------------ *)
(* Canonical forms.                                                         *)

Lemma coeff_esub : forall e1 e2 w, coeff (eterms (esub e1 e2)) w = (coeff (eterms e1) w - coeff (eterms e2) w)%Z.
Proof. intros. unfold esub, eneg. cbn [eterms]. rewrite coeff_app, coeff_negated. lia. Qed.



Lemma increasing_length : forall R lo, increasing R -> rows_fit R -> Forall (fun r => lo <= fst r) R -> (Z.of_nat lo <= 2 ^ 32)%Z ->
  (Z.of_nat (List.length R) + Z.of_nat lo <= 2 ^ 32)%Z.
Proof.
  induction R as [|r R IH]; intros lo Hr Fr Lo Hl; cbn [List.length]; [lia|].
  apply StronglySorted_inv in Hr as [Hr F]. destruct Fr as [[Ir _] Fr]. apply Forall_cons_iff in Lo as [Lo _].
  unfold fits_index in Ir. specialize (IH (S (fst r)) Hr Fr). rewrite Forall_forall in F.
  assert (Fs : Forall (fun x => S (fst r) <= fst x) R) by (rewrite Forall_forall; intros x Hx; specialize (F x Hx); cbn in F; lia).
  specialize (IH Fs ltac:(lia)). lia.
Qed.
Lemma canonical_fits : forall R k, increasing R -> rows_fit R -> fits_wide k ->
  constraint_fits {| terms := filter (fun r => negb (Z.eqb (snd r) 0)) R; constant := k |}.
Proof.
  intros R k Hr Fr Fk. unfold constraint_fits. cbn [terms constant].
  split; [|split; [apply every_filter; exact Fr | exact Fk]].
  pose proof (increasing_length R 0 Hr Fr ltac:(rewrite Forall_forall; intros; lia) ltac:(lia)) as L.
  pose proof (filter_length_le (fun r => negb (Z.eqb (snd r) 0)) R) as L'. unfold fits_size. lia.
Qed.
Lemma increasing_subtract_rows : forall rows2 rows1, increasing rows1 -> increasing (subtract_rows rows2 rows1).
Proof.
  unfold subtract_rows. induction rows2 as [|r rows2 IH]; intros R IR; cbn [fold_left]; [exact IR|].
  apply IH, increasing_subtract_row, IR.
Qed.
(* The kernel's difference, zeros dropped, is the canonical form of the model's. *)
Lemma difference_canonical : forall rows1 k1 e1 rows2 k2 e2 m,
  expr_equiv rows1 k1 e1 -> expr_equiv rows2 k2 e2 ->
  {| terms := filter (fun r => negb (Z.eqb (snd r) 0)) (subtract_rows rows2 rows1); constant := (k1 - k2 + m)%Z |} =
  canonical (Linear.finish (esub e1 e2) m).
Proof.
  intros rows1 k1 e1 rows2 k2 e2 m (I1 & C1 & ->) (I2 & C2 & ->). unfold canonical, Linear.finish. cbn [terms constant].
  f_equal. apply canon_of_totals.
  - apply increasing_subtract_rows, I1.
  - intros w. rewrite coeff_subtract_rows, C1, C2, coeff_esub. reflexivity.
Qed.

(* lhs - rhs + margin <= 0, in canonical form. *)
Lemma linear_spec : forall refuse p a b c rows1 k1 rows2 k2 e1 e2 l m M n,
  below n M -> gives M a (enc_expression rows1 k1) -> gives M b (enc_expression rows2 k2) -> gives M c (VInt l m) ->
  expr_equiv rows1 k1 e1 -> expr_equiv rows2 k2 e2 -> rows_fit rows1 -> rows_fit rows2 ->
  fits_wide k1 -> fits_wide k2 -> fits_wide m ->
  pure (kernel refuse (here "Builder::linear" 0) [RLoc p; a; b; c]) M n
    (expects (RClass C_LinearConstraint) enc_constraint
       (fun x => x = canonical (Linear.finish (esub e1 e2) m) /\ constraint_fits x)) only_allocation.
Proof.
  intros refuse p a b c rows1 k1 rows2 k2 e1 e2 l m M n B A Bb Cc E1 E2 R1 R2 K1 K2 Km.
  pose proof (difference_canonical rows1 k1 e1 rows2 k2 e2 m E1 E2) as D.
  destruct E1 as [I1 _]. destruct E2 as [I2 _].
  enter. unfold located. cbv beta iota. repeat bind.
  lazymatch type of F1 with context [Some (V_wide ?z)] => replace z with m in F1 by
    (first [apply convert_in_kind, wide_in_kind, Km | unfold fits_wide in Km; change (2 ^ 127)%Z with 170141183460469231731687303715884105728%Z in Km; rewrite Z.mod_small; lia]) end.
  shapes. go.
  destruct Y as [(e & -> & (Ee & Ek & IE & RE & KE)) | (e & -> & (kk & ss & Hk & ->))]; go.
  unfold extend, at_cell. cbn [root version path app is_dynamic]. go.
  match goal with |- wp (kernel _ _ [_; RVal (V_wide ?z)]) _ _ _ =>
    replace z with m by (unfold fits_wide in Km; change (2 ^ 127)%Z with
      170141183460469231731687303715884105728%Z in Km; rewrite Z.mod_small; lia)
  end. go.
  destruct Y as [(x & -> & (Ex & Kx)) | (x & -> & H)]; go.
  all: try leave.
  all: try (right; eexists; split; [reflexivity | first [exact H | exists kk, ss; split; [exact Hk | reflexivity]]]).
  all: try (left; exists x; split; [reflexivity|]; subst x; rewrite Ee, Ek; split; [exact D|];
    apply canonical_fits; [apply increasing_subtract_rows, I1 | rewrite <- Ee; exact RE | rewrite <- Ek; exact Kx]).
Qed.
#[export] Hint Resolve linear_spec : kernel_specs.

(* ------------------------------------------------------------------------ *)
(* What linear.cpp takes from the other sources.                            *)

Abbreviation C_Polynomial := ltac:(kernel_symbol "Polynomial") (only parsing).
Abbreviation C_Monomial := ltac:(kernel_symbol "Monomial") (only parsing).
Abbreviation F_monomials := ltac:(kernel_symbol "monomials") (only parsing).
Abbreviation F_factors := ltac:(kernel_symbol "factors") (only parsing).
Abbreviation F_coefficient := ltac:(kernel_symbol "coefficient") (only parsing).

Definition enc_monomial (m : mono) : value :=
  VObj C_Monomial [(F_factors, VVec (RClass C_Term) (map enc_of_term (fst m))); (F_coefficient, V_wide (snd m))].
Definition enc_polynomial (w : nat) (s : bool) (p : poly) : value :=
  VObj C_Polynomial
    [(F_type, enc_int w (sign_number s)); (F_monomials, VVec (RClass C_Monomial) (map enc_monomial (fst p)));
     (F_constant, V_wide (snd p))].
(* A monomial's coefficient is a nonzero residue at a machine type, a nonzero
   integer at z; distinct monomials have distinct factors. *)
Definition residue (w : nat) (z : Z) : Prop := match w with O => fits_wide z | S _ => (0 <= z < 2 ^ Z.of_nat w)%Z end.
Definition polynomial_fits (w : nat) (s : bool) (p : poly) : Prop :=
  fits_size (List.length (fst p)) /\ residue w (snd p) /\
  every (fun m => fits_size (List.length (fst m)) /\ every term_fits (fst m) /\ residue w (snd m) /\ snd m <> 0%Z) (fst p) /\
  NoDup (map (fun m => rfactors w s (fst m)) (fst p)).

Definition polynomial_refines : Prop := forall refuse a b c t w s L M n,
  below n M -> gives M a (enc_of_term t) -> term_fits t -> gives M b (enc_int w (sign_number s)) -> int_ty_ok w s = true ->
  limits_at M c L ->
  pure (kernel refuse (arithmetic_function "polynomial" 0) [a; b; c]) M n
    (expects (RClass C_Polynomial) (enc_polynomial w s) (fun p => p = Normalize.read w s t /\ polynomial_fits w s p)) only_allocation.
(* front() of an empty vector is undefined, so the factors are not none; every
   caller shows it, for a polynomial's monomials by read_with_factors. *)
Definition render_factors_refines : Prop := forall refuse a b w s fs M n,
  below n M -> gives M a (enc_int w (sign_number s)) -> gives M b (VVec (RClass C_Term) (map enc_of_term fs)) ->
  int_ty_ok w s = true -> fs <> [] -> fits_size (List.length fs) -> every term_fits fs ->
  pure (kernel refuse (arithmetic_function "render_factors" 0) [a; b]) M n
    (fun r => r = RVal (enc_of_term (rfactors w s fs)) /\ term_fits (rfactors w s fs)) only_allocation.
Definition value_of_refines : Prop := forall refuse a b w s z M n,
  below n M -> gives M a (enc_int w (sign_number s)) -> gives M b (V_wide z) -> int_ty_ok w s = true -> residue w z ->
  pure (kernel refuse (arithmetic_function "value_of" 0) [a; b]) M n (yields (V_wide (twrap w s z))) only_allocation.
Definition literal_integer_refines : Prop := forall refuse a w s v M n,
  below n M -> gives M a (VObj C_Literal [(F_type, enc_int w (sign_number s)); (F_value, V_wide v)]) ->
  int_ty_ok w s = true -> fits_wide v ->
  pure (kernel refuse (arithmetic_function "literal_integer" 0) [a]) M n (yields (V_wide (twrap w s v))) only_allocation.
(* Term::primitive takes its operands by value. *)
Definition primitive_term_refines : Prop := forall refuse a b c o w s ts M n,
  below n M -> gives M a (VEnum E_PrimOp (Z.of_nat (op_number o))) -> gives M b (enc_int w (sign_number s)) ->
  gives M c (VVec (RClass C_Term) (map enc_of_term ts)) -> fits_width w -> fits_size (List.length ts) -> every term_fits ts ->
  pure (kernel refuse ltac:(function_number "kernel/include/cppl/kernel/term.hpp" "Term::primitive" 0)
    [a; b; c]) M n (yields (enc_of_term (Prim o w s ts))) only_allocation.

(* Every promise of another source that the Builder relies on. *)
Definition linear_premises : Prop :=
  type_of_refines /\ normalize_refines /\ compare_refines /\ polynomial_refines /\ render_factors_refines /\
  value_of_refines /\ literal_integer_refines /\ primitive_term_refines.

(* ------------------------------------------------------------------------ *)
(* What the Builder's functions promise.                                    *)

(* The Builder is the object in the cell c0, made for a context, limits and
   binders that are objects in older cells. *)
Definition apart (c0 : nat) (a : rv) : Prop := match a with RVal _ => True | RLoc p | RMove p => root p <> c0 end.
Definition builder_at (N : heap) (c0 : nat) (ds : list definition) (L : core_limits) (G : list ty) (r : nat)
    (St : Linear.state) : Prop :=
  exists g b pc pl lv revision q first t before after,
    lookup c0 N = Some (Cell g b) /\ builder_of b pc pl lv r St /\
    root pc < c0 /\ fetch N pc = Some (enc_context ds revision) /\ context_fits ds /\
    root pl < c0 /\ fetch N pl = Some (enc_limits L) /\ limits_fit L /\
    lv = VSpan q first (List.length G) /\ root q < c0 /\ List.length before = first /\
    fetch N q = Some (VVec t (before ++ map enc_ty (rev G) ++ after)) /\ fits_size (List.length G) /\ every ty_fits G.

(* The Builder is an object of its class, whatever its state: what a call of its members needs. *)
Lemma builder_class : forall N c0 ds L G r St, builder_at N c0 ds L G r St -> has_class N (at_cell c0) C_Builder.
Proof.
  intros N c0 ds L G r St (g & b & pc & pl & lv & revision & q & first & t & before & after & Lk & Bo & _).
  destruct Bo as (hints & vt & xt & dt & rt & _ & -> & _). eexists.
  unfold fetch. cbn [root at_cell]. rewrite Lk. reflexivity.
Qed.
Lemma has_class_there : forall a d M c0 c, c0 <> a -> has_class ((a, d) :: M) (at_cell c0) c <-> has_class M (at_cell c0) c.
Proof. intros a d M c0 c H. unfold has_class. rewrite fetch_there by exact H. reflexivity. Qed.
Lemma has_class_extends : forall N M p c, has_class N p c -> extends N M -> has_class M p c.
Proof. intros N M p c [fs F] X. exists fs. eapply fetch_extends; eassumption. Qed.
Ltac builder_object :=
  repeat rewrite has_class_there by lia;
  match goal with H : builder_at ?N ?c0 _ _ _ _ _ |- has_class ?M (at_cell ?c0) _ =>
    let X := fresh "X" in pose proof (builder_class _ _ _ _ _ _ _ H) as X; repeat rewrite has_class_there in X by lia;
    first [exact X | eapply has_class_extends; [exact X | extends_tac]] end.
#[export] Hint Extern 1 (has_class _ (at_cell _) _) => builder_object : kernel_objects.

(* The level of BuilderFuel in the Builder of the cell c0: the calls it still allows. *)
Definition level_at (M : heap) (c0 r : nat) : Prop :=
  fetch M (Place c0 None [PField F_fuel_; PField F_remaining_]) = Some (VInt (KU 32) (Z.of_nat r)).

Section Specifications.
Variables (ds : list definition) (L : core_limits) (G : list ty).
Abbreviation sig := (signature_of ds).
Abbreviation bodies := (body_of ds).
Abbreviation normal_fuel := (S (max_term_depth L)).
(* A result of the model for every fuel from some point on. *)
Definition eventually {A} (f : nat -> option A) (a : A) : Prop := exists l, forall l', l <= l' -> f l' = Some a.

(* A call of a member with the given fuel: only the Builder changes; a good
   result is the model's, with the Builder standing for the model's state after
   it. Where it ends otherwise, the Builder's level is the one it had. *)
Definition member_call_at (refuse : platform) (i : positive) (args : list rv) (N : heap) (n c0 : nat)
    (r : nat) (t : rty) (good : value -> Linear.state -> Prop) : Prop :=
  wp (kernel refuse i (RLoc (at_cell c0) :: args))
    (fun u res => exists cell, memory u = update c0 cell N /\ n <= next u /\
       ((exists v St', res = RVal (VExp t (RClass C_CoreError) true v) /\ builder_at (memory u) c0 ds L G r St' /\ good v St') \/
        (exists v, res = RVal (VExp t (RClass C_CoreError) false v) /\ core_error v /\ level_at (memory u) c0 r)))
    (fun u e => exists cell, memory u = update c0 cell N /\ n <= next u /\ only_allocation e /\ level_at (memory u) c0 r)
    (State N n).
Definition member_call (i : positive) (args : list rv) (N : heap) (n c0 : nat) (r : nat) (t : rty)
    (good : value -> Linear.state -> Prop) : Prop :=
  forall refuse, member_call_at refuse i args N n c0 r t good.

(* The members that call each other, at a fixed fuel for a proof by induction on it. *)
Definition value_refines_at (refuse : platform) : Prop := forall N n c0 r St a t b w s,
  below n N -> c0 < n -> builder_at N c0 ds L G r St ->
  gives N a (enc_of_term t) -> apart c0 a -> term_fits t -> gives N b (enc_int w (sign_number s)) -> apart c0 b ->
  int_ty_ok w s = true ->
  member_call_at refuse (here "Builder::value" 0) [a; b] N n c0 r (RClass C_Expression) (fun v St' =>
    exists rows k e, v = enc_expression rows k /\ expr_same rows k e /\ rows_fit rows /\ fits_wide k /\
      eventually (fun l => Linear.value sig bodies G normal_fuel l St t w s) (St', e)).
Definition value_refines : Prop := forall refuse, value_refines_at refuse.

Definition variable_refines_at (refuse : platform) : Prop := forall N n c0 r St a b w s fs,
  below n N -> c0 < n -> builder_at N c0 ds L G r St ->
  gives N a (enc_int w (sign_number s)) -> apart c0 a -> int_ty_ok w s = true ->
  gives N b (VVec (RClass C_Term) (map enc_of_term fs)) -> apart c0 b -> fs <> [] -> fits_size (List.length fs) -> every term_fits fs ->
  member_call_at refuse (here "Builder::variable" 0) [a; b] N n c0 r (RInt (KU 32)) (fun v St' =>
    exists i, v = V_index i /\ eventually (fun l => Linear.variable sig bodies G normal_fuel l St w s fs) (St', i)).
Definition variable_refines : Prop := forall refuse, variable_refines_at refuse.

Definition enc_prim (o : op) (w : nat) (s : bool) (ts : list term) : value :=
  VObj C_Prim [(F_op, VEnum E_PrimOp (Z.of_nat (op_number o))); (F_type, enc_int w (sign_number s));
               (F_arguments, VVec (RClass C_Term) (map enc_of_term ts))].

Definition define_conversion_refines_at (refuse : platform) : Prop := forall N n c0 r St a i b w s x,
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> gives N a (V_index i) -> apart c0 a -> fits_index i ->
  i < List.length (svars St) -> gives N b (enc_prim OConvert w s [x]) -> apart c0 b -> int_ty_ok w s = true -> term_fits x ->
  member_call_at refuse (here "Builder::define_conversion" 0) [a; b] N n c0 r RUnit (fun v St' =>
    v = VUnit /\ eventually (fun l => Linear.define_conversion sig bodies G normal_fuel l St i w s x) St').
Definition define_conversion_refines : Prop := forall refuse, define_conversion_refines_at refuse.

Definition define_division_refines_at (refuse : platform) : Prop := forall N n c0 r St b o w s x y,
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> is_division o = true ->
  gives N b (enc_prim o w s [x; y]) -> apart c0 b -> int_ty_ok w s = true -> term_fits x -> term_fits y ->
  member_call_at refuse (here "Builder::define_division" 0) [b] N n c0 r RUnit (fun v St' =>
    v = VUnit /\ eventually (fun l => Linear.define_division sig bodies G normal_fuel l St w s x y) St').
Definition define_division_refines : Prop := forall refuse, define_division_refines_at refuse.

Definition truth_refines_at (refuse : platform) : Prop := forall N n c0 r St a t h,
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> gives N a (enc_of_term t) -> apart c0 a -> term_fits t ->
  member_call_at refuse (here "Builder::truth" 0) [a; RVal (VBool h)] N n c0 r RUnit (fun v St' =>
    v = VUnit /\ eventually (fun l => Linear.truth sig bodies G normal_fuel l St t h) St').
Definition truth_refines : Prop := forall refuse, truth_refines_at refuse.

(* unbounded and product_always_fits read both operands first. *)
Definition operands (l : nat) (St : Linear.state) (x y : term) (w : nat) (s : bool) : option (Linear.state * (Linear.expr * Linear.expr)) :=
  match Linear.value sig bodies G normal_fuel l St x w s with
  | Some (S1, e1) => match Linear.value sig bodies G normal_fuel l S1 y w s with
                     | Some (S2, e2) => Some (S2, (e1, e2)) | None => None end
  | None => None
  end.
Definition enc_optional_expression (o : option (list (nat * Z) * Z)) : value :=
  VOpt (RClass C_Expression) (option_map (fun e => enc_expression (fst e) (snd e)) o).
Definition unbounded_result (St : Linear.state) (o : op) (w : nat) (s : bool) (x y : term)
    (v : value) (St' : Linear.state) : Prop :=
  exists ex ey o', v = enc_optional_expression o' /\ eventually (fun l => operands l St x y w s) (St', (ex, ey)) /\
    match o' with
    | Some (rows, k) => exists e, Linear.exact o ex ey = Some e /\ expr_equiv rows k e /\ rows_fit rows /\ fits_wide k
    | None => Linear.exact o ex ey = None
    end.
Definition unbounded_refines_at (refuse : platform) : Prop := forall N n c0 r St b o w s x y,
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> is_fits o = true ->
  gives N b (enc_prim o w s [x; y]) -> apart c0 b -> int_ty_ok w s = true -> term_fits x -> term_fits y ->
  member_call_at refuse (here "Builder::unbounded" 0) [b] N n c0 r (ROpt (RClass C_Expression))
    (unbounded_result St o w s x y).
Definition unbounded_refines : Prop := forall refuse, unbounded_refines_at refuse.
Definition product_always_fits_refines_at (refuse : platform) : Prop := forall N n c0 r St b o w s x y,
  below n N -> c0 < n -> builder_at N c0 ds L G r St ->
  gives N b (enc_prim o w s [x; y]) -> apart c0 b -> int_ty_ok w s = true -> term_fits x -> term_fits y ->
  member_call_at refuse (here "Builder::product_always_fits" 0) [b] N n c0 r (RInt KBool) (fun v St' =>
    if op_eqb o MulFits then
      exists ex ey, eventually (fun l => operands l St x y w s) (St', (ex, ey)) /\ v = VBool (Linear.product_fits St' ex ey w s)
    else v = VBool false /\ St' = St).
Definition product_always_fits_refines : Prop := forall refuse, product_always_fits_refines_at refuse.

(* Members that only read the Builder. *)
Definition reads_at (refuse : platform) (i : positive) (args : list rv) (N : heap) (n c0 : nat)
    (P : rv -> Prop) : Prop :=
  pure (kernel refuse i (RLoc (at_cell c0) :: args)) N n P only_allocation.
Definition reads (i : positive) (args : list rv) (N : heap) (n c0 : nat) (P : rv -> Prop) : Prop :=
  forall refuse, reads_at refuse i args N n c0 P.
(* The model's range runs over the raw terms, so the kernel's rows are a
   permutation of them. *)
Definition static_range_refines : Prop := forall N n c0 r St a rows k e,
  below n N -> c0 < n -> builder_at N c0 ds L G r St ->
  gives N a (enc_expression rows k) -> apart c0 a -> expr_same rows k e -> rows_fit rows -> fits_wide k ->
  reads (here "Builder::static_range" 0) [a] N n c0 (fun res => exists o, res = RVal (VOpt (RPair (RInt (KI 128)) (RInt (KI 128)))
      (option_map (fun p => VPair (V_wide (fst p)) (V_wide (snd p))) o)) /\
    match o with
    | Some p => Linear.static_range St e = Some p
    | None => Linear.static_range St e = None \/ exists p, Linear.static_range St e = Some p /\ ~ (fits_wide (fst p) /\ fits_wide (snd p))
    end).
(* A hint for producers: two numbers, and nothing claimed of them. *)
Definition wrap_range_refines : Prop := forall N n c0 r St a b rows k w s,
  below n N -> c0 < n -> builder_at N c0 ds L G r St ->
  gives N a (enc_expression rows k) -> apart c0 a -> rows_fit rows -> fits_wide k ->
  every (fun x => fst x < List.length (svars St)) rows -> gives N b (enc_int w (sign_number s)) -> apart c0 b ->
  int_ok w = true ->
  reads (here "Builder::wrap_range" 0) [a; b] N n c0 (fun res => exists x y, res = RVal (VPair (V_wide x) (V_wide y))).

(* Members that add constraints. The expressions are the model's up to the
   order and grouping of their terms. *)
Definition adds (i : positive) (args : list rv) (N : heap) (n c0 r : nat) (St : Linear.state) (St' : Linear.state) : Prop :=
  member_call i args N n c0 r RUnit (fun v S2 => v = VUnit /\ S2 = St').
Definition expression_at (N : heap) (c0 : nat) (a : rv) (e : Linear.expr) : Prop :=
  exists rows k, gives N a (enc_expression rows k) /\ apart c0 a /\ expr_equiv rows k e /\ rows_fit rows /\ fits_wide k.
Definition constrain_refines : Prop := forall N n c0 r St a e b l x,
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> expression_at N c0 a e ->
  gives N b (VInt l x) -> apart c0 b -> fits_wide x ->
  adds (here "Builder::constrain" 0) [a; b] N n c0 r St (Linear.constrain St e x).
Definition bound_refines : Prop := forall N n c0 r St a e b w s,
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> expression_at N c0 a e ->
  gives N b (enc_int w (sign_number s)) -> apart c0 b -> int_ty_ok w s = true ->
  adds (here "Builder::bound" 0) [a; b] N n c0 r St (Linear.bound St e w s).
Definition outside_refines : Prop := forall N n c0 r St a e b w s,
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> expression_at N c0 a e ->
  gives N b (enc_int w (sign_number s)) -> apart c0 b -> int_ty_ok w s = true ->
  adds (here "Builder::outside" 0) [a; b] N n c0 r St (Linear.outside St e w s).
Definition before_refines : Prop := forall N n c0 r St a b c e1 e2 l m,
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> expression_at N c0 a e1 -> expression_at N c0 b e2 ->
  gives N c (VInt l m) -> apart c0 c -> fits_wide m ->
  adds (here "Builder::before" 0) [a; b; c] N n c0 r St (Linear.before St e1 e2 m).
Definition equal_refines : Prop := forall N n c0 r St a b e1 e2,
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> expression_at N c0 a e1 -> expression_at N c0 b e2 ->
  adds (here "Builder::equal" 0) [a; b] N n c0 r St (Linear.equal St e1 e2).
Definition differ_refines : Prop := forall N n c0 r St a b e1 e2,
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> expression_at N c0 a e1 -> expression_at N c0 b e2 ->
  adds (here "Builder::differ" 0) [a; b] N n c0 r St (Linear.differ St e1 e2).
Definition linear_refines : Prop := forall N n c0 r St a b c e1 e2 l m,
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> expression_at N c0 a e1 -> expression_at N c0 b e2 ->
  gives N c (VInt l m) -> fits_wide m ->
  reads (here "Builder::linear" 0) [a; b; c] N n c0
    (expects (RClass C_LinearConstraint) enc_constraint (fun c => c = canonical (Linear.finish (esub e1 e2) m) /\ constraint_fits c)).

(* fact and refuted, the public entry points of the Builder. *)
Definition fact_refines : Prop := forall N n c0 r St a P,
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> gives N a (enc_of_prop P) -> apart c0 a -> prop_fits P ->
  member_call (here "Builder::fact" 0) [a] N n c0 r RUnit (fun v St' =>
    v = VUnit /\ eventually (fun l => Linear.fact sig bodies G normal_fuel l St P) St').
Definition refuted_refines : Prop := forall N n c0 r St a P,
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> gives N a (enc_of_prop P) -> apart c0 a -> prop_fits P ->
  member_call (here "Builder::refuted" 0) [a] N n c0 r RUnit (fun v St' =>
    v = VUnit /\ eventually (fun l => Linear.refuted sig bodies G normal_fuel l St P) St').

End Specifications.

Lemma linear_refines_holds : forall ds L G, linear_refines ds L G.
Proof.
  intros ds L G N n c0 r St a b c e1 e2 l m B _ _ (rows1 & k1 & A & _ & E1 & R1 & K1) (rows2 & k2 & Bb & _ & E2 & R2 & K2) Cc Km
    refuse.
  exact (linear_spec refuse (at_cell c0) a b c rows1 k1 rows2 k2 e1 e2 l m N n B A Bb Cc E1 E2 R1 R2 K1 K2 Km).
Qed.

(* The translation: a good system of the kernel is the model's, each
   constraint in canonical form. *)
Definition arithmetic_system_canonical_refines : Prop := forall refuse a b c d e ds Fs P L G M n,
  below n M -> context_at M a ds -> shows M b (map enc_of_prop Fs) -> gives M c (enc_of_prop P) ->
  limits_at M d L -> locals_at M e G -> fits_size (List.length Fs) -> every prop_fits Fs -> prop_fits P ->
  pure (kernel refuse (linear_function "arithmetic_system" 0) [a; b; c; d; e]) M n
    (fun r => (exists s v, r = RVal (VExp (RClass C_ArithmeticSystem) (RClass C_CoreError) true v) /\
                 system_object (canonical_system s) v /\ system_fits (canonical_system s) /\
                 exists l, forall l', (l <= l')%nat ->
                   arithmetic_system_at (signature_of ds) (body_of ds) G (S (max_term_depth L)) l' Fs P = Some s) \/
              (exists v, r = RVal (VExp (RClass C_ArithmeticSystem) (RClass C_CoreError) false v) /\ core_error v))
    (fun e => only_allocation e \/ e = SubstitutionFailure).

Lemma comparison_number_op : forall o, comparison_number (op_number o) = Linear.is_comparison o.
Proof. destruct o; reflexivity. Qed.
Lemma representability_number_op : forall o, representability_number (op_number o) = is_fits o.
Proof. destruct o; reflexivity. Qed.
