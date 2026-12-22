(* Builder::wrap_range: a hint for producers, two numbers of which nothing is claimed. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Normalize Certificate Linear NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinear NativeKernelLinearState NativeKernelLinearRanges NativeKernelLinearStatic.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Ltac same_wrap := cbn [memory]; unwrap; reflexivity.
#[local] Ltac store_same ::= same_wrap.

(* The bounds of every admitted type: those the kernel computes for @Z, of
   width 0, are 0 and -1, as the model's. *)
Lemma modulus_unbounded_spec : forall refuse a M n, below n M -> gives M a (enc_int 0 (sign_number true)) ->
  pure (kernel refuse (here "modulus" 0) [a]) M n (yields (V_wide 1%Z)) only_allocation.
Proof. intros refuse a M n B A. enter. repeat bind. shapes. go. leave. reflexivity. Qed.
Section SupportedTypes.
#[local] Hint Resolve modulus_unbounded_spec : kernel_specs.
Lemma lowest_unbounded_spec : forall refuse a M n, below n M -> gives M a (enc_int 0 (sign_number true)) ->
  pure (kernel refuse (here "lowest" 0) [a]) M n (yields (V_wide 0%Z)) only_allocation.
Proof. intros refuse a M n B A. enter. repeat bind. shapes. run. all: try (vm_compute; split; discriminate). all: try (exfalso; cbn in *; congruence). all: leave; reflexivity. Qed.
Lemma highest_unbounded_spec : forall refuse a M n, below n M -> gives M a (enc_int 0 (sign_number true)) ->
  pure (kernel refuse (here "highest" 0) [a]) M n (yields (V_wide (-1)%Z)) only_allocation.
Proof. intros refuse a M n B A. enter. repeat bind. shapes. run. all: try (vm_compute; split; discriminate). all: try (exfalso; cbn in *; congruence). all: leave; reflexivity. Qed.
End SupportedTypes.

Lemma admitted_cases : forall w s, int_ty_ok w s = true -> (w = 0 /\ s = true) \/ machine_width w.
Proof.
  intros [|w] s H; [left; destruct s; [auto | discriminate H] | right]. unfold int_ty_ok, int_ok in H. unfold machine_width.
  apply orb_true_iff in H as [H|H]; apply andb_true_iff in H as [H1 H2]; [apply Nat.leb_le in H1, H2; lia | discriminate H1].
Qed.
Lemma lowest_admitted_spec : forall refuse a w s M n, below n M -> gives M a (enc_int w (sign_number s)) -> int_ty_ok w s = true ->
  pure (kernel refuse (here "lowest" 0) [a]) M n (yields (V_wide (min_int w s))) only_allocation.
Proof.
  intros refuse a w s M n B A Ok. destruct (admitted_cases _ _ Ok) as [[-> ->]|W]; [exact (lowest_unbounded_spec _ _ _ _ B A) | exact (lowest_spec _ _ _ _ _ _ B A W)].
Qed.
Lemma highest_admitted_spec : forall refuse a w s M n, below n M -> gives M a (enc_int w (sign_number s)) -> int_ty_ok w s = true ->
  pure (kernel refuse (here "highest" 0) [a]) M n (yields (V_wide (max_int w s))) only_allocation.
Proof.
  intros refuse a w s M n B A Ok. destruct (admitted_cases _ _ Ok) as [[-> ->]|W]; [exact (highest_unbounded_spec _ _ _ _ B A) | exact (highest_spec _ _ _ _ _ _ B A W)].
Qed.
Lemma admitted_bounds : forall w s, int_ty_ok w s = true ->
  (-9223372036854775808 <= min_int w s <= 0 /\ -1 <= max_int w s < 18446744073709551616)%Z.
Proof.
  intros w s Ok. destruct (admitted_cases _ _ Ok) as [[-> ->]|W]; [cbn; lia|].
  pose proof (machine_powers w W) as (P1 & P2). unfold min_int, max_int. destruct s; lia.
Qed.
Lemma machine_value_bounds : forall w s, machine_width w ->
  (-9223372036854775808 <= min_int w s <= 0 /\ 0 <= max_int w s < 18446744073709551616)%Z.
Proof. intros w s W. pose proof (machine_powers w W) as (P1 & P2). unfold min_int, max_int. destruct s; lia. Qed.
Lemma quotient_small : forall x d, fits_wide x -> (2 <= d)%Z ->
  (-85070591730234615865843651857942052864 <= Z.quot x d <= 85070591730234615865843651857942052864)%Z /\
  (-85070591730234615865843651857942052864 <= x / d <= 85070591730234615865843651857942052864)%Z.
Proof.
  intros x d F D. unfold fits_wide in F. split; split.
  - destruct (Z.le_gt_cases 0 x) as [P|P]; [pose proof (Z.quot_pos x d P ltac:(lia)); lia|].
    rewrite <- (Z.opp_involutive x), Z.quot_opp_l, Z.quot_div_nonneg by lia.
    assert ((- x) / d <= 85070591730234615865843651857942052864)%Z by (apply Z.div_le_upper_bound; nia). lia.
  - destruct (Z.le_gt_cases 0 x) as [P|P]; [rewrite Z.quot_div_nonneg by lia; apply Z.div_le_upper_bound; nia|].
    rewrite <- (Z.opp_involutive x), Z.quot_opp_l, Z.quot_div_nonneg by lia.
    pose proof (Z.div_pos (- x) d ltac:(lia) ltac:(lia)). lia.
  - apply Z.div_le_lower_bound; nia.
  - apply Z.div_le_upper_bound; nia.
Qed.

Section Wrap.
Variables (ds : list definition) (L : core_limits) (G : list ty).
Definition pair_of_wides (r : rv) : Prop := exists x y, r = RVal (VPair (V_wide x) (V_wide y)) /\ fits_wide x /\ fits_wide y.

Ltac bounds_call :=
  cbv beta iota; try (apply wp_chain; apply wp_ret; cbv beta);
  eapply wp_pure; [first [eapply lowest_admitted_spec | eapply highest_admitted_spec];
      [below_tac | cbn [gives]; match goal with Ft : forall _, _ -> fetch _ (member ?q 100%positive) = _ |- _ => apply Ft; cbn [memory]; extends_tac end | assumption]
    | result_tac; shapes | intros; go].
Ltac overflowed := sign_steps; go; leave; exists 1%Z, 0%Z; split; [reflexivity | unfold fits_wide; lia].
Ltac in_range_step := lazymatch goal with |- _ => overflow_split; [|overflowed] end.
Ltac type_call spec Mw := cbv beta iota; try (apply wp_chain; apply wp_ret; cbv beta);
  eapply wp_pure; [eapply spec; [below_tac | gives_tac | exact Mw] | result_tac; shapes | intros; go].
Ltac quotient_call spec := cbv beta iota; try (apply wp_chain; apply wp_ret; cbv beta);
  eapply wp_pure; [eapply spec; [below_tac | gives_tac | gives_tac | assumption | assumption | lia | try (unfold fits_wide; lia) ..]
    | result_tac; shapes | intros; go].
Lemma wrap_range_at : forall refuse N n c0 r St a b rows k w s,
  below n N -> c0 < n -> builder_at N c0 ds L G r St ->
  gives N a (enc_expression rows k) -> apart c0 a -> rows_fit rows -> fits_wide k ->
  every (fun x => fst x < List.length (svars St)) rows -> gives N b (enc_int w (sign_number s)) -> apart c0 b ->
  int_ok w = true ->
  reads_at refuse (here "Builder::wrap_range" 0) [a; b] N n c0 pair_of_wides.
Proof.
  intros refuse N n c0 r St a b rows k w s B Lc Bu A Ap RF K Lr Bb Abb Okw.
  destruct Bu as (g & bd & pc & pl & lv & rv & q & first & t & before & after & Lk & Bo & Rc & Fc & Cf & Rl & Fl & Lf & Lv & Rq & Lb & Fq & Sz & Tys).
  destruct Bo as (hints & vt & xt & dt & rt & Lh & -> & Vt & Xt & Dt & Rt & Sf & Tf & Hf & Fb).
  pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Sf))))))) as Ty.
  assert (Fb0 : fetch N (at_cell c0) = Some (enc_builder pc pl lv r (map (fun p => enc_avar (fst p) (snd p)) (combine (svars St) hints)) St vt xt dt rt))
    by exact (fetch_cell _ _ _ _ Lk).
  assert (Lvars : (Z.of_nat (List.length (combine (svars St) hints)) <= 4294967296)%Z)
    by (rewrite length_combine, Lh, Nat.min_id; exact (proj1 Sf)).
  unfold reads_at. numerals. enter. unfold located. cbv beta iota. repeat bind. shapes. go.
  eapply (wp_each_row (fun i s => exists lo hi n', fits_wide lo /\ fits_wide hi /\ S (S n1) <= n' /\
      s = State ((S n1, Cell 0 (V_wide hi)) :: (n1, Cell 0 (V_wide lo)) :: M0) n')).
  - eapply fetch_member; [exact F | reflexivity].
  - cbn [memory]. extends_tac.
  - exists k, k, (S (S n1)). split; [exact K | split; [exact K | split; [lia | reflexivity]]].
  - intros i rw qq st Hi Fq0 Rq0 (lo & hi & n' & Wlo & Whi & Ln & ->). unfold enc_terms in Hi. rewrite nth_error_map in Hi.
    destruct (nth_error rows i) as [[v c]|] eqn:E; [|discriminate]. injection Hi as <-. cbn [fst snd] in Fq0.
    pose proof (every_nth _ _ _ _ _ RF E) as [Iv Wc]. cbn [fst snd] in Iv, Wc.
    pose proof (every_nth _ _ _ _ _ Lr E) as Vin. cbn [fst] in Vin. numerals.
    repeat (lazymatch goal with |- wp (overflowing _ _ _ _) _ _ _ => fail | |- wp (kernel _ _ _) _ _ _ => fail | _ => step end).
    rewrite index_of_nat. destruct (nth_error (svars St) v) as [x|] eqn:Ev; [|apply nth_error_None in Ev; lia].
    pose proof (every_nth _ _ _ _ _ Ty Ev) as Tx. cbn beta in Tx.
    destruct (nth_error hints v) as [h|] eqn:Eh; [|apply nth_error_None in Eh; assert (v < List.length (svars St)) by (apply nth_error_Some; congruence); lia].
    assert (Fv : fetch N (member (member (at_cell c0) 196%positive) 136%positive) =
      Some (VVec (RClass C_ArithmeticVariable) (map (fun p => enc_avar (fst p) (snd p)) (combine (svars St) hints)))).
    { eapply fetch_member; [eapply fetch_member; [exact Fb0 | reflexivity] | reflexivity]. }
    repeat (lazymatch goal with |- wp (overflowing _ _ _ _) _ _ _ => fail | |- wp (kernel _ _ _) _ _ _ => fail | _ => step end).
    rewrite length_map, length_combine, Lh, Nat.min_id, (proj2 (Nat.ltb_lt _ _)) by lia.
    repeat (lazymatch goal with |- wp (overflowing _ _ _ _) _ _ _ => fail | |- wp (kernel _ _ _) _ _ _ => fail | _ => step end).
    eapply (wp_part N _ _ _ (enc_avar x h)); [exact Fv | cbn [memory]; extends_tac
      | cbn [step_get]; rewrite nth_error_map, (nth_combine _ _ _ _ _ _ _ Ev Eh); reflexivity | intros qv Fqv Rqv; cbv beta iota].
    assert (Ft : forall M', extends N M' -> fetch M' (member qv 100%positive) = Some (enc_int (aw x) (sign_number (asg x))))
      by (intros M' XM; eapply fetch_extends; [eapply fetch_member; [exact Fqv | reflexivity] | exact XM]).
    destruct (admitted_bounds _ _ Tx) as [Bl Bh].
    repeat (lazymatch goal with |- wp (overflowing _ _ _ _) _ _ _ => fail | |- wp (kernel _ _ _) _ _ _ => fail | _ => step end).
    destruct (Z.leb_spec 0 c) as [Sc|Sc].
    all: bounds_call.
    all: in_range_step.
    all: sign_steps.
    all: bounds_call.
    all: in_range_step.
    all: in_range_step.
    all: in_range_step.
    all: sign_steps; go.
    all: eexists _, _, _; split; [|split; [|split; [|reflexivity]]].
    all: try (apply (proj1 (wide_in_kind _)); assumption).
    all: try lia.
  - intros st (lo & hi & n' & Wlo & Whi & Ln & ->).
    repeat (lazymatch goal with |- wp (overflowing _ _ _ _) _ _ _ => fail | |- wp (kernel _ _ _) _ _ _ => fail | _ => step end).
    unwrap.
    assert (Mw : machine_width w) by (unfold machine_width; apply andb_true_iff in Okw as [O1 O2]; apply Nat.leb_le in O1, O2; lia).
    destruct (machine_bounds_wide w s Mw) as [Wmin Wmax].
    pose proof (machine_value_bounds w s Mw) as (Bl & Bh).
    type_call highest_spec Mw. sign_steps. all: try lia.
    in_range_step. sign_steps.
    all: try lia.
    in_range_step.
    all: sign_steps.
    assert (D2 : (2 <= 2 ^ Z.of_nat w <= 18446744073709551616)%Z)
      by (unfold machine_width in Mw; split; [change 2%Z with (2 ^ 1)%Z at 1 | change 18446744073709551616%Z with (2 ^ 64)%Z]; apply Z.pow_le_mono_r; lia).
    remember (2 ^ Z.of_nat w)%Z as d eqn:Hd. apply wide_in_kind in Fit, Fit0.
    remember (lo + - max_int w s)%Z as x eqn:Hx. remember (hi + - min_int w s)%Z as y eqn:Hy.
    assert (Wd : fits_wide d) by (unfold fits_wide; lia). unwrap.
    destruct (quotient_small x d Fit ltac:(lia)) as [Q1 _]. destruct (quotient_small y d Fit0 ltac:(lia)) as [Q2 Q3].
    quotient_call divide_spec. sign_steps. unwrap.
    pose proof (Z.rem_bound_abs x d ltac:(lia)) as Rb.
    quotient_call remainder_spec. sign_steps. all: try lia.
    destruct (0 <? Z.rem x d)%Z.
    all: sign_steps; unwrap; try lia; quotient_call floor_divide_spec; sign_steps; unwrap; try lia.
    all: leave; eexists _, _; split; [reflexivity | unfold fits_wide; lia].
Qed.

Theorem wrap_range_refines_holds : wrap_range_refines ds L G.
Proof.
  intros N n c0 r St a b rows k w s B Lc Bu A Ap RF K Lr Bb Abb Okw refuse.
  eapply pure_weaken; [exact (wrap_range_at refuse N n c0 r St a b rows k w s B Lc Bu A Ap RF K Lr Bb Abb Okw) | |].
  - intros v (x & y & E & _). exists x, y. exact E.
  - intros e H. exact H.
Qed.
End Wrap.
