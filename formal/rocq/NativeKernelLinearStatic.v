(* Builder::static_range: the range of an expression over its variables. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Normalize Certificate Linear NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinear NativeKernelLinearState NativeKernelLinearRanges.
From CppL Require Import NativeCxxOrder NativeCxxOperands.
Import ListNotations.
Unset Lia Cache.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Set Printing Depth 1000. Set Printing Width 160.

Lemma wide_wrap : forall z, (-170141183460469231731687303715884105728 <= z < 170141183460469231731687303715884105728)%Z ->
  ((z + 170141183460469231731687303715884105728) mod 340282366920938463463374607431768211456 - 170141183460469231731687303715884105728)%Z = z.
Proof. intros z H. rewrite Z.mod_small by lia. lia. Qed.
Lemma machine_bounds_wide : forall w s, machine_width w ->
  fits_wide (min_int w s) /\ fits_wide (max_int w s).
Proof.
  intros w s W. pose proof (machine_powers w W) as [P E]. unfold fits_wide, min_int, max_int.
  destruct s; split; try lia. all: rewrite E; lia.
Qed.

Ltac unwrap :=
  repeat match goal with |- context [((?z + 170141183460469231731687303715884105728) mod 340282366920938463463374607431768211456
                                       - 170141183460469231731687303715884105728)%Z] =>
    rewrite (wide_wrap z) by (first [match goal with H : in_kind (KI 128) z = true |- _ => exact (proj1 (wide_in_kind z) H) end
                                     | assumption | unfold fits_wide in *; lia]) end.
Ltac wide_steps select :=
  repeat (first [select tt
                | apply wp_steady_here; [cbn [memory]; unwrap; reflexivity | cbv beta iota]
                | progress (repeat (lazymatch goal with |- wp (overflowing _ _ _ _) _ _ _ => fail | _ => step end))
                | match goal with H : (0 <= ?c)%Z |- context [(0 <=? ?c)%Z] => rewrite (proj2 (Z.leb_le _ _) H)
                                | H : (?c < 0)%Z |- context [(0 <=? ?c)%Z] => rewrite (proj2 (Z.leb_gt _ _) H) end]).
Ltac sign_steps := wide_steps ltac:(fun _ => fail).
Ltac split_overflow :=
  lazymatch goal with |- wp (overflowing _ _ _ _) _ _ _ => idtac end;
  unwrap; unfold overflowing; do 4 step; unwrap;
  match goal with |- context [convert (KI 128) ?z] =>
    let Fit := fresh "Fit" in destruct (in_kind (KI 128) z) eqn:Fit; [rewrite (convert_in_kind _ _ Fit), ?Fit | rewrite ?Fit] end.

Ltac overflow_split := sign_steps; split_overflow.

Section Ranges.
Variables (ds : list definition) (L : core_limits) (G : list ty).

Definition term_size (St : Linear.state) (t : nat * Z) : Z :=
  match nth_error (svars St) (fst t) with
  | Some x => match arole x, var_range St (fst t) x with
              | RValue, Some r => Z.abs (snd t) * Z.max (Z.abs (fst r)) (Z.abs (snd r))
              | _, _ => 0 end
  | None => 0 end.
Definition term_range (St : Linear.state) (t : nat * Z) : option (Z * Z) :=
  match nth_error (svars St) (fst t) with
  | Some x => match arole x with
              | RValue => match var_range St (fst t) x with
                          | Some r => Some (snd t * (if (0 <=? snd t)%Z then fst r else snd r),
                                            snd t * (if (0 <=? snd t)%Z then snd r else fst r))%Z
                          | None => None end
              | RWrap => None end
  | None => None
  end.
Fixpoint sum_ranges (St : Linear.state) (ts : list (nat * Z)) : option (Z * Z) :=
  match ts with
  | [] => Some (0, 0)%Z
  | t :: ts => match term_range St t, sum_ranges St ts with
               | Some (a, b), Some (c, d) => Some (a + c, b + d)%Z
               | _, _ => None end
  end.
Definition magnitude (St : Linear.state) (rows : list (nat * Z)) : Z := fold_right (fun t m => term_size St t + m)%Z 0%Z rows.

Lemma range_terms_sum : forall St ts lo hi,
  range_terms St ts lo hi = option_map (fun p => (lo + fst p, hi + snd p)%Z) (sum_ranges St ts).
Proof.
  intros St ts. induction ts as [|[v c] ts IH]; intros lo hi; cbn [range_terms sum_ranges].
  - cbn [option_map fst snd]. rewrite !Z.add_0_r. reflexivity.
  - unfold term_range. cbn [fst snd]. destruct (nth_error (svars St) v) as [x|]; [|reflexivity].
    destruct (arole x); [|reflexivity]. destruct (var_range St v x) as [[a b]|]; [|reflexivity]. cbn [fst snd].
    rewrite IH. destruct (sum_ranges St ts) as [[c' d']|]; cbn [option_map fst snd]; [f_equal; f_equal; lia | reflexivity].
Qed.
Lemma sum_ranges_perm : forall St ts ts', Permutation ts ts' -> sum_ranges St ts = sum_ranges St ts'.
Proof.
  intros St ts ts' P. induction P; cbn [sum_ranges].
  - reflexivity.
  - rewrite IHP. reflexivity.
  - destruct (term_range St x) as [[a b]|], (term_range St y) as [[c d]|], (sum_ranges St l) as [[u w]|]; try reflexivity.
    f_equal; f_equal; lia.
  - congruence.
Qed.
Lemma sum_ranges_missing : forall St ts t, In t ts -> term_range St t = None -> sum_ranges St ts = None.
Proof.
  intros St ts t I N. induction ts as [|u ts IH]; [destruct I|]. cbn [sum_ranges]. destruct I as [<-|I].
  - rewrite N. reflexivity.
  - rewrite (IH I). destruct (term_range St u) as [[]|]; reflexivity.
Qed.
Lemma sum_ranges_snoc : forall St ts t, sum_ranges St (ts ++ [t]) =
  match sum_ranges St ts, term_range St t with Some (a, b), Some (c, d) => Some (a + c, b + d)%Z | _, _ => None end.
Proof.
  intros St ts t. induction ts as [|u ts IH]; cbn [app sum_ranges].
  - destruct (term_range St t) as [[c d]|]; [f_equal; f_equal; lia | reflexivity].
  - rewrite IH. destruct (term_range St u) as [[a b]|], (sum_ranges St ts) as [[c d]|], (term_range St t) as [[x y]|];
      try reflexivity. f_equal; f_equal; lia.
Qed.

(* The model's range is the kernel's sums, taken over its rows in any order. *)
Lemma static_range_sum : forall St rows k e, expr_same rows k e ->
  static_range St e = option_map (fun p => (k + fst p, k + snd p)%Z) (sum_ranges St rows).
Proof. intros St rows k e (_ & P & ->). unfold static_range. rewrite range_terms_sum, (sum_ranges_perm _ _ _ P). reflexivity. Qed.
Lemma static_range_missing : forall St rows k e i t, expr_same rows k e -> nth_error rows i = Some t ->
  term_range St t = None -> static_range St e = None.
Proof.
  intros St rows k e i t S E N. rewrite (static_range_sum _ _ _ _ S), (sum_ranges_missing _ _ t (nth_error_In _ _ E) N). reflexivity.
Qed.

Lemma term_size_nonneg : forall St t, (0 <= term_size St t)%Z.
Proof.
  intros St t. unfold term_size. destruct (nth_error (svars St) (fst t)) as [x|]; [|lia].
  destruct (arole x), (var_range St (fst t) x) as [r|]; try lia; apply Z.mul_nonneg_nonneg; lia.
Qed.
Lemma magnitude_app : forall St l l', magnitude St (l ++ l') = (magnitude St l + magnitude St l')%Z.
Proof. intros St l l'. unfold magnitude. induction l as [|t l IH]; cbn [app fold_right]; lia. Qed.
Lemma magnitude_nonneg : forall St l, (0 <= magnitude St l)%Z.
Proof. intros St l. unfold magnitude. induction l as [|t l IH]; cbn [fold_right]; [lia|]. pose proof (term_size_nonneg St t). lia. Qed.
Lemma magnitude_prefix : forall St rows i t, nth_error rows i = Some t ->
  (magnitude St (firstn i rows) + term_size St t <= magnitude St rows)%Z.
Proof.
  intros St rows i t E. rewrite <- (firstn_skipn (S i) rows) at 2. rewrite magnitude_app, (firstn_snoc _ _ _ _ E), magnitude_app.
  pose proof (magnitude_nonneg St (skipn (S i) rows)). cbn [magnitude fold_right]. lia.
Qed.
Lemma term_range_size : forall St t a b, term_range St t = Some (a, b) -> (Z.abs a <= term_size St t /\ Z.abs b <= term_size St t)%Z.
Proof.
  intros St [v c] a b H. unfold term_range, term_size in *. cbn [fst snd] in *.
  destruct (nth_error (svars St) v) as [x|]; [|discriminate]. destruct (arole x); [|discriminate].
  destruct (var_range St v x) as [[l h]|]; [|discriminate]. injection H as <- <-. cbn [fst snd].
  rewrite !Z.abs_mul. split; apply Z.mul_le_mono_nonneg_l; try lia; destruct (0 <=? c)%Z; lia.
Qed.
Lemma sum_ranges_size : forall St ts a b, sum_ranges St ts = Some (a, b) -> (Z.abs a <= magnitude St ts /\ Z.abs b <= magnitude St ts)%Z.
Proof.
  intros St ts. induction ts as [|t ts IH]; intros a b H; cbn [sum_ranges magnitude fold_right] in *.
  - injection H as <- <-. lia.
  - destruct (term_range St t) as [[x y]|] eqn:T, (sum_ranges St ts) as [[c d]|]; try discriminate. injection H as <- <-.
    destruct (term_range_size _ _ _ _ T). destruct (IH c d eq_refl). unfold magnitude in *. lia.
Qed.

Lemma index_of_nat : forall v, index_value (V_index v) = Some v.
Proof. intros v. unfold index_value. rewrite (proj2 (Z.leb_le 0 (Z.of_nat v))) by lia. rewrite Nat2Z.id. reflexivity. Qed.

Lemma nth_combine : forall A B (l : list A) (l' : list B) i a b,
  nth_error l i = Some a -> nth_error l' i = Some b -> nth_error (combine l l') i = Some (a, b).
Proof.
  intros A B l. induction l as [|x l IH]; intros [|y l'] [|i] a b H1 H2; cbn in *; try discriminate; [congruence | exact (IH _ _ _ _ H1 H2)].
Qed.

Definition range_below (v : nat) (rt : list (nat * (Z * Z))) : nat := List.length (filter (fun x => Nat.ltb (fst x) v) rt).
Lemma ranges_above : forall rt u v, Forall (fun x => (u < fst x)%nat) rt -> v <= u ->
  range_below v rt = 0 /\ existsb (fun x => Nat.eqb (fst x) v) rt = false.
Proof.
  induction rt as [|x rt IH]; intros u v F Le; [split; reflexivity|]. apply Forall_cons_iff in F as [F1 F].
  destruct (IH u v F Le) as [A B]. unfold range_below in *. cbn [filter existsb].
  destruct (Nat.ltb_spec (fst x) v); [lia|]. destruct (Nat.eqb_spec (fst x) v); [lia|]. split; assumption.
Qed.
Lemma wp_position_range : forall rt v i (Q : state -> nat * bool -> Prop) E s,
  StronglySorted (fun a b => (fst a < fst b)%nat) rt ->
  Q s (i + range_below v rt, existsb (fun x => Nat.eqb (fst x) v) rt) ->
  wp (position natural_order (V_index v) (map range_row rt) i) Q E s.
Proof.
  induction rt as [|[u d] rt IH]; intros v i Q E s Hs HQ.
  - cbn [position map]. apply wp_ret. unfold range_below in HQ. cbn [filter existsb List.length] in HQ.
    rewrite Nat.add_0_r in HQ. exact HQ.
  - apply StronglySorted_inv in Hs as [Hs Hx]. cbn [position map range_row natural_order ikind_eqb fst snd].
    apply wp_chain. apply wp_ret. destruct (Z.ltb_spec (Z.of_nat u) (Z.of_nat v)) as [Lt|Ge].
    + apply IH; [exact Hs |].
      replace (S i + range_below v rt) with (i + range_below v ((u, d) :: rt))
        by (unfold range_below; cbn [filter fst]; destruct (Nat.ltb_spec u v); [cbn [List.length]; lia | lia]).
      replace (existsb (fun x => Nat.eqb (fst x) v) rt) with (existsb (fun x => Nat.eqb (fst x) v) ((u, d) :: rt))
        by (cbn [existsb fst]; destruct (Nat.eqb_spec u v); [lia | reflexivity]).
      exact HQ.
    + apply wp_chain. apply wp_ret. apply wp_ret.
      destruct (ranges_above rt u v Hx ltac:(lia)) as [A1 A2].
      unfold range_below in HQ, A1. cbn [filter existsb fst] in HQ.
      destruct (Nat.ltb_spec u v) as [Lu|_]; [lia|]. rewrite A1, A2, Nat.add_0_r, orb_false_r in HQ.
      destruct (Nat.eqb_spec u v) as [->|Ne].
      * rewrite Z.ltb_irrefl. exact HQ.
      * rewrite (proj2 (Z.ltb_lt _ _)) by lia. exact HQ.
Qed.

Lemma found_range : forall rt v, StronglySorted (fun a b => (fst a < fst b)%nat) rt ->
  existsb (fun x => Nat.eqb (fst x) v) rt = true -> exists r, nth_error rt (range_below v rt) = Some (v, r).
Proof.
  induction rt as [|[u d] rt IH]; intros v Hs F; [discriminate|]. apply StronglySorted_inv in Hs as [Hs Hx].
  unfold range_below in *. cbn [existsb filter fst] in *. destruct (Nat.ltb_spec u v) as [Lt|Ge].
  - destruct (Nat.eqb_spec u v); [lia|]. cbn [orb] in F. destruct (IH v Hs F) as [r E]. exists r. exact E.
  - destruct (Nat.eqb_spec u v) as [->|Ne].
    + exists d. destruct (ranges_above rt v v Hx (le_n _)) as [A _]. unfold range_below in A. rewrite A. reflexivity.
    + destruct (ranges_above rt u v Hx Ge) as [_ A]. cbn [orb] in F. congruence.
Qed.
Lemma range_found_model : forall St rt i v r, range_table rt St -> nth_error rt i = Some (v, r) -> find_range (sranges St) v = Some r.
Proof. intros St rt i v r [_ H] E. apply H. exact (nth_error_In _ _ E). Qed.
Lemma range_missing_model : forall St rt v, range_table rt St -> existsb (fun x => Nat.eqb (fst x) v) rt = false ->
  find_range (sranges St) v = None.
Proof.
  intros St rt v [_ H] F. destruct (find_range (sranges St) v) as [r|] eqn:E; [|reflexivity]. apply H in E.
  assert (T : existsb (fun x => Nat.eqb (fst x) v) rt = true) by (apply existsb_exists; exists (v, r); split; [exact E | apply Nat.eqb_refl]).
  congruence.
Qed.

Ltac range_part N M X B0 n0 v rg Erg :=
  match goal with |- wp (part ?qq (PRow _)) _ _ _ => match goal with Hq : fetch N qq = Some _ |- _ =>
    eapply (wp_part N _ _ _ (VPair (V_index v) (VPair (V_wide (fst rg)) (V_wide (snd rg)))));
    [exact Hq | cbn [memory]; apply (extends_trans _ M _ X);
       repeat (first [apply extends_refl | apply (extends_cons M _ _ _ n0); [ | exact B0 | lia]])
     | cbn [step_get]; rewrite nth_error_map, Erg; reflexivity | intros ? ? ?; cbv beta iota] end end.

Ltac load_builder H := eapply wp_load;
  [eapply fetch_member; [cbn [memory]; repeat (rewrite fetch_there by (cbn [root at_cell]; lia)); exact H | reflexivity] | reflexivity | ];
  cbv beta iota.

Definition static_range_wide_refines_at (refuse : platform) : Prop := forall N n c0 r St a rows k e,
  below n N -> c0 < n -> builder_at N c0 ds L G r St ->
  gives N a (enc_expression rows k) -> apart c0 a -> expr_same rows k e -> rows_fit rows -> fits_wide k ->
  reads_at refuse (here "Builder::static_range" 0) [a] N n c0 (fun res => exists o,
    res = RVal (VOpt (RPair (RInt (KI 128)) (RInt (KI 128))) (option_map (fun p => VPair (V_wide (fst p)) (V_wide (snd p))) o)) /\
    match o with
    | Some p => Linear.static_range St e = Some p /\ fits_wide (fst p) /\ fits_wide (snd p)
    | None => Linear.static_range St e = None \/ (2 ^ 127 <= Z.abs k + magnitude St rows)%Z
    end).

Lemma static_overflow : forall St rows i t a b lo hi k,
  nth_error rows i = Some t -> term_range St t = Some (a, b) ->
  sum_ranges St (firstn i rows) = Some (lo, hi) ->
  in_kind (KI 128) a = false \/ in_kind (KI 128) b = false \/
  in_kind (KI 128) (k + lo + a) = false \/ in_kind (KI 128) (k + hi + b) = false ->
  (2 ^ 127 <= Z.abs k + magnitude St rows)%Z.
Proof.
  intros St rows i t a b lo hi k E TR Sr Bad.
  pose proof (term_range_size _ _ _ _ TR) as [S1 S2]. pose proof (magnitude_prefix St rows i _ E) as Mp.
  pose proof (sum_ranges_size _ _ _ _ Sr) as [S3 S4]. pose proof (magnitude_nonneg St (firstn i rows)) as Mn.
  destruct Bad as [B | [B | [B | B]]]; apply Bool.not_true_iff_false in B; rewrite wide_in_kind in B;
    unfold fits_wide in B; lia.
Qed.

(* Select the location first. Each of the two wide operands is still
   fetched from its own live cell, with one continuation for either sign. *)
Local Ltac select_bound :=
  lazymatch goal with
  | |- NativeCxxOrder.moved _ _ _ _ _ => unwrap; moved_tac
  | |- wp (if ?b then ret ?u else ret ?v) ?Q _ ?s =>
      enough (Q s (if b then u else v)) by (destruct b; apply wp_ret; assumption)
  | TR : term_range _ _ = Some ((?c * ?x)%Z, (?c * ?y)%Z) |-
      wp (obtain _ (if ?b then _ else _)) _ _ (State ?M _) =>
      let choose z :=
        eapply (wp_obtain_scalar M _ _ (V_wide z));
        [destruct b; gives_tac | cbn [memory]; extends_tac | reflexivity | reflexivity | cbv beta iota] in
      first [choose x | choose y]
  end.

Local Ltac range_steps := wide_steps ltac:(fun _ => select_bound).
Local Ltac range_overflow := range_steps; split_overflow.

Lemma static_range_wide : forall refuse, static_range_wide_refines_at refuse.
Proof using ds L G.
  intros refuse N n c0 r St a rows k e B Lc Bu A Ap Es RF K.
  destruct Bu as (g & b & pc & pl & lv & rv & q & first & t & before & after & Lk & Bo & Rc & Fc & Cf & Rl & Fl & Lf & Lv & Rq & Lb & Fq & Sz & Tys).
  destruct Bo as (hints & vt & xt & dt & rt & Lh & -> & Vt & Xt & Dt & Rt & Sf & Tf & Hf & Fb).
  pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Sf))))))) as Ty.
  assert (Fb0 : fetch N (at_cell c0) = Some (enc_builder pc pl lv r (map (fun p => enc_avar (fst p) (snd p)) (combine (svars St) hints)) St vt xt dt rt))
    by exact (fetch_cell _ _ _ _ Lk).
  assert (Lvars : (Z.of_nat (List.length (combine (svars St) hints)) <= 4294967296)%Z)
    by (rewrite length_combine, Lh, Nat.min_id; exact (proj1 Sf)).
  unfold reads_at. numerals. enter. unfold located. cbv beta iota. repeat bind. shapes. go.
  eapply (wp_each_row (fun i s => exists lo hi n', sum_ranges St (firstn i rows) = Some (lo, hi) /\ fits_wide (k + lo) /\ fits_wide (k + hi) /\ S (S n0) <= n' /\
      s = State ((S n0, Cell 0 (V_wide (k + hi))) :: (n0, Cell 0 (V_wide (k + lo))) :: M) n')).
  - eapply fetch_member; [exact F | reflexivity].
  - cbn [memory]. extends_tac.
  - exists 0%Z, 0%Z, (S (S n0)). rewrite !Z.add_0_r. split; [reflexivity | split; [exact K | split; [exact K | split; [lia | reflexivity]]]].
  - intros i rw qq s Hi Fq0 Rq0 (lo & hi & n' & Sr & Wlo & Whi & Ln & ->). unfold enc_terms in Hi. rewrite nth_error_map in Hi.
    destruct (nth_error rows i) as [[v c]|] eqn:E; [|discriminate]. injection Hi as <-. cbn [fst snd] in Fq0.
    pose proof (every_nth _ _ _ _ _ RF E) as [Iv Wc]. cbn [fst snd] in Iv, Wc. numerals.
    repeat (lazymatch goal with |- wp (overflowing _ _ _ _) _ _ _ => fail | |- wp (kernel _ _ _) _ _ _ => fail | _ => step end).
    rewrite length_combine, Lh, Nat.min_id.
    destruct (Z.leb_spec (Z.of_nat (List.length (svars St))) (Z.of_nat v)) as [Out|In].
    { go. leave. exists None. split; [reflexivity|]. left.
      apply (static_range_missing St rows k e i (v, c) Es E). unfold term_range. cbn [fst].
      rewrite (proj2 (nth_error_None _ _)) by lia. reflexivity. }
    repeat (lazymatch goal with |- wp (overflowing _ _ _ _) _ _ _ => fail | |- wp (kernel _ _ _) _ _ _ => fail | _ => step end).
    rewrite index_of_nat.
    destruct (nth_error (svars St) v) as [x|] eqn:Ev; [|apply nth_error_None in Ev; lia].
    pose proof (every_nth _ _ _ _ _ Ty Ev) as Tx. cbn beta in Tx.
    repeat (lazymatch goal with |- wp (overflowing _ _ _ _) _ _ _ => fail | |- wp (kernel _ _ _) _ _ _ => fail | _ => step end).
    destruct (nth_error hints v) as [h|] eqn:Eh; [|apply nth_error_None in Eh; assert (v < List.length (svars St)) by (apply nth_error_Some; congruence); lia].
    rewrite length_map, length_combine, Lh, Nat.min_id, (proj2 (Nat.ltb_lt _ _)) by lia.
    repeat (lazymatch goal with |- wp (overflowing _ _ _ _) _ _ _ => fail | |- wp (kernel _ _ _) _ _ _ => fail | _ => step end).
    assert (Fv : fetch N (member (member (at_cell c0) 196%positive) 136%positive) =
      Some (VVec (RClass C_ArithmeticVariable) (map (fun p => enc_avar (fst p) (snd p)) (combine (svars St) hints)))).
    { eapply fetch_member; [eapply fetch_member; [exact Fb0 | reflexivity] | reflexivity]. }
    eapply (wp_part N _ _ _ (enc_avar x h)); [exact Fv | cbn [memory]; extends_tac
      | cbn [step_get]; rewrite nth_error_map, (nth_combine _ _ _ _ _ _ _ Ev Eh); reflexivity | intros qv Fqv Rqv; cbv beta iota].
    repeat (lazymatch goal with |- wp (overflowing _ _ _ _) _ _ _ => fail | |- wp (kernel _ _ _) _ _ _ => fail | _ => step end).
    destruct (arole x) eqn:Ro; cbn [role_number Z.eqb negb].
    2: { go. leave. exists None. split; [reflexivity|]. left.
      apply (static_range_missing St rows k e i (v, c) Es E). unfold term_range. cbn [fst]. rewrite Ev, Ro. reflexivity. }
    repeat (lazymatch goal with |- wp (overflowing _ _ _ _) _ _ _ => fail | |- wp (kernel _ _ _) _ _ _ => fail | _ => step end).
    cbn [fst map_order]. rewrite (convert_in_kind (KU 32)) by (apply in_range; cbn; lia).
    fold (position natural_order (V_index v) (map range_row rt) 0).
    eapply wp_position_range; [exact (proj1 Rt) | cbv beta iota].
    repeat (lazymatch goal with |- wp (overflowing _ _ _ _) _ _ _ => fail | |- wp (kernel _ _ _) _ _ _ => fail | _ => step end).
    cbn [fst snd Nat.add].
    destruct (existsb (fun y : nat * (Z * Z) => Nat.eqb (fst y) v) rt) eqn:Found.
    all: pose proof (proj1 (every_nth _ _ _ _ _ (proj1 (proj2 Sf)) Ev)) as Wx.
    all: assert (Ft : forall M', extends N M' -> fetch M' (member qv 100%positive) = Some (enc_int (aw x) (sign_number (asg x))))
      by (intros M' XM; eapply fetch_extends; [eapply fetch_member; [exact Fqv | reflexivity] | exact XM]).
    all: eapply wp_pure; [eapply is_unbounded_spec; [below_tac | cbn [gives]; apply Ft; cbn [memory]; extends_tac | exact Wx]
      | result_tac; shapes | cbv beta; intros; try match goal with H : nothing _ |- _ => destruct H end].
    all: destruct (unbounded (aw x) (sign_number (asg x))) eqn:U.
    all: repeat (lazymatch goal with |- wp (overflowing _ _ _ _) _ _ _ => fail | |- wp (kernel _ _ _) _ _ _ => fail | _ => step end).
    3: { rewrite Nat.eqb_refl. go. leave. exists None. split; [reflexivity|]. left.
         apply (static_range_missing St rows k e i (v, c) Es E). unfold term_range, var_range. cbn [fst]. rewrite Ev, Ro.
         rewrite (range_missing_model St rt v Rt Found).
         destruct (aw x); [reflexivity | unfold unbounded in U; cbn in U; discriminate]. }
    all: try (destruct (found_range rt v (proj1 Rt) Found) as [rg Erg];
         assert (Lt : range_below v rt < List.length rt) by (apply nth_error_Some; congruence)).
    1: (rewrite length_map, (proj2 (Nat.eqb_neq _ _)) by lia; go).
    all: try (eapply wp_pure; [eapply is_unbounded_spec; [below_tac | cbn [gives]; apply Ft; cbn [memory]; extends_tac | exact Wx]
      | result_tac; shapes | cbv beta; intros; try match goal with H : nothing _ |- _ => destruct H end]).
    all: try (pose proof (machine_type _ _ Tx U) as Mw).
    all: repeat (first [rewrite U; cbv iota | progress (repeat (lazymatch goal with |- wp (overflowing _ _ _ _) _ _ _ => fail | _ => step end))]).
    all: try (destruct (machine_bounds_wide (aw x) (asg x) Mw) as [Wmin Wmax]; rewrite ?(wide_wrap _ Wmin), ?(wide_wrap _ Wmax)).
    all: rewrite length_map; first [rewrite Nat.eqb_refl | rewrite (proj2 (Nat.eqb_neq _ _)) by lia]; cbn [negb].
    all: repeat (lazymatch goal with |- wp (overflowing _ _ _ _) _ _ _ => fail | |- wp (part _ (PRow _)) _ _ _ => fail | _ => step end).
    1-2: range_part N M X B0 n0 v rg Erg.
    1-2: repeat (lazymatch goal with |- wp (overflowing _ _ _ _) _ _ _ => fail | |- wp (part _ (PRow _)) _ _ _ => fail | _ => step end).
    1-2: try (range_part N M X B0 n0 v rg Erg).
    1-2: repeat (lazymatch goal with |- wp (overflowing _ _ _ _) _ _ _ => fail | |- wp (part _ (PRow _)) _ _ _ => fail | _ => step end).
    all: try solve [destruct (Z.leb_spec 0 c); sign_steps].
    1-2: (pose proof (every_nth _ _ _ _ _ (proj2 (proj2 (proj2 Tf))) Erg) as (_ & Wl & Wh); cbn [fst snd] in Wl, Wh;
          rewrite (wide_wrap _ Wl), (wide_wrap _ Wh);
          assert (VR : var_range St v x = Some rg) by (unfold var_range; rewrite (range_found_model St rt _ v rg Rt Erg); reflexivity)).
    3: assert (VR : var_range St v x = Some (min_int (aw x) (asg x), max_int (aw x) (asg x))) by
          (unfold var_range; rewrite (range_missing_model St rt v Rt Found); destruct (aw x); [unfold machine_width in Mw; lia | reflexivity]).
    all: match goal with VR : var_range _ _ _ = Some ?r |- _ =>
           assert (TR : term_range St (v, c) = Some (c * (if (0 <=? c)%Z then fst r else snd r), c * (if (0 <=? c)%Z then snd r else fst r))%Z)
             by (unfold term_range; cbn [fst snd]; rewrite Ev, Ro, VR; reflexivity) end.
    all: cbn [fst snd] in TR.
    all: match type of TR with term_range _ _ = Some ((?coeff * ?x)%Z, (?coeff * ?y)%Z) =>
      assert (Bfirst : fits_wide x) by (destruct (0 <=? c)%Z; assumption);
      assert (Bsecond : fits_wide y) by (destruct (0 <=? c)%Z; assumption) end.
    all: abstract (
      range_overflow;
      try (lazymatch goal with H : in_kind (KI 128) _ = false |- _ => idtac | _ => range_overflow end);
      try (lazymatch goal with H : in_kind (KI 128) _ = false |- _ => idtac | _ => range_overflow end);
      try (lazymatch goal with H : in_kind (KI 128) _ = false |- _ => idtac | _ => range_overflow end);
      try (lazymatch goal with H : in_kind (KI 128) ?z = false |- _ =>
      range_steps; go; leave; exists None; split; [reflexivity|]; right;
      eapply (static_overflow _ _ _ _ _ _ _ _ k E TR Sr); solve [left; assumption | right; left; assumption |
        right; right; left; assumption | right; right; right; assumption] end);
      range_steps; go;
      match goal with TR : term_range _ _ = Some (?a, ?b) |- _ => exists (lo + a)%Z, (hi + b)%Z end; eexists;
      rewrite (firstn_snoc _ _ _ _ E), sum_ranges_snoc, Sr, TR; split; [reflexivity|]; rewrite !Z.add_assoc;
      split; [apply (proj1 (wide_in_kind _)); assumption|];
      split; [apply (proj1 (wide_in_kind _)); assumption|];
      split; [|reflexivity];
      lia).
  - intros s (lo & hi & n' & Sr & Wlo & Whi & Ln & ->). rewrite length_terms, firstn_all in Sr.
    go. leave. exists (Some (k + lo, k + hi)%Z). split; [reflexivity|].
    rewrite (static_range_sum _ _ _ _ Es), Sr. split; [reflexivity | split; assumption].
Qed.

End Ranges.
