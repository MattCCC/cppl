(* The Reader of kernel/src/arithmetic.cpp, run from its source: a normal term
   read as a polynomial of its type, under the caller's step budget. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelPolynomials NativeKernelSizes NativeKernelDescriptions NativeKernelArithmetic
  NativeKernelCells.
From Stdlib Require Sorting.Sorted.
From CppL Require NativeCxxSearch NativeCxxDirected NativeComparatorLaws.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

Abbreviation here name nth := ltac:(function_number "kernel/src/arithmetic.cpp" name nth) (only parsing).

(* ------------------------------------------------------------------------ *)
(* The model's accumulation, by where the search for the key ends.           *)

Lemma seat_slot : forall k l, seat (list term) flt k (map fst l) = slot k l.
Proof. intros k l. induction l as [|m l IH]; cbn [map seat slot]; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma accumulate_mod : forall m p k c, Normalize.accumulate m p k (c mod m)%Z = Normalize.accumulate m p k c.
Proof. intros. unfold Normalize.accumulate. rewrite mod_mod'. reflexivity. Qed.
Lemma accumulate_zero : forall m p k, Normalize.accumulate m p k 0 = p.
Proof. intros. unfold Normalize.accumulate. rewrite zero_mod'. reflexivity. Qed.

(* The comparison the map of a Work runs. *)
Definition factors_fit (k : list term) : Prop := every term_fits k /\ fits_size (List.length k).
#[local] Hint Resolve describe_type_spec : kernel_specs.
(* An argument may be a part of an object that a called function has changed. *)
#[local] Hint Extern 0 (gives _ (RLoc _) _) => cbn [gives memory]; own_fetch : kernel_specs.

Lemma factor_map_order : forall refuse us,
  for_class C_FactorOrder us = Some (here "FactorOrder::operator()" 0) ->
  compares_by (list term) enc_factors factors_fit flt (map_order (kernel refuse) us (Some C_FactorOrder)).
Proof.
  intros refuse us F a b M n B [A La] [A' Lb]. unfold map_order. cbv beta iota. rewrite F.
  unfold pure. apply wp_chain. eapply wp_pure; [apply (factor_order_spec describe_type_spec); assumption | |].
  - intros n' r L ->. apply wp_chain. unfold read. apply wp_ret. apply wp_truthy_bool.
    unfold returns. cbn [memory next]. split; [reflexivity | split; [exact L | reflexivity]].
  - intros n' e L X. unfold returns. cbn [memory next]. split; [reflexivity | split; [exact L | exact X]].
Qed.

(* A Reader, its limits in the place pl and its step counter in the cell q. *)
Definition enc_reader (w : nat) (s : bool) (pl : place) (q : nat) : value :=
  VObj C_Reader [(F_type_, V_int w s); (F_limits_, VRef pl); (F_steps_, VRef (at_cell q))].
(* The rows of a Work in the order of their factors. *)
Lemma factor_rows_keys : forall l, map fst (map factor_row l) = map enc_factors (map fst l).
Proof. intros l. rewrite !map_map. reflexivity. Qed.
Lemma factor_keys_fit : forall w l, every (mono_fits w) l -> Forall factors_fit (map fst l).
Proof.
  intros w l H. apply every_forall in H. rewrite Forall_map. eapply Forall_impl; [|exact H].
  intros m (_ & Lk & Tk & _). split; assumption.
Qed.
(* The map of a Work is searched as the platform directs (NativeCxxDirected),
   by FactorOrder::operator() on the key of a row and the key of the caller,
   each where it is. The order is a strict weak order: two keys neither of
   which precedes the other are one key. *)
Lemma flt_same : forall a b, flt a b = false -> flt b a = false -> a = b.
Proof.
  intros a b E F.
  assert (N : forall x y, flt x y = false -> NativeComparatorLaws.factor_key_cmp x y <> Lt).
  { intros x y H C. apply NativeComparatorLaws.factor_order_exact in C. congruence. }
  apply N in E. apply N in F. apply NativeComparatorLaws.factor_key_eq.
  pose proof (NativeComparatorLaws.factor_key_reverse a b) as R.
  destruct (NativeComparatorLaws.factor_key_cmp a b); [reflexivity|contradiction|].
  destruct (NativeComparatorLaws.factor_key_cmp b a); cbn in R; try discriminate. contradiction.
Qed.
Lemma factor_weak_order : NativeCxxSearch.weak_order (list term) factors_fit flt.
Proof.
  split; [intros a _; exact (flt_irreflexive a)|]. split.
  - intros a b c _ _ _. exact (flt_trans a b c).
  - intros a b c _ _ _ Ab Ba Bc Cb. pose proof (flt_same a b Ab Ba) as ->. pose proof (flt_same b c Bc Cb) as ->.
    split; apply flt_irreflexive.
Qed.
Lemma factor_map_compare : forall refuse us,
  for_class C_FactorOrder us = Some (here "FactorOrder::operator()" 0) ->
  NativeCxxDirected.compares_at (list term) enc_factors factors_fit flt (map_compare (kernel refuse) us C_FactorOrder).
Proof.
  intros refuse us F a b x y M n B Ga Gb [A La] [A' Lb]. unfold map_compare. cbv beta iota. rewrite F.
  unfold pure. apply wp_chain.
  eapply wp_pure; [exact (factor_order_at describe_type_spec refuse a b x y M n B Ga Gb A A' La Lb) | |].
  - intros n' r L ->. apply wp_chain. unfold read. apply wp_ret. apply wp_truthy_bool.
    unfold returns. cbn [memory next]. split; [reflexivity | split; [exact L | reflexivity]].
  - intros n' e L X. unfold returns. cbn [memory next]. split; [reflexivity | split; [exact L | exact X]].
Qed.
(* Monomials in factor order have sorted keys. *)
Lemma ordered_keys_sorted : forall l, ordered l -> Sorted.StronglySorted (fun x y => flt x y = true) (map fst l).
Proof.
  intros l. induction l as [|m l IH]; intros Ord; cbn [map]; [constructor|].
  destruct Ord as [Hd Ord]. constructor; [exact (IH Ord)|].
  apply Forall_forall. intros k Ik. apply in_map_iff in Ik. destruct Ik as [m' [<- Ik]]. exact (Hd m' Ik).
Qed.
(* The search of the rows of a Work for a key ends at the slot of the key,
   with the store as it was. `count` is the number of the rows as the
   operation wrote it. *)
Lemma wp_find_row_factors : forall refuse less p key o kt wt w l k count (Q : state -> nat * bool -> Prop) E M n,
  NativeCxxDirected.compares_at (list term) enc_factors factors_fit flt less -> below n M ->
  fetch M p = Some (VMap o kt wt (map factor_row l)) -> gives M key (enc_factors k) ->
  ordered l -> every (mono_fits w) l -> factors_fit k -> count = List.length l ->
  (forall n', n <= n' -> Q (State M n') (slot k l)) ->
  (forall n' x, n <= n' -> only_allocation x -> E (State M n') x) ->
  wp (find_row refuse less p key count) Q E (State M n).
Proof.
  intros refuse less p key o kt wt w l k count Q E M n C B Fp G Ord F Fk -> HQ HE.
  rewrite <- (length_map factor_row l).
  apply (NativeCxxDirected.wp_find_row refuse (list term) enc_factors factors_fit flt factor_weak_order less p key o kt wt
           (map factor_row l) (map fst l) k Q E M n C B Fp G).
  - apply factor_rows_keys.
  - exact (factor_keys_fit w l F).
  - exact Fk.
  - exact (ordered_keys_sorted l Ord).
  - intros n' L. rewrite seat_slot. exact (HQ n' L).
  - exact HE.
Qed.
(* The comparisons a library repeats before it links a new row leave the
   store as it was too; their answers decide nothing. *)
Lemma wp_again_factors : forall refuse less p key o kt wt w l k j count (Q : state -> bounds -> Prop) E M n,
  NativeCxxDirected.compares_at (list term) enc_factors factors_fit flt less -> below n M ->
  fetch M p = Some (VMap o kt wt (map factor_row l)) -> gives M key (enc_factors k) ->
  ordered l -> every (mono_fits w) l -> factors_fit k -> slot k l = (j, false) -> count = List.length l ->
  (forall n' b, n <= n' -> Q (State M n') b) ->
  (forall n' x, n <= n' -> only_allocation x -> E (State M n') x) ->
  wp (again refuse count (ask_row less p key) (Bounds j j j j)) Q E (State M n).
Proof.
  intros refuse less p key o kt wt w l k j count Q E M n C B Fp G Ord F Fk Ej -> HQ HE.
  rewrite <- (length_map factor_row l).
  assert (Sj : NativeCxxMaps.seat (list term) flt k (map fst l) = (j, false)) by (rewrite seat_slot; exact Ej).
  pose proof (NativeCxxDirected.wp_again_row refuse (list term) enc_factors factors_fit flt factor_weak_order less p key o kt wt
           (map factor_row l) (map fst l) k Q E M n C B Fp G (factor_rows_keys l) (factor_keys_fit w l F) Fk
           (ordered_keys_sorted l Ord)) as R.
  rewrite Sj in R. cbn [fst snd] in R. exact (R eq_refl HQ HE).
Qed.
(* Where the search ends: the row of the key, or the place a row of it goes to. *)
Lemma slot_cases : forall k l,
  (exists j c, slot k l = (j, true) /\ @nth_error mono l j = Some (k, c) /\ j < List.length l /\
     forall m x, at_slot m k x l = if ((c + x) mod m =? 0)%Z then remove_at j l else @replace_at mono j (k, ((c + x) mod m)%Z) l) \/
  (exists j l', slot k l = (j, false) /\ @nth_error mono l' j = Some (k, 0%Z) /\ j < List.length l' /\ List.length l' = S (List.length l) /\
     insert_at j (factor_row (k, 0%Z)) (map factor_row l) = map factor_row l' /\ (forall m x, at_slot m k x l = @replace_at mono j (k, x) l') /\
     forall x m, In m (@replace_at mono j (k, x) l') -> m = (k, x) \/ In m l).
Proof.
  intros k l. pose proof (slot_bound k l) as B. pose proof (slot_found k l) as F. unfold at_slot.
  destruct (slot k l) as [j [|]]; cbn [fst snd] in *; [left | right].
  - destruct (F eq_refl) as [c E]. exists j, c. split; [reflexivity|]. split; [exact E|].
    split; [apply nth_error_Some; congruence|]. intros m x. rewrite E. destruct ((c + x) mod m =? 0)%Z; reflexivity.
  - exists j, (insert_at j (k, 0%Z) l). split; [reflexivity|]. split; [apply nth_insert_at; exact B|].
    assert (Z : List.length (@insert_at mono j (k, 0%Z) l) = S (List.length l)) by (apply length_insert_at; exact B).
    split; [refine (eq_ind_r (fun m => j < m) _ Z); lia|]. split; [exact Z|]. split; [symmetry; apply (map_insert_at _ _ factor_row)|].
    split; intros x m; rewrite replace_insert_at by exact B; [reflexivity | apply in_insert_at].
Qed.
(* The coefficient of a row replaced, below the cells a function has made. *)
Lemma assign_coefficient : forall c g w s l z k d j y M,
  lookup c M = Some (Cell g (enc_work w s (l, z))) -> nth_error l j = Some (k, d) ->
  assign false M (Place c (Some g) [PField F_terms; PRow j; PField s_second]) (V_wide y) =
    Some (update c (Cell g (enc_work w s (@replace_at mono j (k, y) l, z))) M).
Proof.
  intros c g w s l z k d j y M Lk Nj. unfold assign, current. cbn [root version path]. rewrite Lk. cbn [generation contents].
  rewrite Nat.eqb_refl. unfold enc_work, enc_terms. cbn [fst snd path_set step_get field_get Pos.eqb].
  rewrite nth_error_map, Nj. unfold VPair. cbn [option_map fst snd factor_row path_set step_set field_set field_get Pos.eqb].
  change (s_second =? s_second)%positive with true. change (s_second =? s_first)%positive with false. cbv beta iota. cbn [option_map].
  rewrite list_set_replace by (rewrite length_map; apply nth_error_Some; congruence). cbn [option_map].
  change (enc_factors k, V_wide y) with (factor_row (k, y)). rewrite <- map_replace_at. reflexivity.
Qed.
Lemma row_there : forall A (l : list A) j x, nth_error l j = Some x -> j < List.length l.
Proof. intros A l j x H. apply nth_error_Some. congruence. Qed.
Ltac store_coefficient :=
  match goal with |- wp (store false _ (V_wide ?y)) _ _ _ => match goal with Nj : nth_error ?l ?j = Some (?k, _) |- _ =>
    eapply wp_store;
      [cbn [memory]; unfold member, extend, at_cell; cbn [root version path List.app is_dynamic];
       repeat (apply assign_there; [cbn [root]; lia | ]); eapply assign_coefficient; [lookup_tac | exact Nj]
      | let Rj := fresh "Rj" in assert (Rj : @nth_error mono (@replace_at mono j (k, y) l) j = Some (k, y)) by (apply nth_replace_at, (row_there _ _ _ _ Nj));
        unfold enc_work, enc_terms; cbn [fst snd]; rewrite ?update_update; cbv beta iota] end end.
(* The key a search is given: a value, or what the store holds at a place. *)
Ltac factor_key :=
  lazymatch goal with
  | |- gives _ (RVal _) _ => reflexivity
  | |- gives _ (RLoc _) _ => cbn [gives memory]; own_fetch
  end.
(* The search of the map of a Work, and the comparisons repeated before a new
   row is linked: each by its rule, the first by where the key is found. *)
Ltac find_factors :=
  lazymatch goal with
  | |- wp (find_row _ _ _ _ (List.length [])) ?Q ?E ?s =>
      refine (wp_now _ _ s (0, false) Q E s (fun _ => eq_refl) _); cbv beta iota
  | |- wp (again _ (List.length []) _ ?b) ?Q ?E ?s =>
      refine (wp_now _ _ s b Q E s (fun _ => eq_refl) _); cbv beta iota
  | |- wp (find_row _ _ ?p ?key _) _ _ _ =>
      eapply (wp_find_row_factors _ _ p key);
      [ eapply factor_map_compare; reflexivity | below_tac | cbn [memory]; own_fetch | factor_key
      | eassumption | eassumption | split; assumption | rewrite ?length_map; reflexivity
      | lazymatch goal with |- forall n', _ -> _ _ (slot ?k ?l) =>
          let j := fresh "j" in let c := fresh "c" in let Ej := fresh "Ej" in let Nj := fresh "Nj" in let Lj := fresh "Lj" in
          let Aj := fresh "Aj" in let l' := fresh "l" in let Zj := fresh "Zj" in let Ij := fresh "Ij" in let Mj := fresh "Mj" in
          destruct (slot_cases k l) as [(j & c & Ej & Nj & Lj & Aj) | (j & l' & Ej & Nj & Lj & Zj & Ij & Aj & Mj)];
          [ match goal with Wr : forall i d, nth_error l i = Some (k, d) -> _ |- _ => pose proof (Wr j c Nj) end
          | assert (fits_wide (snd (k, 0%Z))) by (cbn [snd]; unfold fits_wide; lia) ];
          rewrite ?Ej; cbn [fst snd] end
      | ]
  | |- wp (again _ _ (ask_row _ ?p ?key) _) _ _ _ =>
      eapply (wp_again_factors _ _ p key);
      [ eapply factor_map_compare; reflexivity | below_tac | cbn [memory]; own_fetch | factor_key
      | eassumption | eassumption | split; assumption | eassumption | rewrite ?length_map; reflexivity
      | let n1 := fresh "again_n" in let b := fresh "again_b" in let L := fresh "again_L" in intros n1 b L
      | ]
  end.

(* A coefficient made by the ring of the type, or an error. *)
Lemma ring_outcome : forall w z r, w <= 64 -> ring_result w z r ->
  (exists y, r = RVal (VExp (RInt (KI 128)) (RClass C_CoreError) true (V_wide y)) /\ y = (z mod tmod w)%Z /\ coefficient_range w y /\
     (-170141183460469231731687303715884105728 <= y < 170141183460469231731687303715884105728)%Z) \/
  (exists e, r = RVal (VExp (RInt (KI 128)) (RClass C_CoreError) false e) /\ core_error e).
Proof.
  intros w z r Wd [(y & -> & Ey & Ry) | (e & -> & Ce)]; [left | right; eauto].
  exists y. split; [reflexivity|]. split; [exact Ey|]. split; [exact Ry|]. pose proof (coefficient_range_wide w y Wd Ry) as F.
  unfold fits_wide in F. numerals. exact F.
Qed.
Ltac outcomes :=
  match goal with Wd : ?w <= 64, Y : ring_result ?w _ _ |- _ =>
    let y := fresh "y" in let e := fresh "e" in let Ey := fresh "Ey" in let Ry := fresh "Ry" in let Wy := fresh "Wy" in let ke := fresh "ke" in let se := fresh "se" in let Ke := fresh "Ke" in
    apply (ring_outcome _ _ _ Wd) in Y; destruct Y as [(y & -> & Ey & Ry & Wy) | (e & -> & (ke & se & Ke & ->))] end.
Ltac pairs := match goal with |- context [snd (factor_row (?k, ?y))] => change (snd (factor_row (k, y))) with (V_wide y) | |- context [fst (?a, ?b)] => change (fst (a, b)) with a | |- context [snd (?a, ?b)] => change (snd (a, b)) with b end.
Ltac new_row :=
  match goal with Ij : insert_at ?j (factor_row (?k, 0%Z)) (map factor_row ?l) = _
      |- context [insert_at ?j (VVec ?t (map enc_of_term ?k), V_wide ?z) (map factor_row ?l)] =>
    change (insert_at j (VVec t (map enc_of_term k), V_wide z) (map factor_row l)) with (insert_at j (factor_row (k, 0%Z)) (map factor_row l));
    rewrite Ij end.
Ltac same_map := match goal with |- context [same_place ?a ?b] => rewrite (same_place_paths a b eq_refl eq_refl) end.
Ltac moved_out := lazymatch goal with A : assign false ?M ?p VMoved = Some _ |- wp (store false ?p ?v) _ _ (State ?M _) => change v with VMoved; eapply wp_store; [exact A | cbv beta iota] end.
Ltac reader_step := first [same_map | moved_out | outcomes | find_factors | pairs | new_row | store_coefficient | own_step].
Ltac reader_run := repeat (repeat reader_step; try (split_if; try (exfalso; congruence))).

(* accumulate, by what it finds. *)
Lemma accumulate_constant : forall w p x, x <> 0%Z -> coefficient_range w x ->
  Normalize.accumulate (tmod w) p [] x = (fst p, ((snd p + x) mod tmod w)%Z).
Proof.
  intros w p x N R. unfold Normalize.accumulate. rewrite (coefficient_range_exact w x R).
  destruct (Z.eqb_spec x 0); [contradiction | reflexivity].
Qed.
Lemma accumulate_rows : forall w p k x, k <> [] -> x <> 0%Z -> coefficient_range w x ->
  Normalize.accumulate (tmod w) p k x = (at_slot (tmod w) k x (fst p), snd p).
Proof.
  intros w p k x Nk N R. unfold Normalize.accumulate. rewrite (coefficient_range_exact w x R).
  destruct (Z.eqb_spec x 0); [contradiction|]. destruct k as [|t k]; [contradiction|]. rewrite ins_at_slot. reflexivity.
Qed.
Ltac settle_updates := repeat first [rewrite update_cons by lia | rewrite update_update | progress (cbn [update]; rewrite ?Nat.eqb_refl)].
Ltac accumulates spec :=
  match goal with |- wp (kernel _ _ [RLoc _; RLoc (at_cell ?c); RLoc ?pk; ?px]) _ _ (State ?N ?m) =>
    eapply wp_mono;
      [eapply spec;
        [below_tac | cbn [memory]; own_fetch | cbn [memory]; own_fetch | lookup_tac | eassumption | lia | lia
        | cbn [memory]; own_fetch | cbn [memory gives]; first [reflexivity | own_fetch] | eassumption | eassumption]
      | let N2 := fresh "N" in let n2 := fresh "n" in let g2 := fresh "g" in let E2 := fresh "E" in let L2 := fresh "L" in
        let P2 := fresh "P" in let X := fresh "X" in let Ce := fresh "Ce" in let ke := fresh "ke" in let se := fresh "se" in let Ke := fresh "Ke" in
        intros [N2 n2] ? [(g2 & E2 & L2 & -> & P2) | ((X & E2 & L2) & (? & -> & (ke & se & Ke & ->)))]
      | let N2 := fresh "N" in let n2 := fresh "n" in let E2 := fresh "E" in let L2 := fresh "L" in let X := fresh "X" in let Xe := fresh "Xe" in
        intros [N2 n2] ? ((X & E2 & L2) & Xe)];
    cbn [memory next] in *; subst; settle_updates end.

Section Accumulate.
Variables (refuse : platform) (w : nat) (s : bool) (L : core_limits).
Hypotheses (S : int_ty_ok w s = true) (W : fits_width w) (Lf : limits_fit L).

(* What a member leaves of the store when it changes the Work in the cell c. *)
Definition only_changes (c : nat) (M : heap) (n : nat) (u : state) : Prop := exists X, memory u = update c X M /\ n <= next u.

(* A coefficient may have been loaded by the call's parameter unit. *)
Lemma accumulate_argument : forall pl q pr pk px c k x p g M n,
  below n M -> fetch M pr = Some (enc_reader w s pl q) -> fetch M pl = Some (enc_limits L) ->
  lookup c M = Some (Cell g (enc_work w s p)) -> poly_fits w p -> root pr <> c -> root pl <> c ->
  fetch M pk = Some (enc_factors k) -> gives M px (V_wide x) -> factors_fit k -> coefficient_range w x ->
  wp (kernel refuse (here "Reader::accumulate" 0) [RLoc pr; RLoc (at_cell c); RLoc pk; px])
    (fun u r => (exists g', memory u = update c (Cell g' (enc_work w s (Normalize.accumulate (tmod w) p k x))) M /\ n <= next u /\
                    r = RVal (VExp RUnit (RClass C_CoreError) true VUnit) /\ poly_fits w (Normalize.accumulate (tmod w) p k x)) \/
                (only_changes c M n u /\ exists e, r = RVal (VExp RUnit (RClass C_CoreError) false e) /\ core_error e))
    (fun u e => only_changes c M n u /\ only_allocation e) (State M n).
Proof.
  intros pl q pr pk px c k x p g M n B Fr Fl Lc P Nr Nl Fk Fx [Tk Lk] Hx. pose proof P as (Op & Ep & Lp & Cp).
  assert (Cn : c < n) by (exact (B _ _ Lc)).
  assert (Wd : w <= 64) by (destruct (supported_cases w s S) as [[-> _] | ?]; lia).
  assert (Wx : fits_wide x) by (apply (coefficient_range_wide w); assumption).
  assert (Wp : fits_wide (snd p)) by (apply (coefficient_range_wide w); assumption).
  assert (Rr : root pr < n) by (exact (fetch_root _ _ _ _ Fr B)).
  assert (Rl : root pl < n) by (exact (fetch_root _ _ _ _ Fl B)).
  assert (Wr : forall i d, nth_error (fst p) i = Some (k, d) -> fits_wide d).
  { intros i d Hi. apply every_forall in Ep. rewrite Forall_forall in Ep. destruct (Ep _ (nth_error_In _ _ Hi)) as (_ & _ & _ & _ & R).
    apply (coefficient_range_wide w); assumption. }
  assert (Same : M = update c (Cell g (enc_work w s p)) M) by (symmetry; apply update_self; exact Lc).
  assert (Keep : forall m, n <= m -> only_changes c M n (State M m)) by (intros m Hm; exists (Cell g (enc_work w s p)); split; [exact Same | exact Hm]).
  assert (New : forall X m, n <= m -> only_changes c M n (State (update c X M) m)) by (intros X m Hm; exists X; split; [reflexivity | exact Hm]).
  destruct Lf as (_ & _ & Lt & _).
  (* The rows after the change, where they are no more than the limit. *)
  assert (Fit : forall y l, k <> [] -> coefficient_range w y -> Normalize.accumulate (tmod w) p k x = (l, snd p) ->
    (forall m, In m l -> (m = (k, y) /\ y <> 0%Z) \/ In m (fst p)) -> fits_size (List.length l) -> poly_fits w (l, snd p)).
  { intros y l Nk Ry A I Sz. split; [|split; [|split; [exact Sz | exact Cp]]].
    - change l with (fst (l, snd p)). rewrite <- A. apply accumulate_ordered. exact Op.
    - cbn [fst]. apply every_forall. apply every_forall in Ep. rewrite Forall_forall in *. intros m Hm.
      destruct (I m Hm) as [[-> Ny]|Hm']; [repeat split; assumption | exact (Ep m Hm')]. }
  numerals. enter. repeat bind. unfold enc_reader, enc_work, enc_terms, enc_factors in *. reader_run.
  all: try (match goal with |- only_changes _ _ _ _ /\ _ => split; [first [apply Keep | apply New]; lia | first [assumption | reflexivity]] end).
  (* A refused copy leaves the store as it was. *)
  all: try (match goal with |- forall _ _, _ <= _ -> only_allocation _ -> _ => intros ? ? ? ?; split; [reflexivity | split; [apply Keep; cbn [next]; lia | assumption]] end).
  all: try (match goal with |- _ \/ (only_changes _ _ _ _ /\ (exists e, RVal (VExp _ _ false _) = _ /\ _)) =>
         right; split; [first [apply Keep | apply New]; cbn [next]; lia | eexists; split; [reflexivity | do 2 eexists; split; [|reflexivity]; lia]] end).
  all: try (exfalso; rewrite ?length_map, ?length_replace_at, ?length_insert_at in * by lia; first [lia | congruence]).
  all: try (match goal with |- (0 <= Z.of_nat _ <= _)%Z => rewrite ?length_map, ?length_replace_at, ?length_insert_at by (rewrite ?length_insert_at; lia);
         first [lia | match goal with |- context [remove_at ?i ?l] => pose proof (length_remove_at _ i l ltac:(rewrite ?length_map, ?length_replace_at by lia; lia)) end;
           rewrite ?length_map, ?length_replace_at in * by lia; lia] end).
  all: try (left; eexists; split; [|split; [cbn [next]; lia | split; [reflexivity|]]]).
  (* The polynomial accumulated, case by case. *)
  all: assert (Nk : x = 0%Z \/ k = [] \/ k <> []) by (destruct k; [tauto | right; right; discriminate]).
  5-12: destruct Nk as [?|[->|Nk]]; [contradiction | exfalso; apply D0; reflexivity |].
  5-12: cbn [snd] in Ey; assert (A := accumulate_rows w p k x Nk D Hx); rewrite Aj in A; rewrite ?Z.add_0_l, ?(coefficient_range_exact w x Hx) in Ey.
  - subst x. rewrite accumulate_zero. exact Same.
  - subst x. rewrite accumulate_zero. exact P.
  - assert (k = []) as -> by (destruct k; [reflexivity | cbn in D0; discriminate]). rewrite accumulate_constant by assumption.
    cbn [fst snd]. rewrite <- Ey. reflexivity.
  - assert (k = []) as -> by (destruct k; [reflexivity | cbn in D0; discriminate]). rewrite accumulate_constant by assumption. rewrite <- Ey.
    repeat split; assumption.
  - rewrite A, <- Ey, D1. cbn [fst snd Z.eqb]. rewrite <- map_remove_at, remove_replace_at by exact Lj. reflexivity.
  - rewrite <- Ey, D1 in A. cbn [Z.eqb] in A. rewrite A. apply (Fit y); [exact Nk | exact Ry | exact A | |].
    + intros m' Hm. right. exact (in_remove_at _ _ _ _ Hm).
    + pose proof (length_remove_at _ j (fst p) Lj). unfold fits_size. numerals. lia.
  - rewrite <- Ey, (proj2 (Z.eqb_neq _ _) D1) in A. rewrite A. reflexivity.
  - rewrite <- Ey, (proj2 (Z.eqb_neq _ _) D1) in A. rewrite A. apply (Fit y); [exact Nk | exact Ry | exact A | |].
    + intros m' Hm. destruct (in_replace_at _ _ _ _ _ Hm) as [->|Hm']; [left; split; [reflexivity | exact D1] | right; exact Hm'].
    + rewrite length_replace_at by exact Lj. exact Lp.
  - exfalso. congruence.
  - exfalso. congruence.
  - rewrite A, <- Ey. reflexivity.
  - subst y. rewrite A. apply (Fit x); [exact Nk | exact Hx | exact A | |].
    + intros m' Hm. destruct (Mj _ _ Hm) as [->|Hm']; [left; split; [reflexivity | exact D] | right; exact Hm'].
    + rewrite length_replace_at by exact Lj. unfold fits_size. numerals.
      match goal with Z : (Z.of_nat (List.length (replace_at _ _ _)) <= _)%Z |- _ => rewrite length_replace_at in Z by exact Lj end. lia.
  Unshelve. all: exact 0.
Qed.

Lemma accumulate_spec : forall pl q pr pk px c k x p g M n,
  below n M -> fetch M pr = Some (enc_reader w s pl q) -> fetch M pl = Some (enc_limits L) ->
  lookup c M = Some (Cell g (enc_work w s p)) -> poly_fits w p -> root pr <> c -> root pl <> c ->
  fetch M pk = Some (enc_factors k) -> fetch M px = Some (V_wide x) -> factors_fit k -> coefficient_range w x ->
  wp (kernel refuse (here "Reader::accumulate" 0) [RLoc pr; RLoc (at_cell c); RLoc pk; RLoc px])
    (fun u r => (exists g', memory u = update c (Cell g' (enc_work w s (Normalize.accumulate (tmod w) p k x))) M /\ n <= next u /\
                    r = RVal (VExp RUnit (RClass C_CoreError) true VUnit) /\ poly_fits w (Normalize.accumulate (tmod w) p k x)) \/
                (only_changes c M n u /\ exists e, r = RVal (VExp RUnit (RClass C_CoreError) false e) /\ core_error e))
    (fun u e => only_changes c M n u /\ only_allocation e) (State M n).
Proof.
  intros pl q pr pk px. exact (accumulate_argument pl q pr pk (RLoc px)).
Qed.

(* What a member leaves of the store when it only counts steps in the cell q. *)
Definition stepped (q : nat) (M : heap) (n : nat) (u : state) : Prop :=
  exists z, fits_word z /\ memory u = update q (Cell 0 (VInt (KU 64) z)) M /\ n <= next u.

Lemma spend_spec : forall pl q pr z M n,
  below n M -> fetch M pr = Some (enc_reader w s pl q) -> fetch M pl = Some (enc_limits L) ->
  lookup q M = Some (Cell 0 (VInt (KU 64) z)) -> fits_word z -> root pr <> q -> root pl <> q ->
  wp (kernel refuse (here "Reader::spend" 0) [RLoc pr; RVal (VInt (KI 32) 1)])
    (fun u r => stepped q M n u /\ (r = RVal (VExp RUnit (RClass C_CoreError) true VUnit) \/
                                    exists e, r = RVal (VExp RUnit (RClass C_CoreError) false e) /\ core_error e))
    (fun u e => stepped q M n u /\ only_allocation e) (State M n).
Proof.
  intros pl q pr z M n B Fr Fl Lq Z Nr Nl. destruct Lf as (Ls & _).
  assert (Cn : q < n) by (exact (B _ _ Lq)).
  assert (Rr : root pr < n) by (exact (fetch_root _ _ _ _ Fr B)).
  assert (Rl : root pl < n) by (exact (fetch_root _ _ _ _ Fl B)).
  assert (Same : M = update q (Cell 0 (VInt (KU 64) z)) M) by (symmetry; apply update_self; exact Lq).
  unfold fits_word in *. numerals. enter. repeat bind. unfold enc_reader in *. reader_run.
  all: split; [eexists; split; [|split; [first [exact Same | reflexivity] | cbn [next]; lia]]; unfold fits_word; numerals; lia |].
  all: try (match goal with |- only_allocation _ => first [assumption | reflexivity] end).
  - right. eexists. split; [reflexivity | do 2 eexists; split; [|reflexivity]; lia].
  - right. eexists. split; [reflexivity | do 2 eexists; split; [|reflexivity]; lia].
  - left. reflexivity.
Qed.

Lemma add_mod_r : forall a b m, ((a + b mod m) mod m)%Z = ((a + b) mod m)%Z.
Proof.
  intros a b m. destruct (Z.eq_dec m 0) as [->|N]; [rewrite !Z.mod_0_r; reflexivity | apply Z.add_mod_idemp_r; exact N].
Qed.
(* A store changed in one cell, with the function's own cells before it. *)
(* The first Work may already have been moved into the parameter unit. *)
Lemma sum_argument : forall pl q pr r pa into added scale M M' n,
  (match r with
   | RVal v => v = enc_work w s into /\ M' = M
   | RMove p => fetch M p = Some (enc_work w s into) /\ assign false M p VMoved = Some M'
   | RLoc _ => False
   end) -> below n M' ->
  fetch M' pr = Some (enc_reader w s pl q) -> fetch M' pl = Some (enc_limits L) -> fetch M' pa = Some (enc_work w s added) ->
  poly_fits w into -> poly_fits w added -> coefficient_range w scale ->
  wp (kernel refuse (here "Reader::sum" 0) [RLoc pr; r; RLoc pa; RVal (V_wide scale)])
    (fun u r => memory u = M' /\ n <= next u /\
       expects (RClass C_Work) (enc_work w s) (fun x => poly_fits w x /\ x = psum (tmod w) into added scale) r)
    (fun u e => memory u = M' /\ n <= next u /\ only_allocation e) (State M n).
Proof.
  intros pl q pr src pa into added scale M M' n Arg B' Fr Fl Fa Pi Pa Rs.
  assert (Take : forall (Q : state -> value -> Prop) E,
    Q (State M' n) (enc_work w s into) -> wp (obtain refuse src) Q E (State M n)).
  { intros Q E HQ. destruct src as [v|p|p]; [destruct Arg as [-> ->] | contradiction | destruct Arg as [Fp A]].
    - apply wp_ret. exact HQ.
    - unfold obtain. apply wp_chain. eapply wp_load; [exact Fp | reflexivity |].
      apply wp_chain. eapply wp_store; [exact A |]. apply wp_ret. exact HQ. }
  assert (Wd : w <= 64) by (destruct (supported_cases w s S) as [[-> _] | ?]; lia).
  assert (Ws : fits_wide scale) by (apply (coefficient_range_wide w); assumption).
  assert (Rr : root pr < n) by (exact (fetch_root _ _ _ _ Fr B')).
  assert (Rl : root pl < n) by (exact (fetch_root _ _ _ _ Fl B')).
  numerals. enter. unfold enc_reader, enc_work, enc_terms in *.
  repeat lazymatch goal with |- wp (obtain _ src) _ _ _ => fail | _ => reader_step end.
  apply Take. cbv beta iota. reader_run.
  eapply (wp_each_row (fun i t => exists acc g' n', Datatypes.S (Datatypes.S n) <= n' /\ poly_fits w acc /\
      acc = fold_left (fun a kc => Normalize.accumulate (tmod w) a (fst kc) (snd kc * scale)) (firstn i (fst added)) into /\
      t = State ((Datatypes.S n, Cell 0 (V_wide scale)) :: (n, Cell g' (enc_work w s acc)) :: M') n') M').
  - eapply fetch_member; [exact Fa | reflexivity].
  - cbn [memory]. extends_tac.
  - exists into, 0, (Datatypes.S (Datatypes.S n)). split; [lia | split; [exact Pi | split; reflexivity]].
  - intros i r q0 t Hi Fq Rq (acc & g' & n' & Ln & Pc & Ea & ->). rewrite nth_error_map in Hi.
    destruct (nth_error (fst added) i) as [[k c]|] eqn:Ei; [|discriminate]. injection Hi as <-. unfold factor_row in Fq. cbn [fst snd] in Fq.
    destruct (Pa) as (_ & Ep & _ & _). apply every_forall in Ep. rewrite Forall_forall in Ep.
    destruct (Ep _ (nth_error_In _ _ Ei)) as (Nk & Lk & Tk & Nc & Rc). cbn [fst snd] in Nk, Lk, Tk, Nc, Rc. clear Ep.
    assert (Fk : factors_fit k) by (split; assumption).
    assert (Wc : fits_wide c) by (apply (coefficient_range_wide w); assumption).
    assert (Next : fold_left (fun a kc => Normalize.accumulate (tmod w) a (fst kc) (snd kc * scale)) (firstn (Datatypes.S i) (fst added)) into =
                   Normalize.accumulate (tmod w) acc k (c * scale)) by (rewrite (NativeCxxMaps.firstn_snoc _ _ _ _ Ei), fold_left_app, Ea; reflexivity).
    rewrite Next. clear Next Ea. numerals. reader_run. accumulates accumulate_argument. all: reader_run.
    all: try (split; [lia | first [assumption | reflexivity]]).
    all: try (split; [lia | right; eexists; split; [reflexivity | do 2 eexists; split; [|reflexivity]; lia]]).
    rewrite accumulate_mod in *. do 3 eexists. split; [|split; [eassumption | split; reflexivity]]. lia.
  - intros t (acc & g' & n' & Ln & Pc & Ea & ->). rewrite length_map, firstn_all in Ea.
    destruct Pa as (_ & _ & _ & Ca). destruct (Pc) as (_ & _ & _ & Cc).
    assert (Wa : fits_wide (snd added)) by (apply (coefficient_range_wide w); assumption).
    assert (Wc : fits_wide (snd acc)) by (apply (coefficient_range_wide w); assumption).
    numerals. reader_run.
    all: try (split; [lia | first [assumption | reflexivity]]).
    all: try (split; [lia | right; eexists; split; [reflexivity | do 2 eexists; split; [|reflexivity]; lia]]).
    split; [lia|]. left. exists (psum (tmod w) into added scale).
    assert (Es : psum (tmod w) into added scale = (fst acc, y0))
      by (unfold psum; rewrite <- Ea, Ey0, Ey, add_mod_r; reflexivity).
    split; [rewrite Es; reflexivity|]. split; [|reflexivity]. rewrite Es. destruct Pc as (Oc & Mc & Zc & _). repeat split; assumption.
Qed.

Lemma sum_spec : forall pl q pr p pa into added scale M M' n,
  below n M -> fetch M p = Some (enc_work w s into) -> assign false M p VMoved = Some M' -> below n M' ->
  fetch M' pr = Some (enc_reader w s pl q) -> fetch M' pl = Some (enc_limits L) -> fetch M' pa = Some (enc_work w s added) ->
  poly_fits w into -> poly_fits w added -> coefficient_range w scale ->
  wp (kernel refuse (here "Reader::sum" 0) [RLoc pr; RMove p; RLoc pa; RVal (V_wide scale)])
    (fun u r => memory u = M' /\ n <= next u /\
       expects (RClass C_Work) (enc_work w s) (fun x => poly_fits w x /\ x = psum (tmod w) into added scale) r)
    (fun u e => memory u = M' /\ n <= next u /\ only_allocation e) (State M n).
Proof.
  intros pl q pr p pa into added scale M M' n B Fp A B' Fr Fl Fa Pi Pa Rs.
  eapply (sum_argument pl q pr (RMove p) pa into added scale M M' n); [split | ..]; assumption.
Qed.

End Accumulate.

(* for (x& : xs): the loop may change the elements; the places it is given
   are those of the elements of the vector at its start. *)
Definition element_at (p : place) (g : nat) (i : nat) : place :=
  Place (root p) (Some (match version p with Some v => v | None => g end)) (path p ++ [PIdx i]).
Lemma wp_each_place : forall (I : nat -> state -> Prop) M p c t vs body Q E s,
  lookup (root p) M = Some c -> fetch M p = Some (VVec t vs) -> extends M (memory s) -> I 0 s ->
  (forall i s, i < List.length vs -> I i s -> wp (body (element_at p (generation c) i)) (fun u (c0 : control) => match c0 with
       | CBreak => Q u CNext | CReturn r => Q u (CReturn r) | CNext | CContinue => I (S i) u end) E s) ->
  (forall s, I (List.length vs) s -> Q s CNext) ->
  wp (ps <- elements (RLoc p) ; for_each ps body) Q E s.
Proof.
  intros I M p c t vs body Q E s Lc F X H0 Hbody Hend. apply wp_chain. unfold elements.
  apply wp_chain. eapply wp_load; [eapply fetch_extends; eauto | reflexivity |].
  assert (Cc : current p c = true).
  { unfold fetch in F. rewrite Lc in F. destruct (current p c); [reflexivity | discriminate]. }
  apply wp_chain. eapply wp_part_at; [exact (X _ _ Lc) | exact Cc |]. apply wp_ret.
  assert (Eq : map (fun i => Place (root p) (version (extend (generation c) p (PIdx 0))) (path p ++ [PIdx i])) (seq 0 (List.length vs))
               = map (element_at p (generation c)) (seq 0 (List.length vs))).
  { unfold element_at, extend. cbn [version is_dynamic]. destruct (version p); reflexivity. }
  rewrite Eq. apply (wp_for_each I); [exact H0 | |].
  - intros i q u Hq Hi. rewrite nth_error_map in Hq.
    destruct (nth_error (seq 0 (List.length vs)) i) as [j|] eqn:J; [|discriminate]. injection Hq as <-.
    assert (i < List.length vs) by (rewrite <- (length_seq (List.length vs) 0); apply nth_error_Some; congruence).
    assert (j = i) as ->.
    { rewrite (nth_error_nth' _ 0) in J by (rewrite length_seq; lia). injection J as <-. rewrite seq_nth by lia. lia. }
    apply Hbody; assumption.
  - intros u Hu. apply Hend. rewrite length_map, length_seq in Hu. exact Hu.
Qed.

