(* The product of two polynomials in kernel/src/arithmetic.cpp, run from its
   source: every pair of monomials, the factors merged in term order. *)
From Stdlib Require Import String List Permutation ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelPolynomials NativeKernelSizes NativeKernelDescriptions NativeKernelArithmetic
  NativeKernelCells NativeKernelReader NativeKernelWork NativeKernelTreeCopies.
From CppL Require NativeCxxSortedMerge NativeKernelSortedFactors.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

Abbreviation here name nth := ltac:(function_number "kernel/src/arithmetic.cpp" name nth) (only parsing).

(* ------------------------------------------------------------------------ *)
Section Merge.
Variables (refuse : platform) (M : heap) (less : place -> place -> exec bool) (p q : place) (t u : rty) (a b : list term).
Hypotheses (Fp : fetch M p = Some (VVec t (map enc_of_term a))) (Fq : fetch M q = Some (VVec u (map enc_of_term b))).
Hypothesis Less : forall x y pa pb n, below n M -> In x b -> In y a -> fetch M pa = Some (enc_of_term x) -> fetch M pb = Some (enc_of_term y) ->
  pure (less pa pb) M n (fun c => c = tlt x y) only_allocation.

Lemma place_current : forall r v, fetch M r = Some v -> exists c, lookup (root r) M = Some c /\ current r c = true.
Proof.
  intros r v F. unfold fetch in F. destruct (lookup (root r) M) as [c|]; [|discriminate]. exists c. split; [reflexivity|].
  destruct (current r c); [reflexivity | discriminate].
Qed.
Lemma wp_merged : forall fuel i j xs ys n (Q : state -> list value -> Prop) E,
  below n M -> a = (firstn i a ++ xs)%list -> b = (firstn j b ++ ys)%list -> i <= List.length a -> j <= List.length b ->
  List.length xs + List.length ys < fuel ->
  (forall n', n <= n' -> Q (State M n') (map enc_of_term (fmerge xs ys))) -> (forall n' x, n <= n' -> only_allocation x -> E (State M n') x) ->
  wp (merged fuel less p q i j (map enc_of_term xs) (map enc_of_term ys)) Q E (State M n).
Proof.
  induction fuel as [|fuel IH]; intros i j xs ys n Q E B Ea Eb Li Lj Lf HQ HE; [lia|].
  destruct xs as [|x xs].
  { cbn [merged map]. apply wp_ret. apply (HQ n). lia. }
  destruct ys as [|y ys].
  { cbn [merged map]. apply wp_ret. specialize (HQ n (le_n n)). cbn [fmerge] in HQ. exact HQ. }
  assert (Ni : nth_error a i = Some x) by (rewrite Ea, nth_error_app2; rewrite length_firstn, Nat.min_l by lia; [rewrite Nat.sub_diag; reflexivity | lia]).
  assert (Nj : nth_error b j = Some y) by (rewrite Eb, nth_error_app2; rewrite length_firstn, Nat.min_l by lia; [rewrite Nat.sub_diag; reflexivity | lia]).
  assert (Ea' : a = (firstn (S i) a ++ xs)%list) by (rewrite (NativeCxxMaps.firstn_snoc _ _ _ _ Ni), <- app_assoc; exact Ea).
  assert (Eb' : b = (firstn (S j) b ++ ys)%list) by (rewrite (NativeCxxMaps.firstn_snoc _ _ _ _ Nj), <- app_assoc; exact Eb).
  assert (Bi : S i <= List.length a) by (apply nth_error_Some; congruence).
  assert (Bj : S j <= List.length b) by (apply nth_error_Some; congruence).
  destruct (place_current p _ Fp) as (cp & Lp & Cp). destruct (place_current q _ Fq) as (cq & Lq & Cq).
  cbn [merged map]. apply wp_chain. eapply wp_part_at; [exact Lp | exact Cp|]. apply wp_chain. eapply wp_part_at; [exact Lq | exact Cq|].
  apply wp_chain. eapply wp_pure; [apply (Less y x) | |].
  - exact B.
  - exact (nth_error_In _ _ Nj).
  - exact (nth_error_In _ _ Ni).
  - eapply fetch_extend; [exact Lq | exact Fq |]. cbn [step_get]. rewrite nth_error_map, Nj. reflexivity.
  - eapply fetch_extend; [exact Lp | exact Fp |]. cbn [step_get]. rewrite nth_error_map, Ni. reflexivity.
  - intros n' c L ->. cbv beta. cbn [fmerge] in HQ. destruct (tlt y x) eqn:T.
    + apply wp_chain. change (enc_of_term x :: map enc_of_term xs) with (map enc_of_term (x :: xs)).
      apply IH; [eapply below_later; eauto | exact Ea | exact Eb' | exact Li | exact Bj | cbn [List.length] in *; lia | |].
      * intros n'' L'. apply wp_ret. specialize (HQ n'' ltac:(lia)). exact HQ.
      * intros n'' x' L' X. apply HE; [lia | exact X].
    + apply wp_chain. change (enc_of_term y :: map enc_of_term ys) with (map enc_of_term (y :: ys)).
      apply IH; [eapply below_later; eauto | exact Ea' | exact Eb | exact Bi | exact Lj | cbn [List.length] in *; lia | |].
      * intros n'' L'. apply wp_ret. specialize (HQ n'' ltac:(lia)). exact HQ.
      * intros n'' x' L' X. apply HE; [lia | exact X].
  - intros n' e L X. apply HE; [exact L | exact X].
Qed.
End Merge.

(* ------------------------------------------------------------------------ *)
(* std::ranges::merge requires each range to be sorted by the comparison, and
   the merge of the model tests it (NativeCxxMachine.sorted_range). A sorted
   list of factors passes on every platform, with the store and the counter
   as they were. *)
Section Range.
Variables (M : heap) (less : place -> place -> exec bool) (p : place) (t : rty) (a : list term).
Hypothesis Fp : fetch M p = Some (VVec t (map enc_of_term a)).
Hypothesis Less : forall x y pa pb n, below n M -> In x a -> In y a -> fetch M pa = Some (enc_of_term x) -> fetch M pb = Some (enc_of_term y) ->
  pure (less pa pb) M n (fun c => c = tlt x y) only_allocation.

Lemma wp_sorted_terms : forall n (Q : state -> unit -> Prop) E,
  below n M -> NativeKernelSortedFactors.sorted_factors a -> Q (State M n) tt ->
  wp (sorted_range less p (List.length (map enc_of_term a))) Q E (State M n).
Proof.
  intros n Q E B Sa HQ. apply NativeCxxSortedMerge.wp_sorted_range; [|exact HQ].
  intros i j Lij Lj. rewrite length_map in Lj.
  destruct (nth_error a i) as [x|] eqn:Ni; [|apply nth_error_None in Ni; lia].
  destruct (nth_error a j) as [y|] eqn:Nj; [|apply nth_error_None in Nj; lia].
  destruct (place_current M p _ Fp) as (c & Lp & Cp).
  unfold comes_before. apply wp_chain. eapply wp_part_at; [exact Lp | exact Cp|]. apply wp_chain. eapply wp_part_at; [exact Lp | exact Cp|].
  eapply wp_pure; [apply (Less y x) | |].
  - exact B.
  - exact (nth_error_In _ _ Nj).
  - exact (nth_error_In _ _ Ni).
  - eapply fetch_extend; [exact Lp | exact Fp |]. cbn [step_get]. rewrite nth_error_map, Nj. reflexivity.
  - eapply fetch_extend; [exact Lp | exact Fp |]. cbn [step_get]. rewrite nth_error_map, Ni. reflexivity.
  - intros n' c' _ ->. exact (Sa i j x y Lij Ni Nj).
  - intros n' e _ X. exact X.
Qed.
End Range.

Lemma wp_push_terms : forall refuse c t rest ts xs g n (Q : state -> unit -> Prop) E,
  (forall g' n', n <= n' ->
    Q (State ((c, Cell g' (VVec t (xs ++ map enc_of_term ts))) :: rest) n') tt) ->
  (forall v n' e, n <= n' -> only_allocation e -> E (State ((c, v) :: rest) n') e) ->
  wp (push_all refuse (at_cell c) (map enc_of_term ts)) Q E (State ((c, Cell g (VVec t xs)) :: rest) n).
Proof.
  intros refuse c t rest ts. induction ts as [|a ts IH]; intros xs g n Q E H F.
  - cbn [map push_all]. apply wp_ret. rewrite app_nil_r in H. apply H. lia.
  - cbn [map push_all]. apply wp_chain. unfold NativeCxxMachine.append. apply wp_chain.
    eapply wp_load; [cbn [memory]; unfold at_cell; rewrite fetch_here; reflexivity | reflexivity |]. cbv beta iota.
    apply wp_chain. apply wp_acquire.
    2: { intros. apply F; [lia | assumption]. }
    apply wp_chain. apply wp_copy_once; [apply intact_term | | ].
    2: { intros. apply F; [lia | assumption]. }
    intros m L. apply wp_chain. eapply wp_store; [apply assign_here; reflexivity|].
    apply wp_ret. apply IH.
    + intros. rewrite <- app_assoc. apply H. lia.
    + intros. apply F; [lia | assumption].
Qed.

Section Product.
Variables (refuse : platform) (w : nat) (s : bool) (L : core_limits).
Hypotheses (S : int_ty_ok w s = true) (W : fits_width w) (Lf : limits_fit L).

(* The run stops at the merge and at each test of its ranges. *)
Ltac product_run :=
  repeat (first [spends Lf
    | (tryif lazymatch goal with
             | |- wp (merged _ _ _ _ _ _ _ _) _ _ _ => idtac
             | |- wp (sorted_range _ _ _) _ _ _ => idtac
             end then fail else reader_step)
    | split_if]).

(* Each row borrows its key from the unchanged operand or the empty
   local vector. The coefficient is owned by the row. *)
Definition row_type := RPair RPtr (RInt (KI 128)).
Definition row_pair (p : place) c := VObj 1%positive [(2%positive,VPtr (Some p)); (3%positive,V_wide c)].
Definition row_view (M : heap) (q : nat) (t : mono) v :=
  exists p, root p <> q /\ fetch M p = Some (enc_factors (fst t)) /\ v = row_pair p (snd t).
Definition row_vector (M : heap) q l (r : rv) :=
  exists vs, r = RVal (VVec row_type vs) /\ Forall2 (row_view M q) (each l) vs.
Lemma constant_view : forall m M q (p : poly),
  q < m -> fits_wide (snd p) ->
  row_view ((Datatypes.S m,Cell 0 (VVec (RClass C_Term) []))::M) q ([],snd p)
    (VPair (VPtr (Some (at_cell (Datatypes.S m))))
      (V_wide (((let (_, y) := p in y) + 170141183460469231731687303715884105728)
        mod 340282366920938463463374607431768211456 - 170141183460469231731687303715884105728))).
Proof.
  intros m M q [xs c] Less Fit. exists (at_cell (Datatypes.S m)).
  split;[cbn [root at_cell];lia|]. split;[apply fetch_here|].
  cbn [snd] in *. unfold fits_wide in Fit. numerals.
  rewrite Z.mod_small by lia. replace (c + 170141183460469231731687303715884105728 -
    170141183460469231731687303715884105728)%Z with c by lia. reflexivity.
Qed.
Lemma viewed_length : forall M q l rows,
  Forall2 (row_view M q) l rows -> List.length rows = List.length l.
Proof. intros * Seen. induction Seen;cbn;congruence. Qed.

Lemma viewed_row : forall M q m l rows,
  below m M -> (exists c, lookup q M = Some c) ->
  Forall2 (row_view ((Datatypes.S m,Cell 0 (VVec (RClass C_Term) []))::M) q) l rows ->
  forall i t, nth_error l i = Some t ->
  exists p, nth_error rows i = Some (row_pair p (snd t)) /\ root p < Datatypes.S (Datatypes.S m) /\
    forall c d, fetch ((Datatypes.S m,Cell 0 (VVec (RClass C_Term) []))::(m,c)::update q d M) p =
      Some (enc_factors (fst t)).
Proof.
  intros * Below [old AtQ] Seen. induction Seen as [|u v xs vs [p [Away [Read ->]]] More IH]; intros [|i] t At;
    cbn [nth_error] in At;try discriminate.
  2: { exact (IH i t At). }
  injection At as <-. exists p. split;[reflexivity|].
  destruct (Nat.eq_dec (root p) (Datatypes.S m)) as [Same|Other].
  - split;[lia|]. intros c d. unfold fetch in *. rewrite Same in Read |- *. cbn [lookup] in Read |- *. rewrite Nat.eqb_refl in Read |- *. exact Read.
  - rewrite fetch_there in Read by exact Other.
    pose proof (fetch_root _ _ _ _ Read Below) as Low.
    split;[lia|]. intros c d. rewrite !fetch_there by lia.
    rewrite (fetch_past_update _ _ _ _ _ AtQ Away). exact Read.
Qed.

Ltac fetch_viewed :=
  cbn [memory];
  first [match goal with H : forall c d, fetch _ ?p = Some _ |- fetch _ ?p = _ => apply H end | rewrite fetch_there by lia; fetch_viewed].
Ltac viewed_step :=
  lazymatch goal with
  | |- wp (load _) _ _ _ => eapply wp_load; [fetch_viewed | first [reflexivity | assumption] | cbv beta iota]
  | |- wp (peek _) _ _ _ => eapply wp_peek; [fetch_viewed | cbv beta iota]
  end.
Lemma product_parameters : forall E A (a b c : NativeCxxOperands.operand)
    (k : list rv -> exec A) Q X M n v u,
  NativeCxxOperands.act a = ret v -> NativeCxxOperands.act b = ret u ->
  wp (r <- NativeCxxOperands.act c; k [v; u; r]) Q X (State M (Datatypes.S n)) ->
  wp (fun d s => NativeCxxOperands.in_any_order (turn E (next s)) [a; b; c] k d
    (State (memory s) (Datatypes.S (next s)))) Q X (State M n).
Proof.
  intros * Left Right Last. unfold NativeCxxOperands.act in Left,Right.
  evaluate_units;rewrite Left,Right;exact Last.
Qed.

#[local] Hint Extern 0 (gives _ (RLoc _) _) => cbn [gives memory]; own_fetch : kernel_specs.
(* The merged vector is local to one iteration. Insertion may move its
   contents. A hit leaves it intact. Both results preserve the enclosing
   coefficient cell and all storage outside that vector and the accumulator. *)
Definition product_changes c M n a v b (u : state) :=
  exists key X, memory u = (a,v)::(b,key)::update c X M /\ n <= next u.

Lemma accumulate_product : forall pl q pr c k x p g M n a v b gen,
  below b M -> b < a -> a < n ->
  fetch M pr = Some (enc_reader w s pl q) -> fetch M pl = Some (enc_limits L) ->
  lookup c M = Some (Cell g (enc_work w s p)) -> poly_fits w p -> root pr <> c -> root pl <> c ->
  factors_fit k -> coefficient_range w x ->
  wp (kernel refuse (here "Reader::accumulate" 1)
        [RLoc pr; RLoc (at_cell c); RMove (at_cell b); RVal (V_wide x)])
    (fun u r => (exists key g', memory u = (a,v)::(b,key)::
                    update c (Cell g' (enc_work w s (Normalize.accumulate (tmod w) p k x))) M /\ n <= next u /\
                    r = RVal (VExp RUnit (RClass C_CoreError) true VUnit) /\ poly_fits w (Normalize.accumulate (tmod w) p k x)) \/
                (product_changes c M n a v b u /\ exists e, r = RVal (VExp RUnit (RClass C_CoreError) false e) /\ core_error e))
    (fun u e => product_changes c M n a v b u /\ only_allocation e)
    (State ((a,v)::(b,Cell gen (enc_factors k))::M) n).
Proof.
  intros pl q pr c k x p g M n a v b gen B Before Later Fr Fl Lc P Nr Nl [Tk Lk] Hx.
  pose proof P as (Op & Ep & Lp & Cp).
  assert (Cn : c < b) by (exact (B _ _ Lc)).
  assert (Wd : w <= 64) by (destruct (supported_cases w s S) as [[-> _] | ?]; lia).
  assert (Wx : fits_wide x) by (apply (coefficient_range_wide w); assumption).
  assert (Wp : fits_wide (snd p)) by (apply (coefficient_range_wide w); assumption).
  assert (Rr : root pr < b) by (exact (fetch_root _ _ _ _ Fr B)).
  assert (Rl : root pl < b) by (exact (fetch_root _ _ _ _ Fl B)).
  assert (Wr : forall i d, nth_error (fst p) i = Some (k, d) -> fits_wide d).
  { intros i d Hi. apply every_forall in Ep. rewrite Forall_forall in Ep. destruct (Ep _ (nth_error_In _ _ Hi)) as (_ & _ & _ & _ & R).
    apply (coefficient_range_wide w); assumption. }
  assert (Same : M = update c (Cell g (enc_work w s p)) M) by (symmetry; apply update_self; exact Lc).
  destruct Lf as (_ & _ & Lt & _).
  (* The rows after the change, where they are no more than the limit. *)
  assert (Fit : forall y l, k <> [] -> coefficient_range w y -> Normalize.accumulate (tmod w) p k x = (l, snd p) ->
    (forall m, In m l -> (m = (k, y) /\ y <> 0%Z) \/ In m (fst p)) -> fits_size (List.length l) -> poly_fits w (l, snd p)).
  { intros y l Nk Ry A I Sz. split; [|split; [|split; [exact Sz | exact Cp]]].
    - change l with (fst (l, snd p)). rewrite <- A. apply accumulate_ordered. exact Op.
    - cbn [fst]. apply every_forall. apply every_forall in Ep. rewrite Forall_forall in *. intros m Hm.
      destruct (I m Hm) as [[-> Ny]|Hm']; [repeat split; assumption | exact (Ep m Hm')]. }
  assert (Keep : forall key m, n <= m -> product_changes c M n a v b (State ((a,v)::(b,key)::M) m)).
  { intros key m Time. exists key,(Cell g (enc_work w s p)). split;[now rewrite <- Same|exact Time]. }
  assert (New : forall key X m, n <= m ->
    product_changes c M n a v b (State ((a,v)::(b,key)::update c X M) m))
    by (intros key X m Time;exists key,X;split;[reflexivity|exact Time]).
  numerals. enter. repeat bind. unfold enc_reader, enc_work, enc_terms, enc_factors in *. reader_run.

  all: try (match goal with |- forall _ _, _ <= _ -> only_allocation _ -> _ =>
    intros ? ? ? ?; split; [reflexivity | split;[first [apply Keep|apply New];cbn [next];lia|assumption]] end).
  all: try (match goal with |- product_changes _ _ _ _ _ _ _ /\ _ =>
    split; [first [apply Keep|apply New];cbn [next];lia | first [assumption | reflexivity]] end).
  all: try (match goal with |- _ \/ (product_changes _ _ _ _ _ _ _ /\ (exists e, RVal (VExp _ _ false _) = _ /\ _)) =>
    right; split; [first [apply Keep|apply New];cbn [next];lia |
      eexists;split;[reflexivity|do 2 eexists;split;[|reflexivity];lia]] end).
  all: try (exfalso; rewrite ?length_map, ?length_replace_at, ?length_insert_at in * by lia; first [lia | congruence]).
  all: try (match goal with |- (0 <= Z.of_nat _ <= _)%Z => rewrite ?length_map, ?length_replace_at, ?length_insert_at by (rewrite ?length_insert_at; lia);
         first [lia | match goal with |- context [remove_at ?i ?l] => pose proof (length_remove_at _ i l ltac:(rewrite ?length_map, ?length_replace_at by lia; lia)) end;
           rewrite ?length_map, ?length_replace_at in * by lia; lia] end).
  all: try (left; do 2 eexists; split; [|split; [cbn [next]; lia | split; [reflexivity|]]]).
  (* The polynomial accumulated, case by case. *)
  all: assert (Nk : x = 0%Z \/ k = [] \/ k <> []) by (destruct k; [tauto | right; right; discriminate]).
  5-12: destruct Nk as [?|[->|Nk]]; [contradiction | exfalso; apply D0; reflexivity |].
  5-12: cbn [snd] in Ey; assert (A := accumulate_rows w p k x Nk D Hx); rewrite Aj in A; rewrite ?Z.add_0_l, ?(coefficient_range_exact w x Hx) in Ey.
  - subst x. rewrite accumulate_zero. exact (f_equal (fun N => (a,v)::(b,Cell gen (enc_factors k))::N) Same).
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
  Unshelve. all: first [exact 0 | exact (Cell gen (enc_factors k))].
Qed.

(* The monomials a product runs through, the constant as the one of no factor. *)
Definition enc_pair (m : mono) : value := VObj 1%positive [(2%positive, enc_factors (fst m)); (3%positive, V_wide (snd m))].
Lemma each_rows_zero : forall p, snd p = 0%Z ->
  map (fun r : value * value => VObj 1%positive [(2%positive, let (x, _) := r in x); (3%positive, let (_, y) := r in y)]) (map factor_row (fst p))
  = map enc_pair (each p).
Proof.
  intros [k c] E. cbn [snd] in E. subst c. unfold each. cbn [fst snd Z.eqb]. rewrite app_nil_r, map_map. reflexivity.
Qed.
Lemma each_rows_constant : forall p, snd p <> 0%Z -> fits_wide (snd p) ->
  (map (fun r : value * value => VObj 1%positive [(2%positive, let (x, _) := r in x); (3%positive, let (_, y) := r in y)]) (map factor_row (fst p)) ++
   [VObj 1%positive [(2%positive, VVec (RClass C_Term) []);
     (3%positive, V_wide (((let (_, y) := p in y) + 170141183460469231731687303715884105728) mod 340282366920938463463374607431768211456 - 170141183460469231731687303715884105728))]])%list
  = map enc_pair (each p).
Proof.
  intros [k c] N Wc. cbn [snd] in N, Wc. unfold each. cbn [fst snd]. apply Z.eqb_neq in N. rewrite N, map_app, map_map.
  assert (Wc' : (-170141183460469231731687303715884105728 <= c < 170141183460469231731687303715884105728)%Z) by exact Wc.
  f_equal. cbn [map]. unfold enc_pair, enc_factors. cbn [fst snd map]. do 4 f_equal.
  rewrite Z.mod_small by lia. f_equal. f_equal. lia.
Qed.
Lemma poly_fits_zero : poly_fits w ([], 0%Z).
Proof.
 split; [exact I|]. split; [exact I|]. split; [unfold fits_size; cbn; lia|].
  destruct w as [|w']; cbn [coefficient_range snd]; [lia | split; [lia | apply Z.pow_pos_nonneg; lia]].
Qed.
Definition outer_step (m : Z) (r : poly) (acc : poly) (lm : mono) : poly :=
  fold_left (fun acc2 rm => Normalize.accumulate m acc2 (fmerge (fst lm) (fst rm)) (snd lm * snd rm)) (each r) acc.
Lemma pprod_outer : forall m l r, pprod m l r = fold_left (outer_step m r) (each l) ([], 0%Z).
Proof. reflexivity. Qed.
Lemma pair_rows_copy : forall t l,
  copying (VVec t (map (fun r : value * value => VObj 1%positive
    [(2%positive, let (x, _) := r in x); (3%positive, let (_, y) := r in y)]) (map factor_row l))) = CopyOk.
Proof.
  intros t l. rewrite map_map. apply intact_vector, Forall_forall. intros [k c] _.
  apply copies_object. apply copies_field; [|reflexivity].
  change (copying (enc_factors k) = CopyOk).
  apply intact_vector, Forall_forall. intros. apply intact_term.
Qed.

Lemma merged_fits : forall (a b : list term) degree,
  fits_index degree -> every term_fits a -> every term_fits b ->
  fits_size (List.length a) -> fits_size (List.length b) ->
  ((Z.of_nat (List.length a) + Z.of_nat (List.length b)) mod 18446744073709551616 <= Z.of_nat degree)%Z ->
  factors_fit (fmerge a b).
Proof.
  intros a b degree D Ta Tb La Lb Bound. split.
  - apply every_forall. eapply Permutation_Forall; [apply Permutation_sym, fmerge_perm | ].
    apply Forall_app. split; apply every_forall; assumption.
  - rewrite (Permutation_length (fmerge_perm a b)), length_app.
    unfold fits_size, fits_index in *. rewrite Z.mod_small in Bound by lia. lia.
Qed.

Lemma member_fits : forall p i m, poly_fits w p -> nth_error (each p) i = Some m ->
  factors_fit (fst m) /\ coefficient_range w (snd m).
Proof.
  intros p i m (_ & F & _ & C) H. apply nth_error_In in H. unfold each in H.
  apply in_app_or in H. destruct H as [H|H].
  - apply every_forall in F. rewrite Forall_forall in F. destruct (F _ H) as (_ & Lk & Tk & _ & R).
    split; [split | ]; assumption.
  - destruct (Z.eqb (snd p) 0) in H; [contradiction|]. destruct H as [<-|[]].
    split; [split; [exact I|unfold fits_size; cbn; lia]|exact C].
Qed.
(* The factors of a monomial the product runs through are sorted where those
   of the polynomial are. *)
Lemma member_sorted : forall p i m, NativeKernelSortedFactors.sorted_keys (fst p) -> nth_error (each p) i = Some m ->
  NativeKernelSortedFactors.sorted_factors (fst m).
Proof.
  intros p i m K H. pose proof (NativeKernelSortedFactors.each_sorted_keys p K) as E.
  unfold NativeKernelSortedFactors.sorted_keys in E. rewrite Forall_forall in E. exact (E m (nth_error_In _ _ H)).
Qed.

Definition compare_factor := NativeKernelComparison.compare_spec NativeKernelDescriptions.describe_type_spec.
#[local] Hint Resolve compare_factor : kernel_specs.
(* The lambda turns the optional constant into the final row. Keep its
   two cases local so the nested loops need only one pair of invariants. *)
Ltac prepare_rows p fr atp m M q n B Wd E Same Z rowsName viewName :=
  let Post := fresh "Post" in let Later := fresh "Later" in
  apply wp_chain_later; intros Post Later;
  eapply wp_pure with (P:=row_vector ((Datatypes.S m,Cell 0 (VVec (RClass C_Term) []))::M) q p) (X:=only_allocation);
  [ unfold pure; own_run;
    lazymatch goal with |- wp _ _ _ (State ((?a,_)::?rest) ?n0) =>
      eapply (wp_each_row (fun i st => exists rows g clock,
        Forall2 (row_view ((Datatypes.S m,Cell 0 (VVec (RClass C_Term) []))::M) q)
          (firstn i (fst p)) rows /\ n0 <= clock /\
        st = State ((a,Cell g (VVec row_type rows))::rest) clock) M)
    end;
    [ eapply fetch_member; [exact fr | reflexivity]
    | cbn [memory]; extends_tac
    | exists [],1; eexists; split;[exact (Forall2_nil _)|split;[apply Nat.le_refl|reflexivity]]
    | let j := fresh "j" in let ptr := fresh "ptr" in let Hj := fresh "Hj" in
      let Fetch := fresh "Fetch" in let Root := fresh "Root" in let Seen := fresh "Seen" in
      let key := fresh "key" in let co := fresh "co" in let At := fresh "At" in
      let Cost := fresh "Cost" in let Low := fresh "Low" in
      intros j val ptr st Hj Fetch Root (rows & g0 & clock & Seen & Time & ->);
      rewrite nth_error_map in Hj;
      destruct (nth_error (fst p) j) as [[key co]|] eqn:At; [|discriminate];
      injection Hj as <-; unfold factor_row in Fetch; cbn [fst snd] in Fetch;
      assert (Cost : fits_wide co) by
        (apply (coefficient_range_wide w); [exact Wd|];
         apply every_forall in E; rewrite Forall_forall in E;
         exact (proj2 (proj2 (proj2 (proj2 (E _ (nth_error_In _ _ At)))))));
      numerals; own_run;
      do 3 eexists; split;[|split;[|reflexivity];lia];
      rewrite (NativeCxxMaps.firstn_snoc _ _ _ _ At);
      apply Forall2_app;[exact Seen|]; constructor;[|constructor];
      exists (member ptr s_first);
      assert (Low : root atp < n) by (exact (fetch_root _ _ _ _ fr B));
      change (root ptr = root atp) in Root;
      split;[cbn [member root];lia|]; split;
      [ rewrite fetch_there by (cbn [member root];lia); eapply fetch_member; [exact Fetch|reflexivity]
      | destruct ptr;reflexivity ]
    | let Seen := fresh "Seen" in let Cost := fresh "Cost" in let rows := fresh "rows" in
      intros st (rows & g0 & clock & Seen & Time & ->);
      rewrite length_map,firstn_all in Seen;
      assert (Cost : fits_wide (snd p)) by (apply (coefficient_range_wide w);assumption);
      numerals; own_run; leave;
      [ exists rows;split;[reflexivity|];unfold each;rewrite (ltac:(assumption) : snd p = 0%Z),Z.eqb_refl,app_nil_r;exact Seen
      | eexists; split;[reflexivity|]; unfold each;
        rewrite (proj2 (Z.eqb_neq _ _) (ltac:(assumption) : snd p <> 0%Z)); apply Forall2_app;[exact Seen|];
        constructor;[|constructor];apply constant_view;[lia|exact Cost] ] ]
  | let k := fresh "k" in let r1 := fresh "r" in let Lk := fresh "Lk" in
    intros k r1 Lk (rowsName & -> & viewName);apply Later;clear Later Post;cbv beta iota
  | intros next_cell x Lx X;own_run;split;[eexists;split;[|split;[exact Same|cbn [next];lia]];exact Z|exact X] ].

Ltac product_view_run := repeat (first [viewed_step | progress product_run]).
Ltac product_failure :=
  split; [eexists; split; [|split; [reflexivity | cbn [next];lia]]; eassumption |
    first [assumption | right; eexists; split; [reflexivity | do 2 eexists; split; [|reflexivity]; lia]]].

Lemma product_spec : forall pl q pr pa pb l r z M n,
  below n M -> fetch M pr = Some (enc_reader w s pl q) -> fetch M pl = Some (enc_limits L) ->
  fetch M pa = Some (enc_work w s l) -> fetch M pb = Some (enc_work w s r) ->
  lookup q M = Some (Cell 0 (VInt (KU 64) z)) -> fits_word z -> root pr <> q -> root pl <> q -> root pa <> q -> root pb <> q ->
  poly_fits w l -> poly_fits w r ->
  NativeKernelSortedFactors.sorted_keys (fst l) -> NativeKernelSortedFactors.sorted_keys (fst r) ->
  wp (kernel refuse (here "Reader::product" 0) [RLoc pr; RLoc pa; RLoc pb])
    (fun u x => stepped q M n u /\ expects (RClass C_Work) (enc_work w s) (fun p => poly_fits w p /\ p = pprod (tmod w) l r) x)
    (fun u e => stepped q M n u /\ only_allocation e) (State M n).
Proof.
  intros pl q pr pa pb l r z M n B Fr Fl Fa Fb Lq Z Nr Nl Na Nb Pl Pr Kl Kr.
  assert (Wd : w <= 64) by (destruct (supported_cases w s S) as [[-> _] | ?]; lia).
  assert (Rr : root pr < n) by (exact (fetch_root _ _ _ _ Fr B)).
  assert (Rl : root pl < n) by (exact (fetch_root _ _ _ _ Fl B)).
  assert (Cq : q < n) by (exact (B _ _ Lq)).
  pose proof Pl as (Ol & El & Ll & Cl). pose proof Pr as (Or & Er & Lr & Cr).
  assert (Same : M = update q (Cell 0 (VInt (KU 64) z)) M) by (symmetry; apply update_self; exact Lq).
  numerals. enter. unfold enc_reader, enc_work, enc_terms in *.

  repeat (tryif lazymatch goal with |- wp (chain _ (fun r => into _ _ RAny r)) _ _ _ => idtac end then fail else own_step).
  1: {
    prepare_rows l Fa pa m M q n B Wd El Same Z leftRows LeftView.
    repeat (tryif lazymatch goal with |- wp (chain _ (fun r => into _ _ RAny r)) _ _ _ => idtac end then fail else own_step).
    prepare_rows r Fb pb m M q n B Wd Er Same Z rightRows RightView.
    own_run.
    assert (Older : below m M) by (intros a c At;specialize (B a c At);lia).
    (* Row i starts with the polynomial computed by the first i left rows. *)
    lazymatch goal with |- wp _ _ _ {| memory := ?Mem; next := ?nx |} => lazymatch Mem with (?cR, Cell 0 (VVec ?ty ?vr)) :: (?cL, Cell 0 (VVec _ ?vl)) :: ?none :: (?cw, Cell 0 _) :: ?Rest =>
      eapply (wp_each_place (fun i st => exists z' acc g' n', fits_word z' /\ nx <= n' /\ poly_fits w acc /\
          acc = fold_left (outer_step (tmod w) r) (firstn i (each l)) ([], 0%Z) /\
          st = State ((cR, Cell 0 (VVec ty rightRows)) :: (cL, Cell 0 (VVec ty leftRows)) :: none :: (cw, Cell g' (enc_work w s acc)) :: update q (Cell 0 (VInt (KU 64) z')) Rest) n')
        Mem (at_cell cL) (Cell 0 (VVec ty vl)));
      [ cbn [root at_cell lookup]; rewrite (proj2 (Nat.eqb_neq cL cR)) by lia; rewrite Nat.eqb_refl; reflexivity
      | eapply fetch_cell; cbn [lookup]; rewrite (proj2 (Nat.eqb_neq cL cR)) by lia; rewrite Nat.eqb_refl; reflexivity
      | cbn [memory]; intros ? ? Hx; exact Hx
      | exists z, ([], 0%Z), 0, nx; split; [exact Z|]; split; [lia|]; split; [apply poly_fits_zero|]; split; [reflexivity|];
        rewrite <- Same; reflexivity
      | let i := fresh "i" in let st := fresh "st" in let Hi := fresh "Hi" in
        intros i st Hi (z' & acc & g' & n' & Z' & Ln & Pacc & Eacc & ->);
        rewrite (viewed_length _ _ _ _ LeftView) in Hi; let lm := fresh "lm" in let Ei := fresh "Ei" in
        destruct (nth_error (each l) i) as [lm|] eqn:Ei; [|apply nth_error_None in Ei; lia];
        destruct (viewed_row _ _ _ _ _ Older (ex_intro _ _ Lq) LeftView i lm Ei) as (leftPtr & LeftRow & LeftLow & LeftRead); unfold row_pair in LeftRow;
        unfold element_at; cbn [root at_cell version path generation List.app]; reader_run
      | let st := fresh "st" in intros st (z' & acc & g' & n' & Z' & Ln & Pacc & Eacc & ->); rewrite (viewed_length _ _ _ _ LeftView), firstn_all, <- pprod_outer in Eacc ]
    end end.
    (* Row j adds only the first j products for this left row. *)
    1: lazymatch goal with |- wp _ _ _ {| memory := ?Mem; next := ?nx |} =>
      lazymatch Mem with (?cR, Cell 0 (VVec ?ty ?vr)) :: (?cL, Cell 0 (VVec _ ?vl)) :: ?none :: (?cw, Cell ?g0 (enc_work _ _ ?acc0)) :: update ?qq (Cell 0 (VInt (KU 64) ?z0)) ?Rest =>
      lazymatch goal with Ei : nth_error (each _) _ = Some ?lm |- _ =>
      eapply (wp_each_place (fun j st => exists z2 acc2 g2 n2, fits_word z2 /\ nx <= n2 /\ poly_fits w acc2 /\
          acc2 = fold_left (fun a rm => Normalize.accumulate (tmod w) a (fmerge (fst lm) (fst rm)) (snd lm * snd rm)) (firstn j (each r)) acc0 /\
          st = State ((cR, Cell 0 (VVec ty rightRows)) :: (cL, Cell 0 (VVec ty leftRows)) :: none :: (cw, Cell g2 (enc_work w s acc2)) :: update q (Cell 0 (VInt (KU 64) z2)) Rest) n2)
        Mem (at_cell cR) (Cell 0 (VVec ty rightRows)));
      [ cbn [root at_cell lookup]; rewrite Nat.eqb_refl; reflexivity
      | eapply fetch_cell; cbn [lookup]; rewrite Nat.eqb_refl; reflexivity
      | cbn [memory]; intros ? ? Hx; exact Hx
      | exists z0, acc0, g0, nx; split; [assumption|]; split; [lia|]; split; [assumption|]; split; [reflexivity|reflexivity]
      | let j := fresh "j" in let st := fresh "st" in let Hj := fresh "Hj" in
        intros j st Hj (z2 & acc2 & g2 & n2 & Z2 & Ln2 & Pacc2 & Eacc2 & ->);
        rewrite (viewed_length _ _ _ _ RightView) in Hj; let rm := fresh "rm" in let Ej := fresh "Ej" in
        destruct (nth_error (each r) j) as [rm|] eqn:Ej; [|apply nth_error_None in Ej; lia];
        destruct (viewed_row _ _ _ _ _ Older (ex_intro _ _ Lq) RightView j rm Ej) as (rightPtr & RightRow & RightLow & RightRead); unfold row_pair in RightRow;
        destruct (member_fits _ _ _ Pl Ei) as [[Tl Ll'] Rl'];
        destruct (member_fits _ _ _ Pr Ej) as [[Tr Lr'] Rr'];
        pose proof Lf as (_ & _ & _ & Ldegree & _);
        unfold element_at; cbn [root at_cell version path generation List.app]; product_view_run
      | let st := fresh "st" in intros st (z2 & acc2 & g2 & n2 & Z2 & Ln2 & Pacc2 & Eacc2 & ->); rewrite (viewed_length _ _ _ _ RightView), firstn_all in Eacc2 ]
    end end end.

      all: try solve [product_failure | unfold fits_size, fits_index in *; lia].
    (* ranges::merge requires each range to be sorted by its comparison, and
       the factors of a monomial are. *)
      1: { eapply wp_sorted_terms with (a:=fst lm).
      1: { fetch_viewed. }
      1: { intros x y pa' pb' nx Bx Ix Iy Fx Fy.
           apply every_forall in Tl. rewrite Forall_forall in Tl.
           pose proof (Tl _ Ix) as Tx. specialize (Tl _ Iy). unfold pure. own_run.
           all: try solve [leave; reflexivity | leave; assumption | leave; unfold tlt; destruct (tcmp x y); reflexivity].
      }
      1: below_tac.
      1: exact (member_sorted _ _ _ Kl Ei).
      product_view_run.
      eapply wp_sorted_terms with (a:=fst rm).
      1: { fetch_viewed. }
      1: { intros x y pa' pb' nx Bx Ix Iy Fx Fy.
           apply every_forall in Tr. rewrite Forall_forall in Tr.
           pose proof (Tr _ Ix) as Tx. specialize (Tr _ Iy). unfold pure. own_run.
           all: try solve [leave; reflexivity | leave; assumption | leave; unfold tlt; destruct (tcmp x y); reflexivity].
      }
      1: below_tac.
      1: exact (member_sorted _ _ _ Kr Ej).
      product_view_run.
    (* The comparison passed to ranges::merge uses the source implementation. *)
      eapply wp_merged with (a:=fst lm) (b:=fst rm).
      1: { fetch_viewed. }
      1: { fetch_viewed. }
      1: { intros x y pa' pb' nx Bx Ix Iy Fx Fy.
           apply every_forall in Tr, Tl. rewrite Forall_forall in Tr, Tl.
           specialize (Tr _ Ix). specialize (Tl _ Iy). unfold pure. own_run.
           all: try solve [leave; reflexivity | leave; assumption | leave; unfold tlt; destruct (tcmp x y); reflexivity].
      }
      1: below_tac.
      1-4: try reflexivity; try lia.
      1: rewrite !length_map; lia.
      2: { intros. own_run.  all: try solve [product_failure | unfold fits_size, fits_index in *; lia].
      }
      intros nx Lx. step. apply wp_chain. apply wp_push_terms.
      2: { intros. own_run.
      all: try solve [product_failure | unfold fits_size, fits_index in *; lia].
      }
      intros g3 n3 L3x.
      pose proof (merged_fits _ _ _ Ldegree Tl Tr Ll' Lr' D) as Fm.
      assert (Wcl : fits_wide (snd lm)) by (apply (coefficient_range_wide w);assumption).
      assert (Wcr : fits_wide (snd rm)) by (apply (coefficient_range_wide w);assumption).
      numerals. reader_run.
      all: try solve [product_failure | unfold fits_size, fits_index in *; lia].

      1: { eapply product_parameters; [reflexivity|reflexivity|].
           cbv beta iota delta [NativeCxxOperands.act]. reader_run.
           eapply wp_mono;
             [eapply accumulate_product;
               [below_tac | lia | lia | cbn [memory]; own_fetch | cbn [memory]; own_fetch
               | lookup_tac | eassumption | lia | lia | exact Fm | eassumption]
             | intros [N4 n4] ? [(key4 & g4 & Store & Late & -> & P) |
                 ((key4 & new & Store & Late) & (? & -> & (ke & se & Ke & ->)))]
             | intros [N4 n4] ? ((key4 & new & Store & Late) & Xe)];
             cbn [memory next] in *; subst; settle_updates. all: reader_run.
      all: try solve [product_failure | unfold fits_size, fits_index in *; lia].
      rewrite accumulate_mod in *.
      exists z0. do 3 eexists. split; [exact Z0 | ].
      split; cycle 1; [split; [exact P | split; [rewrite (NativeCxxMaps.firstn_snoc _ _ _ _ Ej), fold_left_app; reflexivity | reflexivity]] | lia].
    }
    }
    all: reader_run.
    - exists z2, acc2, g2, n2. split; [exact Z2|]. split; [lia|]. split; [exact Pacc2|].
      split; [rewrite (NativeCxxMaps.firstn_snoc _ _ _ _ Ei), fold_left_app, <- Eacc; exact Eacc2 | reflexivity].
    - split; [exists z'; split; [exact Z'|split; [reflexivity|cbn [next];lia]] | ].
      left. exists acc. split; [reflexivity|]. split; [exact Pacc|exact Eacc].
  }
  split; [exists z; split; [exact Z|split; [exact Same|cbn [next];lia]] | assumption].
Qed.
End Product.
