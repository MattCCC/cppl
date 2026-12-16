(* The product of two polynomials in kernel/src/arithmetic.cpp, run from its
   source: every pair of monomials, the factors merged in term order. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelPolynomials NativeKernelSizes NativeKernelDescriptions NativeKernelArithmetic
  NativeKernelCells NativeKernelReader.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.


Abbreviation here name nth := ltac:(function_number "kernel/src/arithmetic.cpp" name nth) (only parsing).

(* ------------------------------------------------------------------------ *)
(* Copies of a polynomial being built.                                      *)

Lemma factors_copy : forall k, every term_fits k -> copying (enc_factors k) = CopyOk.
Proof. intros k H. apply trees_copy, H. Qed.
Definition copying_rows := fix rows (rs : list (value * value)) : copy_result :=
  match rs with
  | [] => CopyOk
  | (a, b) :: rs => match copying a with
      | CopyOk => match copying b with CopyOk => rows rs | r => r end | r => r end end.
Lemma rows_copy : forall w o u v l, every (mono_fits w) l -> copying (VMap o u v (map factor_row l)) = CopyOk.
Proof.
  intros w o u v l H. change (copying_rows (map factor_row l) = CopyOk). induction l as [|[k c] l IH]; [reflexivity|].
  destruct H as [(_ & _ & Tk & _) H]. pose proof (factors_copy k Tk) as C. specialize (IH H).
  change (map factor_row ((k, c) :: l)) with ((enc_factors k, V_wide c) :: map factor_row l).
  cbn [copying_rows]. rewrite C. exact IH.
Qed.
Lemma work_copies : forall w s p, every (mono_fits w) (fst p) -> copying (enc_work w s p) = CopyOk.
Proof.
  intros w s p H. apply copies_object. apply copies_field; [apply int_copies|].
  apply copies_field; [eapply rows_copy; exact H | reflexivity].
Qed.
#[export] Hint Resolve factors_copy rows_copy work_copies : copies.

(* ------------------------------------------------------------------------ *)
(* std::ranges::merge of two lists of terms in term order.                   *)

Section Merge.
Variables (refuse : nat -> nat -> bool) (M : heap) (less : place -> place -> exec bool) (p q : place) (t u : rty) (a b : list term).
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
  (forall n', n <= n' -> Q (State M n') (map enc_of_term (fmerge xs ys))) -> (forall n', n <= n' -> E (State M n') AllocationFailure) ->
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
      * intros n'' L'. apply HE. lia.
    + apply wp_chain. change (enc_of_term y :: map enc_of_term ys) with (map enc_of_term (y :: ys)).
      apply IH; [eapply below_later; eauto | exact Ea' | exact Eb | exact Bi | exact Lj | cbn [List.length] in *; lia | |].
      * intros n'' L'. apply wp_ret. specialize (HQ n'' ltac:(lia)). exact HQ.
      * intros n'' L'. apply HE. lia.
  - intros n' e L ->. apply HE, L.
Qed.
End Merge.

Section Product.
Variables (refuse : nat -> nat -> bool) (w : nat) (s : bool) (L : core_limits).
Hypotheses (S : int_ty_ok w s = true) (W : fits_width w) (Lf : limits_fit L).

Ltac settle_updates := repeat first [rewrite update_cons by lia | rewrite update_update | progress (cbn [update]; rewrite ?Nat.eqb_refl)].
Ltac spends :=
  lazymatch goal with |- wp (kernel _ _ [RLoc _; RVal (VInt (KI 32) 1)]) _ _ (State ?N ?m) =>
    eapply wp_mono;
      [eapply (spend_spec _ w s L Lf); [below_tac | cbn [memory]; own_fetch | cbn [memory]; own_fetch | lookup_tac | eassumption | lia | lia]
      | let N2 := fresh "N" in let n2 := fresh "n" in let z3 := fresh "z" in let Z3 := fresh "Z" in let E3 := fresh "E" in let L3 := fresh "L" in
        let ke := fresh "ke" in let se := fresh "se" in let Ke := fresh "Ke" in
        intros [N2 n2] ? [(z3 & Z3 & E3 & L3) [-> | (? & -> & (ke & se & Ke & ->))]]
      | let N2 := fresh "N" in let n2 := fresh "n" in let z3 := fresh "z" in let Z3 := fresh "Z" in let E3 := fresh "E" in let L3 := fresh "L" in
        intros [N2 n2] ? ((z3 & Z3 & E3 & L3) & ?)];
    cbn [memory next] in *; subst; settle_updates end.
Ltac product_run := repeat (first [spends | progress reader_run]).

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
Lemma fetch_front : forall a b x y R R' p, root p = b ->
  fetch ((a, x) :: (b, y) :: R) p = fetch ((a, x) :: (b, y) :: R') p.
Proof. intros a b x y R R' p E. unfold fetch. rewrite E. cbn [lookup]. destruct (Nat.eqb b a); [reflexivity|]. rewrite Nat.eqb_refl. reflexivity. Qed.
Lemma fetch_second : forall a x R R' p, root p = a -> fetch ((a, x) :: R) p = fetch ((a, x) :: R') p.
Proof. intros a x R R' p E. unfold fetch. rewrite E. cbn [lookup]. rewrite Nat.eqb_refl. reflexivity. Qed.

Lemma product_spec : forall pl q pr pa pb l r z M n,
  below n M -> fetch M pr = Some (enc_reader w s pl q) -> fetch M pl = Some (enc_limits L) ->
  fetch M pa = Some (enc_work w s l) -> fetch M pb = Some (enc_work w s r) ->
  lookup q M = Some (Cell 0 (VInt (KU 64) z)) -> fits_word z -> root pr <> q -> root pl <> q -> root pa <> q -> root pb <> q ->
  poly_fits w l -> poly_fits w r ->
  wp (kernel refuse (here "Reader::product" 0) [RLoc pr; RLoc pa; RLoc pb])
    (fun u x => stepped q M n u /\ expects (RClass C_Work) (enc_work w s) (fun p => poly_fits w p /\ p = pprod (tmod w) l r) x)
    (fun u e => stepped q M n u /\ only_allocation e) (State M n).
Proof.
  intros pl q pr pa pb l r z M n B Fr Fl Fa Fb Lq Z Nr Nl Na Nb Pl Pr.
  assert (Wd : w <= 64) by (destruct (supported_cases w s S) as [[-> _] | ?]; lia).
  assert (Rr : root pr < n) by (exact (fetch_root _ _ _ _ Fr B)).
  assert (Rl : root pl < n) by (exact (fetch_root _ _ _ _ Fl B)).
  assert (Cq : q < n) by (exact (B _ _ Lq)).
  pose proof Pl as (Ol & El & Ll & Cl). pose proof Pr as (Or & Er & Lr & Cr).
  assert (Same : M = update q (Cell 0 (VInt (KU 64) z)) M) by (symmetry; apply update_self; exact Lq).
  numerals. enter. unfold enc_reader, enc_work, enc_terms in *. reader_run.
  all: try (split; [eexists; split; [|split; [first [exact Same | reflexivity] | cbn [next]; lia]]; unfold fits_word; numerals; lia | first [assumption | reflexivity]]).
  all: try (let H := fresh in match goal with |- (_ <= snd ?p <= _)%Z => assert (H : fits_wide (snd p)) by (apply (coefficient_range_wide w); assumption);
    assert (H' : (-170141183460469231731687303715884105728 <= snd p < 170141183460469231731687303715884105728)%Z) by exact H; lia end).
  all: try lazymatch goal with |- wp _ _ _ {| memory := ?Mem; next := ?nx |} => lazymatch Mem with (?cR, Cell 0 (VVec ?ty ?vr)) :: (?cL, Cell 0 (VVec _ ?vl)) :: (?cw, Cell 0 _) :: ?Rest =>
    let El' := fresh "El" in let Er' := fresh "Er" in
    assert (El' : vl = map enc_pair (each l)) by (first [apply each_rows_zero | apply each_rows_constant]; first [assumption | apply (coefficient_range_wide w); [lia | assumption]]);
    assert (Er' : vr = map enc_pair (each r)) by (first [apply each_rows_zero | apply each_rows_constant]; first [assumption | apply (coefficient_range_wide w); [lia | assumption]]);
    eapply (wp_each_place (fun i st => exists z' acc g' n', fits_word z' /\ nx <= n' /\ poly_fits w acc /\
        acc = fold_left (outer_step (tmod w) r) (firstn i (each l)) ([], 0%Z) /\
        st = State ((cR, Cell 0 (VVec ty (map enc_pair (each r)))) :: (cL, Cell 0 (VVec ty (map enc_pair (each l)))) :: (cw, Cell g' (enc_work w s acc)) :: update q (Cell 0 (VInt (KU 64) z')) Rest) n')
      Mem (at_cell cL) (Cell 0 (VVec ty vl)));
    [ cbn [root at_cell lookup]; rewrite (proj2 (Nat.eqb_neq cL cR)) by lia; rewrite Nat.eqb_refl; reflexivity
    | eapply fetch_cell; cbn [lookup]; rewrite (proj2 (Nat.eqb_neq cL cR)) by lia; rewrite Nat.eqb_refl; reflexivity
    | cbn [memory]; intros ? ? Hx; exact Hx
    | exists z, ([], 0%Z), 0, nx; split; [exact Z|]; split; [lia|]; split; [apply poly_fits_zero|]; split; [reflexivity|];
      rewrite <- Same, <- El', <- Er'; reflexivity
    | let i := fresh "i" in let st := fresh "st" in let Hi := fresh "Hi" in
      intros i st Hi (z' & acc & g' & n' & Z' & Ln & Pacc & Eacc & ->);
      rewrite El', length_map in Hi; let lm := fresh "lm" in let Ei := fresh "Ei" in
      destruct (nth_error (each l) i) as [lm|] eqn:Ei; [|apply nth_error_None in Ei; lia];
      unfold element_at; cbn [root at_cell version path generation List.app]; reader_run
    | let st := fresh "st" in intros st (z' & acc & g' & n' & Z' & Ln & Pacc & Eacc & ->); rewrite El', length_map, firstn_all, <- pprod_outer in Eacc ]
  end end.
  all: try lazymatch goal with |- wp _ _ _ {| memory := ?Mem; next := ?nx |} =>
    lazymatch Mem with (?cR, Cell 0 (VVec ?ty (map enc_pair (each _)))) :: (?cL, Cell 0 (VVec _ (map enc_pair (each _)))) :: (?cw, Cell ?g0 (enc_work _ _ ?acc0)) :: update ?qq (Cell 0 (VInt (KU 64) ?z0)) ?Rest =>
    lazymatch goal with Ei : nth_error (each _) _ = Some ?lm |- _ =>
    eapply (wp_each_place (fun j st => exists z2 acc2 g2 n2, fits_word z2 /\ nx <= n2 /\ poly_fits w acc2 /\
        acc2 = fold_left (fun a rm => Normalize.accumulate (tmod w) a (fmerge (fst lm) (fst rm)) (snd lm * snd rm)) (firstn j (each r)) acc0 /\
        st = State ((cR, Cell 0 (VVec ty (map enc_pair (each r)))) :: (cL, Cell 0 (VVec ty (map enc_pair (each l)))) :: (cw, Cell g2 (enc_work w s acc2)) :: update q (Cell 0 (VInt (KU 64) z2)) Rest) n2)
      Mem (at_cell cR) (Cell 0 (VVec ty (map enc_pair (each r)))));
    [ cbn [root at_cell lookup]; rewrite Nat.eqb_refl; reflexivity
    | eapply fetch_cell; cbn [lookup]; rewrite Nat.eqb_refl; reflexivity
    | cbn [memory]; intros ? ? Hx; exact Hx
    | exists z0, acc0, g0, nx; split; [assumption|]; split; [lia|]; split; [assumption|]; split; [reflexivity|reflexivity]
    | let j := fresh "j" in let st := fresh "st" in let Hj := fresh "Hj" in
      intros j st Hj (z2 & acc2 & g2 & n2 & Z2 & Ln2 & Pacc2 & Eacc2 & ->);
      rewrite length_map in Hj; let rm := fresh "rm" in let Ej := fresh "Ej" in
      destruct (nth_error (each r) j) as [rm|] eqn:Ej; [|apply nth_error_None in Ej; lia];
      unfold element_at; cbn [root at_cell version path generation List.app]; product_run
    | let st := fresh "st" in intros st (z2 & acc2 & g2 & n2 & Z2 & Ln2 & Pacc2 & Eacc2 & ->); rewrite length_map, firstn_all in Eacc2 ]
  end end end.
  all: report.
Abort.
End Product.
