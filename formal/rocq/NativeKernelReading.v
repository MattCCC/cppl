(* Reader::read in kernel/src/arithmetic.cpp, run from its source: the
   polynomial of a term, by the size of the term. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelPolynomials NativeKernelSizes NativeKernelDescriptions NativeKernelArithmetic
  NativeKernelCells NativeKernelReader NativeKernelWork NativeKernelProduct.
From CppL Require NativeKernelSortedFactors.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

Abbreviation here name nth := ltac:(function_number "kernel/src/arithmetic.cpp" name nth) (only parsing).

Ltac parts :=
  lazymatch goal with |- wp (part ?p ?st) _ _ ?s0 =>
    eapply (wp_part (memory s0)); [cbn [memory]; own_fetch | cbn [memory]; intros ? ? Hx; exact Hx | reflexivity |
      let q := fresh "q" in let Fq := fresh "Fq" in let Rq := fresh "Rq" in intros q Fq Rq; cbn [memory] in Fq; cbn [root member extend at_cell] in Rq;
      repeat rewrite fetch_there in Fq by (cbn [root at_cell] in *; lia);
      try match goal with Lk : lookup ?c0 ?N = Some _ |- _ => rewrite (fetch_past_update c0 _ _ _ N Lk) in Fq by (first [assumption | cbn [root at_cell] in *; lia]) end] end.
#[local] Hint Resolve inlined_term_primitive inlined_term_literal inlined_is_arithmetic inlined_arity inlined_fail inlined_overflow : inlined_functions.

Ltac same_type :=
  match goal with D : ?b = true <-> ?w' = ?w /\ sign_number ?s' = sign_number ?s, E : ?b = true |- _ =>
    let Hw := fresh "Hw" in let Hs := fresh "Hs" in
    destruct (proj1 D E) as [Hw Hs]; apply sign_number_injective in Hs; subst w' s'; clear D end.
Ltac reads IH :=
  lazymatch goal with |- wp (kernel _ _ [RLoc _; RLoc ?pc; RVal (VInt (KU 32) ?dd)]) _ _ (State ?N ?m) =>
    replace dd with (Z.of_nat (Z.to_nat dd)) by (rewrite Z2Nat.id; [reflexivity | apply Z.mod_pos_bound; lia]);
    eapply wp_mono;
      [eapply IH; cycle 1; [below_tac | cbn [memory]; own_fetch | cbn [memory]; own_fetch | cbn [memory]; own_fetch | assumption | lookup_tac
                  | eassumption | lia | lia | lia | match goal with |- (Z.of_nat (Z.to_nat (?x mod ?m)) < _)%Z => pose proof (Z.mod_pos_bound x m ltac:(lia)); rewrite Z2Nat.id by lia; lia end
                  | cbn [term_size fold_right] in *; lia]
      | let N2 := fresh "N" in let n2 := fresh "n" in let z3 := fresh "z" in let Z3 := fresh "Z" in let E3 := fresh "E" in let L3 := fresh "L" in
        let p1 := fresh "p" in let P1 := fresh "P" in let E1 := fresh "E" in let ke := fresh "ke" in let se := fresh "se" in let Ke := fresh "Ke" in
        intros [N2 n2] ? ((z3 & Z3 & E3 & L3) & [(p1 & -> & P1 & E1) | (? & -> & (ke & se & Ke & ->))])
      | let N2 := fresh "N" in let n2 := fresh "n" in let z3 := fresh "z" in let Z3 := fresh "Z" in let E3 := fresh "E" in let L3 := fresh "L" in
        intros [N2 n2] ? ((z3 & Z3 & E3 & L3) & ?)];
    cbn [memory next] in *; subst; settle_updates end.

Ltac coefficient :=
  lazymatch goal with |- wp (kernel _ _ [RLoc (member _ _); ?amount]) _ _ _ =>
    eapply wp_pure; [eapply coefficient_of_spec; [below_tac | cbn [gives memory]; own_fetch | cbn [gives memory]; first [reflexivity | own_fetch] | assumption | assumption | assumption]
      | let n2 := fresh "n" in let r2 := fresh "r" in let L2 := fresh "L" in let Y := fresh "Y" in intros n2 r2 L2 Y; cbv beta
      | let n2 := fresh "n" in let e2 := fresh "e" in let L2 := fresh "L" in let Y := fresh "Y" in intros n2 e2 L2 Y]
  end.

Ltac moves :=
  try unfold extend, at_cell; cbn [is_dynamic root version path List.app];
  repeat (apply assign_there; [cbn [root]; lia | ]); first [apply assign_here_at | apply assign_here]; reflexivity.
Lemma scale_one : forall w, w <= 64 -> coefficient_range w 1.
Proof. intros [|w] H; cbn [coefficient_range]; [lia | split; [lia|]]. apply Z.pow_gt_1; lia. Qed.
Lemma scale_minus_one : forall w, w <= 64 -> coefficient_range w (tmod w - 1).
Proof.
  intros [|w] H; [cbn; lia|]. rewrite tmod_machine by lia. cbn [coefficient_range].
  pose proof (Z.pow_pos_nonneg 2 (Z.of_nat (Datatypes.S w)) ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma atom_fits : forall w t, w <= 64 -> term_fits t -> poly_fits w (atom t).
Proof.
  intros w t W Ft. split; [split; [intros m F; contradiction|exact I]|].
  split.
  - split; [|exact I]. unfold mono_fits. cbn [fst snd every List.length].
    split; [discriminate|]. split; [reflexivity|]. split; [tauto|]. split; [discriminate|apply scale_one; exact W].
  - split; [reflexivity|]. destruct w; cbn [coefficient_range atom snd]; [lia | split; [lia | apply Z.pow_pos_nonneg; lia]].
Qed.

Ltac move_work :=
  apply wp_chain; apply wp_chain_ret; apply wp_ret; cbv beta iota;
  apply wp_chain; apply wp_chain; apply wp_chain;
  eapply wp_load; [cbn [memory]; own_fetch | reflexivity | ];
  apply wp_chain; eapply wp_store; [moves | ];
  apply wp_ret; apply wp_initialize_same; [reflexivity | ];
  apply wp_ret; split; reflexivity.

(* In Reader::sum the middle argument merely names the right-hand work.
   Retain both orders of the move and the evaluation of the scale. *)
Lemma sum_orders : forall E A (a b c : NativeCxxOperands.operand)
    (k : list rv -> exec A) Q X M n v,
  NativeCxxOperands.act b = ret v ->
  wp (r <- NativeCxxOperands.act a; t <- NativeCxxOperands.act c; k [r; v; t]) Q X (State M (S n)) ->
  wp (t <- NativeCxxOperands.act c; r <- NativeCxxOperands.act a; k [r; v; t]) Q X (State M (S n)) ->
  wp (fun d s => NativeCxxOperands.in_any_order (turn E (next s)) [a; b; c] k d (State (memory s) (S (next s)))) Q X (State M n).
Proof.
  intros E A a b c k Q X M n v H L R.
  unfold NativeCxxOperands.act in H. evaluate_units; rewrite H; first [exact L | exact R].
Qed.

(* The first unit moves the left-hand work and leaves the clock unchanged.
   The scale preserves the store and may advance the clock or throw. *)
Lemma sum_parameters : forall E A (a b c : NativeCxxOperands.operand)
    (k : list rv -> exec A) Q X M n v M' r t,
  NativeCxxOperands.act b = ret v ->
  (forall j, S n <= j ->
    wp (NativeCxxOperands.act a) (fun u x => u = State M' j /\ x = r) X (State M j)) ->
  (forall N, N = M \/ N = M' ->
    wp (NativeCxxOperands.act c) (fun u x => memory u = N /\ S n <= next u /\ x = t) X (State N (S n))) ->
  (forall j, S n <= j -> wp (k [r; v; t]) Q X (State M' j)) ->
  wp (fun d s => NativeCxxOperands.in_any_order (turn E (next s)) [a; b; c] k d (State (memory s) (S (next s)))) Q X (State M n).
Proof.
  intros E A a b c k Q X M n v M' r t B U W H.
  eapply sum_orders; [exact B| |].
  - apply wp_chain. eapply wp_mono; [apply U; lia | intros u x [-> ->] | auto].
    apply wp_chain. eapply wp_mono; [apply W; auto | intros [N j] x (Eq & L & ->) | auto].
    cbn [memory] in Eq. subst N. apply H. exact L.
  - apply wp_chain. eapply wp_mono; [apply W; auto | intros [N j] x (Eq & L & ->) | auto].
    cbn [memory] in Eq. subst N.
    apply wp_chain. eapply wp_mono; [apply U; exact L | intros u x [-> ->] | auto].
    apply H. exact L.
Qed.

Ltac minus_one :=
  lazymatch goal with |- wp (kernel _ _ [RLoc (member _ _)]) _ _ _ =>
    eapply wp_pure; [eapply minus_one_spec; [below_tac | cbn [gives memory]; own_fetch | assumption | assumption]
      | let n2 := fresh "n" in let r2 := fresh "r" in let L2 := fresh "L" in let Y := fresh "Y" in intros n2 r2 L2 Y; cbv beta; unfold yields in Y; subst r2
      | let n2 := fresh "n" in let e2 := fresh "e" in let L2 := fresh "L" in let Y := fresh "Y" in intros n2 e2 L2 Y] end.

(* Compute the scale both before and after the move. Exceptions escape the
   argument computation before the sum is entered. *)
Ltac sum_units w Wd range_of execute failed :=
  let j := fresh "stage" in let Lj := fresh "Later" in
  let scale_bound := fresh "Bound" in let N := fresh "Before" in
  eapply sum_parameters; [reflexivity | | |]; cbn [NativeCxxOperands.act];
  [ intros j Lj; move_work
  | pose proof (coefficient_range_wide w _ Wd (range_of w Wd)) as scale_bound;
    numerals; intros N [-> | ->]; execute; try minus_one; execute;
    first [solve [failed] | split; [reflexivity | split; [cbn [next]; lia | reflexivity]]]
  | intros j Lj; execute ].

#[local] Hint Resolve readable_work : copies.

Section Reading.
Variables (refuse : platform) (w : nat) (s : bool) (L : core_limits).
Hypotheses (S : int_ty_ok w s = true) (W : fits_width w) (Lf : limits_fit L).

Ltac sums :=
  lazymatch goal with |- wp (kernel _ _ [RLoc _; RVal ?x; RLoc ?pa; RVal (V_wide ?sc)]) _ _ (State ?N ?m) =>
    eapply wp_mono;
      [eapply (sum_argument _ w s L S W Lf);
        [split; reflexivity | below_tac | own_fetch | own_fetch | own_fetch | eassumption | eassumption
        | first [apply scale_one; lia | apply scale_minus_one; lia]]
      | let N2 := fresh "N" in let n2 := fresh "n" in let E2 := fresh "E" in let L2 := fresh "L" in
        let p1 := fresh "p" in let P1 := fresh "P" in let E1 := fresh "E" in let ke := fresh "ke" in let se := fresh "se" in let Ke := fresh "Ke" in
        intros [N2 n2] ? (E2 & L2 & [(p1 & -> & P1 & E1) | (? & -> & (ke & se & Ke & ->))])
      | let N2 := fresh "N" in let n2 := fresh "n" in let E2 := fresh "E" in let L2 := fresh "L" in
        intros [N2 n2] ? (E2 & L2 & ?)];
    cbn [memory next] in *; subst end.
(* The factors of what the reader built are sorted, as the merges of the
   product require. *)
Ltac products :=
  lazymatch goal with |- wp (kernel _ _ [RLoc _; RLoc ?pa; RLoc ?pb]) _ _ (State ?N ?m) =>
    eapply wp_mono;
      [eapply (product_spec refuse w s L S W Lf); [below_tac | cbn [memory]; own_fetch | cbn [memory]; own_fetch | cbn [memory]; own_fetch | cbn [memory]; own_fetch
                          | lookup_tac | eassumption | lia | lia | cbn [root extend at_cell] in *; lia | cbn [root extend at_cell] in *; lia | eassumption | eassumption
                          | apply NativeKernelSortedFactors.read_sorted_keys | apply NativeKernelSortedFactors.read_sorted_keys]
      | let N2 := fresh "N" in let n2 := fresh "n" in let z3 := fresh "z" in let Z3 := fresh "Z" in let E3 := fresh "E" in let L3 := fresh "L" in
        let p1 := fresh "p" in let P1 := fresh "P" in let E1 := fresh "E" in let ke := fresh "ke" in let se := fresh "se" in let Ke := fresh "Ke" in
        intros [N2 n2] ? ((z3 & Z3 & E3 & L3) & [(p1 & -> & P1 & E1) | (? & -> & (ke & se & Ke & ->))])
      | let N2 := fresh "N" in let n2 := fresh "n" in let z3 := fresh "z" in let Z3 := fresh "Z" in let E3 := fresh "E" in let L3 := fresh "L" in
        intros [N2 n2] ? ((z3 & Z3 & E3 & L3) & ?)];
    cbn [memory next] in *; subst; settle_updates end.
Ltac step_count Same :=
  split; [eexists; split; [|split; [first [exact Same | reflexivity] | cbn [next]; lia]];
          unfold fits_word; numerals; lia | ].
Ltac read_failure Same :=
  step_count Same; first [assumption | right; eexists; split; [reflexivity | do 2 eexists; split; [|reflexivity]; lia]].
Ltac out_of_bounds := exfalso; cbn [List.length map] in *; rewrite ?length_map in *; lia.

Ltac opaque_term Wd Original :=
  match goal with |- expects _ _ (fun p => _ /\ p = Normalize.read _ _ ?t) _ =>
    left; exists (atom t); split;
    [ first [reflexivity | unfold enc_work, enc_terms, factor_row, enc_factors, atom; cbn [map fst snd];
             rewrite ?enc_term_prim, ?enc_term_call, ?enc_term_fprim; reflexivity]
    | split; [apply atom_fits; [exact Wd|exact Original] | ] ]
  end.

Ltac read_opaque Same Ld Wd Original :=
  numerals; enter; unfold enc_reader in *;
  repeat (first [spends Lf | parts | same_type | progress own_run | solve [out_of_bounds]]);
  try solve [unfold fits_index in Ld; lia | reflexivity | assumption | read_failure Same];
  step_count Same; opaque_term Wd Original; reflexivity.

(* Preserve the result of the recursive calls as a polynomial while returning
   the expected value. Unfolding it here would expand both recursive reads. *)
Ltac return_operation :=
  repeat (first [lazymatch goal with
    | |- wp (initialize _ _ (RExp _ _) (VExp _ _ _ _)) _ _ _ =>
         apply wp_initialize_same; [reflexivity | cbv beta iota] end | reader_step]);
  split; [eexists; split; [|split; [reflexivity|cbn [next]; lia]]; eassumption | ];
  first [assumption | right; eexists; split; [reflexivity | do 2 eexists; split; [|reflexivity]; lia]
        | left; eexists; split; [reflexivity|]; split; [eassumption|]; cbn [Normalize.read is_arith];
          unfold same_int; rewrite Nat.eqb_refl, Bool.eqb_reflx; reflexivity].

Lemma read_spec : forall t d pl q pr pt z M n,
  below n M -> fetch M pr = Some (enc_reader w s pl q) -> fetch M pl = Some (enc_limits L) ->
  fetch M pt = Some (enc_of_term t) -> term_fits t ->
  lookup q M = Some (Cell 0 (VInt (KU 64) z)) -> fits_word z -> root pr <> q -> root pl <> q -> root pt <> q ->
  (Z.of_nat d < 4294967296)%Z ->
  wp (kernel refuse (here "Reader::read" 0) [RLoc pr; RLoc pt; RVal (VInt (KU 32) (Z.of_nat d))])
    (fun u x => stepped q M n u /\ expects (RClass C_Work) (enc_work w s) (fun p => poly_fits w p /\ p = Normalize.read w s t) x)
    (fun u e => stepped q M n u /\ only_allocation e) (State M n).
Proof.
  intros t. bounded (term_size t) by j. revert t. induction j as [|j IH]; intros t Sz d pl q pr pt z M n B Fr Fl Ft Tt Lq Z Nr Nl Nt Dd; [lia|].
  assert (Rr : root pr < n) by (exact (fetch_root _ _ _ _ Fr B)).
  assert (Rl : root pl < n) by (exact (fetch_root _ _ _ _ Fl B)).
  assert (Rt : root pt < n) by (exact (fetch_root _ _ _ _ Ft B)).
  assert (Cq : q < n) by (exact (B _ _ Lq)).
  assert (Same : M = update q (Cell 0 (VInt (KU 64) z)) M) by (symmetry; apply update_self; exact Lq).
  pose proof Lf as (Ls & Ld & _).
  assert (Wd : w <= 64) by (destruct (supported_cases w s S) as [[-> _] | ?]; lia).
  assert (Ct : copying (enc_of_term t) = CopyOk) by (apply tree_copies, Tt).
  destruct t as [i | w' s' v | d' ts | o w' s' ts | D i u | D u x | Fl' b0 | o U ts];
  rewrite ?enc_term_lit, ?enc_term_prim, ?enc_term_var, ?enc_term_proj, ?enc_term_elem, ?enc_term_call, ?enc_term_fprim, ?enc_term_flit in Ft, Ct.
  4: destruct ts as [|a [|b [|c ts]]].
  all: pose proof Tt as Original.
  all: cbn [term_fits every] in Tt; repeat match goal with H : _ /\ _ |- _ => destruct H end.
  6: { numerals; enter; unfold enc_reader in *.
  reader_run.
  all: try (spends Lf).
  all: reader_run.
  all: try parts.
  all: reader_run.
  all: try same_type.
  all: try parts.
  all: reader_run.

  all: try solve [read_failure Same].
  9: { assert (o = MulWrap) by (destruct o; discriminate || reflexivity). subst o. reads IH. all: reader_run. all: try parts. all: reader_run.
  Optimize Proof. 1: { reads IH. all: reader_run. all: try (unfold extend, at_cell; cbn [is_dynamic root version path List.app]; reader_run).
  1: { products. Optimize Proof. all: return_operation. }

  all: try solve [read_failure Same].
  all: try solve [out_of_bounds].
  }

  all: try solve [read_failure Same].
  all: try solve [out_of_bounds].
  }
  5: { assert (o = SubWrap) by (destruct o; discriminate || reflexivity). subst o. reads IH. all: reader_run. all: try parts. all: reader_run.
  Optimize Proof. 1: { reads IH. all: reader_run. all: try (unfold extend, at_cell; cbn [is_dynamic root version path List.app]; reader_run).
  1: { Optimize Proof.
       sum_units w Wd scale_minus_one ltac:(reader_run) ltac:(read_failure Same).
       sums. Optimize Proof. all: return_operation. }

  all: try solve [read_failure Same].
  all: try solve [out_of_bounds].
  }

  all: try solve [read_failure Same].
  all: try solve [out_of_bounds].
  }
  1: { assert (o = AddWrap) by (destruct o; discriminate || reflexivity). subst o. reads IH. all: reader_run. all: try parts. all: reader_run.
  Optimize Proof. 1: { reads IH. all: reader_run. all: try (unfold extend, at_cell; cbn [is_dynamic root version path List.app]; reader_run).
  1: { Optimize Proof.
       sum_units w Wd scale_one ltac:(reader_run) ltac:(read_failure Same).
       sums. Optimize Proof. all: return_operation. }

  all: try solve [read_failure Same].
  all: try solve [out_of_bounds].
  }

  all: try solve [read_failure Same].
  all: try solve [out_of_bounds].
  }
  Optimize Proof.
  all: try solve [out_of_bounds].
  all: try (step_count Same).
  all: opaque_term Wd Original.
  all: cbn [Normalize.read].
  all: try solve [match goal with H : ?b0 = true <-> ?w1 = ?w0 /\ sign_number ?s1 = sign_number ?s0, D : ?b0 = false |- _ => assert (E : same_int w0 s0 w1 s1 = false) by (unfold same_int; destruct (Nat.eqb_spec w1 w0); [|reflexivity]; destruct (Bool.eqb_spec s1 s0); [exfalso; assert (b0 = true) by (apply H; split; congruence); congruence|reflexivity]); rewrite E, andb_false_r; reflexivity end].
  all: assert (is_arith o = false) as No by (destruct o; first [reflexivity | exfalso; apply D0; reflexivity | exfalso; apply D1; reflexivity | exfalso; apply D2; reflexivity]); rewrite No; reflexivity.
  }
  Optimize Proof.
  2: { numerals; enter; unfold enc_reader in *; repeat (first [spends Lf | parts | same_type | reads IH | progress reader_run | solve [exfalso; cbn [List.length map] in *; rewrite ?length_map in *; lia]]).
  all: repeat (first [reads IH | coefficient | sums | products | minus_one | spends Lf | parts | same_type | progress reader_run | solve [exfalso; cbn [List.length map] in *; rewrite ?length_map in *; lia]]).
  all: try (unfold fits_index in Ld; lia).
  all: try reflexivity; try assumption.
  all: try (step_count Same).
  all: try assumption.
  all: try (right; eexists; split; [reflexivity | do 2 eexists; split; [|reflexivity]; lia]).
  all: try solve [opaque_term Wd Original; reflexivity].
  all: left.

  - lazymatch goal with Y : ?y = (_ mod tmod _)%Z |- _ =>
      exists ([], y); split; [try rewrite centered_small by assumption; reflexivity|];
      split; [split; [exact I|]; split; [exact I|]; split; [reflexivity|assumption]
            |cbn [Normalize.read]; unfold same_int; rewrite Nat.eqb_refl, Bool.eqb_reflx; now rewrite Y] end.
  - exists (atom (Lit w' s' v)). split; [reflexivity|].
    split; [apply atom_fits; [exact Wd|exact Original]|].
    cbn [Normalize.read]. unfold same_int. destruct (Nat.eqb_spec w' w); [|reflexivity].
    destruct (Bool.eqb_spec s' s); [exfalso; assert (b = true) by (apply D0; split; congruence); congruence|reflexivity].
  }
  Optimize Proof.
  (* Check the nonbinary primitives separately to bound proof memory. *)
  1-2: read_opaque Same Ld Wd Original. Optimize Proof.
  1: read_opaque Same Ld Wd Original. Optimize Proof.
  1: read_opaque Same Ld Wd Original. Optimize Proof.
  1: read_opaque Same Ld Wd Original. Optimize Proof.
  all: read_opaque Same Ld Wd Original.
Qed.
End Reading.
