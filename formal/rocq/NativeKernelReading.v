(* Reader::read in kernel/src/arithmetic.cpp, run from its source: the
   polynomial of a term, by the size of the term. *)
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

Ltac settle_updates := repeat first [rewrite update_cons by lia | rewrite update_update | progress (cbn [update]; rewrite ?Nat.eqb_refl)].
Ltac spends Lf :=
  lazymatch goal with |- wp (kernel _ _ [RLoc _; RVal (VInt (KI 32) 1)]) _ _ (State ?N ?m) =>
    eapply wp_mono;
      [eapply (spend_spec _ _ _ _ Lf); [below_tac | cbn [memory]; own_fetch | cbn [memory]; own_fetch | lookup_tac | eassumption | lia | lia]
      | let N2 := fresh "N" in let n2 := fresh "n" in let z3 := fresh "z" in let Z3 := fresh "Z" in let E3 := fresh "E" in let L3 := fresh "L" in
        let ke := fresh "ke" in let se := fresh "se" in let Ke := fresh "Ke" in
        intros [N2 n2] ? [(z3 & Z3 & E3 & L3) [-> | (? & -> & (ke & se & Ke & ->))]]
      | let N2 := fresh "N" in let n2 := fresh "n" in let z3 := fresh "z" in let Z3 := fresh "Z" in let E3 := fresh "E" in let L3 := fresh "L" in
        intros [N2 n2] ? ((z3 & Z3 & E3 & L3) & ?)];
    cbn [memory next] in *; subst; settle_updates end.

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
  lazymatch goal with |- wp (kernel _ _ [RLoc (member _ _); RLoc (member _ _)]) _ _ _ =>
    eapply wp_pure; [eapply coefficient_of_spec; [below_tac | cbn [gives memory]; own_fetch | cbn [gives memory]; own_fetch | assumption | assumption | assumption]
      | let n2 := fresh "n" in let r2 := fresh "r" in let L2 := fresh "L" in let Y := fresh "Y" in intros n2 r2 L2 Y; cbv beta
      | let n2 := fresh "n" in let e2 := fresh "e" in let L2 := fresh "L" in let Y := fresh "Y" in intros n2 e2 L2 Y]
  end.

Ltac moves :=
  unfold extend, at_cell; cbn [is_dynamic root version path List.app];
  repeat (apply assign_there; [cbn [root]; lia | ]); first [apply assign_here_at | apply assign_here]; reflexivity.
Lemma scale_one : forall w, w <= 64 -> coefficient_range w 1.
Proof. intros [|w] H; cbn [coefficient_range]; [lia | split; [lia|]]. apply Z.pow_gt_1; lia. Qed.
Lemma scale_minus_one : forall w, w <= 64 -> coefficient_range w (tmod w - 1).
Proof.
  intros [|w] H; [cbn; lia|]. rewrite tmod_machine by lia. cbn [coefficient_range].
  pose proof (Z.pow_pos_nonneg 2 (Z.of_nat (Datatypes.S w)) ltac:(lia) ltac:(lia)). lia.
Qed.

Section Reading.
Variables (refuse : nat -> nat -> bool) (w : nat) (s : bool) (L : core_limits).
Hypotheses (S : int_ty_ok w s = true) (W : fits_width w) (Lf : limits_fit L).

Hypothesis product_ok : forall pl q pr pa pb l r z M n,
  below n M -> fetch M pr = Some (enc_reader w s pl q) -> fetch M pl = Some (enc_limits L) ->
  fetch M pa = Some (enc_work w s l) -> fetch M pb = Some (enc_work w s r) ->
  lookup q M = Some (Cell 0 (VInt (KU 64) z)) -> fits_word z -> root pr <> q -> root pl <> q -> root pa <> q -> root pb <> q ->
  poly_fits w l -> poly_fits w r ->
  wp (kernel refuse (here "Reader::product" 0) [RLoc pr; RLoc pa; RLoc pb])
    (fun u x => stepped q M n u /\ expects (RClass C_Work) (enc_work w s) (fun p => poly_fits w p /\ p = pprod (tmod w) l r) x)
    (fun u e => stepped q M n u /\ only_allocation e) (State M n).

Ltac sums :=
  lazymatch goal with |- wp (kernel _ _ [RLoc _; RMove ?p; RLoc ?pa; RVal (V_wide ?sc)]) _ _ (State ?N ?m) =>
    eapply wp_mono;
      [eapply (sum_spec _ w s L S W Lf);
        [below_tac | cbn [memory]; own_fetch | moves | below_tac | own_fetch | own_fetch | own_fetch | eassumption | eassumption
        | first [apply scale_one; lia | apply scale_minus_one; lia]]
      | let N2 := fresh "N" in let n2 := fresh "n" in let E2 := fresh "E" in let L2 := fresh "L" in
        let p1 := fresh "p" in let P1 := fresh "P" in let E1 := fresh "E" in let ke := fresh "ke" in let se := fresh "se" in let Ke := fresh "Ke" in
        intros [N2 n2] ? (E2 & L2 & [(p1 & -> & P1 & E1) | (? & -> & (ke & se & Ke & ->))])
      | let N2 := fresh "N" in let n2 := fresh "n" in let E2 := fresh "E" in let L2 := fresh "L" in
        intros [N2 n2] ? (E2 & L2 & ?)];
    cbn [memory next] in *; subst end.
Ltac products :=
  lazymatch goal with |- wp (kernel _ _ [RLoc _; RLoc ?pa; RLoc ?pb]) _ _ (State ?N ?m) =>
    eapply wp_mono;
      [eapply product_ok; [below_tac | cbn [memory]; own_fetch | cbn [memory]; own_fetch | cbn [memory]; own_fetch | cbn [memory]; own_fetch
                          | lookup_tac | eassumption | lia | lia | cbn [root extend at_cell] in *; lia | cbn [root extend at_cell] in *; lia | eassumption | eassumption]
      | let N2 := fresh "N" in let n2 := fresh "n" in let z3 := fresh "z" in let Z3 := fresh "Z" in let E3 := fresh "E" in let L3 := fresh "L" in
        let p1 := fresh "p" in let P1 := fresh "P" in let E1 := fresh "E" in let ke := fresh "ke" in let se := fresh "se" in let Ke := fresh "Ke" in
        intros [N2 n2] ? ((z3 & Z3 & E3 & L3) & [(p1 & -> & P1 & E1) | (? & -> & (ke & se & Ke & ->))])
      | let N2 := fresh "N" in let n2 := fresh "n" in let z3 := fresh "z" in let Z3 := fresh "Z" in let E3 := fresh "E" in let L3 := fresh "L" in
        intros [N2 n2] ? ((z3 & Z3 & E3 & L3) & ?)];
    cbn [memory next] in *; subst; settle_updates end.
Ltac minus_one :=
  lazymatch goal with |- wp (kernel _ _ [RLoc (member _ _)]) _ _ _ =>
    eapply wp_pure; [eapply minus_one_spec; [below_tac | cbn [gives memory]; own_fetch | assumption | assumption]
      | let n2 := fresh "n" in let r2 := fresh "r" in let L2 := fresh "L" in let Y := fresh "Y" in intros n2 r2 L2 Y; cbv beta; unfold yields in Y; subst r2
      | let n2 := fresh "n" in let e2 := fresh "e" in let L2 := fresh "L" in let Y := fresh "Y" in intros n2 e2 L2 Y] end.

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
  all: cbn [term_fits every] in Tt; repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: numerals; enter; unfold enc_reader in *; repeat (first [spends Lf | parts | same_type | reads IH | progress reader_run | solve [exfalso; cbn [List.length map] in *; rewrite ?length_map in *; lia]]).
  all: repeat (first [reads IH | coefficient | sums | products | minus_one | spends Lf | parts | same_type | progress reader_run | solve [exfalso; cbn [List.length map] in *; rewrite ?length_map in *; lia]]).
  all: try (unfold fits_index in Ld; lia).
  all: try reflexivity; try assumption.
  all: try (split; [eexists; split; [|split; [first [exact Same | reflexivity] | cbn [next]; lia]]; unfold fits_word; numerals; lia |]).
  all: try (right; eexists; split; [reflexivity | do 2 eexists; split; [|reflexivity]; lia]).
  all: report.
Abort.
End Reading.
