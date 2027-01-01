(* Rendering a polynomial as a term in kernel/src/arithmetic.cpp. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelPolynomials NativeKernelSizes NativeKernelDescriptions NativeKernelArithmetic
  NativeKernelCells NativeKernelReader NativeKernelTreeCopies.
From CppL Require Export NativeKernelPolynomialFinish.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

Abbreviation here name nth := ltac:(function_number "kernel/src/arithmetic.cpp" name nth) (only parsing).

#[local] Hint Resolve inlined_term_primitive inlined_term_literal inlined_is_arithmetic inlined_arity inlined_fail inlined_overflow : inlined_functions.
#[local] Hint Resolve half_spec residue_spec mask_spec render_factors_spec : kernel_specs.

#[local] Hint Resolve intact_term : copies.

Lemma literal_zero_spec : forall refuse a w s M n,
  below n M -> gives M a (V_int w s) -> int_ty_ok w s = true -> fits_width w ->
  pure (kernel refuse (here "literal_of" 0) [a; RVal (VInt (KI 32) 0)]) M n (yields (enc_of_term (litw w s 0))) only_allocation.
Proof.
  intros refuse a w s M n B A1 S W.
  pose proof (tin_range_wide w s 0 S ltac:(unfold fits_wide; lia)) as T.
  numerals. enter. repeat bind. run'.
  all: leave; subst; rewrite wrapped_twrap by exact S; unfold litw; rewrite enc_term_lit; reflexivity.
Qed.
#[export] Hint Resolve literal_zero_spec : kernel_specs.

Ltac each_monomial w s p pp M A B Wd Ep combine initial :=
  lazymatch goal with |- wp _ _ _ {| memory := (?c, Cell ?g0 (VOpt ?t _)) :: ?R; next := ?nx |} =>
    eapply (wp_each_element (fun i st => exists g2 n2, nx <= n2 /\
      st = State ((c, Cell g2 (VOpt t (option_map enc_of_term (fold_left combine (firstn i (fst p)) initial)))) :: R) n2)
      M (member pp 101%positive));
    [ eapply fetch_member; [exact A | reflexivity]
    | cbn [memory]; intros ? ? Hx; cbn [lookup]; rewrite (proj2 (Nat.eqb_neq _ c)) by (pose proof (B _ _ Hx); lia); exact Hx
    | exists g0, nx; split; [lia | reflexivity]
    | let i := fresh "i" in let v := fresh "v" in let q0 := fresh "q" in let st := fresh "st" in
      let Hi := fresh "Hi" in let Fq := fresh "Fq" in let Rq := fresh "Rq" in
      intros i v q0 st Hi Fq Rq (g2 & n2 & Ln2 & ->);
      rewrite nth_error_map in Hi; let km := fresh "km" in let Ei := fresh "Ei" in
      destruct (nth_error (fst p) i) as [km|] eqn:Ei; [|discriminate]; injection Hi as <-;
      let Nk := fresh "Nk" in let Lk := fresh "Lk" in let Tk := fresh "Tk" in let Nc := fresh "Nc" in let Rc := fresh "Rc" in
      pose proof Ep as Ep'; apply every_forall in Ep'; rewrite Forall_forall in Ep';
      destruct (Ep' _ (nth_error_In _ _ Ei)) as (Nk & Lk & Tk & Nc & Rc); clear Ep';
      apply wp_chain; eapply wp_peek; [cbn [memory]; rewrite fetch_there by (rewrite Rq; cbn [root member]; lia); exact Fq|]; cbv beta iota;
      let Wk := fresh "Wk" in let Wk' := fresh "Wk" in
      assert (Wk : fits_wide (snd km)) by (exact (coefficient_range_wide w _ Wd Rc));
      assert (Wk' : (-170141183460469231731687303715884105728 <= snd km < 170141183460469231731687303715884105728)%Z) by exact Wk
    | let st := fresh "st" in intros st (g2 & n2 & Ln2 & ->); rewrite length_map, firstn_all ]
  end.

Ltac negative_result w s c Ok Rc wide :=
  apply wp_chain_later;
  let Kneg := fresh "Kneg" in let HKneg := fresh "HKneg" in intros Kneg HKneg;
  eapply wp_pure with (P:=yields (VBool (negc w c))) (X:=only_allocation);
  [ unfold pure; repeat (first [progress own_run | machine_width | progress (rewrite ?centered_small in * by exact wide)]);
    try solve [leave; assumption];
    try (match goal with |- (0 <= 2 ^ (Z.of_nat ?w0 - 1) <= _)%Z => destruct (half_bounds w0 ltac:(assumption)); lia end);
    leave; unfold yields; rewrite (negc_decided w s _ Ok Rc);
    match goal with D : unbounded ?ww _ = _ |- _ => rewrite D; reflexivity end
  | intros k r Lr Yr; unfold yields in Yr; subst r; apply HKneg; clear HKneg Kneg; cbv beta iota
  | intros k x L X; cbn [popping memory next]; repeat split; first [assumption | reflexivity | lia] ].

(* In Term::primitive the enum is constant and IntType is a plain value.
   The list moves a rendered term. Show that the type reads the same before
   and after that list, and run the continuation only once. *)
Lemma render_arguments : forall E A (a b c : NativeCxxOperands.operand)
    (k : list rv -> exec A) Q X M n x y,
  NativeCxxOperands.act a = ret x ->
  wp (NativeCxxOperands.act b) (fun u r => u = State M (S n) /\ r = y) X (State M (S n)) ->
  wp (NativeCxxOperands.act c)
     (fun u t => wp (NativeCxxOperands.act b) (fun v r => v = u /\ r = y) X u /\
                 wp (k [x; y; t]) Q X u) X (State M (S n)) ->
  wp (fun d s => NativeCxxOperands.in_any_order (NativeCxxPlatform.turn E (next s)) [a; b; c] k d (State (memory s) (S (next s)))) Q X (State M n).
Proof.
  intros E A a b c k Q X M n x y H B C.
  assert (L : wp (r <- NativeCxxOperands.act b; t <- NativeCxxOperands.act c; k [x; r; t]) Q X (State M (S n))).
  { apply wp_chain. eapply wp_mono; [exact B | intros u r [-> ->] | auto].
    apply wp_chain. eapply wp_mono; [exact C | intros u t [_ D]; exact D | auto]. }
  assert (R : wp (t <- NativeCxxOperands.act c; r <- NativeCxxOperands.act b; k [x; r; t]) Q X (State M (S n))).
  { apply wp_chain. eapply wp_mono; [exact C | intros u t [B' D] | auto].
    apply wp_chain. eapply wp_mono; [exact B' | intros v r [-> ->]; exact D | auto]. }
  unfold NativeCxxOperands.act in H. evaluate_units; rewrite H; first [exact L | exact R].
Qed.

Ltac render_type :=
  apply wp_chain_ret; apply wp_chain; apply wp_chain; apply wp_chain;
  eapply wp_load; [cbn [memory]; own_fetch | reflexivity | ];
  apply wp_ret; apply wp_initialize_same; [reflexivity | ]; apply wp_ret; split; reflexivity.
Ltac render_store :=
  first [ vector_store
        | unfold extend,at_cell;cbn [root version path is_dynamic List.app];vector_store ].

Ltac render_operands :=
  lazymatch goal with
  | |- wp (kernel _ 512 [RVal _;RMove _]) _ _ _ =>
      eapply vector_value_move;
        [ cbn [root at_cell extend];lia | own_fetch | render_store
        | vector_finished | vector_failed | vector_failed ]
  | |- wp (kernel _ 512 [RMove _;RVal _]) _ _ _ =>
      eapply vector_move_value;
        [ cbn [root at_cell extend];lia | own_fetch | render_store
        | vector_finished | vector_failed | vector_failed ]
  | |- wp (kernel _ 512 [RMove _;RMove _]) _ _ _ =>
      eapply vector_move_move;
        [ cbn [root at_cell extend];lia | own_fetch | render_store
        | cbn [root at_cell extend];lia | own_fetch | own_fetch | render_store
        | vector_failed | vector_finished | vector_failed | vector_failed ]
  end.

Ltac render_step :=
  first [render_operands | lazymatch goal with
    | |- wp (NativeCxxOperands.read_whole (RMove (extend _ _ PSome))) _ _ _ =>
      apply NativeCxxOrder.wp_read_whole;
      [ cbn [NativeCxxOperands.readable memory]; unfold NativeCxxOperands.whole_at;
        let v := fresh "value" in let F := fresh "Read" in
        lazymatch goal with |- context [fetch ?M ?p] =>
          evar (v : value); assert (F : fetch M p = Some v) by (subst v; own_fetch);
          rewrite F; subst v; clear F
        end; whole_value_tac
      | cbv beta iota ]
    | |- wp (fun d s => NativeCxxOperands.in_any_order _ [_;_] _ d _) _ _ _ =>
      first [single_units | evaluate_units]
    | |- wp (fun d s => NativeCxxOperands.in_any_order _ _ _ d _) _ _ _ =>
      eapply render_arguments; [reflexivity | cbn [NativeCxxOperands.act]; render_type | cbn [NativeCxxOperands.act]]
    | |- wp _ _ _ _ /\ wp _ _ _ _ => split; [render_type | ]
    end
  | own_step ].
Ltac render_run := repeat (repeat render_step; try (split_if; try (exfalso; congruence))).

(* Keep the continuation outside the coefficient test in the scaled lambda.
   Both branches return the same abstract term. *)
Ltac scaled_result w s k c wide :=
  repeat (tryif lazymatch goal with |- wp (chain _ (fun r => into _ _ _ r)) _ _ _ => idtac end then fail else render_step);
  apply wp_chain_later;
  let Ksc := fresh "Ksc" in let HKsc := fresh "HKsc" in intros Ksc HKsc;
  eapply wp_pure with (P:=yields (enc_of_term (scaled w s k c))) (X:=only_allocation);
  [ unfold pure; repeat (first [progress render_run | machine_width | progress (rewrite ?centered_small in * by exact wide)]);

    first [solve [leave; assumption] | leave; unfold yields, scaled; decide_eqb; reflexivity]
  | intros k1 r Lt Yt; unfold yields in Yt; subst r; apply HKsc; clear HKsc Ksc; cbv beta iota
  | intros k1 x L X; cbn [popping memory next]; repeat split; first [assumption | reflexivity | lia] ].

Lemma render_spec : forall refuse pp w s p M n,
  below n M -> fetch M pp = Some (enc_polynomial w s p) -> poly_fits w p -> int_ty_ok w s = true ->
  wp (kernel refuse (here "render" 0) [RLoc pp])
    (fun u r => memory u = M /\ n <= next u /\ r = RVal (enc_of_term (render w s p))) (fun u e => memory u = M /\ n <= next u /\ only_allocation e) (State M n).
Proof.
  intros refuse pp w s p M n B A P Ok. assert (Ra : root pp < n) by (exact (fetch_root _ _ _ _ A B)). pose proof P as (Op & Ep & Lp & Cp).
  assert (Wd : w <= 64) by (destruct (supported_cases w s Ok) as [[-> _] | ?]; lia).
  assert (Fw : fits_width w) by (unfold fits_width; lia).
  numerals. enter. render_run.
  all: try (split; [reflexivity|]); try reflexivity; try assumption; try solve [split; [cbn [next]; lia | assumption]].
  (* First add the positive monomials, in the order stored in the polynomial. *)
  each_monomial w s p pp M A B Wd Ep (addpos w s) (@None term).
  1: {
    repeat (tryif lazymatch goal with |- wp (chain _ (fun r => chain (truth _ _ r) _)) _ _ _ => idtac end then fail else render_step).
    negative_result w s (snd km) Ok Rc Wk'.
    destruct (negc w (snd km)) eqn:Neg.
    1: { render_run. do 2 eexists. split; cycle 1; [rewrite (addpos_next w s _ _ _ Ei); unfold addpos; rewrite Neg; reflexivity | lia]. }
    scaled_result w s (fst km) (snd km) Wk'.
    destruct (fold_left (addpos w s) (firstn i (fst p)) None) as [a|] eqn:Ea; cbn [option_map] in *; render_run.
    all: try solve [assumption | reflexivity | (repeat split; first [assumption|reflexivity|cbn [next]; lia])].

    all: try (do 2 eexists; split; cycle 1; [rewrite (addpos_next w s _ _ _ Ei), Ea; unfold addpos; rewrite Neg; reflexivity | lia]).
  }
  Optimize Proof.
  rename g2 into g', n2 into n', Ln2 into Ln. render_run.
  (* The second loop continues from that exact sum, including the empty case. *)
  each_monomial w s p pp M A B Wd Ep (subneg w s) (fold_left (addpos w s) (fst p) None).
  1: {
    repeat (tryif lazymatch goal with |- wp (chain _ (fun r => chain (truth _ _ r) _)) _ _ _ => idtac end then fail else render_step).
    apply wp_chain_later. intros Ktest HKtest.
    negative_result w s (snd km) Ok Rc Wk'.
    destruct (negc w (snd km)) eqn:Neg.
    2: { render_run. do 2 eexists. split; cycle 1; [rewrite (subneg_next w s _ _ _ _ Ei); unfold subneg; rewrite Neg; reflexivity | lia]. }
    pose proof (negate_range w _ Wd Rc) as Rmag.
    assert (Wmag : (-170141183460469231731687303715884105728 <= (- snd km) mod tmod w < 170141183460469231731687303715884105728)%Z)
      by exact (coefficient_range_wide w _ Wd Rmag).
    scaled_result w s (fst km) ((- snd km) mod tmod w)%Z Wmag.
    destruct (fold_left (subneg w s) (firstn i (fst p)) (fold_left (addpos w s) (fst p) None)) as [a|] eqn:Ea; cbn [option_map] in *; render_run.
    all: try solve [assumption | reflexivity | (repeat split; first [assumption|reflexivity|cbn [next]; lia])].
    all: try (do 2 eexists; split; cycle 1; [rewrite (subneg_next w s _ _ _ _ Ei), Ea; unfold subneg; rewrite Neg; reflexivity | lia]).
  }
  Optimize Proof.

  (* Add or subtract the constant last. *)
  pose proof (coefficient_range_wide w _ Wd Cp) as Wc.
  pose proof (negate_range w _ Wd Cp) as Rmag.
  pose proof (coefficient_range_wide w _ Wd Rmag) as Wmag.
  assert (Wc' : (-170141183460469231731687303715884105728 <= snd p < 170141183460469231731687303715884105728)%Z) by exact Wc.
  destruct (fold_left (subneg w s) (fst p) (fold_left (addpos w s) (fst p) None)) as [a|] eqn:Ea; cbn [option_map] in *;
    repeat (first [progress (repeat (tryif lazymatch goal with
      | |- wp (chain (chain _ (fun r => chain (into _ _ (RInt (KI 128)) r) _)) (fun v => chain (truth _ _ v) _)) _ _ _ => idtac end
      then fail else render_step)) | progress (rewrite ?centered_small in * by exact Wc') | split_if]).
  2: {
  negative_result w s (snd p) Ok Cp Wc'.
  destruct (negc w (snd p)) eqn:Neg.
  all: repeat (first [progress render_run | progress (rewrite ?centered_small by first [exact Wc'|exact Wmag])]).
  all: try solve [assumption | repeat split; first [assumption | reflexivity | cbn [next]; lia]].
  all: split; [reflexivity|]; split; [cbn [next]; lia|]; unfold render; rewrite Ea; decide_eqb; cbv iota; rewrite Neg; reflexivity.
  }
  all: try solve [assumption | repeat split; first [assumption | reflexivity | cbn [next]; lia]].
  all: split; [reflexivity|]; split; [cbn [next]; lia|]; unfold render; rewrite Ea; decide_eqb; reflexivity.
Qed.
