(* Negation, literal extraction and less-than in kernel/src/arithmetic.cpp. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelPolynomials.
From CppL Require Import NativeCxxDepth NativeCxxProgramDepth NativeKernelSizes.
From CppL Require NativeCxxSingleAction NativeCxxOrderBridge NativeCxxOperands NativeCxxUnits NativeCxxUnitRules NativeKernelFactSteps.
From CppL Require NativeComparatorLaws NativeTermIdentity NativeTermOrder.
From CppL Require Export NativeKernelComparison.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
#[local] Unset Lia Cache.
Local Open Scope nat_scope.

#[local] Hint Resolve inlined_term_literal inlined_term_primitive inlined_is_arithmetic inlined_arity : inlined_functions.

(* One non-constant argument, including conversion and any move, can run
   on either side of the constant operands without changing its state. *)
Lemma wp_one_action : forall A c us (k : list rv -> exec A) Q X s,
  NativeCxxSingleAction.one_action us ->
  wp (NativeCxxOperands.in_turn false us k) Q X s ->
  wp (NativeCxxOperands.in_any_order c us k) Q X s.
Proof.
  intros * One Run. destruct (NativeCxxOrderBridge.chosen_arranged A c us) as (order & run & Plan & Same).
  eapply NativeCxxUnitRules.wp_same; [|exact Run].
  intros d. rewrite Same. symmetry. now apply (NativeCxxSingleAction.single_action_order _ _ _ _ Plan One).
Qed.

Ltac single_units :=
  apply wp_unit_codes; let code := fresh "code" in intros code;
  apply wp_one_action;
  [ solve [repeat first [left; split; [eexists; reflexivity|] | right; repeat constructor]]
  | cbn [NativeCxxOperands.in_turn NativeCxxOperands.act] ].

(* The canonical forms of the comparisons, negation and selection. *)
Lemma negate_spec : forall refuse x M n,
  below n M -> term_fits x ->
  pure (kernel refuse (here "negate" 0) [RVal (enc_of_term x)]) M n (yields (enc_of_term (Normalize.negate x))) only_allocation.
Proof.
  intros refuse x M n B X. enter. repeat bind.
  destruct x as [i | w s v | d cs | o w s ts | D i u | D u y | Fm b | o Ty fs]; try destruct ts as [|t1 [|t2 ts]];
    rewrite ?enc_term_prim; cbn [map]; known_bounds; shapes; numerals; run'.
  all: try (single_units; run').
  all: leave; unfold yields; cbn [Normalize.negate];
    first [ reflexivity | solve [booleans]
          | destruct o; cbn [op_number] in *; try lia; cbn [Normalize.negate]; repeat (rewrite enc_term_prim; cbn [map]); reflexivity ].
Qed.
#[local] Hint Resolve negate_spec : kernel_specs.

Lemma sign_number_injective : forall s s', sign_number s = sign_number s' -> s = s'.
Proof. intros [|] [|] H; cbn in H; congruence. Qed.
Lemma same_int_decided : forall b w s w' s', (b = true <-> w' = w /\ sign_number s' = sign_number s) -> same_int w s w' s' = b.
Proof.
  intros b w s w' s' D. unfold same_int. destruct b.
  - destruct (proj1 D eq_refl) as [-> Sg]. apply sign_number_injective in Sg. subst. rewrite Nat.eqb_refl. destruct s; reflexivity.
  - destruct (Nat.eqb_spec w' w) as [E|E]; [|reflexivity].
    destruct (Bool.eqb_spec s' s) as [F|F]; [|reflexivity].
    assert (false = true) by (apply D; subst; split; reflexivity). discriminate.
Qed.
Lemma term_eqb_decided : forall b x y, (b = true <-> x = y) -> term_eqb x y = b.
Proof.
  intros b x y D. destruct b; [apply NativeTermIdentity.term_eqb_exact, D; reflexivity|].
  destruct (term_eqb x y) eqn:E; [|reflexivity]. apply NativeTermIdentity.term_eqb_exact, D in E. discriminate.
Qed.
Lemma twrap_machine : forall w s z, (1 <= w)%nat -> twrap w s z = wrap w s z.
Proof. intros [|w] s z H; [lia | reflexivity]. Qed.

Lemma literal_value_spec : forall refuse a b t w s M n,
  below n M -> gives M a (enc_of_term t) -> gives M b (V_int w s) -> term_fits t -> int_ty_ok w s = true -> fits_width w ->
  pure (kernel refuse (here "literal_value" 0) [a; b]) M n
    (yields (VOpt (RInt (KI 128)) (option_map wide (lit_value w s t)))) only_allocation.
Proof.
  intros refuse a b t w s M n B A1 A2 T S W. enter. repeat bind.
  destruct t; known_bounds; shapes; numerals; run'.
  all: leave; unfold yields; cbn [lit_value option_map]; try reflexivity;
    match goal with H : (_ = true <-> _ = _ /\ sign_number _ = sign_number _) |- _ => rewrite (same_int_decided _ _ _ _ _ H) end;
    subst; reflexivity.
Qed.
#[local] Hint Resolve literal_value_spec : kernel_specs.


(* A term that is not a literal, seen only as far as the test for a literal
   looks at it. *)
Definition literal_term (t : term) : bool := match t with Lit _ _ _ => true | _ => false end.
Lemma term_node : forall t, literal_term t = false ->
  exists i u, enc_of_term t = VObj C_Term [(F_node, VAlt i u)] /\ has_type (RClass C_Literal) u = false.
Proof. intros [] L; try discriminate L; do 2 eexists; split; reflexivity. Qed.
Ltac term_view x X :=
  let L := fresh "L" in let E := fresh "E" in let H := fresh "H" in
  destruct (literal_term x) eqn:L; [destruct x; try discriminate L; clear L | destruct (term_node x L) as (? & ? & E & H)].

Lemma int_bounds : forall w s, (1 <= w <= 64)%nat ->
  (-9223372036854775808 <= min_int w s <= 0 /\ 0 <= max_int w s <= 18446744073709551615)%Z.
Proof.
  intros w s Wr. unfold min_int, max_int.
  pose proof (Z.pow_le_mono_r 2 (Z.of_nat w) 64 ltac:(lia) ltac:(lia)).
  pose proof (Z.pow_le_mono_r 2 (Z.of_nat w - 1) 63 ltac:(lia) ltac:(lia)).
  pose proof (Z.pow_pos_nonneg 2 (Z.of_nat w - 1) ltac:(lia) ltac:(lia)).
  numerals. destruct s; lia.
Qed.

(* The native literal test distinguishes just two cases. Keep non-literal
   terms abstract even when both operands have failed this test. *)
Definition literal_bits (t : term) : option Z :=
  match t with Lit _ _ z => Some z | _ => None end.
Lemma no_literal_bits : forall t, literal_term t = false -> literal_bits t = None.
Proof. intros [] H; first [ reflexivity | discriminate H ]. Qed.
Lemma less_by_literals : forall w s x y,
  Normalize.less w s x y =
  match literal_bits x, literal_bits y with
  | Some a, Some b => Lit 1 false (b2z (twrap w s a <? twrap w s b)%Z)
  | _, _ =>
      if term_eqb x y then Lit 1 false 0
      else if match literal_bits y with
              | Some b => Normalize.machine w && (wrap w s b =? min_int w s)%Z
              | None => false end then Lit 1 false 0
      else if match literal_bits x with
              | Some a => Normalize.machine w && (wrap w s a =? max_int w s)%Z
              | None => false end then Lit 1 false 0
      else Prim OLt w s [x; y]
  end.
Proof. intros w s [] []; reflexivity. Qed.

Ltac close_less :=
  leave; unfold yields;
  repeat match goal with E : enc_of_term _ = VObj _ _ |- _ => try rewrite <- E in *; clear E end;
  rewrite less_by_literals;
  repeat match goal with L : literal_term ?x = false |- context [literal_bits ?x] => rewrite (no_literal_bits x L) end;
  cbn [literal_bits]; unfold Normalize.machine;
  repeat match goal with H : (?b = true <-> ?x = ?y) |- context [term_eqb ?x ?y] => rewrite (term_eqb_decided b x y H); clear H end;
  subst; rewrite ?twrap_machine in * by lia;
  repeat match goal with H : Nat.eqb ?w 0 = false |- context [Nat.eqb ?w 0] => rewrite H end;
  cbn [negb andb Nat.eqb]; booleans; repeat (rewrite enc_term_prim; cbn [map]); reflexivity.

Lemma less_spec : forall refuse a w s x y M n,
  below n M -> gives M a (V_int w s) -> int_ty_ok w s = true -> fits_width w -> term_fits x -> term_fits y ->
  pure (kernel refuse (here "less" 0) [a; RVal (enc_of_term x); RVal (enc_of_term y)]) M n
    (yields (enc_of_term (Normalize.less w s x y))) only_allocation.
Proof.
  intros refuse a w s x y M n B A S W X Y. pose proof (tree_compares x y X Y) as TC.
  destruct (supported_cases w s S) as [[-> ->] | Wr];
    [| assert (Nat.eqb w 0 = false) by (apply Nat.eqb_neq; lia); assert (int_ok w = true) by (apply machine_ok; lia);
       pose proof (int_bounds w s Wr)];
    term_view x X; term_view y Y.
  all: repeat match goal with E : enc_of_term ?t = VObj _ _ |- context [enc_of_term ?t] => rewrite E in * end.
  all: known_bounds; shapes; numerals; enter; repeat bind.
  all: run'.
  all: try (single_units; run').
  all: try solve [close_less].
  all: eapply NativeKernelFactSteps.wp_argument_result;
    [ evaluate_units; run'; first [cbn [memory next]; split; [reflexivity | split; [reflexivity | lia]] | leave; first [assumption | reflexivity]]
    | let j := fresh "j" in let L := fresh "L" in intros j L; cbv beta iota; run'; close_less ].
Qed.
#[export] Hint Resolve negate_spec literal_value_spec less_spec : kernel_specs.
