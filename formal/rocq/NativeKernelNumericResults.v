From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require FloatRound FloatEncode FloatOps FloatKernel.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelTerms NativeKernelFactSteps NativeTermOrder NativeKernelFloatValues NativeKernelFloatTermSteps.
From CppL Require Import NativeKernelFloatFold.
From CppL Require Import NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelFloatBasicRows NativeKernelIntFactTerms NativeKernelRowOrder
  NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeKernelHelperSelection NativeCxxOperandPair.
From CppL Require Import NativeKernelLiteralOrder NativeKernelDivisionOrder.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

(* Both executions must finish, including when one of the two allocation
   schedules refuses a request. Equality of values is required on a pair
   of returns. The counters may record different amounts of local work. *)
Definition agrees_on_return (M : heap) n (left right : exec rv) :=
  pure left M n (fun _ => True) only_allocation /\
  pure right M n (fun _ => True) only_allocation /\
  forall t r u s, ends left (State M n) (Returned t r) ->
    ends right (State M n) (Returned u s) ->
    memory t = M /\ memory u = M /\ r = s.

Lemma normal_answer : forall m M n (P : rv -> Prop) t r,
  pure m M n P only_allocation -> ends m (State M n) (Returned t r) ->
  returns M n P t r.
Proof.
  intros m M n P t r [o [[d R] Q]] [k S].
  specialize (R (Nat.max d k) (Nat.le_max_l _ _)).
  rewrite (S _ (Nat.le_max_r _ _)) in R. injection R as <-. exact Q.
Qed.

Lemma unique_answers : forall left right M n (P : rv -> Prop),
  pure left M n P only_allocation -> pure right M n P only_allocation ->
  (forall x y, P x -> P y -> x = y) -> agrees_on_return M n left right.
Proof.
  intros l r M n P L R U. split.
  - eapply wp_mono; [exact L | intros t a (H & K & _); repeat split; assumption | auto].
  - split.
    + eapply wp_mono; [exact R | intros t a (H & K & _); repeat split; assumption | auto].
    + intros t x u y X Y.
      destruct (normal_answer _ _ _ _ _ _ L X) as (A & _ & B).
      destruct (normal_answer _ _ _ _ _ _ R Y) as (C & _ & D).
      repeat split; auto.
Qed.

Theorem fold_orders_agree : forall pick E F' a b c d o T F vs xs M n,
  below n M -> gives M a (VEnum E_FloatOp (Z.of_nat (fop_number o))) -> gives M (RLoc b) (enc_ty T) -> ty_fits T ->
  gives M (RLoc c) (VVec (RInt (KU 64)) vs) -> words vs = Some xs -> gives M d (V_fmt F) -> foldable o T F xs ->
  agrees_on_return M n (kernel E literal_fold [a; RLoc b; RLoc c; d])
    (helper_call literal_fold_body pick F' [a; RLoc b; RLoc c; d]).
Proof.
  intros pick E F' a b c d o T F vs xs M n B A1 A2 Ty A3 Ws A4 H.
  eapply unique_answers; [eapply (fold_spec E a b c d o T F vs xs); eassumption
    | eapply (selected_fold pick F' a b c d o T F vs xs); eassumption |].
  intros r s (u & -> & U) (v & -> & V). unfold decided in *. subst. reflexivity.
Qed.

Theorem divide_orders_agree : forall pick E F' a b x y M n,
  below n M -> gives M a (V_wide x) -> gives M b (V_wide y) -> fits_wide x -> fits_wide y -> y <> 0%Z -> fits_wide (Z.quot x y) ->
  agrees_on_return M n (kernel E (op_at "divide") [a; b])
    (helper_call divide_body pick F' [a; b]).
Proof.
  intros pick E F' a b x y M n B A1 A2 X Y N R.
  eapply unique_answers; [eapply (divide_spec E a b x y); eassumption
    | eapply (selected_divide pick F' a b x y); eassumption |].
  unfold yields. congruence.
Qed.

Theorem remainder_orders_agree : forall pick E F' a b x y M n,
  below n M -> gives M a (V_wide x) -> gives M b (V_wide y) -> fits_wide x -> fits_wide y -> y <> 0%Z ->
  agrees_on_return M n (kernel E (op_at "remainder") [a; b])
    (helper_call remainder_body pick F' [a; b]).
Proof.
  intros pick E F' a b x y M n B A1 A2 X Y N.
  eapply unique_answers; [eapply (remainder_spec E a b x y); eassumption
    | eapply (selected_remainder pick F' a b x y); eassumption |].
  unfold yields. congruence.
Qed.
