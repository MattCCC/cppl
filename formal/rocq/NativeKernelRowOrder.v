(* Select a permutation at each unsequenced operand group of the captured table. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelFactSteps NativeKernelFloatFactTerms NativeKernelFloatMonotonicity
  NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelFloatBasicRows NativeKernelIntFactTerms NativeKernelFactOrder.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.


Definition table_group (pick : selection) E (fixed : bool) (us : list operand) (k : list rv -> exec rv) :=
  if fixed then among E true us k else selected pick us k.

Ltac abstract_rows i :=
  let src := constr:(fun E a b => kernel_body E (kernel E) i [a; b]) in
  let body := eval residual in src in
  let grouped := eval pattern (@among rv) in body in
  lazymatch grouped with
  | ?h _ => exact h
  end.

Definition float_table :
    (platform -> bool -> list operand -> (list rv -> exec rv) -> exec rv) ->
    platform -> rv -> rv -> exec rv :=
  ltac:(abstract_rows (floats "float_row_at" 0)).

Lemma original_float_table : forall E a b,
  float_table (@among rv) E a b =
    kernel_body E (kernel E) (floats "float_row_at" 0) [a; b].
Proof.
  intros E a b.
  let t := eval unfold float_table in (float_table (@among rv) E a b) in
  let t := eval cbv beta in t in exact (@eq_refl _ t).
Qed.

Definition reordered_rows (within : nat -> Prop) : Prop := forall pick refuse a b k F M n,
  within k -> below n M -> gives M a (V_index k) -> gives M b (V_fmt F) -> fits_index k ->
  pure (float_table (table_group pick) refuse a b) M n (fitting_row (float_row k [TFloat F])) only_allocation.

Ltac later_row := let m := fresh "m" in let L := fresh "Le" in intros m L.

(* Establish the result of each operand once for every counter it
   can start at. This supplies both the safety proof and all inputs
   to the continuation, without re-executing nested calls. *)
Lemma row_values : forall M n pick us k Q E vs,
  contracts M n only_allocation us (map (@eq rv) vs) ->
  all_spent us = [] ->
  (forall j, n <= j -> wp (k vs) Q E (State M j)) ->
  (forall j e, n <= j -> only_allocation e -> E (State M j) e) ->
  wp (selected pick us k) Q E (State M n).
Proof.
  intros M n pick us k Q E vs Ready Spent Continue Fail. apply wp_selected.
  refine (proj2 (argument_orders _ plain_platform us k M n only_allocation _ Q E Ready Spent _ Fail)).
  intros j rs Le Values. rewrite <- (argument_values _ _ Values). now apply Continue.
Qed.

Lemma row_value : forall M n u us v vs,
  (forall m, n <= m -> pure (act u) M m (eq v) only_allocation) ->
  contracts M n only_allocation us (map (@eq rv) vs) ->
  contracts M n only_allocation (u :: us) (map (@eq rv) (v :: vs)).
Proof. intros. constructor; assumption. Qed.

Ltac selected_row_step :=
  lazymatch goal with
  | |- wp (selected _ _ _) _ _ _ =>
      eapply row_values;
      [idtac |reflexivity |later_row; cbn [spread]
      |let m := fresh "m" in let ex := fresh "ex" in let Le := fresh "Le" in
       let H := fresh "Hfail" in intros m ex Le H; cbv beta iota]
  | |- contracts _ _ _ (_ :: _) _ => eapply row_value; [later_row; cbn [act]; unfold pure |]
  | |- contracts _ _ _ [] _ => instantiate (1 := @nil rv); constructor
  | |- returns _ _ only_allocation _ _ => solve [leave; assumption]
  | |- returns _ _ (eq _) _ _ => solve [leave; reflexivity]
  | |- _ <= _ /\ _ => split; [lia | first [reflexivity | assumption]]
  | |- memory _ = _ /\ _ /\ _ =>
      split; [reflexivity | split; [cbn [next]; lia | first [reflexivity | assumption]]]
  end.

Ltac selected_facts := repeat (repeat (first [selected_row_step | fact_step]); try (split_if; try excluded)).

Ltac selected_rows :=
  intros pick refuse a b k F M n In B A1 A2 K; cbv beta in In; numerals;
  lazymatch goal with
  | |- pure ?fn M n ?P ?X =>
    let body := eval lazy beta iota zeta delta [float_table table_group] in fn in
    lazymatch body with context [selected pick _ _] => change (pure body M n P X) end
  end;
  inline (type_header "Type::floating" 0); inline_props;
  inline (floats "all1" 0); inline (floats "all2" 0); inline (floats "all3" 0); inline (floats "implies" 0);
  named_consts; unfold pure; selected_facts.
