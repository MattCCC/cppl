From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker CheckedSubstitution NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelSizes NativeKernelTypes
  NativeKernelBoxes NativeTermIdentity NativeKernelInterface NativeKernelSubstitution.
From CppL Require Import NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeCxxOperandPair
  NativeKernelRowOrder NativeKernelHelperSelection NativeKernelWalkOrder.
From CppL Require Import NativeKernelPropositions NativeKernelCondition NativeKernelPredicateOrder.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

(* The same predicate helper serves both polarities of conditional
   elimination, induction on bounded integers and the natural guard. *)
Definition predicate_target E (order : option selection) :=
  match order with
  | None => kernel E (proposition_function "predicate" 0)
  | Some pick => helper_call predicate_body pick E
  end.

Lemma target_predicate : forall refuse order a b c pos M n,
  below n M -> gives M a (enc_of_term c) -> gives M b (VBool pos) -> term_fits c ->
  pure (predicate_target refuse order [a; b]) M n (states (pred c pos)) only_allocation.
Proof. intros refuse [pick|]; [apply selected_predicate | apply predicate_spec]. Qed.

Abbreviation natural_id := (goal_function "natural_guard" 0) (only parsing).
Definition natural_body (E : platform) : (list rv -> exec rv) -> rv -> exec rv :=
  ltac:(let src := constr:(fun a => kernel_body E (kernel E) natural_id [a]) in
        let t := eval residual in src in
        let predicate := constr:(kernel E (proposition_function "predicate" 0)) in
        let lifted := eval pattern predicate in t in
        lazymatch lifted with ?body _ => exact body end).

Lemma captured_natural : forall E a,
  natural_body E (predicate_target E None) a =
    kernel_body E (kernel E) natural_id [a].
Proof. reflexivity. Qed.

Definition natural_target E pick (args : list rv) :=
  match args with
  | [a] => natural_body E (predicate_target E (Some pick)) a
  | _ => undefined
  end.

#[local] Opaque predicate_target.

Ltac selected_stating c :=
  eapply wp_pure;
  [eapply (target_predicate _ _ _ _ c true); [below_tac | built | reflexivity | fits_tac] | |];
  [let P := fresh in intros ? ? ? [-> P]; run_once | intros; run_once].

Lemma ordered_natural_fact : forall E pick a t M n,
  below n M -> gives M a (enc_of_term t) -> term_fits t ->
  pure (natural_target E pick [a]) M n (states (natural_fact t)) only_allocation.
Proof.
  intros E pick a t M n B A T.
  unfold natural_target, natural_body. cbv beta iota.
  lazymatch goal with |- context [predicate_target E (Some pick)] => idtac end.
  repeat bind. run.
  all: selected_stating (Prim OLe 0 true [Lit 0 true 0; t]).
  all: leave; first [assumption | split; [reflexivity | assumption]].
Qed.

Example natural_arity : forall E pick a b, natural_target E pick [a;b] = undefined.
Proof. reflexivity. Qed.
