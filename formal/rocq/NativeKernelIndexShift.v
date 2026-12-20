From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax CheckedSubstitution NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelSizes NativeKernelBoxes NativeKernelInterface NativeKernelReturnCallOrder NativeKernelIndexParameterOrder NativeKernelIndexOrderExact NativeKernelIndexOrderClock NativeKernelDepth NativeKernelIndexOrderAgreement NativeKernelIndexClient NativeKernelSubstitution.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.


(* Only direct calls in the selected body use this dispatch. Descendant
   calls keep their existing kernel denotation and depth discipline. *)
Definition ordered_substitution order refuse i a b c :=
  kernel_body refuse (with_index_order order refuse) i [a;b;c].

Ltac order_enter order refuse i a b c :=
  let f := constr:(fun add x y z => kernel_body refuse (route_add add refuse) i [x;y;z]) in
  let r := eval residual in f in
  let e := eval cbv beta in (r (ordered_add order refuse) a b c) in
  change (ordered_substitution order refuse i a b c) with e.

#[local] Hint Resolve index_client index_next_binder : kernel_specs.

Ltac order_step :=
  lazymatch goal with
  | |- wp (ordered_add _ _ _ _) _ _ _ =>
      eapply wp_pure; [solve [eauto with kernel_specs] | result_tac; shapes | cbv beta; intros]
  | _ => step
  end.

Ltac order_run := repeat (repeat order_step; try (split_if; try (exfalso; congruence))).

Theorem ordered_term_shift : forall order refuse a b b' t n c M m,
  below m M -> gives M a (enc_of_term t) -> gives M b (V_index n) -> gives M b' (V_index c) ->
  term_fits t -> fits_index n -> fits_index c ->
  pure (ordered_substitution order refuse (substitution_function "shift" 0) a b b') M m
    (computes (checked_shift index_bound n c t) enc_of_term term_fits)
    (overflows (checked_shift index_bound n c t)).
Proof.
  intros order refuse a b b' t n c M m B A1 A2 A3 T N C.
  order_enter order refuse (substitution_function "shift" 0) a b b'. known_bounds. repeat bind. destruct t as [i | w s v | d ts | o w s ts | D i u | D u x | Fl b0 | o U ts].
  all: known_bounds; order_run.
  all: try solve [overflowed].
  all: try (assert (n = 0) as -> by lia; solve [leave; eexists; split; [apply checked_shift_none | split; [reflexivity | assumption]]]).
  all: try solve [leave_tree].
  (* A variable. *)
  1-4: rewrite checked_shift_var by lia; destruct (Nat.ltb_spec i c); try (exfalso; lia).
  1-2: leave; eexists; split; [reflexivity | split; [reflexivity | assumption]].
  1-2: known_bounds; rewrite Z.mod_small by lia; leave; eexists; split; [rewrite O; reflexivity | split; [reflexivity | assumption]].
  1: rewrite checked_shift_var by lia; destruct (Nat.ltb_spec i c); [exfalso; lia | overflowed].
  all: traverse_arguments (checked_shift index_bound n c).
  all: collected_arguments.
Qed.
