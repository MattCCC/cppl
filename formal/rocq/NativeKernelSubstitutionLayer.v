From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax CheckedSubstitution NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelSizes NativeKernelBoxes NativeKernelInterface NativeKernelReturnCallOrder NativeKernelIndexParameterOrder NativeKernelIndexOrderExact NativeKernelIndexOrderClock NativeKernelDepth NativeKernelIndexOrderAgreement NativeKernelIndexClient NativeKernelSubstitution NativeKernelIndexShift NativeKernelSubstitutionCalls.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.


#[local] Hint Resolve index_client index_next_binder : kernel_specs.

Ltac next_enter order refuse g i a b c :=
  let f := constr:(fun add s1 s2 i1 i2 x y z => kernel_body refuse
    (dispatch_substitution refuse add (Calls s1 s2 i1 i2)) i [x;y;z]) in
  let r := eval residual in f in
  let e := eval cbv beta in (r (ordered_add order refuse) (ts g) (ps g) (ti g) (pi g) a b c) in
  change (layer_entry order refuse g i a b c) with e.

Ltac next_spec :=
  try match goal with H : fits_index ?i |- context [(Z.of_nat ?i mod 4294967296)%Z] =>
    rewrite (Z.mod_small (Z.of_nat i) 4294967296 ltac:(split; [lia|exact H])) end;
  try change (VInt (KU 32) 0) with (V_index 0);
  eapply wp_pure; [solve [eauto with kernel_specs] | result_tac; shapes | cbv beta; intros].

Ltac next_step :=
  lazymatch goal with
  | |- wp (ts _ _ _ _) _ _ _ => next_spec
  | |- wp (ps _ _ _ _) _ _ _ => next_spec
  | |- wp (ti _ _ _ _) _ _ _ => next_spec
  | |- wp (pi _ _ _ _) _ _ _ => next_spec
  | _ => order_step
  end.

Ltac next_run := repeat (repeat next_step; try (split_if; try (exfalso; congruence))).

Ltac next_arguments :=
  lazymatch goal with
  | |- forall (j : nat), _ =>
      let V := fresh "V" in
      intros ? ? ? ? ? ? V ? ? ? ? ? ? ? ?; next_run; [ | overflowed ..];
      lazymatch goal with HV : forall y g n, _ |- _ => eapply HV; [eassumption | assumption | lia] end
  | |- forall (ys : list _), _ =>
      let Cs := fresh "Cs" in let Ly := fresh "Ly" in
      intros ? ? ? Cs ? Ly ?; rewrite ?Ly in *; next_run; try (evaluate_units; next_run); first [ solve [overflowed] |
      open_arguments Cs; known_bounds; leave; eexists; split;
        [autorewrite with substitutions; rewrite ?Cs; known_parts; reflexivity | split; [tree_tac | fits_tac]] ]
  end.

Theorem raise_term_shift : forall order refuse g, ts_correct (ts g) ->
  ts_correct (ts (advance_calls order refuse g)).
Proof.
  intros order refuse g Prev a b b' t n c M m B A1 A2 A3 T N C.
  unfold ts_correct in Prev. change (ts (advance_calls order refuse g)) with
    (layer_entry order refuse g (substitution_function "shift" 0)).
  next_enter order refuse g (substitution_function "shift" 0) a b b'. known_bounds. repeat bind. destruct t as [i | w s v | d ts | o w s ts | D i u | D u x | Fl b0 | o U ts].
  all: known_bounds; next_run.
  all: try solve [overflowed].
  all: try (assert (n = 0) as -> by lia; solve [leave; eexists; split; [apply checked_shift_none | split; [reflexivity | assumption]]]).
  all: try solve [leave_tree].
  (* A variable. *)
  1-4: rewrite checked_shift_var by lia; destruct (Nat.ltb_spec i c); try (exfalso; lia).
  1-2: leave; eexists; split; [reflexivity | split; [reflexivity | assumption]].
  1-2: known_bounds; rewrite Z.mod_small by lia; leave; eexists; split; [rewrite O; reflexivity | split; [reflexivity | assumption]].
  1: rewrite checked_shift_var by lia; destruct (Nat.ltb_spec i c); [exfalso; lia | overflowed].
  all: traverse_arguments (checked_shift index_bound n c).
  all: next_arguments.
Qed.
