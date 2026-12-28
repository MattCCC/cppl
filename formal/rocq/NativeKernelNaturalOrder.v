From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker CheckedSubstitution NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelSizes NativeKernelTypes
  NativeKernelBoxes NativeTermIdentity NativeKernelInterface NativeKernelSubstitution.
From CppL Require Import NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeCxxOperandPair
  NativeKernelRowOrder NativeKernelHelperSelection NativeKernelWalkOrder.
From CppL Require Import NativeKernelPropositions NativeKernelRangePredicate.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

(* Each recursive call re-enters the captured guard with a smaller
   bound. Both the recursive dispatch and all argument groups are
   abstracted in this one body. *)
Abbreviation guard_id := (goal_function "strip_natural_guard" 0) (only parsing).
Definition guard_body (E : platform) :
    grouping -> (list rv -> exec rv) -> (list rv -> exec rv) -> rv -> rv -> exec rv :=
  ltac:(let src := constr:(fun a b => kernel_body E (kernel E) guard_id [a; b]) in
        let t := eval residual in src in
        let recurse := constr:(kernel E guard_id) in
        let guard := constr:(kernel E natural_id) in
        let grouped := eval pattern (@among rv), recurse, guard in t in
        lazymatch grouped with ?f _ _ _ => exact f end).

Lemma captured_natural_guard : forall E a b,
  guard_body E (@among rv) (kernel E guard_id) (kernel E natural_id) a b =
    kernel_body E (kernel E) guard_id [a; b].
Proof. reflexivity. Qed.

Definition guard_frame E pick child args :=
  match args with
  | [a; b] => guard_body E (table_group pick) child (natural_target E pick) a b
  | _ => undefined
  end.

Fixpoint strip_order (E : platform) (pick : selection) (height : nat) : list rv -> exec rv :=
  match height with
  | O => fun _ => diverge
  | S h => guard_frame E pick (strip_order E pick h)
  end.

#[local] Opaque natural_target.
Ltac enter_strip :=
  lazymatch goal with
  | |- pure (strip_order ?E ?pick (S ?h) ?args) ?M ?n ?P ?X =>
    let body := eval lazy beta iota zeta delta [guard_frame guard_body table_group] in
      (guard_frame E pick (strip_order E pick h) args) in
    lazymatch body with context [natural_target E pick _] => idtac end;
    lazymatch body with context [selected pick _ _] => change (pure body M n P X) end
  end.

Ltac guard_steps :=
  repeat (repeat first [
    lazymatch goal with
    | |- wp (strip_order _ _ _ _) _ _ _ =>
      eapply wp_pure; [solve [eauto with kernel_specs] | result_tac; shapes | cbv beta; intros]
    end | lazymatch goal with |- wp (_ (spent _)) _ _ _ => progress cbn [spent] end
    | walk_step_once]; try (split_if; try (exfalso; congruence))).

Theorem selected_natural_guard : forall refuse pick j a b Q i M n,
  below n M -> gives M a (enc_of_prop Q) -> gives M b (V_index i) -> prop_fits Q -> fits_index i -> prop_size Q < j ->
  pure (strip_order refuse pick j [a; b]) M n
    (fun r => exists o, r = RVal (enc_optional_prop o) /\
       match o with Some B => prop_fits B /\ strip_nat_guard i Q = Some B | None => True end) only_allocation.
Proof.
  intros refuse pick j.
  induction j as [|j IH]; intros a b Q i M n B A1 A2 HQ I Z; [lia|].
  enter_strip. known_bounds. repeat bind. destruct Q as [T x y | T Q | T Q | P Q | P Q | P Q |]; known_bounds.
  all: try solve [guard_steps; leave; exists None; split; [reflexivity | exact Logic.I]].
  - (* Another binder: the index of the guarded variable is one more. *)
    guard_steps; try solve [leave; exists None; split; [reflexivity | exact Logic.I]].
    all: numerals; change (2 ^ 32 - 1)%Z with 4294967295%Z in *.
    all: eapply wp_pure; [eapply (IH _ _ Q (S i)); [below_tac | gives_tac | cbn [gives]; do 2 f_equal; numerals; lia | assumption | numerals; lia | size_tac] | |].
    all: try solve [intros ? ? ? ?; guard_steps].
    all: intros m r Lm ([Rest|] & -> & Found); [destruct Found as [FR SR] | ]; unfold enc_optional_prop in *; cbn [option_map]; guard_steps;
        try (evaluate_units; guard_steps); leave; first [ exists (Some (PAll T Rest)); split; [cbn [enc_optional_prop option_map]; rewrite enc_prop_all; reflexivity |
                         split; [fits_tac | cbn [strip_nat_guard]; rewrite SR; reflexivity]]
                     | exists None; split; [reflexivity | exact Logic.I] ].
  - guard_steps; (eapply wp_pure; [eapply (ordered_natural_fact _ _ _ (Var i)); [below_tac | built | fits_tac] | intros ? ? ? [-> ?]; guard_steps | intros; guard_steps]).
    all: try (fold (strip_order refuse pick j); guard_steps).
    all: try solve [leave; assumption].
    all: change (natural_fact (Var i)) with (nat_guard_at i) in *;
    lazymatch goal with
      | D : ?b = true <-> ?P = _, E : ?b = true |- returns _ _ _ _ _ =>
          leave; exists (Some Q); split; [reflexivity | split; [assumption|]]; cbn [strip_nat_guard];
          rewrite (proj1 D E), prop_eqb_reflexive; reflexivity
      | D : ?b = true <-> ?P = _, E : ?b = false, Y : ex _ |- _ =>
          assert (N : prop_eqb P (nat_guard_at i) = false) by
            (destruct (prop_eqb P (nat_guard_at i)) eqn:G; [apply prop_eqb_eq, (proj2 D) in G; congruence | reflexivity]);
          destruct Y as ([Rest|] & -> & Found); [destruct Found as [FR SR]|]; unfold enc_optional_prop in *; cbn [option_map]; guard_steps;
          try (evaluate_units; guard_steps); leave; first [ exists (Some (PImp P Rest)); split; [cbn [option_map]; rewrite enc_prop_imp; reflexivity |
                           split; [fits_tac | cbn [strip_nat_guard]; rewrite N, SR; reflexivity]]
                       | exists None; split; [reflexivity | exact Logic.I] ]
      end.
Qed.
