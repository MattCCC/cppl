From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax CheckedSubstitution NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelSizes NativeKernelBoxes NativeKernelInterface
  NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeCxxOperandPair
  NativeKernelRowOrder NativeKernelHelperSelection NativeKernelSubstitution NativeKernelWalkOrder
  NativeKernelTermShiftOrder NativeKernelPropShiftOrder NativeKernelTermInstOrder NativeKernelPropInstOrder NativeKernelWalkInputs NativeKernelWalkEntry
  Semantics Typing Checker NativeKernelTypes NativeTermIdentity NativeKernelPropositions NativeKernelWalkLiterals NativeKernelCondition NativeKernelRangePredicate.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

(* Capture the three constructors used as recursive checker arguments.
   Enter their shifts and instantiations with the same traversal order.
   The braced lists in the induction step retain their specified order. *)
Definition premise_computation := grouping -> (positive -> list rv -> exec rv) -> rv -> rv -> exec rv.

Ltac extract_premise E i :=
  let src := constr:(fun a b => kernel_body E (kernel E) i [a;b]) in
  let body := eval residual in src in
  let sh := constr:(kernel E (substitution_function "shift" 1)) in
  let inst := constr:(kernel E (substitution_function "instantiate" 1)) in
  let predicate := constr:(kernel E (proposition_function "predicate" 0)) in
  let guard := constr:(kernel E natural_id) in
  let grouped := eval pattern (@among rv), sh, inst, predicate, guard in body in
  lazymatch grouped with
  | ?f _ _ _ _ _ =>
      exact (fun group call => f group (call (substitution_function "shift" 1))
        (call (substitution_function "instantiate" 1))
        (call (proposition_function "predicate" 0)) (call natural_id))
  end.

Definition induction_base_body (E : platform) : premise_computation :=
  ltac:(extract_premise E (goal_function "induction_base" 0)).
Lemma induction_base_source : forall E a b,
  induction_base_body E (@among rv) (kernel E) a b =
    kernel_body E (kernel E) (goal_function "induction_base" 0) [a;b].
Proof. reflexivity. Qed.

Definition induction_step_body (E : platform) : premise_computation :=
  ltac:(extract_premise E (goal_function "induction_step" 0)).
Lemma induction_step_source : forall E a b,
  induction_step_body E (@among rv) (kernel E) a b =
    kernel_body E (kernel E) (goal_function "induction_step" 0) [a;b].
Proof. reflexivity. Qed.

Definition existential_premise_body (E : platform) : premise_computation :=
  ltac:(extract_premise E (goal_function "existential_premise" 0)).
Lemma existential_premise_source : forall E a b,
  existential_premise_body E (@among rv) (kernel E) a b =
    kernel_body E (kernel E) (goal_function "existential_premise" 0) [a;b].
Proof. reflexivity. Qed.

Definition premise_entry E pick i :=
  if Pos.eqb i natural_id then natural_target E pick else
  if Pos.eqb i (proposition_function "predicate" 0) then predicate_target E (Some pick) else
  walk_entry E pick i.

Definition construct_premise (body : platform -> premise_computation) E pick args :=
  match args with
  | [a;b] => body E (table_group pick) (premise_entry E pick) a b
  | _ => undefined
  end.

Example short_premise : forall body E pick a, construct_premise body E pick [a] = undefined.
Proof. reflexivity. Qed.

Ltac enter_premise :=
  lazymatch goal with
  | |- pure (construct_premise ?body ?E ?pick ?args) ?M ?n ?P ?X =>
      let comp := eval lazy beta iota zeta delta [construct_premise body table_group premise_entry Pos.eqb]
        in (construct_premise body E pick args) in
      lazymatch comp with context [walk_entry E pick _ _] => change (pure comp M n P X) end
  end.

#[local] Opaque walk_entry natural_target predicate_target.
Ltac premise_step :=
  lazymatch goal with
  | |- wp (walk_entry _ _ _ [_;_;_]) _ _ _ =>
      eapply wp_pure;
      [solve [eauto using literal_shift_zero, literal_shift_one with kernel_specs]
      |result_tac; shapes |cbv beta; intros]
  | |- wp (walk_entry _ _ _ _) _ _ _ => fail
  | _ => first [copy_once | walk_step_once]
  end.

#[local] Ltac run_once ::=
  repeat (repeat premise_step; try (split_if; try (exfalso; congruence))).

Ltac selected_instantiating u :=
  eapply wp_pure;
  [eapply (input_instantiate_proposition_default _ _ _ _ _ u);
    [below_tac | gives_tac | first [built | placed] | assumption | fits_tac] | |];
  [let O := fresh in let R := fresh in intros ? ? ? (? & O & -> & R); run_once | intros; run_once].

Lemma ordered_induction_base : forall refuse pick a b w s B M n,
  below n M -> gives M a (enc_int w (sign_number s)) -> gives M b (enc_of_prop B) -> fits_width w -> prop_fits B ->
  pure (construct_premise induction_base_body refuse pick [a; b]) M n (states (pinst (Lit w s 0) 0 B)) substitution_fails.
Proof.
  intros refuse pick a b w s B M n B0 A1 A2 W HB. enter_premise. repeat bind. run_once.
  all: try solve [leave; left; first [reflexivity | assumption]].
  all: selected_instantiating (Lit w s 0).
  all: try solve [leave; left; first [reflexivity | assumption] | substitution_failed].
  all: substituted; leave; split; [reflexivity | assumption].
Qed.

(* The prefix orders produce the same five live objects and ordered
   addresses. Infer one common suffix goal from their actual continuations
   and prove it once, including every order of the nested implications. *)
Lemma ordered_induction_step : forall refuse pick a b w s B M n,
  below n M -> gives M a (enc_int w (sign_number s)) -> gives M b (enc_of_prop B) -> fits_width w -> prop_fits B ->
  int_ok w = true /\ s = false \/ w = 0 /\ s = true ->
  pure (construct_premise induction_step_body refuse pick [a; b]) M n
    (states (if s then nat_ind_step B else ind_step w B)) substitution_fails.
Proof.
  intros refuse pick a b w s B M n B0 A1 A2 W HB [[K ->] | [-> ->]]; enter_premise; repeat bind; cbn [sign_number] in *.
  - destruct (greatest_unsigned_spec refuse w W K) as (h & Eh & Bh & Max).
    assert (U : unbounded w 1 = false) by apply andb_false_r.
    evar (tail : Prop). assert (Together : forall _ : unit, tail) by shelve.
    run_once.
    all: try failed.
    all: selected_stating (Prim OLt w false [Var 0; Lit w false h]).
    all: try failed.
    all: cbn [filter fst]; run_once; try failed.
    all: selected_instantiating (Prim AddWrap w false [Var 0; Lit w false 1]); try failed.
    all: subst h; substituted.
    all: match goal with
    | |- wp _ _ _ (State ((?last,_) :: (?rhs,_) :: (?lhs,_) :: (?x,_) :: (?y,_) :: ?base) _) =>
      assert (Along : y < x /\ x < lhs /\ lhs < rhs /\ rhs < last) by lia;
      clear - Together B2 F0 W HB K Bh H H2 HK HK0 HK1 L1 Along;
      revert K0 HK K1 HK0 y x lhs rhs last L1 Along K2 HK1 H H2;
      exact (Together tt)
    end.
    Unshelve.
    intros _ K0 HK K1 HK0 y x lhs rhs last Ly (Lx & Ll & Lr & Llast) K2 HK1 Guard Body.
    all: repeat (evaluate_units; run_once); try failed.
    all: leave; split; [unfold ind_step; rewrite enc_prop_all, !enc_prop_imp; reflexivity | unfold ind_step; fits_tac].
  - assert (U : unbounded 0 0 = true) by reflexivity.
    evar (tail : Prop). assert (Together : forall _ : unit, tail) by shelve.
    run_once; try failed.
    all: try (eapply wp_pure; [eapply (ordered_natural_fact _ _ _ (Var 0)); [below_tac | first [built | placed] | fits_tac] | intros ? ? ? [-> ?]; run_once | intros; run_once]; try failed).
    all: cbn [filter fst]; run_once; try failed.
    all: try (selected_instantiating (Prim AddWrap 0 true [Var 0; Lit 0 true 1]); try failed).
    all: substituted.
    all: match goal with
    | |- wp _ _ _ (State ((?last,_) :: (?rhs,_) :: (?lhs,_) :: (?x,_) :: (?y,_) :: ?base) _) =>
      assert (Along : y < x /\ x < lhs /\ lhs < rhs /\ rhs < last) by lia;
      clear - Together B2 F0 W HB H0 H2 HK HK0 HK1 L1 Along;
      revert K HK K0 HK0 y x lhs rhs last L1 Along K1 HK1 H0 H2;
      exact (Together tt)
    end.
    Unshelve.
    intros _ K HK K0 HK0 y x lhs rhs last Ly (Lx & Ll & Lr & Llast) K1 HK1 Guard Body.
    all: repeat (evaluate_units; run_once); try failed.
    all: leave; split; [unfold nat_ind_step; rewrite enc_prop_all, !enc_prop_imp; reflexivity | unfold nat_ind_step; fits_tac].
Qed.

Lemma ordered_existential_premise : forall refuse pick a b T B P M n,
  below n M -> gives M a (VObj C_Exists [(F_binder, enc_ty T); (F_body, box (enc_of_prop B))]) -> gives M b (enc_of_prop P) ->
  ty_fits T -> prop_fits B -> prop_fits P ->
  pure (construct_premise existential_premise_body refuse pick [a; b]) M n
    (states (PAll T (PImp B (pshift 1 0 P)))) substitution_fails.
Proof.
  intros refuse pick a b T B P M n B0 A1 A2 HT HB HP. enter_premise. repeat bind. run_once.
  all: try failed.
  all: cbn [filter fst]; run_once; try failed.
  all: repeat (evaluate_units; run_once); try failed.
  all: substituted; leave; split; [rewrite enc_prop_all, enc_prop_imp; reflexivity | fits_tac].
Qed.
