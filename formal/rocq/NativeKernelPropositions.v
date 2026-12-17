(* The propositions the kernel states itself: `predicate` of
   kernel/src/proposition.cpp and the goals of induction and of existential
   elimination in kernel/src/proof.cpp, run from their source. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker CheckedSubstitution NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelSizes NativeKernelTypes
  NativeKernelBoxes NativeTermIdentity NativeKernelInterface NativeKernelSubstitution.
Import ListNotations.
Unset Lia Cache.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

Abbreviation goal_function name nth := ltac:(function_number "kernel/src/proof.cpp" name nth) (only parsing).
Abbreviation of_term name nth := ltac:(function_number "kernel/include/cppl/kernel/term.hpp" name nth) (only parsing).
Abbreviation of_type name nth := ltac:(function_number "kernel/src/types.cpp" name nth) (only parsing).

Definition substitution_fails (e : exception_kind) : Prop := e = AllocationFailure \/ e = SubstitutionFailure.
Definition states (P : prop) (r : rv) : Prop := r = RVal (enc_of_prop P) /\ prop_fits P.

Definition predicate_refines : Prop := forall refuse a b c pos M n,
  below n M -> gives M a (enc_of_term c) -> gives M b (VBool pos) -> term_fits c ->
  pure (kernel refuse (proposition_function "predicate" 0) [a; b]) M n (states (pred c pos)) only_allocation.
Definition induction_body (w : nat) (s : bool) (Q : prop) : option prop :=
  if int_ok w && negb s then Some Q else if Nat.eqb w 0 && s then strip_nat_guard 0 Q else None.
(* Nothing is claimed of an empty answer, which only refuses the rule. *)
Definition induction_motive_refines : Prop := forall refuse a b w s Q M n,
  below n M -> gives M a (enc_int w (sign_number s)) -> gives M b (enc_of_prop Q) -> fits_width w -> prop_fits Q ->
  pure (kernel refuse (goal_function "induction_motive" 0) [a; b]) M n
    (fun r => exists o, r = RVal (enc_optional_prop o) /\
       match o with Some B => prop_fits B /\ induction_body w s Q = Some B | None => True end) only_allocation.
Definition induction_base_refines : Prop := forall refuse a b w s B M n,
  below n M -> gives M a (enc_int w (sign_number s)) -> gives M b (enc_of_prop B) -> fits_width w -> prop_fits B ->
  pure (kernel refuse (goal_function "induction_base" 0) [a; b]) M n (states (pinst (Lit w s 0) 0 B)) substitution_fails.
Definition induction_step_refines : Prop := forall refuse a b w s B M n,
  below n M -> gives M a (enc_int w (sign_number s)) -> gives M b (enc_of_prop B) -> fits_width w -> prop_fits B ->
  int_ok w = true /\ s = false \/ w = 0 /\ s = true ->
  pure (kernel refuse (goal_function "induction_step" 0) [a; b]) M n
    (states (if s then nat_ind_step B else ind_step w B)) substitution_fails.
Definition existential_premise_refines : Prop := forall refuse a b T B P M n,
  below n M -> gives M a (VObj C_Exists [(F_binder, enc_ty T); (F_body, box (enc_of_prop B))]) -> gives M b (enc_of_prop P) ->
  ty_fits T -> prop_fits B -> prop_fits P ->
  pure (kernel refuse (goal_function "existential_premise" 0) [a; b]) M n
    (states (PAll T (PImp B (pshift 1 0 P)))) substitution_fails.

Lemma inlined_literal : inlined (of_term "Term::literal" 0). Proof. constructor. Qed.
#[export] Hint Resolve inlined_literal : inlined_functions.

(* predicate: the negations in front are counted first. *)
Definition negated (c : term) : option term := match c with Prim ONot _ _ [x] => Some x | _ => None end.
Lemma strip_negated : forall c x pos, negated c = Some x -> strip_not c pos = strip_not x (negb pos).
Proof.
  intros c x pos H. destruct c as [| | |o w s ts| | | |]; try discriminate. destruct o; try discriminate.
  destruct ts as [|y [|? ?]]; try discriminate. injection H as ->. reflexivity.
Qed.
Lemma strip_plain : forall c pos, negated c = None -> strip_not c pos = (c, pos).
Proof.
  intros c pos H. destruct c as [| | |o w s ts| | | |]; try reflexivity. destruct o; try reflexivity.
  destruct ts as [|y [|? ?]]; try reflexivity. discriminate.
Qed.
Definition statement_of (t : term) (p : bool) : prop :=
  match t with
  | Prim OEq w s [a; b] => if p then PEq (TInt w s) a b else PEq u1 (Prim OEq w s [a; b]) (Lit 1 false 0)
  | Prim ONe w s [a; b] => if negb p then PEq (TInt w s) a b else PEq u1 (Prim OEq w s [a; b]) (Lit 1 false 0)
  | _ => PEq u1 t (Lit 1 false (if p then 1 else 0)%Z)
  end.
Lemma statement_plain : forall o w s ts p, List.length ts <> 2 ->
  statement_of (Prim o w s ts) p = PEq u1 (Prim o w s ts) (Lit 1 false (if p then 1 else 0)%Z).
Proof. intros o w s ts p H. destruct o; try reflexivity; destruct ts as [|? [|? [|? ?]]]; try reflexivity; contradiction H; reflexivity. Qed.
Lemma pred_statement : forall c pos t p, strip_not c pos = strip_not t p -> negated t = None -> pred c pos = statement_of t p.
Proof. intros c pos t p S N. unfold pred. rewrite S, (strip_plain t p N). reflexivity. Qed.

Lemma predicate_spec : predicate_refines.
Proof.
  intros refuse a b c pos M n B A1 A2 C. enter. bind. unfold pure. run_once.
  lazymatch goal with |- wp (repeat _ _ _) _ _ (State ((?t, _) :: (?p, _) :: ?N) _) =>
    eapply (wp_repeat (fun k s => exists d pos' q g g' m, k = term_size d /\
      s = State ((t, Cell g (VPtr (Some q))) :: (p, Cell g' (VBool pos')) :: N) m /\
      strip_not c pos = strip_not d pos' /\ fetch M0 q = Some (enc_of_term d) /\ term_fits d /\ S t <= m /\ S p <= m) _ _ _ _ _ (term_size c)) end.
  { eexists c, pos, _, _, _, _. split; [reflexivity|]. split; [reflexivity|]. repeat split; first [assumption | eassumption | lia]. }
  intros ? s (d & pos' & q & g & g' & m & -> & -> & S0 & Fq & Td & Lt & Lp).
  destruct (negated d) as [x|] eqn:Nd.
  - (* One more negation. *)
    destruct d as [| | |o w s ts| | | |]; try discriminate. destruct o; try discriminate. destruct ts as [|y [|? ?]]; try discriminate.
    injection Nd as ->. known_bounds. run_once; try (exfalso; cbn [List.length map op_number] in *; lia).
    all: exists (term_size x); split; [size_tac|]; eexists x, (negb pos'), _, _, _, _; split; [reflexivity|]; split; [reflexivity|]; split; [exact S0|]; repeat split; first [assumption | eassumption | lia].
  - destruct d as [i | w s v | k ts | o w s ts | D i u | D u x | Fl b0 | o U ts].
    4: destruct (Nat.eq_dec (List.length ts) 2) as [T2|T2]; [destruct ts as [|x [|y [|? ?]]]; try discriminate|].
    all: abstract (known_bounds; run_once;
      try (exfalso; cbn [List.length map] in *; lia);
      try (destruct o; try discriminate; cbn [op_number] in *; try (exfalso; lia));
      try (exfalso; destruct ts as [|? [|? ?]]; cbn [List.length] in *; first [discriminate | lia]);
      destruct pos'; cbn [negb] in *; try discriminate; run_once;
      leave; unfold states; rewrite (pred_statement _ _ _ _ S0 Nd), ?statement_plain by assumption;
      cbn [statement_of negb]; (split; [unfold enc_optional_prop; tree_tac | fits_tac])).
Qed.
Definition predicate_rule := rule predicate_spec.
#[export] Hint Resolve predicate_rule | 1 : kernel_specs.

(* The kernel states a condition it has just built, the term c of the model. *)
Ltac built := cbn [gives]; rewrite ?enc_term_prim; cbn [map]; rewrite ?enc_term_lit, ?enc_term_var; reflexivity.
Ltac stating c :=
  eapply wp_pure; [eapply (predicate_spec _ _ _ c true); [below_tac | built | reflexivity | fits_tac] | |];
  [let P := fresh in intros ? ? ? [-> P]; run_once | intros; run_once].

(* The natural guard and the body behind it. *)
Definition natural_fact (t : term) : prop := pred (Prim OLe 0 true [Lit 0 true 0; t]) true.
Lemma natural_fact_fits : forall t, term_fits t -> prop_fits (natural_fact t).
Proof. intros t T. unfold natural_fact, pred. cbn [strip_not]. fits_tac. Qed.
Lemma natural_guard_spec : forall refuse a t M n,
  below n M -> gives M a (enc_of_term t) -> term_fits t ->
  pure (kernel refuse (goal_function "natural_guard" 0) [a]) M n (states (natural_fact t)) only_allocation.
Proof.
  intros refuse a t M n B A T. enter. repeat bind. run.
  all: stating (Prim OLe 0 true [Lit 0 true 0; t]).
  all: leave; first [assumption | split; [reflexivity | assumption]].
Qed.
#[export] Hint Resolve natural_guard_spec natural_fact_fits : kernel_specs.
Lemma strip_natural_guard_spec : forall refuse a b Q i M n,
  below n M -> gives M a (enc_of_prop Q) -> gives M b (V_index i) -> prop_fits Q -> fits_index i ->
  pure (kernel refuse (goal_function "strip_natural_guard" 0) [a; b]) M n
    (fun r => exists o, r = RVal (enc_optional_prop o) /\
       match o with Some B => prop_fits B /\ strip_nat_guard i Q = Some B | None => True end) only_allocation.
Proof.
  intros refuse a b Q i M n B A1 A2 HQ I. bounded (prop_size Q) by j. revert a b Q i M n B A1 A2 HQ I.
  induction j as [|j IH]; intros a b Q i M n B A1 A2 HQ I Z; [lia|].
  enter. known_bounds. repeat bind. destruct Q as [T x y | T Q | T Q | P Q | P Q | P Q |]; known_bounds.
  all: try solve [run; leave; exists None; split; [reflexivity | exact Logic.I]].
  - (* Another binder: the index of the guarded variable is one more. *)
    run; try solve [leave; exists None; split; [reflexivity | exact Logic.I]].
    numerals. change (2 ^ 32 - 1)%Z with 4294967295%Z in *.
    eapply wp_pure; [eapply (IH _ _ Q (S i)); [below_tac | gives_tac | cbn [gives]; do 2 f_equal; numerals; lia | assumption | numerals; lia | size_tac] | |].
    + intros m r Lm ([Rest|] & -> & Found); [destruct Found as [FR SR] | ]; unfold enc_optional_prop in *; cbn [option_map]; run;
        leave; first [ exists (Some (PAll T Rest)); split; [cbn [enc_optional_prop option_map]; rewrite enc_prop_all; reflexivity |
                         split; [fits_tac | cbn [strip_nat_guard]; rewrite SR; reflexivity]]
                     | exists None; split; [reflexivity | exact Logic.I] ].
    + intros; run.
  - run; (eapply wp_pure; [eapply (natural_guard_spec _ _ (Var i)); [below_tac | built | fits_tac] | intros ? ? ? [-> ?]; run | intros; run]);
    change (natural_fact (Var i)) with (nat_guard_at i) in *;
    lazymatch goal with
      | D : ?b = true <-> P = _, E : ?b = true |- returns _ _ _ _ _ =>
          leave; exists (Some Q); split; [reflexivity | split; [assumption|]]; cbn [strip_nat_guard];
          rewrite (proj1 D E), prop_eqb_reflexive; reflexivity
      | D : ?b = true <-> P = _, E : ?b = false, Y : ex _ |- _ =>
          assert (N : prop_eqb P (nat_guard_at i) = false) by
            (destruct (prop_eqb P (nat_guard_at i)) eqn:G; [apply prop_eqb_eq, (proj2 D) in G; congruence | reflexivity]);
          destruct Y as ([Rest|] & -> & Found); [destruct Found as [FR SR]|]; unfold enc_optional_prop in *; cbn [option_map]; run;
          leave; first [ exists (Some (PImp P Rest)); split; [cbn [option_map]; rewrite enc_prop_imp; reflexivity |
                           split; [fits_tac | cbn [strip_nat_guard]; rewrite N, SR; reflexivity]]
                       | exists None; split; [reflexivity | exact Logic.I] ]
      end.
Qed.
#[export] Hint Resolve strip_natural_guard_spec : kernel_specs.

(* From the goal's own variable, whose index is written 0. *)
Lemma strip_literal_index : forall refuse a,
  alike refuse (goal_function "strip_natural_guard" 0) [a; RVal (VInt (KI 32) 0)] [a; RVal (V_index 0)].
Proof. literal_arguments. Qed.
Lemma strip_from_zero : forall refuse a Q M n,
  below n M -> gives M a (enc_of_prop Q) -> prop_fits Q ->
  pure (kernel refuse (goal_function "strip_natural_guard" 0) [a; RVal (VInt (KI 32) 0)]) M n
    (fun r => exists o, r = RVal (enc_optional_prop o) /\
       match o with Some B => prop_fits B /\ strip_nat_guard 0 Q = Some B | None => True end) only_allocation.
Proof.
  intros refuse a Q M n B A HQ. eapply pure_alike; [apply strip_literal_index|].
  apply strip_natural_guard_spec; first [assumption | reflexivity | numerals; lia].
Qed.
#[export] Hint Resolve strip_from_zero : kernel_specs.
Lemma induction_motive_spec : induction_motive_refines.
Proof.
  intros refuse a b w s Q M n B A1 A2 W HQ. enter. repeat bind. unfold induction_body. destruct s; cbn [sign_number negb] in *.
  all: run.
  all: unfold machine, unbounded in *; cbn [Nat.ltb Nat.leb Nat.eqb] in *; rewrite ?andb_true_r, ?andb_false_r in *.
  all: try solve [leave; exists None; split; [reflexivity | exact Logic.I]].
  all: try solve [leave; exists (Some Q); split; [reflexivity | split; [assumption | repeat match goal with H : ?c = true |- _ => rewrite H end; reflexivity]]].
  all: try (exfalso; lia).
  all: lazymatch goal with Y : ex _ |- _ => destruct Y as ([Rest|] & -> & Found); [destruct Found as [FR SR]|] end;
    unfold enc_optional_prop in *; cbn [option_map]; run; leave.
  all: first [ exists (Some Rest); split; [reflexivity | split; [assumption|]];
                 repeat match goal with H : Nat.eqb _ 0 = true |- _ => rewrite H end; exact SR
             | exists None; split; [reflexivity | exact Logic.I] ].
Qed.
Definition induction_motive_rule := rule induction_motive_spec.
#[export] Hint Resolve induction_motive_rule | 1 : kernel_specs.

Ltac substituted :=
  repeat match goal with
  | O : checked_pinst _ _ _ _ = Some _ |- _ => apply checked_pinst_refines in O; subst
  | O : checked_pshift _ _ _ _ = Some _ |- _ => apply checked_pshift_refines in O; subst
  end.
(* A proposition is instantiated with the term u, which the kernel has just built. *)
Ltac placed := cbn [gives]; etransitivity; [fetch_tac | f_equal; symmetry; built].
Ltac instantiating u :=
  eapply wp_pure; [eapply (instantiate_outermost_spec _ _ _ _ u); [below_tac | gives_tac | first [built | placed] | assumption | fits_tac] | |];
  [let O := fresh in let R := fresh in intros ? ? ? (? & O & -> & R); run_once | intros; run_once].
Ltac substitution_failed := leave; match goal with H : overflows _ _ |- _ => destruct H as [-> | [-> _]]; [left | right]; reflexivity end.
Ltac failed := solve [leave; first [left; reflexivity | left; assumption | assumption] | substitution_failed].
Lemma induction_base_spec : induction_base_refines.
Proof.
  intros refuse a b w s B M n B0 A1 A2 W HB. enter. repeat bind. run.
  all: try solve [leave; left; reflexivity].
  all: instantiating (Lit w s 0).
  all: try solve [leave; left; reflexivity | substitution_failed].
  all: substituted; leave; split; [reflexivity | assumption].
Qed.
Definition induction_base_rule := rule induction_base_spec.
#[export] Hint Resolve induction_base_rule | 1 : kernel_specs.

Lemma greatest_unsigned : forall w, int_ok w = true -> highest_value w 1 = max_int w false.
Proof. intros w H. unfold highest_value, machine. rewrite H. reflexivity. Qed.
(* The greatest value of an unsigned type, as a number of its own. *)
Lemma greatest_unsigned_spec : forall refuse w, fits_width w -> int_ok w = true ->
  exists h, h = max_int w false /\ (0 <= h <= 2 ^ 64 - 1)%Z /\
    forall a M n, below n M -> gives M a (enc_int w 1) ->
      pure (kernel refuse (of_type "maximum_value" 0) [a]) M n (yields (V_wide h)) only_allocation.
Proof.
  intros refuse w W K. exists (highest_value w 1). split; [apply greatest_unsigned, K|]. split; [apply value_bounds|].
  intros. apply maximum_value_spec; assumption.
Qed.
Lemma induction_step_spec : induction_step_refines.
Proof.
  intros refuse a b w s B M n B0 A1 A2 W HB [[K ->] | [-> ->]]; enter; repeat bind; cbn [sign_number] in *.
  - destruct (greatest_unsigned_spec refuse w W K) as (h & Eh & Bh & Max).
    assert (U : unbounded w 1 = false) by apply andb_false_r.
    run_once.
    all: try failed.
    all: stating (Prim OLt w false [Var 0; Lit w false h]).
    all: try failed.
    all: cbn [filter fst]; run_once; try failed.
    all: instantiating (Prim AddWrap w false [Var 0; Lit w false 1]); try failed.
    all: subst h; substituted; leave; split; [unfold ind_step; rewrite enc_prop_all, !enc_prop_imp; reflexivity | unfold ind_step; fits_tac].
  - assert (U : unbounded 0 0 = true) by reflexivity.
    run_once; try failed.
    all: try (eapply wp_pure; [eapply (natural_guard_spec _ _ (Var 0)); [below_tac | first [built | placed] | fits_tac] | intros ? ? ? [-> ?]; run_once | intros; run_once]; try failed).
    all: cbn [filter fst]; run_once; try failed.
    all: try (instantiating (Prim AddWrap 0 true [Var 0; Lit 0 true 1]); try failed).
    all: substituted; leave; split; [unfold nat_ind_step; rewrite enc_prop_all, !enc_prop_imp; reflexivity | unfold nat_ind_step; fits_tac].
Qed.
Definition induction_step_rule := rule induction_step_spec.
#[export] Hint Resolve induction_step_rule | 1 : kernel_specs.

Lemma existential_premise_spec : existential_premise_refines.
Proof.
  intros refuse a b T B P M n B0 A1 A2 HT HB HP. enter. repeat bind. run_once.
  all: try failed.
  all: cbn [filter fst]; run_once; try failed.
  all: substituted; leave; split; [rewrite enc_prop_all, enc_prop_imp; reflexivity | fits_tac].
Qed.
Definition existential_premise_rule := rule existential_premise_spec.
#[export] Hint Resolve existential_premise_rule | 1 : kernel_specs.
