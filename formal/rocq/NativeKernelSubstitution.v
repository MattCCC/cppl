(* The functions of kernel/src/substitution.cpp, with the factories and node
   copies of the headers they use, run from their source. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax CheckedSubstitution NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelSizes NativeKernelBoxes NativeKernelInterface.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.

Abbreviation here name nth := ltac:(function_number "kernel/src/substitution.cpp" name nth) (only parsing).
Abbreviation in_term name nth := ltac:(function_number "kernel/include/cppl/kernel/term.hpp" name nth) (only parsing).
Abbreviation in_proposition name nth := ltac:(function_number "kernel/include/cppl/kernel/proposition.hpp" name nth) (only parsing).
Abbreviation rebuild nth := ltac:(function_number "kernel/include/cppl/kernel/term_rebuild.hpp" "detail::empty_term_node" nth) (only parsing).

Lemma checked_index_add_spec : forall refuse a b i n k l M m,
  below m M -> gives M a (VInt k (Z.of_nat i)) -> gives M b (VInt l (Z.of_nat n)) -> fits_index i -> fits_index n ->
  k = KU 32 -> l = KU 32 \/ l = KI 32 ->
  pure (kernel refuse (here "checked_index_add" 0) [a; b]) M m
    (computes (checked_index_add index_bound i n) (fun j => V_index j) fits_index) (overflows (checked_index_add index_bound i n)).
Proof.
  intros refuse a b i n k l M m B A1 A2 I N -> L. pose proof index_bound_value as IB. numerals. unfold checked_index_add.
  destruct L as [-> | ->]; enter; repeat bind; run.
  all: try (leave; right; split; [reflexivity|]; destruct (Nat.ltb_spec (i + n) index_bound); [lia | reflexivity]).
  all: leave; destruct (Nat.ltb_spec (i + n) index_bound); try lia; eexists; split; [reflexivity|]; split; [do 2 f_equal; lia | numerals; lia].
Qed.
#[export] Hint Resolve checked_index_add_spec : kernel_specs.
(* A step into a binder. *)
Lemma checked_successor : forall refuse a i M m,
  below m M -> gives M a (V_index i) -> fits_index i ->
  pure (kernel refuse (here "checked_index_add" 0) [a; RVal (VInt (KI 32) 1)]) M m
    (computes (checked_index_add index_bound i 1) (fun j => V_index j) fits_index) (overflows (checked_index_add index_bound i 1)).
Proof.
  intros. eapply (checked_index_add_spec refuse a _ i 1); eauto; [reflexivity | unfold fits_index; lia].
Qed.
#[export] Hint Resolve checked_successor : kernel_specs.
Lemma checked_successor_value : forall refuse a i M m,
  below m M -> gives M a (V_index i) -> fits_index i ->
  pure (kernel refuse (here "checked_index_add" 0) [a; RVal (VInt (KU 32) 1)]) M m
    (computes (checked_index_add index_bound i 1) (fun j => V_index j) fits_index) (overflows (checked_index_add index_bound i 1)).
Proof.
  intros. eapply (checked_index_add_spec refuse a _ i 1 (KU 32) (KU 32)); eauto; [reflexivity | unfold fits_index; lia].
Qed.
#[export] Hint Resolve checked_successor_value : kernel_specs.

Lemma inlined_call : inlined (in_term "Term::call" 0). Proof. constructor. Qed.
Lemma inlined_variable : inlined (in_term "Term::variable" 0). Proof. constructor. Qed.
Lemma inlined_primitive : inlined (in_term "Term::primitive" 0). Proof. constructor. Qed.
Lemma inlined_rebuild : inlined (rebuild 0) /\ inlined (rebuild 1) /\ inlined (rebuild 2) /\ inlined (rebuild 3) /\ inlined (rebuild 4).
Proof. repeat split. Qed.
Lemma inlined_propositions :
  inlined (in_proposition "Proposition::equality" 0) /\ inlined (in_proposition "Proposition::for_all" 0) /\
  inlined (in_proposition "Proposition::implication" 0) /\ inlined (in_proposition "Proposition::conjunction" 0) /\
  inlined (in_proposition "Proposition::disjunction" 0) /\ inlined (in_proposition "Proposition::exists" 0).
Proof. repeat split. Qed.
#[export] Hint Resolve inlined_call inlined_variable inlined_primitive : inlined_functions.
#[export] Hint Extern 1 (inlined _) => apply inlined_rebuild : inlined_functions.
#[export] Hint Extern 2 (inlined _) => apply inlined_propositions : inlined_functions.

Create Rewrite HintDb substitutions.
#[export] Hint Rewrite checked_shift_lit checked_shift_flit checked_shift_call checked_shift_prim checked_shift_fprim
  checked_shift_proj checked_shift_elem checked_inst_lit checked_inst_flit checked_inst_call checked_inst_prim checked_inst_fprim
  checked_inst_proj checked_inst_elem : substitutions.

(* The exits of a traversal: the model has no result either, or its result is
   the tree that was built. *)
Ltac known_parts := repeat match goal with O : ?o = Some _ |- context [?o] => rewrite O; cbv beta iota end; unfold lift1, lift2; cbv beta iota.
(* The innermost decision in H. *)
Ltac innermost H k :=
  match type of H with context [match ?o with _ => _ end] =>
    lazymatch o with context [match _ with _ => _ end] => fail | _ => k o end end.
(* A node with a fixed number of arguments fails with any of them. *)
Ltac one_argument_fails O :=
  lazymatch type of O with ?f ?x = None =>
    match goal with H : nth_error ?l _ = Some x |- _ =>
      let P := fresh in pose proof (collect_fails _ _ f l _ x H O) as P; cbn [map collect] in P; unfold lift2 in P;
      repeat innermost P ltac:(fun o => destruct o; cbv iota in P); first [discriminate P | reflexivity] end end.
Ltac overflowed :=
  first [leave | lazymatch goal with |- _ <= _ /\ overflows _ _ => split; [lia |] end];
  first [ left; first [reflexivity | assumption]
        | eapply overflows_mono; [eassumption | let O := fresh in intros O; autorewrite with substitutions; cbn [checked_pwalk];
            first [ rewrite O; known_parts; reflexivity | known_parts; rewrite O; reflexivity
                  | known_parts; rewrite O; match goal with |- (match ?q with _ => _ end) = None => destruct q; reflexivity end
                  | erewrite collect_fails by eassumption; reflexivity | one_argument_fails O ] ] ].
Ltac tree_tac :=
  lazymatch goal with |- RVal _ = RVal ?t => first [reflexivity | open_tree t; first [reflexivity | do 9 f_equal; assumption]] end.
Ltac leave_tree :=
  leave; eexists; split; [autorewrite with substitutions; cbn [checked_pwalk]; known_parts; reflexivity | split; [tree_tac | fits_tac]].
(* The loops over the arguments of a node, for the traversal f. *)
Ltac traverse_arguments f :=
  lazymatch goal with |- wp (chain (elements _) _) _ _ (State ((_, Cell _ ?o) :: _) _) =>
    (* The arguments of a projection and of an element access are fixed in number. *)
    repeat match goal with
    | F : context [[enc_of_term ?u; enc_of_term ?x]] |- _ => change [enc_of_term u; enc_of_term x] with (map enc_of_term [u; x]) in F
    | F : context [[enc_of_term ?u]] |- _ => change [enc_of_term u] with (map enc_of_term [u]) in F
    end;
    lazymatch o with
    | VVec _ [] => collecting f enc_of_term enc_of_term term_fits term_fits (fun v : value => v)
    | VObj ?k [?a; (?g, VVec _ [])] => collecting f enc_of_term enc_of_term term_fits term_fits (fun v : value => VObj k [a; (g, v)])
    | VObj ?k [?a; ?b; (?g, VVec _ [])] =>
        collecting f enc_of_term enc_of_term term_fits term_fits (fun v : value => VObj k [a; b; (g, v)])
    end
  end.
Ltac open_arguments Cs :=
  cbn [map collect] in Cs; unfold lift2 in Cs;
  repeat innermost Cs ltac:(fun o => let O := fresh "O" in destruct o eqn:O; cbv iota in Cs; [|discriminate Cs]);
  try (injection Cs as <-).

Ltac collected_arguments :=
  lazymatch goal with
  | |- forall (j : nat), _ =>
      let V := fresh "V" in
      intros ? ? ? ? ? ? V ? ? ? ? ? ? ? ?; run; [ | overflowed ..];
      lazymatch goal with HV : forall y g n, _ |- _ => eapply HV; [eassumption | assumption | lia] end
  | |- forall (ys : list _), _ =>
      let Cs := fresh "Cs" in let Ly := fresh "Ly" in
      intros ? ? ? Cs ? Ly ?; rewrite ?Ly in *; run; try (evaluate_units; run); first [ solve [overflowed] |
      open_arguments Cs; known_bounds; leave; eexists; split;
        [autorewrite with substitutions; rewrite ?Cs; known_parts; reflexivity | split; [tree_tac | fits_tac]] ]
  end.

Lemma shift_spec : shift_refines.
Proof.
  intros refuse a b b' t n c M m B A1 A2 A3 T N C. bounded (term_size t) by j. revert a b b' t n c M m B A1 A2 A3 T N C.
  induction j as [|j IH]; intros a b b' t n c M m B A1 A2 A3 T N C Z; [lia|].
  enter. known_bounds. repeat bind. destruct t as [i | w s v | d ts | o w s ts | D i u | D u x | Fl b0 | o U ts].
  all: known_bounds; run.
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
Definition shift_rule := rule shift_spec.
#[export] Hint Resolve shift_rule | 1 : kernel_specs.

(* A literal is an int; the parameter it initializes is an index. *)
Lemma shift_literal_cutoff : forall refuse a b,
  alike refuse (here "shift" 0) [a; b; RVal (VInt (KI 32) 0)] [a; b; RVal (V_index 0)].
Proof. literal_arguments. Qed.
Lemma shift_from_zero : forall refuse a b t n M m,
  below m M -> gives M a (enc_of_term t) -> gives M b (V_index n) -> term_fits t -> fits_index n ->
  pure (kernel refuse (here "shift" 0) [a; b; RVal (VInt (KI 32) 0)]) M m
    (computes (checked_shift index_bound n 0 t) enc_of_term term_fits) (overflows (checked_shift index_bound n 0 t)).
Proof.
  intros refuse a b t n M m B A1 A2 T N. eapply pure_alike; [apply shift_literal_cutoff|].
  apply shift_spec; first [assumption | reflexivity | numerals; lia].
Qed.
#[export] Hint Resolve shift_from_zero | 1 : kernel_specs.
Lemma shift_zero_value : forall refuse a b t n M m,
  below m M -> gives M a (enc_of_term t) -> gives M b (V_index n) -> term_fits t -> fits_index n ->
  pure (kernel refuse (here "shift" 0) [a; b; RVal (VInt (KU 32) 0)]) M m
    (computes (checked_shift index_bound n 0 t) enc_of_term term_fits) (overflows (checked_shift index_bound n 0 t)).
Proof.
  intros refuse a b t n M m B A1 A2 T N. eapply (shift_spec refuse a b _ t n 0); first [assumption | reflexivity | numerals; lia].
Qed.
#[export] Hint Resolve shift_zero_value | 1 : kernel_specs.
Lemma shift_proposition_spec : shift_proposition_refines.
Proof.
  intros refuse a b b' P n c M m B A1 A2 A3 HP N C. bounded (prop_size P) by j. revert a b b' P n c M m B A1 A2 A3 HP N C.
  induction j as [|j IH]; intros a b b' P n c M m B A1 A2 A3 HP N C Z; [lia|].
  enter. known_bounds. repeat bind.
  destruct (Nat.eq_dec n 0) as [-> | N0].
  { run. all: first [exfalso; lia | solve [overflowed] | leave; eexists; split; [reflexivity | split; [reflexivity | assumption]]]. }
  destruct P as [U x y | U P | U P | P Q | P Q | P Q |].
  all: known_bounds; run.
  all: try (exfalso; lia).
  all: try (known_bounds; rewrite Z.mod_small by lia; run).
  all: rewrite ?checked_pshift_walk in * by assumption.
  all: try solve [overflowed].
  all: solve [leave_tree].
Qed.
Definition shift_proposition_rule := rule shift_proposition_spec.
#[export] Hint Resolve shift_proposition_rule | 1 : kernel_specs.

Lemma instantiate_spec : instantiate_refines.
Proof.
  intros refuse a b b' t u k M m B A1 A2 A3 T U K0. bounded (term_size t) by j. revert a b b' t u k M m B A1 A2 A3 T U K0.
  induction j as [|j IH]; intros a b b' t u k M m B A1 A2 A3 T U K0 Z; [lia|].
  enter. known_bounds. repeat bind. destruct t as [i | w s v | d ts | o w s ts | D i u' | D u' x | Fl b0 | o U' ts].
  all: known_bounds; run.
  all: try solve [overflowed].
  all: try solve [leave_tree].
  (* A variable: the bound one, one of an outer binder, one of an inner one. *)
  all: try (rewrite checked_inst_var; destruct (Nat.eqb_spec i k); try (exfalso; lia)).
  all: try solve [subst; leave; first [eassumption | eexists; split; [eassumption | split; [reflexivity | assumption]]]].
  all: try (destruct (Nat.ltb_spec k i); try (exfalso; lia)).
  all: try solve [leave; eexists; split; [reflexivity | split; [rewrite enc_term_var; repeat f_equal; lia | fits_tac]]].
  all: traverse_arguments (checked_inst index_bound u k).
  all: collected_arguments.
Qed.
Definition instantiate_rule := rule instantiate_spec.
#[export] Hint Resolve instantiate_rule | 1 : kernel_specs.

Lemma instantiate_proposition_spec : instantiate_proposition_refines.
Proof.
  intros refuse a b b' P u k M m B A1 A2 A3 HP U K0. bounded (prop_size P) by j. revert a b b' P u k M m B A1 A2 A3 HP U K0.
  induction j as [|j IH]; intros a b b' P u k M m B A1 A2 A3 HP U K0 Z; [lia|].
  enter. known_bounds. repeat bind. unfold checked_pinst in *.
  destruct P as [T x y | T P | T P | P Q | P Q | P Q |].
  all: known_bounds; run.
  all: try (known_bounds; rewrite Z.mod_small by lia; run).
  all: try solve [overflowed].
  all: solve [leave_tree].
Qed.
Definition instantiate_proposition_rule := rule instantiate_proposition_spec.
#[export] Hint Resolve instantiate_proposition_rule | 1 : kernel_specs.

(* The depth that a call leaves out is zero, and the kernel writes the others
   as literals. *)
Lemma shift_outermost : forall refuse a b,
  alike refuse (here "shift" 1) [a; b] [a; b; RVal (V_index 0)].
Proof. literal_arguments. Qed.
Lemma shift_once : forall refuse a,
  alike refuse (here "shift" 1) [a; RVal (VInt (KI 32) 1); RVal (VInt (KI 32) 0)] [a; RVal (V_index 1); RVal (V_index 0)].
Proof. literal_arguments. Qed.
Lemma shift_once_above : forall refuse a,
  alike refuse (here "shift" 1) [a; RVal (VInt (KI 32) 1); RVal (VInt (KI 32) 1)] [a; RVal (V_index 1); RVal (V_index 1)].
Proof. literal_arguments. Qed.
Lemma instantiate_outermost : forall refuse a b,
  alike refuse (here "instantiate" 1) [a; b] [a; b; RVal (V_index 0)].
Proof. literal_arguments. Qed.
Ltac with_indices E spec := intros; eapply pure_alike; [apply E|]; eapply spec; first [eassumption | reflexivity | numerals; lia].
Lemma shift_outermost_spec : forall refuse a b P n M m,
  below m M -> gives M a (enc_of_prop P) -> gives M b (V_index n) -> prop_fits P -> fits_index n ->
  pure (kernel refuse (here "shift" 1) [a; b]) M m
    (computes (checked_pshift index_bound n 0 P) enc_of_prop prop_fits) (overflows (checked_pshift index_bound n 0 P)).
Proof. with_indices shift_outermost shift_proposition_spec. Qed.
Lemma shift_once_spec : forall refuse a P M m,
  below m M -> gives M a (enc_of_prop P) -> prop_fits P ->
  pure (kernel refuse (here "shift" 1) [a; RVal (VInt (KI 32) 1); RVal (VInt (KI 32) 0)]) M m
    (computes (checked_pshift index_bound 1 0 P) enc_of_prop prop_fits) (overflows (checked_pshift index_bound 1 0 P)).
Proof. with_indices shift_once shift_proposition_spec. Qed.
Lemma shift_once_above_spec : forall refuse a P M m,
  below m M -> gives M a (enc_of_prop P) -> prop_fits P ->
  pure (kernel refuse (here "shift" 1) [a; RVal (VInt (KI 32) 1); RVal (VInt (KI 32) 1)]) M m
    (computes (checked_pshift index_bound 1 1 P) enc_of_prop prop_fits) (overflows (checked_pshift index_bound 1 1 P)).
Proof. with_indices shift_once_above shift_proposition_spec. Qed.
Lemma instantiate_outermost_spec : forall refuse a b P u M m,
  below m M -> gives M a (enc_of_prop P) -> gives M b (enc_of_term u) -> prop_fits P -> term_fits u ->
  pure (kernel refuse (here "instantiate" 1) [a; b]) M m
    (computes (checked_pinst index_bound u 0 P) enc_of_prop prop_fits) (overflows (checked_pinst index_bound u 0 P)).
Proof. with_indices instantiate_outermost instantiate_proposition_spec. Qed.
#[export] Hint Resolve shift_outermost_spec shift_once_spec shift_once_above_spec instantiate_outermost_spec | 1 : kernel_specs.
