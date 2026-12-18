(* The proposition constructed by predicate in kernel/src/proposition.cpp. *)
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

Abbreviation of_term name nth := ltac:(function_number "kernel/include/cppl/kernel/term.hpp" name nth) (only parsing).

Definition states (P : prop) (r : rv) : Prop := r = RVal (enc_of_prop P) /\ prop_fits P.

Definition predicate_refines : Prop := forall refuse a b c pos M n,
  below n M -> gives M a (enc_of_term c) -> gives M b (VBool pos) -> term_fits c ->
  pure (kernel refuse (proposition_function "predicate" 0) [a; b]) M n (states (pred c pos)) only_allocation.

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
Lemma statement_other : forall o w s ts p,
  Z.of_nat (op_number o) <> 1%Z -> Z.of_nat (op_number o) <> 2%Z ->
  statement_of (Prim o w s ts) p = PEq u1 (Prim o w s ts) (Lit 1 false (if p then 1 else 0)%Z).
Proof. intros o w s ts p E N. destruct o; first [reflexivity | contradiction E; reflexivity | contradiction N; reflexivity]. Qed.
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
      try (lazymatch type of o with op => idtac end;
        match goal with
        | D : Z.of_nat (op_number ?oo) = 1%Z |- _ => assert (oo = OEq) by (destruct oo; first [reflexivity | discriminate]); subst oo
        | D : Z.of_nat (op_number ?oo) = 2%Z |- _ => assert (oo = ONe) by (destruct oo; first [reflexivity | discriminate]); subst oo
        | D : Z.of_nat (op_number ?oo) = 7%Z |- _ => assert (oo = ONot) by (destruct oo; first [reflexivity | discriminate]); subst oo
        end;
        cbn [op_number] in *; try (exfalso; lia));
      try (exfalso; destruct ts as [|? [|? ?]]; cbn [List.length] in *; first [discriminate | lia]);
      destruct pos'; cbn [negb] in *; try discriminate; run_once;
      leave; unfold states; rewrite (pred_statement _ _ _ _ S0 Nd), ?statement_plain by assumption;
      try rewrite statement_other by lia;
      cbn [statement_of negb]; (split; [unfold enc_optional_prop; tree_tac | fits_tac])).
Qed.
Definition predicate_rule := rule predicate_spec.
#[export] Hint Resolve predicate_rule | 1 : kernel_specs.
