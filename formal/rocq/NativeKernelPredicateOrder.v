From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker CheckedSubstitution NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelSizes NativeKernelTypes
  NativeKernelBoxes NativeTermIdentity NativeKernelInterface NativeKernelSubstitution.
From CppL Require Import NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeCxxOperandPair
  NativeKernelRowOrder NativeKernelHelperSelection NativeKernelWalkOrder.
From CppL Require Import NativeKernelCondition NativeKernelNumericResults.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

Definition predicate_body : helper (proposition_function "predicate" 0) 2 := ltac:(capture_helper).

Lemma captured_predicate : forall E a b,
  grouped_body predicate_body (@among rv) E [a; b] =
    kernel_body E (kernel E) (proposition_function "predicate" 0) [a; b].
Proof. intros. apply as_captured. reflexivity. Qed.

(* Traverse negations in their original order. At the final equality,
   choose independently between evaluating the two subscripts or
   constructing the primitive and literal in either order. *)
(* The indexed operands return places. Their generations are known
   only after evaluating them. Prove each operand safe on its own,
   then consume the tuple once with those exact places still in scope. *)
Ltac independent_arguments :=
  lazymatch goal with
  | |- wp (selected _ _ _) _ _ _ =>
      eapply (choose_arguments _ _ only_allocation);
      [repeat lazymatch goal with |- Forall _ [] => apply Forall_nil | |- Forall _ (_ :: _) => apply Forall_cons end;
         unfold argument_contract; later_row; cbn [act]; unfold pure
      |reflexivity
      |idtac
      |intros ? ? ? ?; cbv beta iota]
  | |- feed _ _ _ [] _ => later_row; cbn [spread]
  | |- feed _ _ _ (Operand _ (NativeCxxMachine.ret _) [] :: _) _ => apply feed_known
  | |- feed _ _ _ (_ :: _) _ => later_row; cbn [act]; unfold pure
  | |- returns _ _ (fun _ => True) _ _ => leave; exact Logic.I
  | |- returns _ _ (fun _ => feed _ _ _ _ _) _ _ => leave; cbv beta
  | |- returns _ _ only_allocation _ _ => leave; assumption
  | |- _ <= _ /\ _ => split; [lia | cbv beta]
  | |- True => exact Logic.I
  | |- only_allocation _ => assumption
  end.

Ltac predicate_steps :=
  repeat (repeat first [
    lazymatch goal with
    | |- wp (selected _ [_] _) _ _ _ =>
        apply selected_single; [right; apply Forall_nil | cbv beta iota zeta delta [in_turn spread act]]
    end
    | lazymatch goal with |- context [spent (Operand _ _ _)] => cbn [spent] end
    | copy_once | independent_arguments | step]; try (split_if; try (exfalso; congruence))).

Theorem selected_predicate : forall pick refuse a b c pos M n,
  below n M -> gives M a (enc_of_term c) -> gives M b (VBool pos) -> term_fits c ->
  pure (helper_call predicate_body pick refuse [a; b]) M n (states (pred c pos)) only_allocation.
Proof.
  intros pick refuse a b c pos M n B A1 A2 C. enter_helper. bind. unfold pure. predicate_steps.
  lazymatch goal with |- wp (repeat _ _ _) _ _ (State ((?t, _) :: (?p, _) :: ?N) _) =>
    eapply (wp_repeat (fun k s => exists d pos' q g g' m, k = term_size d /\
      s = State ((t, Cell g (VPtr (Some q))) :: (p, Cell g' (VBool pos')) :: N) m /\
      strip_not c pos = strip_not d pos' /\ fetch M0 q = Some (enc_of_term d) /\ term_fits d /\ S t <= m /\ S p <= m) _ _ _ _ _ (term_size c)) end.
  { eexists c, pos, _, _, _, _. split; [reflexivity|]. split; [reflexivity|]. repeat split; first [assumption | eassumption | lia]. }
  intros ? s (d & pos' & q & g & g' & m & -> & -> & S0 & Fq & Td & Lt & Lp).
  destruct (negated d) as [x|] eqn:Nd.
  - (* One more negation. *)
    destruct d as [| | |o w s ts| | | |]; try discriminate. destruct o; try discriminate. destruct ts as [|y [|? ?]]; try discriminate.
    injection Nd as ->. known_bounds. predicate_steps; try (exfalso; cbn [List.length map op_number] in *; lia).
    all: exists (term_size x); split; [size_tac|]; eexists x, (negb pos'), _, _, _, _; split; [reflexivity|]; split; [reflexivity|]; split; [exact S0|]; repeat split; first [assumption | eassumption | lia].
  - destruct d as [i | w s v | k ts | o w s ts | D i u | D u x | Fl b0 | o U ts].
    4: destruct (Nat.eq_dec (List.length ts) 2) as [T2|T2]; [destruct ts as [|x [|y [|? ?]]]; try discriminate|].
    Optimize Proof. Optimize Heap.
    all: destruct pos'.
    all: abstract (known_bounds; predicate_steps;
      try (exfalso; cbn [List.length map] in *; lia);
      try (lazymatch type of o with op => idtac end;
        match goal with
        | D : Z.of_nat (op_number ?oo) = 1%Z |- _ => assert (oo = OEq) by (destruct oo; first [reflexivity | discriminate]); subst oo
        | D : Z.of_nat (op_number ?oo) = 2%Z |- _ => assert (oo = ONe) by (destruct oo; first [reflexivity | discriminate]); subst oo
        | D : Z.of_nat (op_number ?oo) = 7%Z |- _ => assert (oo = ONot) by (destruct oo; first [reflexivity | discriminate]); subst oo
        end;
        cbn [op_number] in *; try (exfalso; lia));
      try (exfalso; destruct ts as [|? [|? ?]]; cbn [List.length] in *; first [discriminate | lia]);
      cbn [negb] in *; try discriminate; predicate_steps;
      leave; unfold states; rewrite (pred_statement _ _ _ _ S0 Nd), ?statement_plain by assumption;
      try rewrite statement_other by lia;
      cbn [statement_of negb]; (split; [unfold enc_optional_prop; tree_tac | fits_tac])).
Qed.

Theorem predicate_orders_agree : forall pick E F a b c pos M n,
  below n M -> gives M a (enc_of_term c) -> gives M b (VBool pos) -> term_fits c ->
  agrees_on_return M n (kernel E (proposition_function "predicate" 0) [a; b])
    (helper_call predicate_body pick F [a; b]).
Proof.
  intros pick E F a b c pos M n B A1 A2 C.
  eapply unique_answers; [eapply (predicate_spec E a b c pos); assumption
    | eapply (selected_predicate pick F a b c pos); assumption |].
  intros x y [-> _] [-> _]. reflexivity.
Qed.
