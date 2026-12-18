(* Preserve the routed recursive calls, table choices and traversals.
   For pairs of actions, also with a leading name, one proof treats both
   the source interpreter (including trials) and a selected order. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes Derived FloatFacts IntFacts NativeKernelUnder
  NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelGuardSelection NativeKernelGuardProducts
  NativeKernelRecursiveFrame NativeKernelChildCases NativeKernelFrameCalls NativeKernelWalkEntry NativeKernelPremiseWalks NativeKernelFrameWalks.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.


Definition branch_evaluation (order : option selection) E us (k : list rv -> exec rv) :=
  match order with
  | None => among E false us k
  | Some pick => selected pick us k
  end.

Definition branch_group order E (fixed : bool) (us : list operand) (k : list rv -> exec rv) :=
  match fixed, us with
  | false, [Operand Action _ []; Operand Action _ []]
  | false, [Operand Name _ []; Operand Action _ []; Operand Action _ []] =>
      branch_evaluation order E us k
  | _, _ => among E fixed us k
  end.

Lemma branch_product : forall M n X order E us k Q F,
  Forall (fun u => argument_contract M n X u (fun _ => True)) us ->
  all_spent us = [] ->
  feed M n X us (fun rs => forall j, n <= j -> wp (k rs) Q F (State M j)) ->
  (forall j e, n <= j -> X e -> F (State M j) e) ->
  wp (branch_evaluation order E us k) Q F (State M n).
Proof.
  intros M n X [pick|] E us k Q F Safe Spent Next Fail.
  - exact (choose_arguments M n X pick us k Q F Safe Spent Next Fail).
  - unfold branch_evaluation, among. rewrite Spent. apply wp_tried.
    + exact (trial_contracts _ _ _ _ _ (attainable_list _ _ _ _ Safe) Spent F Fail false).
    + exact (choose_arguments M n X left_to_right us k Q F Safe Spent Next Fail).
Qed.

Definition branch_body (E : platform) (pick : selection) (child fp ip : list rv -> exec rv) (traversal : option selection) :
    (platform -> bool -> list operand -> (list rv -> exec rv) -> exec rv) ->
    list rv -> exec rv :=
  ltac:(let src := eval lazy beta iota zeta delta [routed_frame routed_calls]
          in (routed_frame E pick child fp ip traversal) in
        let lifted := eval pattern (@among rv) in src in
        lazymatch lifted with ?body _ => exact body end).

Definition branch_frame E pick child fp ip traversal orders :=
  branch_body E pick child fp ip traversal (branch_group orders).

Lemma original_branch : forall E pick child fp ip traversal,
  branch_frame E pick child fp ip traversal None =
  routed_frame E pick child fp ip traversal.
Proof.
  intros. unfold branch_frame, branch_body, routed_frame, routed_calls.
  cbv beta. reflexivity.
Qed.

Ltac enter_branch :=
  lazymatch goal with
  | |- wp (branch_frame ?E ?pick ?child ?fp ?ip ?order ?choices ?args) ?Q ?X ?s =>
    let term := eval lazy beta iota zeta delta [branch_frame branch_body branch_group]
      in (branch_frame E pick child fp ip order choices args) in
    lazymatch term with context [branch_evaluation choices _ _ _] => change (wp term Q X s) end
  end.

Ltac branch_step :=
  lazymatch goal with
  | |- wp (branch_evaluation _ _ _ _) _ _ _ =>
      eapply (branch_product _ _ substitution_fails);
      [repeat lazymatch goal with |- Forall _ _ => constructor end; unfold argument_contract; new_start; cbn [act]
      |reflexivity
      |idtac
      |let m := fresh "m" in let ex := fresh "ex" in let Le := fresh "Le" in
       let H := fresh "Hfail" in intros m ex Le H; cbv beta iota]
  | |- memory _ = _ /\ _ /\ _ =>
      split; [reflexivity | split; [cbn [next]; lia | cbv beta]]
  | |- substitution_fails _ =>
      first [assumption | left; reflexivity | left; assumption | right; assumption
            | match goal with H : overflows _ ?x |- substitution_fails ?x =>
                destruct H as [H | [H _]]; [left | right]; exact H end]
  | |- True => exact Logic.I
  | _ => routed_step
  end.

Ltac branch_go :=
  repeat (repeat (first [branch_step | fstep]); try (split_if; try (exfalso; congruence))).
