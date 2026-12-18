(* The same entry conditions, postcondition and exceptional exits as
   under_case. Seven explicit arguments are evaluated in the selected
   order before the callee receives them in their original positions. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes Derived FloatFacts IntFacts NativeKernelUnder
  NativeCxxPlatform NativeCxxOperands NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelGuardSelection.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Definition guard_case (pick : selection) (refuse : platform) (e : native_evid) : Prop :=
  forall ds L G H pc pl pa b c pd depth P N n,
  proof_state ds L G H pc pd pl pa N n -> gives N b (enc_of_prop P) -> prop_fits P -> away b pl pa ->
  gives N c (enc_evid e) -> fits_evid e -> away c pl pa -> (Z.of_nat depth < 4294967296)%Z ->
  wp (reordered_guard pick refuse pc (RLoc (at_cell pl)) (RLoc (at_cell pa)) b c pd
        (RVal (VInt (KU 32) (Z.of_nat depth))))
    (framed_post N n pl pa (locals_value G) (premises_value H) (checked_under ds L G H P e))
    (disturbed_post N n pl pa substitution_fails) (State N n).

Ltac enter_selection :=
  lazymatch goal with
  | |- wp (reordered_guard ?pick ?E ?a ?b ?c ?d ?e ?f ?g) ?Q ?X ?s =>
    let term := eval lazy beta iota zeta delta [reordered_guard execution_of_guard guard_group]
      in (reordered_guard pick E a b c d e f g) in
    lazymatch term with context [selected pick _ _] => change (wp term Q X s) end
  end.

Ltac new_start :=
  let m := fresh "m" in let L := fresh "Le" in intros m L.

Ltac selected_step :=
  lazymatch goal with
  | |- wp (selected _ _ _) _ _ _ =>
      eapply (choose_arguments _ _ substitution_fails);
      [repeat lazymatch goal with |- Forall _ _ => constructor end; unfold argument_contract; new_start; cbn [act]
      |reflexivity
      |idtac
      |let m := fresh "m" in let ex := fresh "ex" in let Le := fresh "Le" in
       let H := fresh "Hfail" in intros m ex Le H; cbv beta iota]
  | |- feed _ _ _ [] _ => new_start; cbn [spread]
  | |- feed _ _ _ (Operand _ (NativeCxxMachine.ret _) [] :: _) _ => apply feed_known
  | |- feed _ _ _ (_ :: _) _ => new_start; cbn [act]
  | |- returns _ _ substitution_fails _ _ =>
      solve [leave; first [assumption | left; reflexivity | left; assumption | right; assumption]]
  | |- returns _ _ _ _ _ => leave; cbv beta
  end.

Ltac order_go :=
  repeat (repeat (first [selected_step | fstep]); try (split_if; try (exfalso; congruence))).
