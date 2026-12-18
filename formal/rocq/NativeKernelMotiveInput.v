From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker CheckedSubstitution NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelSizes NativeKernelTypes
  NativeKernelBoxes NativeTermIdentity NativeKernelInterface NativeKernelSubstitution.
From CppL Require Import NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeCxxOperandPair
  NativeKernelRowOrder NativeKernelHelperSelection NativeKernelWalkOrder.
From CppL Require Import NativeKernelPropositions.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

From CppL Require Import NativeKernelNaturalOrder.
From CppL Require Import NativeKernelOrderedMotive NativeKernelWalkInputs.

(* The limit for the recursive guard follows from the actual second
   argument. An invalid location cannot supply a represented proposition. *)
Lemma motive_nodes : forall M b Q,
  gives M b (enc_of_prop Q) -> prop_size Q <= argument_nodes M b.
Proof.
  intros M b Q G. rewrite (given_nodes _ _ _ G).
  eapply Nat.le_trans; [|exact (proposition_nodes Q)].
  clear G. induction Q; cbn [prop_size walk_size]; lia.
Qed.

Definition with_input_height (b : rv) (f : nat -> exec rv) : exec rv :=
  fun d s => f (S (argument_nodes (memory s) b)) d s.

Lemma enter_motive : forall b f M n P X,
  pure (f (S (argument_nodes M b))) M n P X ->
  pure (with_input_height b f) M n P X.
Proof.
  intros b f M n P X (o & End & Post).
  exists o. split; [exact End | exact Post].
Qed.

Definition motive_target E (order : option selection) :=
  match order with
  | None => kernel E motive_id
  | Some pick => fun args =>
      match args with
      | [a; b] => with_input_height b (fun h => ordered_motive E pick h a b)
      | _ => undefined
      end
  end.

Theorem input_motive : forall order refuse a b w s Q M n,
  below n M -> gives M a (enc_int w (sign_number s)) -> gives M b (enc_of_prop Q) -> fits_width w -> prop_fits Q ->
  pure (motive_target refuse order [a; b]) M n
    (fun r => exists o, r = RVal (enc_optional_prop o) /\
       match o with Some B => prop_fits B /\ induction_body w s Q = Some B | None => True end) only_allocation.
Proof.
  intros [pick|] refuse a b w s Q M n B A1 A2 W HQ.
  - change (pure (with_input_height b (fun h => ordered_motive refuse pick h a b)) M n
      (fun r => exists o, r = RVal (enc_optional_prop o) /\
         match o with Some B => prop_fits B /\ induction_body w s Q = Some B | None => True end) only_allocation).
    apply enter_motive. exact (motive_with_height pick refuse (S (argument_nodes M b)) a b w s Q M n
      B A1 A2 W HQ (proj2 (Nat.lt_succ_r _ _) (motive_nodes M b Q A2))).
  - exact (induction_motive_spec refuse a b w s Q M n B A1 A2 W HQ).
Qed.

Example motive_missing_argument : forall E pick a,
  motive_target E (Some pick) [a] = undefined.
Proof. reflexivity. Qed.

Example retired_motive : forall Q,
  let p := Place 0 (Some 1) [] in
  let M := [(0, Cell 2 (enc_of_prop Q))] in
  argument_nodes M (RLoc p) = 0 /\ ~ gives M (RLoc p) (enc_of_prop Q).
Proof. intros. split; [reflexivity | discriminate]. Qed.
