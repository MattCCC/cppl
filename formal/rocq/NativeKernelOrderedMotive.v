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

(* induction_motive supplies a signed zero literal to a uint32_t
   parameter. Its initialization for the selected body is the same
   as for an already materialized zero. *)
Lemma selected_index_zero : forall E pick h b,
  strip_order E pick h [b; RVal (VInt (KI 32) 0)] =
  strip_order E pick h [b; RVal (V_index 0)].
Proof. intros E pick [|h] b; reflexivity. Qed.

Lemma strip_order_from_zero : forall E pick h b Q M n,
  below n M -> gives M b (enc_of_prop Q) -> prop_fits Q -> prop_size Q < h ->
  pure (strip_order E pick h [b; RVal (VInt (KI 32) 0)]) M n
    (fun r => exists o, r = RVal (enc_optional_prop o) /\
       match o with Some B => prop_fits B /\ strip_nat_guard 0 Q = Some B | None => True end) only_allocation.
Proof.
  intros. rewrite selected_index_zero. apply selected_natural_guard; first [assumption | reflexivity | numerals; lia].
Qed.

Abbreviation motive_id := (goal_function "induction_motive" 0) (only parsing).
Definition motive_body (E : platform) : (list rv -> exec rv) -> rv -> rv -> exec rv :=
  ltac:(let src := constr:(fun a b => kernel_body E (kernel E) motive_id [a; b]) in
        let t := eval residual in src in
        let strip := constr:(kernel E guard_id) in
        let routed := eval pattern strip in t in
        lazymatch routed with ?f _ => exact f end).

Lemma captured_motive : forall E a b,
  motive_body E (kernel E guard_id) a b = kernel_body E (kernel E) motive_id [a; b].
Proof. reflexivity. Qed.

Definition ordered_motive E pick h := motive_body E (strip_order E pick h).

Lemma motive_with_height : forall pick refuse h a b w s Q M n,
  below n M -> gives M a (enc_int w (sign_number s)) -> gives M b (enc_of_prop Q) -> fits_width w -> prop_fits Q -> prop_size Q < h ->
  pure (ordered_motive refuse pick h a b) M n
    (fun r => exists o, r = RVal (enc_optional_prop o) /\
       match o with Some B => prop_fits B /\ induction_body w s Q = Some B | None => True end) only_allocation.
Proof.
  intros pick refuse h a b w s Q M n B A1 A2 W HQ Height.
  unfold ordered_motive, motive_body. cbv beta.
  lazymatch goal with |- context [strip_order refuse pick h] => idtac end.
  repeat bind. unfold induction_body. destruct s; cbn [sign_number negb] in *.
  all: run.
  all: try fold (strip_order refuse pick h).
  all: lazymatch goal with
  | |- wp (strip_order _ _ _ _) _ _ _ => eapply wp_pure;
    [eapply (strip_order_from_zero refuse pick h _ Q); [below_tac | gives_tac | assumption | lia]
    |result_tac; shapes; run
    |intros; run]
  | _ => idtac end.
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

Theorem selected_motive : forall pick refuse a b w s Q M n,
  below n M -> gives M a (enc_int w (sign_number s)) -> gives M b (enc_of_prop Q) -> fits_width w -> prop_fits Q ->
  pure (ordered_motive refuse pick (S (prop_size Q)) a b) M n
    (fun r => exists o, r = RVal (enc_optional_prop o) /\
       match o with Some B => prop_fits B /\ induction_body w s Q = Some B | None => True end) only_allocation.
Proof. intros. eapply motive_with_height; first [eassumption | lia]. Qed.

Example guard_bad_arity : forall E pick h b, strip_order E pick (S h) [b] = undefined.
Proof. reflexivity. Qed.

Example guard_cannot_wrap :
  let input := RVal (enc_of_prop (PAll (TInt 0 true) (PImp (nat_guard_at 0) PFalse))) in
  match strip_order plain_platform left_to_right 4 [input; RVal (VInt (KU 32) 4294967295)]
      18 (State [] 0) with
  | Some (Returned t r) => memory t = [] /\ r = RVal (enc_optional_prop None)
  | _ => False
  end.
Proof. vm_compute. split; reflexivity. Qed.
