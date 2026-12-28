(* The integer-type query used in Builder::static_range and define_conversion. *)
From Stdlib Require Import List ZArith.
From CppL Require Import NativeCxxValue NativeCxxMachine NativeUnrMachine NativeUnrTableLogic
  NativeUnrTableArguments NativeUnrTableClientPath NativeUnrTableRegistrationConstrain.
From CppL Require Syntax.
Import ListNotations BodySteps.
Local Open Scope nat_scope.

Lemma unbounded_passage : forall E s ty w sign, fetch (memory s) ty = Some (type_value w sign) ->
  Syntax.int_ty_ok w sign = true ->
  table_path E 501 [RLoc ty] s [] s (Normal (RVal (VBool (Nat.eqb w 0)))).
Proof.
  intros * Read OK k K. nested_call. expose_source.
  eapply pass_peek; [exact Read|reflexivity|]. expose_source.
  eapply pass_load; [exact Read|reflexivity|reflexivity|]. expose_source.
  destruct w as [|w],sign; try discriminate OK; expose_source; step_control; apply resting.
Qed.
