(* Shared reasoning about the operand types of float primitives. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require FloatRound FloatEncode FloatOps FloatKernel.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelTerms NativeKernelFactSteps NativeTermOrder NativeKernelFloatValues NativeKernelFloatTermSteps.
Import ListNotations.
Unset Lia Cache.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

Abbreviation here name nth := ltac:(function_number "kernel/src/float_terms.cpp" name nth) (only parsing).

(* float_primitive_type, by the number of argument types. *)
Definition primitive_typed (o : nat) (A : raw_type) (Us : list ty) : Prop := forall refuse a b c M n,
  below n M -> gives M a (VEnum E_FloatOp (Z.of_nat o)) -> gives M b (enc_type A) -> shows M c (map enc_ty Us) ->
  fits_byte o -> fits_type A -> fits_size (List.length Us) -> every ty_fits Us ->
  pure (kernel refuse (here "float_primitive_type" 0) [a; b; c]) M n
    (expects (RClass C_Type) enc_ty (fun T => ty_fits T /\
       exists o' A', fop_of o = Some o' /\ type_of_native A = Some A' /\
         forall sig G us, map (type_of sig G) us = map Some Us -> type_of sig G (FPrim o' A' us) = Some T)) only_allocation.

(* The type the model gives, from the decisions the run took. *)
Ltac typed_close :=
  leave; left; first [exists u1; split; [reflexivity|] | eexists; split; [reflexivity|]]; split; [first [assumption | exact Logic.I | cbn; unfold fits_width; lia]|];
  (* The operation, where the run left it open: one of those it has not passed. *)
  lazymatch goal with
  | |- context [fop_of ?o] => tryif is_var o then enumerate o 16 ltac:(try solve [contradicted | arity_excluded]) arity_excluded else idtac
  end;
  eexists _, _; split; [reflexivity|]; split; [apply type_of_encoded|];
  intros sig G us E; destruct us as [|v0 [|v1 [|v2 us]]]; try discriminate E; cbn [map] in E; injection E; intros;
  cbn [type_of]; repeat match goal with H : int_ok ?w = true |- context [int_ok ?w] => rewrite H end;
  repeat match goal with H : type_of _ _ ?u = Some _ |- context [type_of _ _ ?u] => rewrite H end;
  repeat match goal with H : (match ?x with _ => _ end) = _ |- _ => is_var x; destruct x; try discriminate H end;
  repeat match goal with D : (true = true <-> _) |- _ => destruct D as [D _]; specialize (D eq_refl) end;
  repeat match goal with H : _ = _ |- _ => progress subst end;
  cbn; rewrite ?ty_eqb_refl, ?teq_some; reflexivity.
Ltac primitive_proof A :=
  intros refuse a b c M n B A1 A2 Sh Bo FA LU WU;
  destruct (admit_native_type A) as [A'|] eqn:Ad;
  [ pose proof (admitted_native_type_inverse _ _ Ad) as EA; subst A; apply ty_fits_iff in FA;
    change (enc_type (encode_native_type A')) with (enc_ty A') in A2
  | idtac ];
  unfold fits_byte in Bo; cbn [every map] in WU;
  span_parameters; inline (here "fail" 0); unfold pure;
  abstract (term_run; first [failed | typed_close]).
