(* kernel/src/float_facts.cpp: basic rows and the common execution tactics. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelFactSteps NativeKernelFloatFactTerms NativeKernelFloatMonotonicity.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

Abbreviation floats name nth := ltac:(function_number "kernel/src/float_facts.cpp" name nth) (only parsing).

(* A braced argument of mono is a constructed vector by call entry. *)
Definition float_mono0_ready := float_mono0_parameter false.
Definition float_mono1_ready := float_mono1_parameter false.
Definition float_mono2_ready := float_mono2_parameter false.
#[export] Hint Resolve float_mono0_ready float_mono1_ready float_mono2_ready : kernel_specs.

(* Conversion to the unsigned parameter reduces the literal index to
   its numeral. Give the existing specification its source index. *)
#[export] Hint Extern 2 (pure (kernel _ _ [_;_;RVal (VInt (KU 32) ?z)]) _ _ _ _) =>
  lazymatch z with
  | 0%Z => eapply (nan_operand_spec _ _ _ _ _ _ _ 0)
  | 1%Z => eapply (nan_operand_spec _ _ _ _ _ _ _ 1)
  end : kernel_specs.

(* Symbolic execution for a range of row numbers. *)
Definition rows_at (within : nat -> Prop) : Prop := forall refuse a b k F M n,
  within k -> below n M -> gives M a (V_index k) -> gives M b (V_fmt F) -> fits_index k ->
  pure (kernel refuse (floats "float_row_at" 0) [a; b]) M n (fitting_row (float_row k [TFloat F])) only_allocation.
Ltac rows_proof :=
  intros refuse a b k F M n In B A1 A2 K; cbv beta in In; numerals; enter;
  inline (type_header "Type::floating" 0); inline_props;
  inline (floats "all1" 0); inline (floats "all2" 0); inline (floats "all3" 0); inline (floats "implies" 0);
  named_consts; unfold pure; fact_run.
(* A number without a row. *)
Ltac no_row_at :=
  leave; match goal with |- fitting_row (float_row ?k _) _ =>
    let L := fresh in destruct (Nat.lt_ge_cases k 59) as [L|L];
    [ enumerate k 59 ltac:(first [contradicted | split; [reflexivity | exact Logic.I]]) ltac:(exfalso; lia)
    | rewrite float_row_beyond by (unfold float_rows; lia); split; [reflexivity | exact Logic.I] ] end.
Lemma float_row_arithmetic : rows_at (fun k => k < 17).
Proof. rows_proof. all: first [solve [known_row; row_close] | no_row_at]. Qed.
