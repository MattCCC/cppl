(* The lemma tables at types the model has not: check_under hands the types of
   the evidence to int_row and float_row before it knows that the model has
   them. Neither table has a row there. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts CheckedSubstitution NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Abbreviation no_row := (yields (VOpt (RClass C_Proposition) None)).
Definition undecoded_without_row (i : positive) : Prop := forall refuse a b k ts M n,
  below n M -> gives M a (V_index k) -> shows M b (map enc_type ts) ->
  fits_index k -> fits_size (List.length ts) -> every fits_type ts -> collect (map type_of_native ts) = None ->
  pure (kernel refuse i [a; b]) M n no_row only_allocation.

(* An integer type the model has not has no signedness it knows. *)
Lemma unsigned_machine : forall w s, sign_of s = None -> machine w s = false /\ supported_int w s = false.
Proof.
  intros w [|[|s]] H; try discriminate. unfold supported_int, machine, unbounded.
  cbn [Nat.ltb Nat.leb Nat.eqb]. rewrite !andb_false_r; split; reflexivity.
Qed.

(* An integer type the kernel does not support has no row either. *)
Lemma float_row_from_undecoded : forall refuse a b c k f w s M n,
  below n M -> gives M a (V_index k) -> gives M b (VEnum E_FloatFormat (Z.of_nat f)) -> gives M (RLoc c) (enc_int w s) ->
  fits_index k -> fits_width w -> sign_of s = None ->
  pure (kernel refuse (float_fact_function "float_row_from" 0) [a; b; RLoc c]) M n no_row only_allocation.
Proof.
  intros refuse a b c k f w s M n B A1 A2 A3 K W U. destruct (unsigned_machine w s U) as [Um Us]. references. numerals.
  enter. repeat bind. unfold pure. fact_run. all: try congruence. all: leave; reflexivity.
Qed.
#[local] Hint Resolve float_row_from_undecoded : kernel_specs.

(* A type whose parts the cases name is decoded. *)
Ltac decoded_type C :=
  exfalso;
  repeat match type of C with context [RawFloat ?f] => is_var f; destruct f as [|[|f]]; try lia end; discriminate C.
Lemma float_rows_undecoded : undecoded_without_row (float_fact_function "float_row" 0).
Proof.
  intros refuse a b k ts M n B A Sh K S W C. numerals.
  destruct ts as [|[w s|i us|z us|f|] [|[w' s'|i' us'|z' us'|f'|] [|T'' ts]]]; cbn [every fits_type] in W;
    repeat match goal with H : _ /\ _ |- _ => destruct H end; try discriminate C.
  all: span_parameters; unfold pure.
  all: fact_run.
  all: try solve [leave; reflexivity].
  all: try solve [decoded_type C].
  all: assert (U : sign_of s' = None) by
    (destruct f as [|[|f]]; try lia; destruct (sign_of s') eqn:Es; [cbn in C; rewrite Es in C; discriminate C | reflexivity]).
  all: fact_run.
  all: leave; reflexivity.
Qed.

Lemma int_rows_undecoded : undecoded_without_row (int_fact_function "int_row" 0).
Proof.
  intros refuse a b k ts M n B A Sh K S W C. numerals.
  destruct ts as [|[w s|i us|z us|f|] [|T' ts]]; cbn [every fits_type] in W;
    repeat match goal with H : _ /\ _ |- _ => destruct H end; try discriminate C.
  1: assert (Es : sign_of s = None) by (destruct (sign_of s) eqn:Es; [cbn in C; rewrite Es in C; discriminate C | reflexivity]);
     destruct (unsigned_machine w s Es) as [Um Us].
  all: span_parameters; unfold pure; fact_run.
  all: try congruence. all: leave; reflexivity.
Qed.
