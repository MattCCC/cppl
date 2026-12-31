(* kernel/src/int_facts.cpp: every row the kernel builds is the model's row
   (IntFacts.int_row), and every other request has none. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelFactSteps NativeKernelIntFactTerms.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

Abbreviation ints name nth := ltac:(function_number "kernel/src/int_facts.cpp" name nth) (only parsing).
Lemma int_row_unsupported : forall k w s, int_ty_ok w s = false -> int_row k [TInt w s] = None.
Proof.
  intros k w s H. pose proof H as M. unfold int_ty_ok in M. apply orb_false_iff in M as [M _].
  destruct s; enumerate k 12 ltac:(cbn [int_row]; rewrite ?H, ?M; reflexivity) ltac:(reflexivity).
Qed.
Lemma int_unsigned : forall w, int_ty_ok w false = int_ok w.
Proof. intros w. unfold int_ty_ok. rewrite andb_false_r, orb_false_r. reflexivity. Qed.

Ltac int_conditions :=
  repeat match goal with
  | D : machine _ (sign_number _) = _ |- _ => rewrite machine_signed in D
  | D : supported_int _ (sign_number _) = _ |- _ => rewrite supported_signed in D
  end;
  try match goal with
  | W : fits_width ?w |- (_ <= Z.of_nat ?w <= _)%Z => unfold fits_width in W; lia
  | T : int_ty_ok ?w true = true |- _ =>
      let N := fresh "Narrow" in
      first [match goal with D : Z.of_nat w = Z.of_nat 1 |- _ =>
               assert (N : Nat.eqb w 1 = true) by (apply Nat.eqb_eq; lia) end
            |match goal with D : Z.of_nat w <> Z.of_nat 1 |- _ =>
               assert (N : Nat.eqb w 1 = false) by (apply Nat.eqb_neq; lia) end]
  end;
  try match goal with H : int_ty_ok ?w false = true |- _ =>
      let I := fresh in pose proof H as I; rewrite int_unsigned in I end.

Lemma int_row_spec : forall refuse a b k ts M n,
  below n M -> gives M a (V_index k) -> shows M b (map enc_ty ts) -> fits_index k -> fits_size (List.length ts) ->
  every ty_fits ts ->
  pure (kernel refuse (ints "int_row" 0) [a; b]) M n (fitting_row (int_row k ts)) only_allocation.
Proof.
  intros refuse a b k ts M n B A Sh K S W. numerals.
  destruct ts as [|T ts]; [|cbn [every] in W; destruct W as [WT W]].
  2: destruct T as [w [|]|i us|U x|F]; destruct ts as [|T' ts].
  all: try match goal with WT : ty_fits (TInt ?w ?s) |- _ =>
         pose proof WT as Ww; cbn [ty_fits] in Ww; pose proof (value_bounds w (sign_number s)) end.
  all: span_parameters; inline_props; named_consts; unfold pure; fact_run.
  all: try solve [unfold fits_size in *; cbn [List.length] in *; lia].
  all: int_conditions.
  all: try solve [leave; rewrite int_row_unsupported by assumption; split; [reflexivity | exact Logic.I]].
  all: try solve [known_row; row_close].
  all: leave; enumerate k 12 ltac:(first [contradicted | split; [reflexivity | exact Logic.I] |
      cbn [int_row]; row_conditions; split; [reflexivity | exact Logic.I] | exfalso; lia])
    ltac:(split; [reflexivity | exact Logic.I]).
Qed.
#[export] Hint Resolve int_row_spec : kernel_specs.
