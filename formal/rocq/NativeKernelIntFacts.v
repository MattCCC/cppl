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
Lemma int_row_unsupported : forall k w, int_ok w = false -> int_row k [TInt w true] = None.
Proof. intros k w H. destruct k as [|[|[|[|[|[|k]]]]]]; cbn [int_row]; rewrite ?H; reflexivity. Qed.

Lemma int_row_spec : forall refuse a b k ts M n,
  below n M -> gives M a (V_index k) -> shows M b (map enc_ty ts) -> fits_index k -> fits_size (List.length ts) ->
  every ty_fits ts ->
  pure (kernel refuse (ints "int_row" 0) [a; b]) M n (fitting_row (int_row k ts)) only_allocation.
Proof.
  intros refuse a b k ts M n B A Sh K S W. numerals.
  destruct ts as [|T ts]; [|cbn [every] in W; destruct W as [WT W]].
  2: destruct T as [w [|]|i us|U x|F]; destruct ts as [|T' ts].
  all: try match goal with WT : ty_fits (TInt ?w _) |- _ =>
         pose proof WT as Ww; cbn [ty_fits] in Ww; pose proof (value_bounds w (sign_number true)) end.
  all: span_parameters; named_consts; unfold pure; fact_run.
  all: try solve [unfold fits_size in *; cbn [List.length] in *; lia].
  all: try solve [leave; split; [destruct k as [|[|[|[|[|[|k]]]]]]; reflexivity | destruct k as [|[|[|[|[|[|k]]]]]]; exact Logic.I]].
  all: try solve [leave; rewrite int_row_unsupported by (rewrite <- (machine_signed w true); assumption); split; [reflexivity | exact Logic.I]].
  all: try (known_row; row_close).
  all: leave; rewrite int_row_beyond by (unfold int_rows; enumerate k 6 contradicted lia); split; [reflexivity | exact Logic.I].
Qed.
#[export] Hint Resolve int_row_spec : kernel_specs.
