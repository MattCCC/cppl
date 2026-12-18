(* Abstract both table calls in a frame which already accepts its
   recursive child. Non-arithmetic cases are independent of both
   targets, so they need only one proof each. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes Derived FloatFacts IntFacts NativeKernelUnder
  NativeCxxPlatform NativeCxxOperands NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelGuardSelection NativeKernelGuardProducts
  NativeKernelRecursiveFrame NativeKernelChildCases.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Definition frame_calls (E : platform) (pick : selection) (child : list rv -> exec rv) :
    (list rv -> exec rv) -> (list rv -> exec rv) ->
    rv -> rv -> rv -> rv -> rv -> rv -> rv -> exec rv :=
  ltac:(let src := eval lazy beta iota zeta delta [recursive_frame] in
          (recursive_frame E pick child) in
        let fp := constr:(kernel E (float_fact_function "float_row" 0)) in
        let ip := constr:(kernel E (int_fact_function "int_row" 0)) in
        let grouped := eval pattern fp, ip in src in
        lazymatch grouped with
        | ?h _ _ => exact h
        end).

Definition open_frame E pick child fp ip (args : list rv) :=
  match args with
  | [a; b; c; d; e; f; g] => frame_calls E pick child fp ip a b c d e f g
  | _ => undefined
  end.

Lemma recover_frame : forall E pick child,
  open_frame E pick child (kernel E (float_fact_function "float_row" 0))
    (kernel E (int_fact_function "int_row" 0)) = check_frame E pick child.
Proof.
  intros E pick child. unfold open_frame, frame_calls. cbv beta. reflexivity.
Qed.

Ltac enter_open_frame :=
  lazymatch goal with
  | |- wp (open_frame ?E ?pick ?child ?fp ?ip ?args) ?Q ?X ?s =>
    let term := eval lazy beta iota zeta delta [open_frame frame_calls]
      in (open_frame E pick child fp ip args) in
    lazymatch term with context [selected pick _ _] =>
      lazymatch term with context [child _] =>
        lazymatch term with context [fp _] =>
          lazymatch term with context [ip _] => change (wp term Q X s) end
        end
      end
    end
  end.
