From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require FloatRound FloatEncode FloatOps FloatKernel.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelTerms NativeKernelFactSteps NativeTermOrder NativeKernelFloatValues NativeKernelFloatTermSteps.
From CppL Require Import NativeKernelFloatFold.
From CppL Require Import NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeCxxOrderedReads NativeKernelFloatBasicRows NativeKernelIntFactTerms NativeKernelRowOrder
  NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeKernelHelperSelection NativeCxxOperandPair
  NativeKernelLiteralOrder NativeKernelFloatNormal NativeKernelFloatSchedule NativeKernelRoundingPrimitives NativeKernelRoundingFold NativeKernelRoundedNormal.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

#[local] Unset Lia Cache.

(* The comparison and swap read two element locations.  Prove each index
   leaves the state unchanged, then share the rest of the normalization. *)
#[local] Ltac rounded_term_step ::= first
  [ lazymatch goal with
    | |- wp (selected _ [Operand _ ?a _; Operand _ ?b _] _) _ _ _ =>
      lazymatch a with context [index_any] =>
      lazymatch b with context [index_any] =>
        apply read_orders; cbn [feed_reads act]; cbv beta iota
      end end
    | |- read_then _ _ _ => split; [reflexivity | cbv beta iota]
    end
  | rounded_fold_call | rounded_primitive_call | literal_selection | term_step | progress cbn [spent]].

Theorem add_rounded : forall out ins rnd T t u,
  normalizes_rounded out ins rnd FAdd T [t;u].
Proof. intros out ins rnd T t u. rounded_each T. Qed.

Theorem multiply_rounded : forall out ins rnd T t u,
  normalizes_rounded out ins rnd FMul T [t;u].
Proof. intros out ins rnd T t u. rounded_each T. Qed.

Theorem subtract_rounded : forall out ins rnd T t u,
  normalizes_rounded out ins rnd FSub T [t;u].
Proof. intros out ins rnd T t u. rounded_each T. Qed.

Theorem divide_rounded : forall out ins rnd T t u,
  normalizes_rounded out ins rnd FDiv T [t;u].
Proof. intros out ins rnd T t u. rounded_each T. Qed.
