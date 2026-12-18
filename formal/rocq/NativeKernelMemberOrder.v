From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Normalize Certificate Linear NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinearState NativeKernelLinear.
From CppL Require Import NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeCxxOperandPair
  NativeKernelRowOrder NativeKernelHelperSelection NativeKernelWalkOrder.
From CppL Require Import NativeKernelLinearConstraints.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope exec_scope.
#[local] Unset Lia Cache.

Abbreviation builder_id name := ltac:(function_number "kernel/src/linear.cpp" name 0) (only parsing).

(* Reuse the complete postconditions of member_call_at. Both the
   return and throw continuations are extracted from that definition. *)
Definition member_execution (ds : list definition) (L : core_limits) (G : list ty)
    (N : heap) (n c0 r : nat) (t : rty) (good : value -> Linear.state -> Prop)
    (execution : exec rv) : Prop :=
  ltac:(let src := constr:(fun E i args => member_call_at ds L G E i args N n c0 r t good) in
        let post := eval unfold member_call_at in src in
        lazymatch post with
        | fun _ _ _ => wp _ ?Q ?X ?s => exact (wp execution Q X s)
        end).

Lemma original_member : forall ds L G E i args N n c0 r t good,
  member_execution ds L G N n c0 r t good (kernel E i (RLoc (at_cell c0) :: args)) =
    member_call_at ds L G E i args N n c0 r t good.
Proof. reflexivity. Qed.

Definition bound_body : helper (builder_id "Builder::bound") 3 := ltac:(capture_helper).
Definition outside_body : helper (builder_id "Builder::outside") 3 := ltac:(capture_helper).

Lemma captured_constraints : forall E p a b,
  grouped_body bound_body (@among rv) E [p; a; b] =
    kernel_body E (kernel E) (builder_id "Builder::bound") [p; a; b] /\
  grouped_body outside_body (@among rv) E [p; a; b] =
    kernel_body E (kernel E) (builder_id "Builder::outside") [p; a; b].
Proof. intros. split; apply as_captured; reflexivity. Qed.

Ltac enter_member :=
  unfold member_execution;
  lazymatch goal with
  | |- wp (helper_call ?h ?pick ?E ?args) ?Q ?X ?s =>
    let body := eval lazy beta iota zeta delta [helper_call grouped_body h table_group]
        in (helper_call h pick E args) in
    lazymatch body with context [selected pick _ _] => change (wp body Q X s) end
  end.

Ltac selected_member_step :=
  first [walk_order | lazymatch goal with |- wp _ _ _ _ /\ _ => split | |- True => exact Logic.I end | step].
