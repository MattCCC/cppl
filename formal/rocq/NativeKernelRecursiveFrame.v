(* Factor direct recursive calls out of the selected frame. Other
   functions, including the body of each premise constructor, still
   execute the captured source. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes Derived FloatFacts IntFacts NativeKernelUnder
  NativeCxxPlatform NativeCxxOperands NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelGuardSelection NativeKernelGuardProducts.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Definition recursive_frame (E : platform) (pick : selection) :
    (list rv -> exec rv) -> rv -> rv -> rv -> rv -> rv -> rv -> rv -> exec rv :=
  ltac:(let src := eval lazy beta iota zeta delta [reordered_guard execution_of_guard guard_group]
           in (reordered_guard pick E) in
        let child := constr:(kernel E (check_function "check_under" 0)) in
        let grouped := eval pattern child in src in
        lazymatch grouped with
        | ?h _ => exact h
        end).

Lemma original_children : forall E pick,
  recursive_frame E pick (kernel E (check_function "check_under" 0)) = reordered_guard pick E.
Proof.
  intros E pick.
  let t := eval unfold recursive_frame in (recursive_frame E pick (kernel E (check_function "check_under" 0))) in
  let t := eval cbv beta in t in exact (@eq_refl _ t).
Qed.

Definition check_frame (E : platform) (pick : selection) (child : list rv -> exec rv)
    (args : list rv) : exec rv :=
  match args with
  | [a; b; c; d; e; f; g] => recursive_frame E pick child a b c d e f g
  | _ => undefined
  end.

Fixpoint check_frames (E : platform) (pick : selection) (height : nat) : list rv -> exec rv :=
  match height with
  | 0 => fun _ => diverge
  | S remaining => check_frame E pick (check_frames E pick remaining)
  end.

Lemma no_frame : forall E pick args s Q X,
  ~ wp (check_frames E pick 0 args) Q X s.
Proof.
  intros E pick args s Q X [o [[d Run] _]].
  specialize (Run d (le_n d)). discriminate.
Qed.
