From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxHeapLogic NativeKernelReferenceActivation NativeKernelValueCrossing NativeKernelShiftedParameters NativeKernelConversionMemory NativeKernelCopyConversion NativeKernelArgumentMemory NativeKernelTransferCheck NativeKernelGroupedFunctions NativeKernelValueCut NativeKernelCrossDispatch NativeKernelValueScan NativeKernelEnabledCrossing NativeKernelAutomaticCrossing NativeKernelParameterGroups NativeKernelDividedDispatch.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Section Disjoint.
Context {A : Type}.
Variable good : A -> A -> bool.

(* Only contiguous pairs can be placed in these two-element groups.
   Skipping an element leaves it to the ordinary one-element group. *)
Inductive pairing : list A -> nat -> Prop :=
| no_pairs : pairing [] 0
| skip_one a xs n : pairing xs n -> pairing (a::xs) n
| use_pair a b xs n : good a b = true -> pairing xs n -> pairing (a::b::xs) (S n).

Fixpoint pair_count (xs : list A) : nat :=
  match xs with
  | [] => 0
  | a::tail =>
    match tail with
    | [] => 0
    | b::rest => if good a b then S (pair_count rest) else pair_count tail
    end
  end.

Lemma count_cons : forall a b xs,
  pair_count (a::b::xs) = if good a b then S (pair_count xs) else pair_count (b::xs).
Proof. reflexivity. Qed.

Lemma count_step : forall xs a,
  pair_count xs <= pair_count (a::xs) <= S (pair_count xs).
Proof.
  induction xs as [|b xs IH]; intros a; [cbn; lia|].
  rewrite count_cons. specialize (IH b). destruct (good a b); lia.
Qed.

Theorem greatest_pairing : forall xs n, pairing xs n -> n <= pair_count xs.
Proof.
  intros * P. induction P as [|a xs n P IH|a b xs n Good P IH].
  - constructor.
  - eapply Nat.le_trans; [exact IH|apply count_step].
  - rewrite count_cons,Good. now apply le_n_S.
Qed.

Theorem realized_pairing : forall xs, pairing xs (pair_count xs).
Proof.
  fix IH 1. intros [|a tail]; [apply no_pairs|].
  pose proof (IH tail) as Later. destruct tail as [|b rest].
  - apply skip_one. apply no_pairs.
  - rewrite count_cons. destruct (good a b) eqn:Test.
    + apply use_pair; [assumption|apply IH].
    + apply skip_one. exact Later.
Qed.

Lemma pair_bound : forall xs n, pairing xs n -> n + n <= length xs.
Proof. intros * P. induction P; cbn [length]; lia. Qed.

Theorem zero_pairs : forall xs, pair_count xs = 0 <->
  forall before a b after, xs = before ++ a::b::after -> good a b = false.
Proof.
  intros xs. split.
  - intros Zero left. revert xs Zero. induction left as [|x left IH]; intros xs Zero a b after ->.
    + cbn [app] in Zero. rewrite count_cons in Zero. now destruct (good a b).
    + cbn [app] in Zero. pose proof (count_step (left ++ a::b::after) x).
      exact (IH (left ++ a::b::after) ltac:(lia) a b after eq_refl).
  - induction xs as [|a xs IH]; intros None; [reflexivity|].
    assert (Tail : pair_count xs = 0).
    { apply IH. intros before u v after Eq. apply (None (a::before) u v after). cbn [app]. now rewrite Eq. }
    destruct xs as [|b xs]; [reflexivity|]. rewrite count_cons, (None [] a b xs eq_refl).
    exact Tail.
Qed.
End Disjoint.
