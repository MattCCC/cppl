From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxHeapLogic NativeKernelReferenceActivation NativeKernelValueCrossing NativeKernelShiftedParameters NativeKernelConversionMemory NativeKernelCopyConversion NativeKernelArgumentMemory NativeKernelTransferCheck NativeKernelGroupedFunctions NativeKernelValueCut NativeKernelCrossDispatch NativeKernelValueScan NativeKernelEnabledCrossing NativeKernelAutomaticCrossing NativeKernelParameterGroups NativeKernelDividedDispatch NativeKernelDisjointPairs NativeKernelAdjacentReferences.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Section Partition.
Context {A : Type}.
Variable good : A -> A -> bool.

Fixpoint pair_widths (xs : list A) : list nat :=
  match xs with
  | [] => []
  | a::tail =>
    match tail with
    | [] => [1]
    | b::rest => if good a b then 2 :: pair_widths rest else 1 :: pair_widths tail
    end
  end.

Inductive divides : list A -> list nat -> Prop :=
| no_groups : divides [] []
| one_group a xs ns : divides xs ns -> divides (a::xs) (1::ns)
| two_group a b xs ns : good a b = true -> divides xs ns -> divides (a::b::xs) (2::ns).

Theorem scan_divides : forall xs, divides xs (pair_widths xs).
Proof.
  fix IH 1. intros [|a tail]; [constructor|]. pose proof (IH tail) as Later.
  destruct tail as [|b rest]; [repeat constructor|].
  change (divides (a::b::rest) (if good a b then 2::pair_widths rest else 1::pair_widths (b::rest))).
  destruct (good a b) eqn:Test; [apply two_group; [assumption|apply IH]|now apply one_group].
Qed.

Lemma lengths_total : forall xs ns, divides xs ns -> fold_right Nat.add 0 ns = length xs.
Proof. intros * Parts. induction Parts; cbn; congruence. Qed.

Lemma division_matching : forall xs ns, divides xs ns ->
  pairing good xs (count_occ Nat.eq_dec ns 2).
Proof.
  intros * Parts. induction Parts; cbn [count_occ]; [apply no_pairs|now apply skip_one|now apply use_pair].
Qed.

Theorem scan_maximum : forall xs, count_occ Nat.eq_dec (pair_widths xs) 2 = pair_count good xs.
Proof.
  fix IH 1. intros [|a tail]; [reflexivity|]. pose proof (IH tail) as Later.
  destruct tail as [|b rest]; [reflexivity|].
  rewrite count_cons.
  change (count_occ Nat.eq_dec (if good a b then 2::pair_widths rest else 1::pair_widths (b::rest)) 2 =
    if good a b then S (pair_count good rest) else pair_count good (b::rest)).
  destruct (good a b); [change (S (count_occ Nat.eq_dec (pair_widths rest) 2) = S (pair_count good rest)); now rewrite IH|exact Later].
Qed.

Theorem scan_optimal : forall xs ns, divides xs ns ->
  count_occ Nat.eq_dec ns 2 <= count_occ Nat.eq_dec (pair_widths xs) 2.
Proof.
  intros * Parts. rewrite scan_maximum. apply greatest_pairing. now apply division_matching.
Qed.
End Partition.
