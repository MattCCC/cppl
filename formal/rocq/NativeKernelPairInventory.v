From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxHeapLogic NativeKernelReferenceActivation NativeKernelValueCrossing NativeKernelShiftedParameters NativeKernelConversionMemory NativeKernelCopyConversion NativeKernelArgumentMemory NativeKernelTransferCheck NativeKernelGroupedFunctions NativeKernelValueCut NativeKernelCrossDispatch NativeKernelValueScan NativeKernelEnabledCrossing NativeKernelAutomaticCrossing NativeKernelParameterGroups NativeKernelDividedDispatch NativeKernelDisjointPairs NativeKernelAdjacentReferences NativeKernelPairWidths.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Section Routes.
Variable N : names.
Variable sc : scope.

Definition mixed_pair a b :=
  (resolved_ref N sc a && plain_value N sc b) ||
  (plain_value N sc a && resolved_ref N sc b).
Definition allowed_pair a b :=
  (resolved_ref N sc a && resolved_ref N sc b) || mixed_pair a b.

Lemma pair_kinds : forall a b,
  allowed_pair a b = true <->
  (resolved_ref N sc a = true /\ resolved_ref N sc b = true) \/
  (resolved_ref N sc a = true /\ plain_value N sc b = true) \/
  (plain_value N sc a = true /\ resolved_ref N sc b = true).
Proof. intros. unfold allowed_pair,mixed_pair. now rewrite !orb_true_iff,!andb_true_iff. Qed.

Lemma mixed_neighbour : forall l p r,
  plain_value N sc p = true ->
  forallb (resolved_ref N sc) l = true -> forallb (resolved_ref N sc) r = true ->
  2 <= length (l ++ p::r) ->
  exists before a b after, l ++ p::r = before ++ a::b::after /\ mixed_pair a b = true.
Proof.
  intros l p [|b rest] P L R Len.
  - destruct (rev l) as [|a tail] eqn:Shape.
    + apply (f_equal (@rev param)) in Shape. rewrite rev_involutive in Shape.
      subst l. cbn in Len. lia.
    + assert (Ref : resolved_ref N sc a = true).
      { apply forallb_forall with (x:=a) in L; [assumption|].
        apply in_rev. rewrite Shape. now left. }
      apply (f_equal (@rev param)) in Shape. rewrite rev_involutive in Shape.
      cbn [rev] in Shape. exists (rev tail),a,p,[]. split.
      * rewrite Shape,<- app_assoc. reflexivity.
      * unfold mixed_pair. now rewrite Ref,P.
  - apply andb_true_iff in R as [B _]. exists l,p,b,rest. split; [reflexivity|].
    unfold mixed_pair. rewrite P,B. now rewrite orb_true_r.
Qed.
End Routes.

Definition pair_number f :=
  pair_count (allowed_pair kernel_names (scope_of f)) (fn_params f).
Definition mixed_number f :=
  pair_count (mixed_pair kernel_names (scope_of f)) (fn_params f).

Theorem previous_pair : forall f, reorder_candidate f = true -> 0 < pair_number f.
Proof.
  intros f Previous. unfold pair_number. apply Nat.neq_0_lt_0. intros Zero.
  apply orb_true_iff in Previous as [Cut|Adjacent].
  - unfold cut_signature in Cut. apply andb_true_iff in Cut as [Len Found].
    apply Nat.leb_le in Len.
    destruct (scan_value _ _ _) as [j|] eqn:Hit; [|discriminate].
    apply scan_value_exact in Hit as (l & p & r & Eq & _ & P & L & R).
    rewrite Eq in Len. destruct (mixed_neighbour _ _ _ _ _ P L R Len)
      as (before & a & b & after & Split & Mixed).
    pose proof (proj1 (zero_pairs _ _) Zero before a b after (eq_trans Eq Split)) as Bad.
    unfold allowed_pair in Bad. rewrite Mixed,orb_true_r in Bad. discriminate.
  - unfold adjacent_refs in Adjacent. apply consecutive_exact in Adjacent as (l & a & b & r & Eq & A & B).
    pose proof (proj1 (zero_pairs _ _) Zero l a b r Eq) as Bad.
    unfold allowed_pair in Bad. now rewrite A,B in Bad.
Qed.

Definition pair_candidates :=
  filter (fun e => Nat.ltb 0 (pair_number (snd e))) executable_bodies.
Definition pair_totals :=
  (length pair_candidates,
   length (filter (fun e => Nat.ltb 0 (mixed_number (snd e))) executable_bodies),
   length (filter (fun e => Nat.leb 2 (mixed_number (snd e))) executable_bodies),
   fold_right Nat.add 0 (map (fun e => pair_number (snd e)) executable_bodies)).
Definition new_pairs :=
  filter (fun e => negb (reorder_candidate (snd e))) pair_candidates.

Theorem partition_candidates :
  Permutation pair_candidates (reorder_candidates ++ new_pairs).
Proof.
  unfold new_pairs, pair_candidates, reorder_candidates.
  generalize executable_bodies. intros fs. induction fs as [|[i f] fs IH]; [constructor|].
  cbn [filter snd]. destruct (reorder_candidate f) eqn:Prev.
  - rewrite (proj2 (Nat.ltb_lt _ _) (previous_pair f Prev)). cbn [filter snd app].
    rewrite Prev. now apply perm_skip.
  - destruct (Nat.ltb 0 (pair_number f)); [|assumption].
    cbn [filter snd]. rewrite Prev. cbn [negb].
    eapply Permutation_trans; [apply perm_skip; exact IH|apply Permutation_middle].
Qed.

Example pair_inventory : pair_totals = (91,60,2,100).
Proof. vm_compute. reflexivity. Qed.

Theorem pair_gain : length new_pairs = 16.
Proof.
  pose proof (Permutation_length partition_candidates) as Len. rewrite length_app in Len.
  assert (Count : forall a b c x y z u : nat, a = b + c ->
    (a,x,y,z) = (91,60,2,100) -> (b,u) = (75,11) -> c = 16).
  { intros * Eq F N. injection N as A _. injection F as B _ _ _. lia. }
  pose proof pair_inventory as F. unfold pair_totals in F.
  pose proof combined_inventory as P. unfold combined_counts in P.
  exact (Count _ _ _ _ _ _ _ Len F P).
Qed.
