From Stdlib Require Import String List Bool Arith ZArith Sorting.Permutation.
From CppL Require Import NativeKernelProgram NativeKernelInterface NativeKernelMemberOrder
  NativeKernelCallSites NativeKernelStandaloneSites NativeKernelTranslationSites
  NativeKernelLiteralOrder NativeKernelDivisionOrder NativeKernelRoundOrder
  NativeKernelListOrder NativeKernelIndexedSites NativeKernelTruthSites NativeKernelFloatSites
  NativeKernelArithmeticSites.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(* Partition by captured caller, without inferring reachability from
   a syntactic occurrence or counting it again for each recursive use. *)
Definition rounding_site (p : positive * site) := Pos.eqb (fst p) round_id.
Definition in_finalization := filter rounding_site after_arithmetic.
Definition after_rounding := filter (fun p => negb (rounding_site p)) after_arithmetic.
Definition rounded_sites := numeric_sites ++ in_finalization.

Theorem rounding_partition :
  Permutation standalone_sites (rounded_sites ++ after_rounding).
Proof.
  unfold rounded_sites. rewrite <- app_assoc.
  eapply Permutation_trans; [exact arithmetic_partition|].
  apply Permutation_app_head. exact (classify_occurrences rounding_site after_arithmetic).
Qed.

Example rounding_inventory :
  (length rounded_sites, occurrence_counts last_bodies in_finalization,
   length after_rounding, occurrence_counts last_bodies after_rounding) =
  (36,[1;0],1,[0;1]).
Proof. vm_compute. reflexivity. Qed.

Theorem finalization_caller : forall i p, In (i,p) in_finalization -> i = round_id.
Proof.
  assert (Aux : forall l i p, In (i,p) (filter rounding_site l) -> i = round_id).
  { intros * H. apply filter_In in H as [_ R]. unfold rounding_site in R.
    apply Pos.eqb_eq in R. exact R. }
  exact (Aux after_arithmetic).
Qed.

Theorem remaining_comparison : forall i p, In (i,p) after_rounding -> i = arith_id "compare_lists".
Proof.
  assert (Aux : forall l, (forall i p, In (i,p) l -> In i last_bodies) ->
    forall i p, In (i,p) (filter (fun x => negb (rounding_site x)) l) ->
    i = arith_id "compare_lists").
  { intros l All i p H. apply filter_In in H as [Found Other].
    specialize (All _ _ Found). unfold rounding_site in Other. apply negb_true_iff, Pos.eqb_neq in Other.
    cbn [fst] in Other. destruct All as [Eq|[Eq|[]]]; congruence. }
  exact (Aux after_arithmetic last_callers).
Qed.

Theorem unique_comparison_site : exists p, after_rounding = [(arith_id "compare_lists",p)].
Proof.
  assert (Aux : forall l : list (positive * site), length l = 1 ->
    (forall i p, In (i,p) l -> i = arith_id "compare_lists") ->
    exists p, l = [(arith_id "compare_lists",p)]).
  { intros [|[i p] [|j rest]] Len Only; try discriminate.
    specialize (Only i p (or_introl eq_refl)). now exists p; subst. }
  assert (Len : length after_rounding = 1) by (vm_compute; reflexivity).
  exact (Aux after_rounding Len remaining_comparison).
Qed.
