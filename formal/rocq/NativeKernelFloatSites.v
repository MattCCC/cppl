(* Standalone sites in the floating normalizer and fold. This is
   a partition by resolved caller. It counts source occurrences,
   independently of the number of visits to a recursive proof node. *)
From Stdlib Require Import String List Bool Arith ZArith Sorting.Permutation.
From CppL Require Import NativeKernelProgram NativeKernelInterface NativeKernelMemberOrder
  NativeKernelCallSites NativeKernelStandaloneSites NativeKernelTranslationSites
  NativeKernelLiteralOrder NativeKernelDivisionOrder NativeKernelRoundOrder
  NativeKernelListOrder NativeKernelIndexedSites NativeKernelTruthSites.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition floating_bodies := [literal_fold; float_term_function "normalize_float_primitive" 0].
Definition float_site (p : positive * site) := existsb (Pos.eqb (fst p)) floating_bodies.
Definition in_float_normalization := filter float_site outside_conditions.
Definition other_sites := filter (fun p => negb (float_site p)) outside_conditions.
Definition normalization_sites := schedule_sites ++ in_float_normalization.

Theorem float_partition :
  Permutation standalone_sites (normalization_sites ++ other_sites).
Proof.
  unfold normalization_sites. rewrite <- app_assoc.
  eapply Permutation_trans; [exact condition_partition|].
  apply Permutation_app_head. exact (classify_occurrences float_site outside_conditions).
Qed.

Example float_inventory :
  (length normalization_sites, occurrence_counts floating_bodies in_float_normalization,
   length other_sites, length (filter from_local_body other_sites),
   length (filter from_indexed_body other_sites)) = (28,[9;1],15,11,4).
Proof. vm_compute. reflexivity. Qed.

Definition other_bodies :=
  [op_at "divide"; op_at "remainder"; round_id; arith_id "compare_lists";
   arith_id "representability"; arith_id "normalize_primitive"] ++ rendering_bodies.

Example other_counts : occurrence_counts other_bodies other_sites = [1;1;1;1;1;4;1;5].
Proof. vm_compute. reflexivity. Qed.

Theorem other_callers : forall i p, In (i,p) other_sites -> In i other_bodies.
Proof.
  assert (All : forallb (fun x => existsb (Pos.eqb (fst x)) other_bodies)
    other_sites = true) by (vm_compute; reflexivity).
  intros i p H. apply forallb_forall with (x := (i,p)) in All; [|exact H].
  apply existsb_exists in All as (j & Found & Match).
  apply Pos.eqb_eq in Match. now subst j.
Qed.

Lemma excluded_caller : forall bodies sites i (p : site),
  In (i,p) (filter (fun x => negb (existsb (Pos.eqb (fst x)) bodies)) sites) ->
  ~ In i bodies.
Proof.
  intros bodies sites i p H Member.
  rewrite filter_In in H. destruct H as [_ Test].
  apply negb_true_iff in Test.
  assert (Hit : existsb (Pos.eqb i) bodies = true).
  { apply existsb_exists. exists i. split; [exact Member|apply Pos.eqb_refl]. }
  cbn [fst] in Test. rewrite Hit in Test. discriminate.
Qed.

Corollary no_floating_caller : forall i p, In (i,p) other_sites -> ~ In i floating_bodies.
Proof. exact (excluded_caller floating_bodies outside_conditions). Qed.
