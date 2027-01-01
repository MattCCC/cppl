(* Partition by resolved caller. A helper reached twice by one
   nonlinear condition still contributes each direct site only once. *)
From Stdlib Require Import String List Bool Arith ZArith Sorting.Permutation.
From CppL Require Import NativeKernelProgram NativeKernelInterface NativeKernelMemberOrder
  NativeKernelCallSites NativeKernelStandaloneSites NativeKernelTranslationSites
  NativeKernelLiteralOrder NativeKernelDivisionOrder NativeKernelRoundOrder
  NativeKernelListOrder NativeKernelIndexedSites.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition condition_bodies := [builder_id "Builder::unbounded"; builder_id "Builder::outside"].
Definition in_condition (p : positive * site) := existsb (Pos.eqb (fst p)) condition_bodies.

Definition condition_sites := filter in_condition outside_translation.
Definition outside_conditions := filter (fun p => negb (in_condition p)) outside_translation.
Definition schedule_sites := filter in_typed_branch standalone_sites ++ translation_sites ++ condition_sites.

Theorem condition_partition :
  Permutation standalone_sites (schedule_sites ++ outside_conditions).
Proof.
  unfold schedule_sites. rewrite <- !app_assoc.
  eapply Permutation_trans; [exact translation_partition|].
  apply Permutation_app_head, Permutation_app_head.
  exact (classify_occurrences in_condition outside_translation).
Qed.

Example condition_inventory :
  (length schedule_sites, occurrence_counts condition_bodies condition_sites,
   length outside_conditions, length (filter from_local_body outside_conditions),
   length (filter from_indexed_body outside_conditions)) =
    (18,[1;1],25,20,5).
Proof. vm_compute. reflexivity. Qed.

Definition remaining_helpers :=
  [literal_fold; op_at "divide"; op_at "remainder"; round_id;
   arith_id "compare_lists"; arith_id "representability"] ++ rendering_bodies.

Definition remaining_normalizers :=
  [arith_id "normalize_primitive"; float_term_function "normalize_float_primitive" 0].

Example remaining_occurrences :
  (occurrence_counts remaining_helpers outside_conditions,
   occurrence_counts remaining_normalizers outside_conditions) = ([9;1;1;1;1;1;1;5],[4;1]).
Proof. vm_compute. reflexivity. Qed.

Lemma remaining_callers : forall i p, In (i,p) outside_conditions ->
  In i (remaining_helpers ++ remaining_normalizers).
Proof.
  assert (All : forallb (fun x => existsb (Pos.eqb (fst x))
    (remaining_helpers ++ remaining_normalizers)) outside_conditions = true)
    by (vm_compute; reflexivity).
  intros i p H. apply forallb_forall with (x := (i,p)) in All; [|exact H].
  apply existsb_exists in All as (j & Found & Match).
  apply Pos.eqb_eq in Match. now subst j.
Qed.

Theorem no_remaining_builder : forall i p, In (i,p) outside_conditions ->
  ~ In i (translated_bodies ++ condition_bodies).
Proof.
  intros i p H. pose proof (remaining_callers i p H) as Member.
  assert (Disjoint : forallb (fun k => negb (existsb (Pos.eqb k)
    (translated_bodies ++ condition_bodies))) (remaining_helpers ++ remaining_normalizers) = true)
    by (vm_compute; reflexivity).
  apply forallb_forall with (x := i) in Disjoint; [|exact Member]. apply negb_true_iff in Disjoint.
  intros Bad. assert (Hit : existsb (Pos.eqb i) (translated_bodies ++ condition_bodies) = true).
  { apply existsb_exists. exists i. split; [exact Bad|apply Pos.eqb_refl]. }
  congruence.
Qed.
