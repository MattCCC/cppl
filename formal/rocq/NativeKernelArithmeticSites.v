(* Binary integer comparisons, division and representability select seven more
   standalone operands on the scheduled normalization path. *)
From Stdlib Require Import String List Bool Arith ZArith Sorting.Permutation.
From CppL Require Import NativeKernelProgram NativeKernelInterface NativeKernelMemberOrder
  NativeKernelCallSites NativeKernelStandaloneSites NativeKernelTranslationSites
  NativeKernelLiteralOrder NativeKernelDivisionOrder NativeKernelRoundOrder
  NativeKernelListOrder NativeKernelIndexedSites NativeKernelTruthSites NativeKernelFloatSites.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition integer_bodies := [op_at "divide"; op_at "remainder"; arith_id "representability"; arith_id "normalize_primitive"].
Definition integer_site (p : positive * site) := existsb (Pos.eqb (fst p)) integer_bodies.
Definition in_integer_normalization := filter integer_site other_sites.
Definition after_arithmetic := filter (fun p => negb (integer_site p)) other_sites.
Definition numeric_sites := normalization_sites ++ in_integer_normalization.

Theorem arithmetic_partition :
  Permutation standalone_sites (numeric_sites ++ after_arithmetic).
Proof.
  unfold numeric_sites. rewrite <- app_assoc.
  eapply Permutation_trans; [exact float_partition|].
  apply Permutation_app_head. exact (classify_occurrences integer_site other_sites).
Qed.

Example arithmetic_inventory :
  (length numeric_sites, occurrence_counts integer_bodies in_integer_normalization,
   length after_arithmetic, length (filter from_local_body after_arithmetic),
   length (filter from_indexed_body after_arithmetic)) = (37,[1;1;1;4],2,2,0).
Proof. vm_compute. reflexivity. Qed.

Definition last_bodies :=
  [round_id; arith_id "compare_lists"].

Example last_counts : occurrence_counts last_bodies after_arithmetic = [1;1].
Proof. vm_compute. reflexivity. Qed.

Theorem last_callers : forall i p, In (i,p) after_arithmetic -> In i last_bodies.
Proof.
  assert (All : forallb (fun x => existsb (Pos.eqb (fst x)) last_bodies)
    after_arithmetic = true) by (vm_compute; reflexivity).
  intros i p H. apply forallb_forall with (x := (i,p)) in All; [|exact H].
  apply existsb_exists in All as (j & Found & Match).
  apply Pos.eqb_eq in Match. now subst j.
Qed.

Corollary no_integer_caller : forall i p, In (i,p) after_arithmetic -> ~ In i integer_bodies.
Proof. exact (excluded_caller integer_bodies other_sites). Qed.
