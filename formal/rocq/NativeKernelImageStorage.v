(* Validate the actual blocks in ownership order. Their address order
   is arbitrary and can include zero extents, gaps, and spare capacity. *)
From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources
  NativeKernelMemoryImage.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.

Definition room_between b rest :=
  (0 <=? base b) && (0 <=? extent b) && (extent b <=? difference_max) &&
  (base b + extent b <=? size_max + 1) && forallb (separate b) rest.

Fixpoint scan_blocks (bs : list block) :=
  match bs with
  | [] => true
  | b::rest => room_between b rest && scan_blocks rest
  end.

Theorem scan_exact : forall bs, scan_blocks bs = true <-> disjoint bs.
Proof.
  induction bs as [|b rest IH].
  - split; [intros; exists []; split; [constructor|cbn; unfold size_max; lia]|reflexivity].
  - cbn [scan_blocks]. rewrite andb_true_iff, IH. unfold room_between.
    rewrite !andb_true_iff, !Z.leb_le, forallb_forall.
    split.
    + intros [[[[[Lo N] S] Hi] Gaps] [cs [P L]]].
      assert (Apart : Forall (fun y => separate b y = true) cs).
      { apply (Permutation_Forall P). now apply Forall_forall. }
      destruct (lay_between cs 0 b L Lo (conj N S) Hi Apart) as [layout [Move Valid]].
      exists layout. split; [eapply Permutation_trans; [apply perm_skip; exact P|exact Move]|exact Valid].
    + intros D. destruct (block_gaps _ _ D) as [Lo [Hi Gaps]].
      destruct (disjoint_extent _ b D (or_introl eq_refl)) as [N S].
      split; [|exact (disjoint_tail _ _ D)].
      exact (conj (conj (conj (conj Lo N) S) Hi) (proj1 (Forall_forall _ _) Gaps)).
Qed.

Definition divisible a p := if a =? 0 then p =? 0 else (p mod a =? 0).
Lemma divisible_exact : forall a p, divisible a p = true <-> (a | p).
Proof.
  intros a p. unfold divisible. destruct (Z.eqb_spec a 0) as [->|NZ].
  - rewrite Z.eqb_eq. split; [intros ->; exists 0; reflexivity|intros [x ->]; lia].
  - rewrite Z.eqb_eq. now apply Z.mod_divide.
Qed.

Definition houses_test E d b :=
  (takes E d <=? extent b) &&
  ((takes E d =? 0) || divisible (alignment_of E d) (base b)) &&
  match d with Text n => Z.of_nat n <=? text_limit E | _ => true end.

Lemma houses_exact : forall E d b, houses_test E d b = true <-> houses E d b.
Proof.
  intros E d b. unfold houses_test, houses.
  rewrite !andb_true_iff, orb_true_iff, Z.leb_le, Z.eqb_eq, divisible_exact.
  destruct d; try rewrite Z.leb_le; tauto.
Qed.

Record image := Image { integers : list (list Z); allocations : list block }.

Definition read_image E low under owners im :=
  matches (reads_field low) (flat_map (scalar_fields under) owners) (integers im) &&
  scan_blocks (allocations im) &&
  matches (houses_test E) (flat_map stored owners) (allocations im).

Theorem image_storage : forall E low under owners im,
  read_image E low under owners im = true ->
  Forall (written low under) owners /\ disjoint (allocations im) /\
  Forall2 (houses E) (flat_map stored owners) (allocations im).
Proof.
  intros E low under owners im. unfold read_image.
  rewrite !andb_true_iff, scan_exact, (matches_exact _ _ _ _ (houses_exact E)).
  intros [[Bytes B] L]. split; [apply bytes_exact; eexists; exact Bytes|exact (conj B L)].
Qed.

Theorem image_exact : forall E low under owners,
  (exists im, read_image E low under owners im = true) <-> native E low under owners.
Proof.
  intros E low under owners. split.
  - intros [im Good]. destruct (image_storage _ _ _ _ _ Good) as [Written Storage].
    split; [exact Written|now exists (allocations im)].
  - intros [W [bs [D H]]]. apply bytes_exact in W as [data R].
    exists (Image data bs). unfold read_image. cbn [integers allocations].
    rewrite !andb_true_iff, scan_exact, (matches_exact _ _ _ _ (houses_exact E)). auto.
Qed.

Theorem image_bounds : forall E low under owners im, read_image E low under owners im = true ->
  sum E (flat_map stored owners) <= total (allocations im) <= size_max + 1 /\
  Forall (fitting E) (flat_map stored owners).
Proof.
  intros E low under owners im R. destruct (image_storage _ _ _ _ _ R) as [_ [D H]].
  split; [split; [exact (housed_total E _ _ H)|now apply disjoint_total]|exact (housed_fitting E _ _ D H)].
Qed.
