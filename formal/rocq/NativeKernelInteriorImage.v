(* Read the actual byte strings and reservations of a subobject
   using the offsets computed on its access path. *)
From Stdlib Require Import List Bool Arith.
From CppL Require Import NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeCxxRepresentation
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelImageSlices NativeKernelInteriorLayout.
Import ListNotations.
Local Open Scope nat_scope.

Definition segment {A B} (pre body : list A) (data : list B) :=
  firstn (length body) (skipn (length pre) data).

Lemma match_segment : forall A B (test : A -> B -> bool) pre body post data,
  matches test (pre ++ body ++ post) data = true ->
  matches test body (segment pre body data) = true.
Proof.
  intros * Read. apply match_cut in Read as [_ Tail]. apply match_cut in Tail as [Here _].
  exact Here.
Qed.

Lemma segment_parts : forall A B (pre body : list A) (data : list B),
  data = firstn (length pre) data ++ segment pre body data ++
    skipn (length body) (skipn (length pre) data).
Proof. intros. unfold segment. now rewrite !firstn_skipn. Qed.

Lemma disjoint_segment : forall A (pre body : list A) bs,
  disjoint bs -> disjoint (segment pre body bs).
Proof.
  intros * D. exact (proj1 (disjoint_cut (length body) _
    (proj2 (disjoint_cut (length pre) _ D)))).
Qed.

Definition view_at under prefix w im :=
  Image (segment (fields_at prefix) (scalar_fields under w) (integers im))
    (segment (needs_at prefix) (stored w) (allocations im)).

Lemma single_image : forall E low under v im,
  read_image E low under [v] im = true <->
  matches (reads_field low) (scalar_fields under v) (integers im) = true /\
  disjoint (allocations im) /\
  matches (houses_test E) (stored v) (allocations im) = true.
Proof.
  intros. unfold read_image. cbn [flat_map]. rewrite !app_nil_r, !andb_true_iff, scan_exact. tauto.
Qed.

Theorem located_image : forall E low under v w prefix im,
  located under v w prefix -> read_image E low under [v] im = true ->
  read_image E low under [w] (view_at under prefix w im) = true.
Proof.
  intros * [[a A] [b B]] Read.
  apply single_image in Read as (Data & D & Storage). apply single_image.
  rewrite A in Data. rewrite B in Storage. split.
  - exact (match_segment _ _ _ _ _ _ _ Data).
  - split; [apply disjoint_segment; exact D|exact (match_segment _ _ _ _ _ _ _ Storage)].
Qed.

Definition path_image under p v w := view_at under (path_prefix under p v) w.

Theorem read_path_image : forall E low under p v w im,
  read_image E low under [v] im = true -> path_get p v = Some w ->
  read_image E low under [w] (path_image under p v w im) = true.
Proof.
  intros * Read Get. exact (located_image _ _ _ _ _ _ _ (locate_path _ _ _ _ Get) Read).
Qed.

Theorem path_block_interval : forall under p v w im,
  exists pre post, allocations im = pre ++ allocations (path_image under p v w im) ++ post.
Proof.
  intros. eexists _,_. apply segment_parts.
Qed.

Theorem path_byte_interval : forall under p v w im,
  exists pre post, integers im = pre ++ integers (path_image under p v w im) ++ post.
Proof.
  intros. eexists _,_. apply segment_parts.
Qed.
