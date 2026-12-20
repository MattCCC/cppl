(* The physical plan is made against the entire image. Project it
   onto any argument after accounting for enclosing objects, earlier
   temporaries and the full interior path. *)
From Stdlib Require Import List Bool Arith.
From CppL Require Import NativeCxxValue NativeCxxMachine NativeCxxRepresentation
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelImageSlices
  NativeKernelInteriorImage NativeKernelArgumentImage NativeKernelArgumentSlices
  NativeKernelNodePacking NativeKernelImagePacking NativeKernelPhysicalNodes
  NativeKernelStackPlacement.
Import ListNotations.
Local Open Scope nat_scope.

Definition contained {A} (parent child : list A) :=
  exists pre post, parent = pre ++ child ++ post.
Definition contains_image parent child :=
  contained (integers parent) (integers child) /\ contained (allocations parent) (allocations child).

Lemma contained_twice : forall A (xs ys zs : list A),
  contained xs ys -> contained ys zs -> contained xs zs.
Proof.
  intros * (a & b & E) (c & d & F).
  exists (a ++ c),(d ++ b). rewrite E, F. now rewrite !app_assoc.
Qed.

Lemma nested_images : forall parent child leaf,
  contains_image parent child -> contains_image child leaf -> contains_image parent leaf.
Proof.
  intros * [I B] [J C]. split; eapply contained_twice; eassumption.
Qed.

Lemma subimage_contained : forall under pre owners im,
  contains_image im (subimage under pre owners im).
Proof.
  intros. split.
  - exact (ex_intro _ _ (ex_intro _ _
      (segment_parts _ _ (flat_map (scalar_fields under) pre)
        (flat_map (scalar_fields under) owners) (integers im)))).
  - exact (ex_intro _ _ (ex_intro _ _
      (segment_parts _ _ (flat_map stored pre) (flat_map stored owners) (allocations im)))).
Qed.

Lemma borrowed_contained : forall under M p im v sub,
  borrowed_image under M p im = Some (v,sub) -> contains_image im sub.
Proof.
  intros * Got. unfold borrowed_image in Got.
  destruct (lookup (root p) M) as [c|]; [|discriminate].
  destruct (current p c); [|discriminate].
  destruct (path_get (path p) (contents c)) as [w|]; [|discriminate].
  injection Got as <- <-.
  eapply nested_images; [apply subimage_contained|].
  split; [apply path_byte_interval|apply path_block_interval].
Qed.

Theorem argument_contained : forall under M pre r im v sub,
  argument_image under M pre r im = Some (v,sub) -> contains_image im sub.
Proof.
  intros * Got. destruct r.
  - injection Got as <- <-. apply subimage_contained.
  - eapply borrowed_contained. exact Got.
  - eapply borrowed_contained. exact Got.
Qed.

Theorem argument_placement : forall E under M pre r im v sub n ps,
  disjoint (allocations im) -> argument_image under M pre r im = Some (v,sub) ->
  place_nodes E (allocations im) n = Some ps ->
  length ps = n /\ physical E (allocations sub) ps.
Proof.
  intros * D Got Plan. destruct (place_nodes_sound _ _ _ _ Plan) as [Len Places].
  pose proof (proj1 (layout_placement _ _ _ D) Places) as Whole.
  destruct (argument_contained _ _ _ _ _ _ _ Got) as [_ (xs & ys & Layout)].
  rewrite Layout in Whole. exact (conj Len (slice_physical _ _ _ _ _ Whole)).
Qed.

Theorem argument_exhausted : forall E under M pre r im v sub n,
  disjoint (allocations im) -> argument_image under M pre r im = Some (v,sub) ->
  place_nodes E (allocations sub) n = None -> place_nodes E (allocations im) n = None.
Proof.
  intros * D Got Empty. destruct (argument_contained _ _ _ _ _ _ _ Got) as [_ (xs & ys & Layout)].
  rewrite Layout in D |- *. exact (smaller_exhausted _ _ _ _ _ D Empty).
Qed.
