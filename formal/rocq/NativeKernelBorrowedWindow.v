(* Compute positions inside the entire caller image. An enclosing
   object may contribute both scalar observations and allocation
   requests before the borrowed field, in different quantities. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeCxxValue NativeCxxMachine NativeCxxRepresentation
  NativeKernelObjectMatch NativeKernelMemoryImage NativeKernelImageStorage
  NativeKernelImageSlices NativeKernelInteriorLayout NativeKernelInteriorImage NativeKernelStackOwners
  NativeKernelArgumentImage NativeKernelArgumentSlices NativeKernelExpressionImage.
Import ListNotations.
Local Open Scope nat_scope.

Lemma slice_nested : forall A (data : list A) start n pos count,
  pos + count <= n ->
  firstn count (skipn pos (firstn n (skipn start data))) =
    firstn count (skipn (start + pos) data).
Proof.
  intros A data start n pos count Room.
  replace (start + pos) with (pos + start) by lia.
  rewrite <- skipn_skipn. generalize (skipn start data) as xs.
  revert n Room. induction pos as [|pos IH]; intros n Room xs.
  - cbn [skipn]. rewrite firstn_firstn, Nat.min_l by lia. reflexivity.
  - destruct n; [lia|]. destruct xs as [|x xs].
    + now rewrite !firstn_nil.
    + cbn [skipn firstn]. apply IH. lia.
Qed.

Definition field_offsets under pre p v :=
  let prefix := path_prefix under p v in
  (scalar_count under pre + length (fields_at prefix),
   block_count pre + length (needs_at prefix)).

Definition borrowed_offsets under M p :=
  match lookup (root p) M with
  | None => None
  | Some c =>
      if current p c then
        option_map (fun _ => field_offsets under (before_cell (root p) M) (path p) (contents c))
          (path_get (path p) (contents c))
      else None
  end.

Definition section_at under offsets v im :=
  Image (firstn (length (scalar_fields under v)) (skipn (fst offsets) (integers im)))
    (window (allocations im) (snd offsets) (length (stored v))).

Theorem field_section : forall under pre p v w im,
  path_get p v = Some w ->
  path_image under p v w (subimage under pre [v] im) =
  section_at under (field_offsets under pre p v) w im.
Proof.
  intros * Get. destruct (locate_path under p v w Get) as [[a Fields] [b Needs]].
  unfold path_image, view_at, section_at, field_offsets, segment, window.
  cbn [subimage prefix_image suffix_image integers allocations fst snd].
  f_equal.
  - apply slice_nested. unfold scalar_count. cbn [flat_map]. rewrite app_nil_r, Fields, !length_app. lia.
  - apply slice_nested. unfold block_count. cbn [flat_map]. rewrite app_nil_r, Needs, !length_app. lia.
Qed.

Lemma offsets_fetch : forall under M p,
  borrowed_offsets under M p = None <-> fetch M p = None.
Proof.
  intros. unfold borrowed_offsets, fetch.
  destruct (lookup (root p) M) as [c|]; [|split; reflexivity].
  destruct (current p c); [|split; reflexivity].
  destruct (path_get (path p) (contents c)); cbn [option_map]; split; congruence.
Qed.

Theorem section_borrowed : forall under M p im v sub,
  borrowed_image under M p im = Some (v,sub) <->
  fetch M p = Some v /\ exists pair,
    borrowed_offsets under M p = Some pair /\ sub = section_at under pair v im.
Proof.
  intros. unfold borrowed_image, fetch, borrowed_offsets.
  destruct (lookup (root p) M) as [c|]; [|split; [discriminate|intros [H _]; discriminate]].
  destruct (current p c); [|split; [discriminate|intros [H _]; discriminate]].
  destruct (path_get (path p) (contents c)) as [w|] eqn:Found; cbn [option_map].
  - rewrite (field_section _ _ _ _ _ _ Found). split.
    + intros H. injection H as <- <-. split; [reflexivity|]. eexists. auto.
    + intros [Eq [pair [Pos View]]]. injection Eq as ->. injection Pos as <-. now subst sub.
  - split; [discriminate|intros [H _]; discriminate].
Qed.

Corollary section_bounds : forall E low under M args im p v pos,
  read_image E low under (owners_of M args) im = true ->
  fetch M p = Some v -> borrowed_offsets under M p = Some pos ->
  fst pos + length (scalar_fields under v) <= length (integers im) /\
  snd pos + length (stored v) <= length (allocations im).
Proof.
  intros * Read Get At. unfold borrowed_offsets in At. unfold fetch in Get.
  destruct (lookup (root p) M) as [c|] eqn:Owner; [|discriminate].
  destruct (current p c); [|discriminate]. rewrite Get in At. injection At as <-.
  unfold field_offsets. cbn [fst snd].
  destruct (locate_path under _ _ _ Get) as [[a Fields] [b Needs]].
  destruct (image_lengths _ _ _ _ _ Read) as [I B]. rewrite <- I, <- B.
  unfold owners_of. rewrite (split_cells _ _ _ Owner).
  unfold scalar_count, block_count. rewrite !flat_map_app. cbn [flat_map].
  rewrite Fields, Needs, !length_app. split; lia.
Qed.
