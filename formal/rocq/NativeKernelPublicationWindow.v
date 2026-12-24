(* Reserve all observed lifetimes together, including allocations
   released before the return and two grants at a reused address. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeCxxPlatform NativeCxxValue NativeCxxMachine
  NativeCxxLogic NativeCxxRepresentation NativeX86Linear NativeKernelImageStorage
  NativeKernelRepresentation NativeKernelLifetimeImage NativeKernelLifetimeCapture
  NativeKernelTableLiveBlocks NativeKernelByteCoverage NativeKernelBufferStacks
  NativeKernelFrameBufferLayers NativeKernelFrameBufferDescent NativeKernelFrameBufferReturn
  NativeKernelFrameBufferStart NativeKernelStackImage NativeKernelPublicFrames
  NativeKernelValidationSpace NativeKernelObjects NativeKernelTrees NativeKernelEncoding
  NativeKernelPublicationSpace NativeKernelPublicationContainers NativeKernelPublicationBuffers
  NativeKernelPublicationStorage NativeKernelPublicationLifetime NativeKernelPublicationRange
  NativeKernelFrameBufferPrefix NativeObligations.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lifetime_image source_layers pops project_stacks.

Definition blocks_at_event x n :=
  let c := request_call x in
  match lifetime_image (machine c) (low_byte_first c) kernel_underlying (owner_objects x)
    (before_trace x ++ firstn n (inside_trace x)) (owner_indices x) (owner_bytes x) with
  | Some (im,extra) => allocations im ++ map snd extra
  | None => []
  end.

Definition observed_blocks x :=
  flat_map (blocks_at_event x) (seq 0 (S (length (inside_trace x)))).
Definition reserved_range x := cover (observed_blocks x).

Lemma event_included : forall x prefix suffix im extra,
  inside_trace x = prefix ++ suffix ->
  let c := request_call x in
  lifetime_image (machine c) (low_byte_first c) kernel_underlying (owner_objects x)
    (before_trace x ++ prefix) (owner_indices x) (owner_bytes x) = Some (im,extra) ->
  incl (allocations im ++ map snd extra) (observed_blocks x).
Proof.
  intros x prefix suffix im extra Eq c Read b InBlock.
  unfold observed_blocks. apply in_flat_map. exists (length prefix). split.
  - apply in_seq. rewrite Eq,length_app. lia.
  - unfold blocks_at_event. rewrite Eq,firstn_app,firstn_all,Nat.sub_diag,app_nil_r.
    unfold c in Read. cbv zeta. rewrite Read. exact InBlock.
Qed.

Definition preserves_events x m image :=
  let c := request_call x in
  exists im, forall prefix suffix, inside_trace x = prefix ++ suffix ->
    exists extra, lifetime_image (machine c) (low_byte_first c) kernel_underlying
      (owner_objects x) (before_trace x ++ prefix) (owner_indices x) (owner_bytes x) = Some (im,extra) /\
      forall b, In b (allocations im ++ map snd extra) -> forall z, contains_byte b z ->
        stack_words image (containing_word z) = m (containing_word z).

Theorem protects_history : forall x E M G H cl ca m im, live_publication x ->
  installed E M G H cl ca (reserved_range x) m im -> preserves_events x m im.
Proof.
  intros * [owners History] Built. exists owners. intros prefix suffix Cut.
  destruct (History prefix suffix Cut) as (extra & Read & Good & _).
  exists extra. split;[exact Read|].
  exact (projection_preserves_all _ _ _ _ _ _ _ _ _ Built _
    (event_included _ _ _ _ _ Cut Read) Good).
Qed.

Lemma placed_image : forall E M G cap bs m,
  placed E M G [] cap 0 bs -> data_words m -> room_for_stacks E bs cap 0 = true ->
  exists im, installed E M G [] cap 0 bs m im.
Proof.
  intros * Place W Room. unfold placed in Place. rewrite Room in Place.
  destruct (Place m W) as [im [Built _]]. now exists im.
Qed.

Definition prefix_image E x cap m old s ts :=
  let bs := reserved_range x in
  exists im, installed E (memory s) (scope_after ts []) [] cap 0 bs m im /\
    stable_image (first_header bs) old im /\ preserves_events x m im /\
    wp (pops (pop_source E) (length ts))
      (fun t _ => project_stacks E (memory t) [] [] cap 0 (first_header bs)
        (second_header bs) bs m = Some old)
      (fun _ _ => False) s.

Lemma prefix_restored : forall E x cap M m old s ts, live_publication x ->
  data_words m -> room_for_stacks E (reserved_range x) cap 0 = true ->
  installed E M [] [] cap 0 (reserved_range x) m old ->
  retained E M s cap ts (reserved_range x) -> prefix_image E x cap m old s ts.
Proof.
  intros * History W Room First (_ & [Place _] & Stable & Pop).
  destruct (placed_image _ _ _ _ _ _ Place W Room) as [im Built].
  exists im. split;[exact Built|]. split;[exact (Stable _ _ _ First Built)|].
  split;[exact (protects_history _ _ _ _ _ _ _ _ _ History Built)|].
  eapply wp_mono;[exact Pop| |].
  - intros t z [_ Restore]. exact (eq_trans (Restore _ _ _ _) (proj1 First)).
  - intros t ex Bad. exact Bad.
Qed.

Definition fixed_placement x E ts Q :=
  let P := quantified ts Q in
  let cap := binder_peak (native_of_prop P) in
  let M := spare_heap cap P in let bs := reserved_range x in
  (room_for_stacks E bs cap 0 = true ->
    forall m, data_words m -> exists old, installed E M [] [] cap 0 bs m old /\
      preserves_events x m old /\
      wp (source_layers E ts (input_slot 4))
        (fun s _ => prefix_image E x cap m old s ts)
        (fun s _ => exists prefix T rest, ts = prefix ++ T :: rest /\
          prefix_image E x cap m old s prefix)
        (State M 5)) /\
  (room_for_stacks E bs cap 0 = false -> (size_max < upper_limit E bs cap 0)%Z).

Theorem place_once : forall x E l h q V ts Q, live_publication x ->
  buffered E l h q V ts Q (reserved_range x) -> fixed_placement x E ts Q.
Proof.
  intros * History [[Place _] Run].
  split;[|exact (proj1 (Z.leb_gt _ _))].
  intros Room m W. destruct (placed_image _ _ _ _ _ _ Place W Room) as [old First].
  exists old. split;[exact First|]. split;[exact (protects_history _ _ _ _ _ _ _ _ _ History First)|].
  eapply wp_mono;[exact Run| |].
  - intros s r [Kept _]. exact (prefix_restored _ _ _ _ _ _ _ _ History W Room First Kept).
  - intros s d (prefix & T & rest & es & Eq & Kept & _).
    exists prefix,T,rest. exact (conj Eq (prefix_restored _ _ _ _ _ _ _ _ History W Room First Kept)).
Qed.

Theorem single_reservation : forall x,
  stored_publication (request_call x) -> live_publication x ->
  let c := request_call x in
  exists ts Q e, goal c = native_of_prop (quantified ts Q) /\
    peel (quantified ts Q) (evidence c) (S (max_term_depth (limits c))) = (ts,Q,e) /\
    fixed_placement x (machine c) ts Q.
Proof.
  intros x (ts & Q & e & N & l & w & ctx & q & k & lim & g & m & result & gl & ga & last & a &
    Goal & _ & Peel & _ & _ & _ & _ & _ & _ & _ & _ & _ & Reserve) Live c.
  exists ts,Q,e. split;[exact Goal|]. split;[exact Peel|].
  exact (place_once _ _ _ _ _ _ _ _ Live (Reserve (reserved_range x) (cover_valid _))).
Qed.
