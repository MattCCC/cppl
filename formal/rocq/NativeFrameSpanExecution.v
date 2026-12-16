(* A source-level FrameBuffer -> span conversion has no ownership transfer.
   Model the borrowed range by its existing allocation/element identities,
   then read every element from the backing allocation. In particular a
   capacity bound alone cannot authorize an element read. The empty range
   performs no pointer access. This is a conservative admitted range model:
   it does not grant validity to arbitrary C++ pointer arithmetic or aliases. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeExecution NativeOwnedStorage NativeMemoryAccess
  NativeAllocatorBridge NativeContainers NativeVectorAllocation
  NativeAllocatedVectorLifetime NativeFrameBuffer.
Import ListNotations.
Local Open Scope nat_scope.

Fixpoint capture_frame_range {A} (v : allocated_vector A) start count
    : option (list allocated_reference) :=
  match count with
  | O => Some []
  | S k => match borrow_allocated v start, capture_frame_range v (S start) k with
      | Some r, Some rs => Some (r::rs)
      | _, _ => None end
  end.
Fixpoint read_frame_range {A} (v : allocated_vector A) (rs : list allocated_reference)
    : option (list A) :=
  match rs with
  | [] => Some []
  | r::rest => match read_allocated r v with
      | Returned _ x => option_map (cons x) (read_frame_range v rest)
      | _ => None end
  end.
Definition capture_frame_span {A} (v : allocated_vector A) :=
  capture_frame_range v 0 (vector_size (av_values v)).
Definition read_frame_span {A} (v : allocated_vector A) : option (list A) :=
  match capture_frame_span v with
  | Some rs => read_frame_range v rs
  | None => None end.

Lemma nonempty_vector_allocation : forall A abi tag (v : allocated_vector A),
  vector_allocation_wf abi tag v -> 0 < vector_size (av_values v) ->
  exists token, current_allocation v = Some token.
Proof.
  intros A abi tag v [[Size _] [_ [_ [Rep _]]]] N.
  unfold current_allocation. destruct (av_owner v) as [owner|] eqn:O;
    try rewrite O in Rep.
  - destruct Rep as [_ [_ [token [base [Own _]]]]].
    unfold owns in Own. rewrite Own. eauto.
  - lia.
Qed.
Lemma borrow_frame_entry_exact : forall A abi tag (v : allocated_vector A) i stamp x,
  vector_allocation_wf abi tag v ->
  nth_error (vector_entries (av_values v)) i = Some (stamp,x) ->
  exists r, borrow_allocated v i = Some r /\ read_allocated r v = Returned v x /\
    reference_index (allocated_ref_element r) = i /\
    reference_stamp (allocated_ref_element r) = stamp.
Proof.
  intros A abi tag v i stamp x W N.
  assert (B : i < vector_size (av_values v)).
  { unfold vector_size. apply nth_error_Some. rewrite N. discriminate. }
  destruct (nonempty_vector_allocation A abi tag v W ltac:(lia)) as [token Token].
  destruct (allocated_payload_exact A abi tag v token W Token) as [Payload [base Layout]].
  unfold borrow_allocated, vector_borrow. rewrite Token, N.
  eexists. split; [reflexivity|]. split; [|split; reflexivity].
  unfold read_allocated. cbn [allocated_ref_token allocated_ref_element].
  rewrite Token, Nat.eqb_refl, Payload, Layout.
  unfold vector_read_reference. cbn [reference_vector reference_epoch reference_index reference_stamp].
  now rewrite !Nat.eqb_refl, N, Nat.eqb_refl.
Qed.
Lemma skipn_entry_head : forall A (xs : list A) i x,
  nth_error xs i = Some x -> skipn i xs = x :: skipn (S i) xs.
Proof.
  intros A xs. induction xs as [|y ys IH]; intros [|i] x N; cbn in *;
    try discriminate; [now inversion N|now apply IH].
Qed.
Theorem capture_frame_range_exact : forall A abi tag (v : allocated_vector A) count start,
  vector_allocation_wf abi tag v -> start + count <= vector_size (av_values v) ->
  exists rs, capture_frame_range v start count = Some rs /\
    read_frame_range v rs = Some (firstn count (skipn start (vector_values (av_values v)))) /\
    List.length rs = count /\ map (fun r => reference_index (allocated_ref_element r)) rs = seq start count.
Proof.
  intros A abi tag v count. induction count as [|count IH]; intros start W Bound.
  - exists []. repeat split; reflexivity.
  - assert (B : start < List.length (vector_entries (av_values v)))
      by (unfold vector_size in Bound; lia).
    destruct (nth_error (vector_entries (av_values v)) start) as [[stamp x]|] eqn:N.
    2:{ apply nth_error_None in N. lia. }
    destruct (borrow_frame_entry_exact A abi tag v start stamp x W N)
      as [r [Borrow [Read [Index Stamp]]]].
    destruct (IH (S start) W ltac:(lia)) as [rs [Capture [Reads [Len Indices]]]].
    exists (r::rs). cbn [capture_frame_range read_frame_range]. rewrite Borrow, Capture, Read, Reads.
    split; [reflexivity|]. split.
    + unfold vector_values. assert (H : nth_error (map snd (vector_entries (av_values v))) start = Some x)
        by (rewrite nth_error_map, N; reflexivity).
      rewrite (skipn_entry_head _ _ _ _ H). reflexivity.
    + simpl. now rewrite Len, Index, Indices.
Qed.
Theorem frame_span_exact : forall A abi tag (v : allocated_vector A),
  vector_allocation_wf abi tag v -> read_frame_span v = Some (vector_values (av_values v)).
Proof.
  intros A abi tag v W. unfold read_frame_span, capture_frame_span.
  destruct (capture_frame_range_exact A abi tag v (vector_size (av_values v)) 0 W ltac:(lia))
    as [rs [Capture [Read _]]]. rewrite Capture, Read. cbn [skipn].
  assert (Len : List.length (vector_values (av_values v)) = vector_size (av_values v))
    by (unfold vector_values, vector_size; apply length_map).
  rewrite <- Len at 1. now rewrite firstn_all.
Qed.
Theorem captured_range_length : forall A (v : allocated_vector A) count start rs,
  capture_frame_range v start count = Some rs -> List.length rs = count.
Proof.
  intros A v count. induction count as [|n IH]; intros start rs E; cbn [capture_frame_range] in E.
  - inversion E; reflexivity.
  - destruct (borrow_allocated v start), (capture_frame_range v (S start) n) eqn:R;
      try discriminate. inversion E; subst rs. simpl. f_equal. eapply IH; exact R.
Qed.
Theorem range_read_length : forall A (v : allocated_vector A) rs xs,
  read_frame_range v rs = Some xs -> List.length xs = List.length rs.
Proof.
  intros A v rs. induction rs as [|r rs IH]; intros xs E; cbn [read_frame_range] in E.
  - inversion E; reflexivity.
  - destruct (read_allocated r v); try discriminate.
    destruct (read_frame_range v rs) eqn:R; try discriminate. inversion E; subst xs.
    simpl. f_equal. apply IH. reflexivity.
Qed.
Theorem range_read_every_element : forall A (v : allocated_vector A) rs xs,
  read_frame_range v rs = Some xs ->
  forall i r, nth_error rs i = Some r ->
    exists s x, nth_error xs i = Some x /\ read_allocated r v = Returned s x.
Proof.
  intros A v rs. induction rs as [|r rs IH]; intros xs E i q Q;
    cbn [read_frame_range] in E.
  - destruct i; discriminate.
  - destruct (read_allocated r v) as [s x|s ex| |] eqn:Read; try discriminate.
    destruct (read_frame_range v rs) as [ys|] eqn:R; try discriminate.
    inversion E; subst xs. destruct i as [|i]; simpl in Q |- *.
    + inversion Q; subst q. eauto.
    + eapply IH; [reflexivity|exact Q].
Qed.
Theorem range_read_only_live : forall A abi tag (v : allocated_vector A) rs xs,
  vector_allocation_wf abi tag v -> read_frame_range v rs = Some xs ->
  forall i r, nth_error rs i = Some r ->
    exists x, nth_error xs i = Some x /\
      current_allocation v = Some (allocated_ref_token r) /\
      vector_read_reference (allocated_ref_element r) (av_values v) = Returned (av_values v) x.
Proof.
  intros A abi tag v rs xs W Read i r N.
  destruct (range_read_every_element A v rs xs Read i r N) as [s [x [X E]]].
  apply (read_allocated_projects A abi tag v s r x W) in E as [_ [Token Value]].
  exists x. auto.
Qed.
Theorem range_read_rejects_dead_element : forall A (v : allocated_vector A) rs r,
  In r rs -> read_allocated r v = Undefined -> read_frame_range v rs = None.
Proof.
  intros A v rs. induction rs as [|q rs IH]; intros r I Dead; [contradiction|].
  cbn [read_frame_range]. destruct I as [->|I].
  - now rewrite Dead.
  - destruct (read_allocated q v); try reflexivity. now rewrite (IH r I Dead).
Qed.
Theorem range_read_retired : forall A (v : allocated_vector A) r rs,
  read_frame_range (allocated_retire v) (r::rs) = None.
Proof. intros. cbn [read_frame_range]. now rewrite read_retired_undefined. Qed.
Theorem range_read_relocated : forall A (v : allocated_vector A) token r rs,
  current_allocation v = Some token -> token <> allocated_ref_token r ->
  read_frame_range v (r::rs) = None.
Proof.
  intros A v token r rs Current Fresh. cbn [read_frame_range].
  now rewrite (read_relocated_undefined A v r token Current Fresh).
Qed.
Theorem range_read_no_wrong_stamp : forall A abi tag (v : allocated_vector A) rs r x i stamp,
  vector_allocation_wf abi tag v -> In r rs -> reference_index (allocated_ref_element r) = i ->
  nth_error (vector_entries (av_values v)) i = Some (stamp,x) ->
  stamp <> reference_stamp (allocated_ref_element r) -> read_frame_range v rs = None.
Proof.
  intros A abi tag v rs r x i stamp W I Index N Different.
  apply range_read_rejects_dead_element with (r:=r); [exact I|].
  unfold read_allocated. destruct (current_allocation v) as [token|] eqn:Token; [|reflexivity].
  destruct (token =? allocated_ref_token r); [|reflexivity].
  destruct (allocated_payload_exact A abi tag v token W Token) as [Payload [base Layout]].
  rewrite Payload, Layout. unfold vector_read_reference.
  destruct (_ && _); [|reflexivity]. rewrite Index, N.
  apply Nat.eqb_neq in Different. now rewrite Different.
Qed.

(* Binding to the actual captured FrameBuffer declaration. No alternate
   parser or arbitrary source-to-native correspondence is assumed. *)
Definition execute_frame_span_source {A} src (v : allocated_vector A) :=
  if compile_frame_buffer src then read_frame_span v else None.
Theorem source_frame_span_exact : forall A src abi tag (v : allocated_vector A),
  compile_frame_buffer src = true -> vector_allocation_wf abi tag v ->
  execute_frame_span_source src v = Some (vector_values (av_values v)).
Proof. intros. unfold execute_frame_span_source. rewrite H. eapply frame_span_exact; eauto. Qed.
Theorem source_frame_span_refuses_change : forall A src (v : allocated_vector A),
  src <> frame_buffer_source -> execute_frame_span_source src v = None.
Proof.
  intros. unfold execute_frame_span_source. destruct (compile_frame_buffer src) eqn:E; [|reflexivity].
  apply frame_buffer_source_exact in E. contradiction.
Qed.

Example empty_frame_span : read_frame_span (@allocated_empty nat
  {| abi_address_limit := 64; abi_size_limit := 64%Z; abi_ptrdiff_limit := 64%Z;
     abi_stride := 4; abi_alignment := 4 |} 0) = Some [].
Proof. reflexivity. Qed.

(* The stale cache fixture is deliberately outside vector_allocation_wf.
   These examples distinguish the operational read from an implementation
   which returns the cache without checking the backing element. *)
Example frame_span_reads_payload_not_cache :
  read_frame_span lifetime_fixture_buffer = Some [8].
Proof. reflexivity. Qed.
Example frame_range_rejects_replaced_stamp :
  read_frame_range lifetime_fixture_buffer
    [{| allocated_ref_token := 0;
        allocated_ref_element := {| reference_vector := 3; reference_epoch := 1;
                                    reference_index := 0; reference_stamp := 1 |} |}] = None.
Proof. reflexivity. Qed.
Example frame_range_rejects_other_buffer :
  read_frame_range lifetime_fixture_buffer
    [{| allocated_ref_token := 1; allocated_ref_element := allocated_ref_element lifetime_fixture_reference |}] = None.
Proof. reflexivity. Qed.
Example frame_range_rejects_retired_buffer :
  read_frame_range (allocated_retire lifetime_fixture_buffer) [lifetime_fixture_reference] = None.
Proof. reflexivity. Qed.
