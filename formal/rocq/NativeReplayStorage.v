(* Executable replay over the allocated-frame interpreter. The wire decoder
   constructs values, not foreign C++ pointers. Materialize those values into
   disjoint recursive roots and use the same acceptance publication as the
   modeled public checker. The two frame arenas use abstract slot units; this
   is not a measurement of sizeof(Type), an ABI probe, or a proof of libc++.
   No successful logical-only fallback is provided. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import Syntax Semantics Checker Certificate KernelFuel NativeBudget
  NativeExecution NativeOwnedStorage NativeMemoryAccess NativeAllocatorBridge
  NativeVectorAllocation NativeAllocatedVectorLifetime NativeCheckerFrames
  NativeFrameAllocation NativeDepthChecker NativeConfiguredCheck NativePhysicalFrames
  NativeRecursiveValue NativeRecursiveLifetime NativeFramePayloads NativeLayoutInjectivity NativeAcceptance
  NativeDepthPublication.
Import ListNotations.
Local Open Scope nat_scope.

(* The two windows of each arena allow growth while the old buffer is still
   live. Alternate windows by the monotonically increasing allocation token;
   never use an allocation token as a byte address or reuse an owner ID. *)
Definition replay_window L := S (S (configured_depth L)).
Definition replay_slot_abi L : allocation_abi :=
  {| abi_address_limit := 4 * replay_window L;
     abi_size_limit := Z.of_nat (replay_window L);
     abi_ptrdiff_limit := Z.of_nat (replay_window L);
     abi_stride := 1; abi_alignment := 1 |}.
Definition replay_buffer_place {A} window offset (v : allocated_vector A) : nat * nat :=
  let token := next_address (laid_heap (av_heap v)) in
  (offset + (if Nat.even token then 0 else window), token).
Definition replay_placement L : placement_policy :=
  {| local_place := @replay_buffer_place ty (replay_window L) 0;
     assumption_place := @replay_buffer_place (prop*nat) (replay_window L) (2 * replay_window L);
     local_copy_budget := fun T => allocation_count (type_layout T);
     assumption_copy_budget := fun P => allocation_count (prop_layout P);
     fact_reserve_failure := fun _ => None;
     fact_copy_budget := fun P => allocation_count (prop_layout P) |}.
Lemma replay_slot_abi_valid : forall L, abi_valid (replay_slot_abi L).
Proof.
  intros L. change (0 < 1 /\ 0 < 1 /\ 1 mod 1 = 0 /\
    (0 <= Z.of_nat (replay_window L) <= Z.of_nat (replay_window L))%Z).
  repeat split; try reflexivity; lia.
Qed.
Lemma replay_slot_fits : forall L n,
  n <= replay_window L -> allocation_fits (replay_slot_abi L) n.
Proof.
  intros L n N. change ((0 <= Z.of_nat n * 1 <= Z.of_nat (replay_window L))%Z /\
    (Z.of_nat n <= Z.of_nat (replay_window L))%Z /\ n * 1 <= 4 * replay_window L).
  rewrite Nat.mul_1_r. repeat split; lia.
Qed.
Lemma replay_window_placements : forall A B L (v : allocated_vector A) (w : allocated_vector B) n m,
  n <= replay_window L -> m <= replay_window L ->
  layout_disjoint
    (allocation_layout (replay_slot_abi L) n (fst (replay_buffer_place (replay_window L) 0 v)) 0)
    (allocation_layout (replay_slot_abi L) m (fst (replay_buffer_place (replay_window L) (2 * replay_window L) w)) 1).
Proof.
  intros A B L v w n m N M. unfold layout_disjoint, allocation_layout, replay_slot_abi, replay_buffer_place.
  cbn [fst object_base object_bytes abi_stride].
  destruct (Nat.even (next_address (laid_heap (av_heap v))));
  destruct (Nat.even (next_address (laid_heap (av_heap w)))); left; lia.
Qed.
Lemma replay_place_fresh_id : forall A offset window (v : allocated_vector A),
  snd (replay_buffer_place window offset v) = next_address (laid_heap (av_heap v)).
Proof. reflexivity. Qed.
(* Allocation IDs and owner slot IDs are distinct namespaces. For replay's
   deterministic policy every created owner has its own token number. The
   generic interpreter still checks owner freshness before any allocation. *)

Definition replay_goal_tree P := allocate_tree 0 (prop_layout P).
Definition replay_evidence_tree P e := allocate_tree (allocation_count (prop_layout P)) (evid_layout e).
Definition replay_input_count P e := allocation_count (prop_layout P) + allocation_count (evid_layout e).
Definition replay_input_heap P e := mkRecursiveHeap (replay_input_count P e) (seq 0 (replay_input_count P e)).
Theorem replay_input_heap_wf : forall P e, recursive_heap_wf (replay_input_heap P e).
Proof.
  intros P e. split; [apply seq_NoDup|]. apply Forall_forall. intros a A.
  change (In a (seq 0 (replay_input_count P e))) in A.
  apply in_seq in A. simpl. lia.
Qed.
Theorem replay_inputs_disjoint : forall P e, trees_disjoint (replay_goal_tree P) (replay_evidence_tree P e).
Proof.
  intros P e. unfold replay_goal_tree, replay_evidence_tree.
  apply allocated_tree_disjoint. exact (allocated_tree_below (prop_layout P) 0).
Qed.
Theorem replay_goal_live : forall P e,
  read_live_tree (replay_input_heap P e) (replay_goal_tree P) = Some (prop_layout P).
Proof.
  intros P e. apply live_read_exact. split; [|apply allocated_tree_read].
  split; [apply allocated_tree_wf|]. intros a A.
  unfold replay_goal_tree in A. apply allocated_tree_interval in A.
  change (In a (seq 0 (replay_input_count P e))). apply in_seq. unfold replay_input_count. lia.
Qed.
Theorem replay_evidence_live : forall P e,
  read_live_tree (replay_input_heap P e) (replay_evidence_tree P e) = Some (evid_layout e).
Proof.
  intros P e. apply live_read_exact. split; [|apply allocated_tree_read].
  split; [apply allocated_tree_wf|]. intros a A.
  unfold replay_evidence_tree in A. apply allocated_tree_interval in A.
  change (In a (seq 0 (replay_input_count P e))). apply in_seq. unfold replay_input_count. lia.
Qed.

(* Check for leaked allocations, not merely an empty abstract vector or an
   absent owner field. On the well-formed heap all live layout tokens are
   strictly below next_address. *)
Definition replay_heap_emptyb {A} (h : laid_memory A) :=
  forallb (fun i => match laid_layout h i with None => true | Some _ => false end)
    (seq 0 (next_address (laid_heap h))).
Theorem replay_heap_empty_exact : forall A (h : laid_memory A), laid_wf h ->
  replay_heap_emptyb h = true <-> forall i, laid_layout h i = None.
Proof.
  intros A h W. unfold replay_heap_emptyb. rewrite forallb_forall. split.
  - intros H i. destruct (laid_layout h i) as [l|] eqn:E; [|reflexivity].
    pose proof (laid_live_below A h i l W E) as B.
    specialize (H i ltac:(apply in_seq; lia)). rewrite E in H. discriminate.
  - intros H i I. now rewrite H.
Qed.
Theorem replay_empty_cells : forall A (h : laid_memory A), laid_wf h ->
  replay_heap_emptyb h = true -> forall i, cells (laid_heap h) i = None.
Proof.
  intros A h W E i. pose proof (proj1 (replay_heap_empty_exact A h W) E) as N.
  destruct W as [_ [Live _]]. destruct (cells (laid_heap h) i) as [x|] eqn:C; [|reflexivity].
  destruct (proj1 (Live i) (ex_intro _ x C)) as [l L]. rewrite N in L. discriminate.
Qed.
Definition replay_retired_cleanb s :=
  replay_heap_emptyb (av_heap (physical_locals s)) && replay_heap_emptyb (av_heap (physical_assumptions s)) &&
  (match recursive_live (payload_heap (physical_payloads s)) with [] => true | _ => false end).
Theorem replay_retired_clean_exact : forall l h s,
  physical_wf l h s -> replay_retired_cleanb s = true ->
  (forall i, cells (laid_heap (av_heap (physical_locals s))) i = None) /\
  (forall i, cells (laid_heap (av_heap (physical_assumptions s))) i = None).
Proof.
  intros l h s [L [H _]] E. unfold replay_retired_cleanb in E.
  apply andb_true_iff in E as [E _]. apply andb_true_iff in E as [A B]. split; eapply replay_empty_cells; eauto;
    first [exact (proj1 (proj2 L))|exact (proj1 (proj2 H))].
Qed.

(* A freshly materialized root has a constructive proof of liveness and
   exactly enough copying budget. Avoid quadratic list-membership checks on
   known freshly constructed roots; this is a specialization of the shared
   publication operation, not a bypass for externally supplied pointers. *)
Definition replay_copied_goal P e := allocate_tree (replay_input_count P e) (prop_layout P).
Definition replay_published_heap P e := mkRecursiveHeap
  (replay_input_count P e + allocation_count (prop_layout P))
  (seq 0 (replay_input_count P e) ++ tree_addresses (replay_copied_goal P e)).
Theorem replay_goal_copy_total : forall P e,
  checked_recursive_copy (allocation_count (prop_layout P)) (replay_goal_tree P) (replay_input_heap P e) =
    Returned (replay_published_heap P e) (replay_copied_goal P e).
Proof.
  intros P e. pose proof (replay_goal_live P e) as R. apply live_read_exact in R as [Live Read].
  rewrite checked_copy_live_equivalence by exact Live. unfold recursive_copy. rewrite Read.
  rewrite bounded_allocate_exact, Nat.leb_refl. reflexivity.
Qed.
Definition replay_fresh_finish P e (raw : option (outcome physical_frames bool)) : acceptance_result * option physical_frames :=
  match raw with
  | Some (Returned t true) => (Some (Returned (replay_published_heap P e) (Some (replay_copied_goal P e))),Some (physical_retire t))
  | _ => physical_scope_finish (allocation_count (prop_layout P)) (replay_goal_tree P) (replay_input_heap P e) raw end.
Theorem replay_fresh_finish_exact : forall P e raw,
  replay_fresh_finish P e raw = physical_scope_finish (allocation_count (prop_layout P)) (replay_goal_tree P) (replay_input_heap P e) raw.
Proof.
  intros P e [[t [|]|t ex| |]|]; try reflexivity.
  unfold replay_fresh_finish, physical_scope_finish.
  cbn [project_physical_outcome publish_acceptance publish_copy].
  rewrite replay_goal_copy_total. reflexivity.
Qed.
Definition replay_physical_scope C L allowed P e : acceptance_result * option physical_frames :=
  if configured_depth_admitted L then
    replay_fresh_finish P e
      (configured_physical_check C L allowed (replay_slot_abi L) (replay_slot_abi L) (replay_placement L) P e)
  else (Some (Returned (replay_input_heap P e) None),None).
Theorem replay_physical_scope_exact : forall C L allowed P e,
  replay_physical_scope C L allowed P e =
  physical_owned_scope C L allowed (replay_slot_abi L) (replay_slot_abi L) (replay_placement L)
    (allocation_count (prop_layout P)) (replay_input_heap P e) (replay_goal_tree P) (replay_evidence_tree P e) P e.
Proof.
  intros C L allowed P e. unfold replay_physical_scope, physical_owned_scope.
  destruct (configured_depth_admitted L); [|reflexivity].
  rewrite (proj2 (live_matches_exact _ _ _) (replay_goal_live P e)),
          (proj2 (live_matches_exact _ _ _) (replay_evidence_live P e)).
  apply replay_fresh_finish_exact.
Qed.
Theorem replay_physical_scope_no_undefined : forall C L allowed P e,
  fst (replay_physical_scope C L allowed P e) <> Some Undefined.
Proof.
  intros. rewrite replay_physical_scope_exact. apply physical_owned_scope_no_undefined;
    [apply replay_goal_live|apply replay_evidence_live].
Qed.
(* Replay owns the decoded inputs and consumes the copied Acceptance. Its
   lifetime extends beyond the public kernel call. Retiring the two local
   buffers alone does not release these caller-owned recursive roots. The
   fresh trees are contiguous token intervals; release by interval is exactly
   destruction of the corresponding root and avoids a quadratic walk of
   each tree for every live token. It never releases a token outside the
   stated interval, including an unexpected allocation in the arena. *)
Definition replay_release_interval base count (heap : recursive_heap) : recursive_heap :=
  mkRecursiveHeap (recursive_next heap)
    (filter (fun a => negb ((base <=? a) && (a <? base+count))) (recursive_live heap)).
Lemma replay_interval_contains_exact : forall v base a,
  ((base <=? a) && (a <? base+allocation_count v)) =
  tree_contains (allocate_tree base v) a.
Proof.
  intros v base a.
  destruct ((base <=? a) && (a <? base+allocation_count v)) eqn:B;
    destruct (tree_contains (allocate_tree base v) a) eqn:T; try reflexivity.
  - apply andb_true_iff in B as [L H]. apply Nat.leb_le in L. apply Nat.ltb_lt in H.
    apply tree_contains_false in T. exfalso. apply T. apply allocated_tree_interval. lia.
  - apply tree_contains_spec in T. apply allocated_tree_interval in T.
    assert (E : ((base <=? a) && (a <? base+allocation_count v)) = true).
    { apply andb_true_iff. split; [apply Nat.leb_le|apply Nat.ltb_lt]; lia. }
    congruence.
Qed.
Lemma replay_filter_ext : forall (f g : nat -> bool) xs,
  (forall a, f a = g a) -> filter f xs = filter g xs.
Proof. intros f g xs E. induction xs as [|a xs IH]; cbn [filter]; [reflexivity|]. now rewrite E, IH. Qed.
Theorem replay_release_interval_exact : forall v base heap,
  replay_release_interval base (allocation_count v) heap = destroy_root heap (allocate_tree base v).
Proof.
  intros. unfold replay_release_interval,destroy_root. f_equal.
  apply replay_filter_ext. intros a. now rewrite replay_interval_contains_exact.
Qed.
Theorem replay_release_interval_live : forall base count heap a,
  In a (recursive_live (replay_release_interval base count heap)) <->
  In a (recursive_live heap) /\ (a < base \/ base+count <= a).
Proof.
  intros. unfold replay_release_interval. cbn [recursive_live]. rewrite filter_In, negb_true_iff, andb_false_iff.
  rewrite Nat.leb_gt, Nat.ltb_ge. tauto.
Qed.
Lemma replay_release_interval_wf : forall base count heap,
  recursive_heap_wf heap -> recursive_heap_wf (replay_release_interval base count heap).
Proof.
  intros base count heap [Unique Below]. split.
  - simpl. now apply NoDup_filter.
  - apply Forall_forall. intros a A. apply replay_release_interval_live in A as [I _].
    rewrite Forall_forall in Below. exact (Below a I).
Qed.
Definition replay_release_inputs P e heap :=
  replay_release_interval 0 (allocation_count (prop_layout P))
    (replay_release_interval (allocation_count (prop_layout P)) (allocation_count (evid_layout e)) heap).
Theorem replay_release_inputs_exact : forall P e heap,
  replay_release_inputs P e heap = destroy_root (destroy_root heap (replay_evidence_tree P e)) (replay_goal_tree P).
Proof. intros. unfold replay_release_inputs,replay_evidence_tree,replay_goal_tree. now rewrite !replay_release_interval_exact. Qed.
Definition replay_release_accepted P e heap :=
  replay_release_inputs P e
    (replay_release_interval (replay_input_count P e) (allocation_count (prop_layout P)) heap).
Theorem replay_release_accepted_exact : forall P e heap,
  replay_release_accepted P e heap = destroy_root (destroy_root (destroy_root heap (replay_copied_goal P e))
    (replay_evidence_tree P e)) (replay_goal_tree P).
Proof. intros. unfold replay_release_accepted,replay_copied_goal. now rewrite replay_release_interval_exact,replay_release_inputs_exact. Qed.
Lemma replay_no_live_empty : forall heap,
  (forall a, ~ In a (recursive_live heap)) -> recursive_live heap = [].
Proof.
  intros heap H. destruct (recursive_live heap) as [|a xs] eqn:E; [reflexivity|].
  exfalso. apply (H a). rewrite E. now left.
Qed.
Theorem replay_release_inputs_empty : forall P e,
  recursive_live (replay_release_inputs P e (replay_input_heap P e)) = [].
Proof.
  intros. apply replay_no_live_empty. intros a I. unfold replay_release_inputs in I.
  apply replay_release_interval_live in I as [I OutsideGoal].
  apply replay_release_interval_live in I as [I OutsideEvidence].
  change (In a (seq 0 (replay_input_count P e))) in I. apply in_seq in I.
  unfold replay_input_count in I. lia.
Qed.
Theorem replay_release_accepted_empty : forall P e,
  recursive_live (replay_release_accepted P e (replay_published_heap P e)) = [].
Proof.
  intros. apply replay_no_live_empty. intros a I. unfold replay_release_accepted,replay_release_inputs in I.
  apply replay_release_interval_live in I as [I OutsideGoal].
  apply replay_release_interval_live in I as [I OutsideEvidence].
  apply replay_release_interval_live in I as [I OutsideCopy].
  change (In a (seq 0 (replay_input_count P e) ++ tree_addresses (replay_copied_goal P e))) in I.
  apply in_app_iff in I as [I|I].
  - apply in_seq in I. unfold replay_input_count in I. lia.
  - unfold replay_copied_goal in I. apply allocated_tree_interval in I. lia.
Qed.
(* A normal result is the only one with an Acceptance object. An escaping
   exception and ordinary rejection have the original input heap. The
   optimized fresh publication remains exactly the shared copy operation. *)
Theorem replay_scope_accepted_fresh : forall C L allowed P e heap copy retired,
  replay_physical_scope C L allowed P e = (Some (Returned heap (Some copy)),Some retired) ->
  heap = replay_published_heap P e /\ copy = replay_copied_goal P e.
Proof.
  intros C L allowed P e heap copy retired E. unfold replay_physical_scope in E.
  destruct (configured_depth_admitted L); [|discriminate].
  destruct (configured_physical_check C L allowed (replay_slot_abi L) (replay_slot_abi L) (replay_placement L) P e)
    as [[t [|]|t ex| |]|]; cbn [replay_fresh_finish physical_scope_finish project_physical_outcome publish_acceptance] in E;
    try discriminate.
  - inversion E. auto.
  - destruct ex; discriminate.
Qed.
Theorem replay_scope_refusal_heap : forall C L allowed P e,
  match fst (replay_physical_scope C L allowed P e) with
  | Some (Returned heap None) | Some (Raised heap _) => heap = replay_input_heap P e
  | _ => True end.
Proof.
  intros C L allowed P e. unfold replay_physical_scope. destruct (configured_depth_admitted L); [|reflexivity].
  destruct (configured_physical_check C L allowed (replay_slot_abi L) (replay_slot_abi L) (replay_placement L) P e)
    as [[t [|]|t ex| |]|]; cbn [replay_fresh_finish physical_scope_finish project_physical_outcome publish_acceptance fst];
    try reflexivity; try exact I. destruct ex; reflexivity.
Qed.
Definition replay_release_scope P e (raw : acceptance_result) : option recursive_heap :=
  match raw with
  | Some (Returned heap (Some _)) => Some (replay_release_accepted P e heap)
  | Some (Returned heap None) | Some (Raised heap _) => Some (replay_release_inputs P e heap)
  | _ => None end.
Definition replay_caller_cleanb P e raw :=
  match replay_release_scope P e raw with
  | Some heap => match recursive_live heap with [] => true | _ => false end
  | None => false end.
Theorem replay_caller_clean_exact : forall P e raw,
  replay_caller_cleanb P e raw = true <-> exists heap,
    replay_release_scope P e raw = Some heap /\ recursive_live heap = [].
Proof.
  intros P e raw. unfold replay_caller_cleanb.
  destruct (replay_release_scope P e raw) as [heap|] eqn:R.
  - destruct (recursive_live heap) as [|a rest] eqn:E.
    + split; [intros _; exists heap; auto|intros _; reflexivity].
    + split; [discriminate|intros [h [H Empty]]; inversion H; subst h; congruence].
  - split; [discriminate|intros [h [H Empty]]; discriminate].
Qed.
Theorem replay_scope_caller_clean : forall C L allowed P e heap,
  replay_release_scope P e (fst (replay_physical_scope C L allowed P e)) = Some heap ->
  recursive_live heap = [].
Proof.
  intros C L allowed P e heap E. unfold replay_physical_scope in E.
  destruct (configured_depth_admitted L); [|inversion E; apply replay_release_inputs_empty].
  destruct (configured_physical_check C L allowed (replay_slot_abi L) (replay_slot_abi L) (replay_placement L) P e)
    as [[t [|]|t ex| |]|]; cbn [replay_fresh_finish physical_scope_finish project_physical_outcome publish_acceptance fst replay_release_scope] in E;
    try discriminate.
  - inversion E; apply replay_release_accepted_empty.
  - inversion E; apply replay_release_inputs_empty.
  - destruct ex; cbn [publish_acceptance replay_release_scope fst] in E; inversion E; apply replay_release_inputs_empty.
Qed.
Example replay_interval_preserves_outside_token :
  recursive_live (replay_release_interval 2 3 (mkRecursiveHeap 8 [0;1;2;3;4;5;6;7])) = [0;1;5;6;7].
Proof. reflexivity. Qed.
Example replay_caller_releases_accepted_roots :
  recursive_live (replay_release_accepted (PAll (TInt 8 false) PFalse) ERefl
      (replay_published_heap (PAll (TInt 8 false) PFalse) ERefl)) = [].
Proof. apply replay_release_accepted_empty. Qed.

Definition replay_physical_decide C L allowed P e :=
  match replay_physical_scope C L allowed P e with
  | (Some (Returned heap (Some copy)), Some retired) =>
      replay_retired_cleanb retired && replay_caller_cleanb P e (Some (Returned heap (Some copy)))
  | _ => false end.
Theorem replay_physical_decide_publication : forall C L allowed P e,
  replay_physical_decide C L allowed P e = true ->
  exists after copy retired,
    replay_physical_scope C L allowed P e = (Some (Returned after (Some copy)),Some retired) /\
    replay_retired_cleanb retired = true.
Proof.
  intros C L allowed P e E. unfold replay_physical_decide in E.
  destruct (replay_physical_scope C L allowed P e) as [raw release] eqn:R.
  destruct raw as [[after [copy|]|after ex| |]|]; try discriminate.
  destruct release as [retired|]; [|discriminate].
  apply andb_true_iff in E as [Clean _]. eauto.
Qed.
Theorem replay_physical_decide_exact : forall C L allowed P e,
  (0 <= configured_steps L <= uint64_max)%Z ->
  replay_physical_decide C L allowed P e = true ->
  kernel_check_at_normal C (S (configured_depth L)) (configured_linear_fuel L) check_certificate P e = true.
Proof.
  intros C L allowed P e B E. apply replay_physical_decide_publication in E as [after [copy [retired [R Clean]]]].
  rewrite replay_physical_scope_exact in R.
  destruct (physical_owned_scope_refines _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B (replay_input_heap_wf P e) R) as [D W].
  exact (proj1 (depth_owned_scope_refines _ _ _ _ _ _ _ _ _ _ _ _ _ B (replay_input_heap_wf P e) D)).
Qed.
Theorem replay_physical_decide_lifetime : forall C L allowed P e,
  (0 <= configured_steps L <= uint64_max)%Z -> replay_physical_decide C L allowed P e = true ->
  exists after copy retired,
    replay_physical_scope C L allowed P e = (Some (Returned after (Some copy)),Some retired) /\
    recursive_heap_wf after /\ read_live_tree after copy = Some (prop_layout P) /\
    read_live_tree after (replay_goal_tree P) = Some (prop_layout P) /\
    read_live_tree after (replay_evidence_tree P e) = Some (evid_layout e) /\
    trees_disjoint (replay_goal_tree P) copy /\ trees_disjoint (replay_evidence_tree P e) copy /\
    (forall i, cells (laid_heap (av_heap (physical_locals retired))) i = None) /\
    (forall i, cells (laid_heap (av_heap (physical_assumptions retired))) i = None).
Proof.
  intros C L allowed P e B E. apply replay_physical_decide_publication in E as [after [copy [retired [R Clean]]]].
  exists after, copy, retired. split; [exact R|]. rewrite replay_physical_scope_exact in R.
  destruct (physical_owned_scope_refines _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B (replay_input_heap_wf P e) R) as [D W].
  destruct (depth_owned_scope_refines _ _ _ _ _ _ _ _ _ _ _ _ _ B (replay_input_heap_wf P e) D)
    as [_ [H [Copy [Goal [Evidence [DG DE]]]]]].
  destruct (replay_retired_clean_exact _ _ _ W Clean) as [L0 H0].
  exact (conj H (conj Copy (conj Goal (conj Evidence (conj DG (conj DE (conj L0 H0))))))).
Qed.
Theorem replay_physical_decide_sound : forall (C : context) (M : model C) L allowed P e,
  (0 <= configured_steps L <= uint64_max)%Z -> replay_physical_decide C L allowed P e = true ->
  holds (m_carrier C M) (m_interp C M) [] P.
Proof.
  intros. eapply kernel_check_at_normal_sound; [exact check_certificate_sound|].
  eapply replay_physical_decide_exact; eauto.
Qed.

(* Cleanup is no longer merely a success filter. Exclusivity of private
   vector arenas implies complete retirement for every returned witness,
   including normal rejection and propagated allocation exceptions. *)
Theorem replay_scope_all_retired : forall C L allowed P e retired,
  snd (replay_physical_scope C L allowed P e) = Some retired ->
  physical_fully_retired retired /\ replay_retired_cleanb retired = true.
Proof.
  intros C L allowed P e retired E. rewrite replay_physical_scope_exact in E.
  destruct (physical_owned_scope_releases_all _ _ _ _ _ _ _ _ _ _ _ _ _ E) as [Clean W].
  split; [exact Clean|]. destruct Clean as [_ [_ [LL [_ [_ [HL Payload]]]]]].
  unfold replay_retired_cleanb, replay_heap_emptyb. rewrite Payload. apply andb_true_iff. split; [|reflexivity].
  apply andb_true_iff. split; apply forallb_forall; intros i I; [now rewrite LL|now rewrite HL].
Qed.
Theorem replay_published_result_implies_decide : forall C L allowed P e after copy retired,
  replay_physical_scope C L allowed P e = (Some (Returned after (Some copy)),Some retired) ->
  replay_physical_decide C L allowed P e = true.
Proof.
  intros C L allowed P e after copy retired E.
  assert (R : snd (replay_physical_scope C L allowed P e) = Some retired) by now rewrite E.
  destruct (replay_scope_all_retired C L allowed P e retired R) as [_ Clean].
  unfold replay_physical_decide. rewrite E,Clean. cbn [andb].
  destruct (replay_scope_accepted_fresh _ _ _ _ _ _ _ _ E) as [-> ->].
  unfold replay_caller_cleanb,replay_release_scope. now rewrite replay_release_accepted_empty.
Qed.

Theorem replay_decision_releases_caller : forall C L allowed P e,
  replay_physical_decide C L allowed P e = true -> exists heap,
    replay_release_scope P e (fst (replay_physical_scope C L allowed P e)) = Some heap /\
    recursive_live heap = [].
Proof.
  intros C L allowed P e E. apply replay_physical_decide_publication in E as [after [copy [retired [R Clean]]]].
  pose proof (replay_scope_accepted_fresh _ _ _ _ _ _ _ _ R) as [-> ->].
  rewrite R. exists (replay_release_accepted P e (replay_published_heap P e)).
  split; [reflexivity|apply replay_release_accepted_empty].
Qed.
