(* Intermediate allocation states for the captured FrameBuffer operations.
   Reuse NativeAllocatorBridge's actual owner/layout transitions. In contrast
   to a postcondition-only growth contract, the old owner and fresh owner
   coexist until commit. No allocation is inferred from a byte address alone.
   The allocator and C++ object representation remain external contracts. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeExecution NativeOwnedStorage NativeMemoryAccess
  NativeAllocatorBridge NativeContainers NativeVectorAllocation
  NativeAllocatedVectorLifetime NativeFrameBuffer.
Import ListNotations.
Local Open Scope nat_scope.

Definition frame_max_count abi : Z :=
  Z.min (abi_size_limit abi / Z.of_nat (abi_stride abi)) (abi_ptrdiff_limit abi).
Theorem frame_max_count_exact : forall abi n,
  abi_valid abi ->
  (Z.of_nat n <= frame_max_count abi)%Z <->
  (allocation_bytes abi n <= abi_size_limit abi /\ Z.of_nat n <= abi_ptrdiff_limit abi)%Z.
Proof.
  intros abi n [Stride [Align [Multiple Bounds]]].
  assert (Pos : (0 < Z.of_nat (abi_stride abi))%Z) by lia.
  pose proof (Z.div_mod (abi_size_limit abi) (Z.of_nat (abi_stride abi)) ltac:(lia)) as D.
  pose proof (Z.mod_pos_bound (abi_size_limit abi) (Z.of_nat (abi_stride abi)) Pos) as R.
  unfold frame_max_count, allocation_bytes.
  assert (Min : forall a b c : Z, (c <= Z.min a b)%Z <-> (c <= a /\ c <= b)%Z).
  { intros a b c. destruct (Z_le_gt_dec a b).
    - rewrite Z.min_l by lia. lia.
    - rewrite Z.min_r by lia. lia. }
  rewrite Min. split.
  - intros [Bytes Dist]. split; [|exact Dist].
    pose proof (Z.mul_le_mono_nonneg_r _ _ (Z.of_nat (abi_stride abi)) ltac:(lia) Bytes) as M.
    nia.
  - intros [Bytes Dist]. split; [|exact Dist].
    destruct (Z_le_gt_dec (Z.of_nat n) (abi_size_limit abi / Z.of_nat (abi_stride abi))) as [B|B]; [exact B|].
    assert (Next : (abi_size_limit abi / Z.of_nat (abi_stride abi) + 1 <= Z.of_nat n)%Z) by lia.
    pose proof (Z.mul_le_mono_nonneg_r _ _ (Z.of_nat (abi_stride abi)) ltac:(lia) Next) as M.
    exfalso. nia.
Qed.
Theorem frame_count_fits_exact : forall abi n,
  abi_valid abi ->
  allocation_fits abi n <->
  (Z.of_nat n <= frame_max_count abi)%Z /\ n * abi_stride abi <= abi_address_limit abi.
Proof.
  intros abi n A. rewrite (frame_max_count_exact abi n A).
  unfold allocation_fits. assert (Nonneg : (0 <= allocation_bytes abi n)%Z)
    by (rewrite allocation_bytes_exact; lia). tauto.
Qed.
Theorem frame_growth_count_successor : forall abi n,
  abi_valid abi -> (Z.of_nat n < frame_max_count abi)%Z ->
  (allocation_bytes abi (S n) <= abi_size_limit abi /\ Z.of_nat (S n) <= abi_ptrdiff_limit abi)%Z.
Proof.
  intros abi n A B. apply (proj1 (frame_max_count_exact abi (S n) A)). lia.
Qed.
Theorem frame_element_slots_disjoint : forall abi base i j,
  i < j -> base + i * abi_stride abi + abi_stride abi <= base + j * abi_stride abi.
Proof.
  intros abi base i j I.
  pose proof (Nat.mul_le_mono_r (S i) j (abi_stride abi) ltac:(lia)) as B.
  simpl in B. lia.
Qed.
Theorem frame_one_past_bound : forall abi tag A (v : allocated_vector A) i,
  abi_valid abi -> vector_allocation_wf abi tag v -> i < vector_size (av_values v) ->
  exists owner token base,
    av_owner v = Some owner /\ owns (laid_heap (av_heap v)) owner token /\
    laid_layout (av_heap v) token = Some (allocation_layout abi (vector_capacity (av_values v)) base tag) /\
    base + i * abi_stride abi < base + S i * abi_stride abi /\
    base + S i * abi_stride abi <= laid_limit (av_heap v).
Proof.
  intros abi tag A v i Valid W I.
  destruct (allocated_element_extent A abi tag v i Valid W I)
    as [owner [token [base [Owner [Own [Layout [Extent Align]]]]]]].
  destruct Valid as [Stride _]. exists owner, token, base. repeat split; try assumption; simpl; lia.
Qed.

(* Extract the precise intermediate state of successful allocation. These
   equalities establish that an old live slot, cell and layout were not
   rewritten while constructing the new buffer. *)
Theorem buffer_allocation_preserves_old : forall A abi n base tag fresh (x : A)
    f (s t : laid_memory A) old token old_layout old_value,
  laid_wf s -> owns (laid_heap s) old token -> laid_layout s token = Some old_layout ->
  cells (laid_heap s) token = Some old_value ->
  allocate_buffer abi n base tag fresh x f s = Returned t tt ->
  old <> fresh /\ owns (laid_heap t) old token /\
  cells (laid_heap t) token = Some old_value /\ laid_layout t token = Some old_layout /\
  owns (laid_heap t) fresh (next_address (laid_heap s)) /\
  layout_disjoint old_layout (allocation_layout abi n base tag) /\ laid_wf t.
Proof.
  intros A abi n base tag fresh x f s t old token old_layout old_value W Own Layout Cell E.
  pose proof (allocate_buffer_success A abi n base tag fresh x f s t W E)
    as [Wt [_ [Fresh [NewLayout Fits]]]].
  pose proof (laid_live_below A s token old_layout W Layout) as Below.
  unfold allocate_buffer in E. destruct (slots (laid_heap s) fresh) eqn:S; [discriminate|].
  destruct f; [discriminate|]. destruct (allocation_placement abi n base tag s) eqn:P; [|discriminate].
  pose proof (allocation_placement_exact A abi n base tag s W P) as [_ [_ [_ Disjoint]]].
  inversion E; subst t.
  assert (Different : old <> fresh) by (intro Eq; subst old; unfold owns in Own; congruence).
  assert (DifferentToken : token <> next_address (laid_heap s)) by lia.
  split; [exact Different|]. split.
  - cbn [laid_allocate laid_heap]. apply (proj2 (allocate_owner_other _ _ _ _ _ _ Different)). exact Own.
  - split.
    + cbn [laid_allocate laid_heap]. rewrite allocate_cell_other by exact DifferentToken. exact Cell.
    + split.
      * cbn [laid_allocate laid_layout]. rewrite update_other by exact DifferentToken. exact Layout.
      * split; [exact Fresh|]. split; [apply layout_disjoint_symmetric; eapply Disjoint; exact Layout|exact Wt].
Qed.

(* A successful relocation must expose a state with BOTH owners live. The
   final old token is dead; its old physical address is not a new token. *)
Theorem relocation_has_live_intermediate : forall A abi n base tag old fresh (x : A)
    f (s t : laid_memory A) token old_layout old_value,
  laid_wf s -> owns (laid_heap s) old token -> laid_layout s token = Some old_layout ->
  cells (laid_heap s) token = Some old_value ->
  relocate_buffer abi n base tag old fresh x f s = Returned t tt ->
  exists u,
    allocate_buffer abi n base tag fresh x f s = Returned u tt /\
    laid_wf u /\ owns (laid_heap u) old token /\
    cells (laid_heap u) token = Some old_value /\
    laid_layout u token = Some old_layout /\
    owns (laid_heap u) fresh (next_address (laid_heap s)) /\
    layout_disjoint old_layout (allocation_layout abi n base tag) /\
    laid_destroy old u = Returned t tt /\
    laid_wf t /\ laid_layout t token = None /\ cells (laid_heap t) token = None.
Proof.
  intros A abi n base tag old fresh x f s t token old_layout old_value W Own Layout Cell E.
  pose proof (relocate_buffer_success A abi n base tag old fresh x f s t token W Own E)
    as [Wt [_ [_ [Dead _]]]].
  unfold relocate_buffer in E. unfold owns in Own. rewrite Own in E.
  destruct (old =? fresh) eqn:N; [discriminate|].
  destruct (allocate_buffer abi n base tag fresh x f s) as [u []|u ex| |] eqn:Allocate; try discriminate.
  destruct (buffer_allocation_preserves_old A abi n base tag fresh x f s u old token old_layout old_value
    W Own Layout Cell Allocate) as [_ [Old [Value [L [New [D Wu]]]]]].
  exists u. split; [reflexivity|]. split; [exact Wu|]. split; [exact Old|]. split; [exact Value|].
  split; [exact L|]. split; [exact New|]. split; [exact D|]. split; [exact E|].
  split; [exact Wt|]. split; [exact Dead|].
  destruct Wt as [_ [Live _]]. destruct (cells (laid_heap t) token) as [value|] eqn:C; [|reflexivity].
  destruct (proj1 (Live token) (ex_intro _ value C)) as [layout L0]. congruence.
Qed.

(* Raw buffer reservation is a distinct phase from element construction.
   The option payload records whether construction has completed, not an
   initialized T object. The following is the rollback path when the fresh
   append-slot constructor throws before the relocation loop starts. *)
Definition reserve_raw_buffer {A} abi n base tag fresh failure
    : computation (laid_memory (option A)) unit :=
  allocate_buffer abi n base tag fresh None failure.
Theorem raw_reservation_rollback : forall A abi n base tag fresh f (s u : laid_memory (option A)),
  laid_wf s -> reserve_raw_buffer abi n base tag fresh f s = Returned u tt ->
  exists t, laid_destroy fresh u = Returned t tt /\ laid_wf t /\
    laid_layout t (next_address (laid_heap s)) = None /\
    cells (laid_heap t) (next_address (laid_heap s)) = None /\
    (forall i, slots (laid_heap t) i = slots (laid_heap s) i) /\
    (forall p, cells (laid_heap t) p = cells (laid_heap s) p) /\
    (forall p, laid_layout t p = laid_layout s p) /\
    next_address (laid_heap t) = S (next_address (laid_heap s)).
Proof.
  intros A abi n base tag fresh f s u W E. unfold reserve_raw_buffer in E.
  pose proof (allocate_buffer_success (option A) abi n base tag fresh None f s u W E)
    as [Wu [_ [Own [L Fits]]]].
  exists (laid_drop u fresh). split.
  - unfold laid_destroy. unfold owns in Own. rewrite Own. reflexivity.
  - split; [now apply laid_drop_wf|]. split.
    + unfold laid_drop. cbn [laid_layout]. unfold owns in Own. now rewrite Own, update_same.
    + split; [cbn [laid_drop laid_heap]; now apply drop_cell_dead|].
      unfold allocate_buffer in E. destruct (slots (laid_heap s) fresh) eqn:S; [discriminate|].
      destruct f; [discriminate|]. destruct (allocation_placement abi n base tag s); [|discriminate].
      inversion E; subst u. split.
      * intro i. destruct (Nat.eq_dec i fresh) as [->|N].
        -- cbn [laid_drop laid_heap]. now rewrite drop_slot_same, S.
        -- cbn [laid_drop laid_heap]. rewrite drop_slot_other by exact N.
           cbn [laid_allocate laid_heap allocate slots]. now rewrite update_other.
      * assert (FreshCell : cells (laid_heap s) (next_address (laid_heap s)) = None).
        { apply (fresh_addresses (proj1 W)). lia. }
        assert (FreshLayout : laid_layout s (next_address (laid_heap s)) = None).
        { destruct (laid_layout s (next_address (laid_heap s))) eqn:P; [|reflexivity].
          pose proof (laid_live_below _ _ _ _ W P). lia. }
        assert (O : slots (laid_heap (laid_allocate s fresh None (allocation_layout abi n base tag))) fresh =
             Some (Some (next_address (laid_heap s)))) by apply allocate_owns.
        split.
        -- intro p. unfold laid_drop. cbn [laid_heap drop cells].
           (* Reduce the owner lookup before reducing the nested allocation. *)
           rewrite O. destruct (Nat.eq_dec p (next_address (laid_heap s))) as [->|N].
           ++ rewrite update_same, FreshCell. reflexivity.
           ++ rewrite update_other by exact N. cbn [laid_allocate laid_heap allocate cells]. now rewrite update_other.
        -- split.
           ++ intro p. unfold laid_drop. cbn [laid_layout]. rewrite O.
              destruct (Nat.eq_dec p (next_address (laid_heap s))) as [->|N].
              ** now rewrite update_same, FreshLayout.
              ** rewrite update_other by exact N. cbn [laid_allocate laid_layout]. now rewrite update_other.
           ++ reflexivity.
Qed.

(* Source admission is already performed on the complete captured header.
   This only binds the allocation count lemma to that admitted method. *)
Theorem admitted_frame_count_contract : forall src abi n,
  compile_frame_buffer src = true -> abi_valid abi ->
  allocation_fits abi n <->
  (Z.of_nat n <= frame_max_count abi)%Z /\ n * abi_stride abi <= abi_address_limit abi.
Proof. intros. now apply frame_count_fits_exact. Qed.

(* The successful constructor changes the raw reservation into a constructed
   payload without changing the owner or the allocation identity. Calling it
   on an already constructed payload is not admitted. *)
Definition construct_reserved_buffer {A} fresh (x : A) (failure : option exception_kind)
    : computation (laid_memory (option A)) unit := fun s =>
  match slots (laid_heap s) fresh with
  | Some (Some token) => match cells (laid_heap s) token with
    | Some None => match failure with
        | Some ex => Raised s ex
        | None => Returned (update_buffer s token (Some x)) tt end
    | _ => Undefined end
  | _ => Undefined end.
Theorem construct_reserved_buffer_exact : forall A fresh (x : A) f (s t : laid_memory (option A)),
  laid_wf s -> construct_reserved_buffer fresh x f s = Returned t tt ->
  exists token, owns (laid_heap s) fresh token /\ cells (laid_heap s) token = Some None /\
    owns (laid_heap t) fresh token /\ cells (laid_heap t) token = Some (Some x) /\
    laid_wf t /\ laid_layout t = laid_layout s /\
    next_address (laid_heap t) = next_address (laid_heap s) /\
    (forall p, p <> token -> cells (laid_heap t) p = cells (laid_heap s) p).
Proof.
  intros A fresh x f s t W E. unfold construct_reserved_buffer in E.
  destruct (slots (laid_heap s) fresh) as [[token|]|] eqn:O; try discriminate.
  destruct (cells (laid_heap s) token) as [[old|]|] eqn:Raw; try discriminate.
  destruct f; [discriminate|]. inversion E; subst t.
  exists token. split; [exact O|]. split; [exact Raw|].
  split; [exact O|]. split.
  - cbn [update_buffer laid_heap replace_live cells]. apply update_same.
  - split; [eapply update_buffer_wf; [exact W|exact Raw]|].
    split; [reflexivity|]. split; [reflexivity|].
    intros p N. cbn [update_buffer laid_heap replace_live cells]. now rewrite update_other.
Qed.
Theorem construct_reserved_buffer_exception_atomic : forall A fresh (x : A) f (s t : laid_memory (option A)) ex,
  construct_reserved_buffer fresh x f s = Raised t ex -> t = s.
Proof.
  intros A fresh x f s t ex E. unfold construct_reserved_buffer in E.
  destruct (slots (laid_heap s) fresh) as [[token|]|]; try discriminate.
  destruct (cells (laid_heap s) token) as [[old|]|]; try discriminate.
  destruct f; congruence.
Qed.
Theorem raw_reservation_can_construct : forall A abi n base tag fresh f (s u : laid_memory (option A)) (x : A),
  laid_wf s -> reserve_raw_buffer abi n base tag fresh f s = Returned u tt ->
  exists t, construct_reserved_buffer fresh x None u = Returned t tt /\
    laid_wf t /\ read_owned (laid_heap t) fresh = Some (Some x) /\
    owns (laid_heap t) fresh (next_address (laid_heap s)) /\
    laid_layout t (next_address (laid_heap s)) = Some (allocation_layout abi n base tag).
Proof.
  intros A abi n base tag fresh f s u x W E. unfold reserve_raw_buffer in E.
  destruct (allocate_buffer_success (option A) abi n base tag fresh None f s u W E)
    as [Wu [Read [Own [Layout _]]]].
  pose proof Own as O. unfold owns in O. unfold read_owned in Read. rewrite O in Read.
  exists (update_buffer u (next_address (laid_heap s)) (Some x)). split.
  - unfold construct_reserved_buffer. rewrite O, Read. reflexivity.
  - split; [eapply update_buffer_wf; [exact Wu|exact Read]|].
    split; [now apply update_buffer_read|]. split; [exact Own|exact Layout].
Qed.
Theorem reserved_buffer_cannot_construct_twice : forall A fresh token (x y : A) f (s : laid_memory (option A)),
  owns (laid_heap s) fresh token -> cells (laid_heap s) token = Some (Some x) ->
  construct_reserved_buffer fresh y f s = Undefined.
Proof. intros. unfold construct_reserved_buffer, owns in *. now rewrite H, H0. Qed.

(* Explicit construction transaction: failed construction releases the fresh
   reservation; successful construction publishes only the constructed state.
   Allocation failure is propagated without attempting destruction. *)
Definition construct_buffer_transaction {A} abi n base tag fresh (x : A)
    (allocation_failure construction_failure : option exception_kind)
    : computation (laid_memory (option A)) unit := fun s =>
  match reserve_raw_buffer abi n base tag fresh allocation_failure s with
  | Returned u _ =>
      match construct_reserved_buffer fresh x construction_failure u with
      | Returned t _ => Returned t tt
      | Raised t ex =>
          match laid_destroy fresh t with
          | Returned v _ => Raised v ex
          | _ => Undefined end
      | _ => Undefined end
  | Raised t ex => Raised t ex
  | _ => Undefined end.

Theorem construction_transaction_success : forall A abi n base tag fresh (x : A)
    af (s u : laid_memory (option A)),
  laid_wf s -> reserve_raw_buffer abi n base tag fresh af s = Returned u tt ->
  exists t, construct_buffer_transaction abi n base tag fresh x af None s = Returned t tt /\
    laid_wf t /\ read_owned (laid_heap t) fresh = Some (Some x) /\
    owns (laid_heap t) fresh (next_address (laid_heap s)) /\
    laid_layout t (next_address (laid_heap s)) = Some (allocation_layout abi n base tag).
Proof.
  intros A abi n base tag fresh x af s u W E.
  destruct (raw_reservation_can_construct A abi n base tag fresh af s u x W E)
    as [t [C [Wt [R [O L]]]]].
  exists t. unfold construct_buffer_transaction. rewrite E, C. auto.
Qed.

Theorem construction_transaction_allocation_exception : forall A abi n base tag fresh
    (x : A) af cf (s t : laid_memory (option A)) ex,
  reserve_raw_buffer abi n base tag fresh af s = Raised t ex ->
  construct_buffer_transaction abi n base tag fresh x af cf s = Raised t ex.
Proof. intros. unfold construct_buffer_transaction. now rewrite H. Qed.

Theorem construction_transaction_constructor_exception : forall A abi n base tag fresh
    (x : A) af (s u : laid_memory (option A)) ex,
  laid_wf s -> reserve_raw_buffer abi n base tag fresh af s = Returned u tt ->
  exists t, construct_buffer_transaction abi n base tag fresh x af (Some ex) s = Raised t ex /\
    laid_wf t /\ laid_layout t (next_address (laid_heap s)) = None /\
    cells (laid_heap t) (next_address (laid_heap s)) = None.
Proof.
  intros A abi n base tag fresh x af s u ex W E.
  pose proof E as Alloc. unfold reserve_raw_buffer in Alloc.
  destruct (allocate_buffer_success (option A) abi n base tag fresh None af s u W Alloc)
    as [Wu [Read [Own [Layout Rest]]]].
  unfold owns in Own. unfold read_owned in Read. rewrite Own in Read.
  destruct (raw_reservation_rollback A abi n base tag fresh af s u W E)
    as [t [D [Wt [L [Dead Rest2]]]]].
  exists t. unfold construct_buffer_transaction. rewrite E.
  unfold construct_reserved_buffer. rewrite Own, Read, D. auto.
Qed.

Theorem construction_transaction_no_second_construction : forall A abi n base tag fresh
    (x y : A) af (s u : laid_memory (option A)),
  laid_wf s -> reserve_raw_buffer abi n base tag fresh af s = Returned u tt ->
  exists t, construct_buffer_transaction abi n base tag fresh x af None s = Returned t tt /\
    construct_reserved_buffer fresh y None t = Undefined.
Proof.
  intros A abi n base tag fresh x y af s u W E.
  destruct (construction_transaction_success A abi n base tag fresh x af s u W E)
    as [t [T [Wt [R [O L]]]]].
  exists t. split; [exact T|].
  eapply reserved_buffer_cannot_construct_twice; [exact O|].
  unfold read_owned in R. unfold owns in O. rewrite O in R. exact R.
Qed.

(* Strong rollback contract: preserve every pre-existing slot, cell and
   layout. The allocation identity counter is intentionally not rewound. *)
Theorem construction_transaction_full_rollback : forall A abi n base tag fresh
    (x : A) af (s u : laid_memory (option A)) ex,
  laid_wf s -> reserve_raw_buffer abi n base tag fresh af s = Returned u tt ->
  exists t, construct_buffer_transaction abi n base tag fresh x af (Some ex) s = Raised t ex /\
    laid_wf t /\
    laid_layout t (next_address (laid_heap s)) = None /\
    cells (laid_heap t) (next_address (laid_heap s)) = None /\
    (forall i, slots (laid_heap t) i = slots (laid_heap s) i) /\
    (forall p, cells (laid_heap t) p = cells (laid_heap s) p) /\
    (forall p, laid_layout t p = laid_layout s p) /\
    next_address (laid_heap t) = S (next_address (laid_heap s)).
Proof.
  intros A abi n base tag fresh x af s u ex W E.
  pose proof E as Alloc. unfold reserve_raw_buffer in Alloc.
  destruct (allocate_buffer_success (option A) abi n base tag fresh None af s u W Alloc)
    as [Wu [Read [Own [Layout Rest]]]].
  unfold owns in Own. unfold read_owned in Read. rewrite Own in Read.
  destruct (raw_reservation_rollback A abi n base tag fresh af s u W E)
    as [t [D Rollback]].
  exists t. split.
  - unfold construct_buffer_transaction. rewrite E.
    unfold construct_reserved_buffer. rewrite Own, Read, D. reflexivity.
  - exact Rollback.
Qed.

(* Undefined reservation never reaches the constructor. *)
Theorem construction_transaction_undefined_reservation : forall A abi n base tag fresh
    (x : A) af cf (s : laid_memory (option A)),
  reserve_raw_buffer abi n base tag fresh af s = Undefined ->
  construct_buffer_transaction abi n base tag fresh x af cf s = Undefined.
Proof. intros. unfold construct_buffer_transaction. now rewrite H. Qed.

(* A successful transaction cannot be repeated on the same live owner,
   regardless of the requested constructor failure mode. *)
Theorem construction_transaction_no_reconstruction : forall A abi n base tag fresh
    (x y : A) af cf (s u : laid_memory (option A)),
  laid_wf s -> reserve_raw_buffer abi n base tag fresh af s = Returned u tt ->
  exists t, construct_buffer_transaction abi n base tag fresh x af None s = Returned t tt /\
    construct_reserved_buffer fresh y cf t = Undefined.
Proof.
  intros A abi n base tag fresh x y af cf s u W E.
  destruct (construction_transaction_success A abi n base tag fresh x af s u W E)
    as [t [T [Wt [R [O L]]]]].
  exists t. split; [exact T|].
  eapply reserved_buffer_cannot_construct_twice; [exact O|].
  unfold read_owned in R. unfold owns in O. rewrite O in R. exact R.
Qed.

(* Local constructor contracts, independent of the allocation transaction. *)
Theorem raw_constructor_failure_exact : forall A fresh token (x : A) ex
    (s : laid_memory (option A)),
  owns (laid_heap s) fresh token -> cells (laid_heap s) token = Some None ->
  construct_reserved_buffer fresh x (Some ex) s = Raised s ex.
Proof.
  intros A fresh token x ex s O C.
  unfold construct_reserved_buffer, owns in *. now rewrite O, C.
Qed.

Theorem raw_constructor_missing_cell : forall A fresh token (x : A) f
    (s : laid_memory (option A)),
  owns (laid_heap s) fresh token -> cells (laid_heap s) token = None ->
  construct_reserved_buffer fresh x f s = Undefined.
Proof.
  intros A fresh token x f s O C.
  unfold construct_reserved_buffer, owns in *. now rewrite O, C.
Qed.

Theorem raw_constructor_missing_slot : forall A fresh (x : A) f
    (s : laid_memory (option A)),
  slots (laid_heap s) fresh = None ->
  construct_reserved_buffer fresh x f s = Undefined.
Proof.
  intros A fresh x f s O. unfold construct_reserved_buffer. now rewrite O.
Qed.

Theorem raw_constructor_empty_slot : forall A fresh (x : A) f
    (s : laid_memory (option A)),
  slots (laid_heap s) fresh = Some None ->
  construct_reserved_buffer fresh x f s = Undefined.
Proof.
  intros A fresh x f s O. unfold construct_reserved_buffer. now rewrite O.
Qed.

(* A throwing constructor leaves its raw reservation available for retry;
   this is the local operation, not the transaction which releases it. *)
Theorem raw_constructor_retry : forall A fresh token (x y : A) ex
    (s : laid_memory (option A)),
  owns (laid_heap s) fresh token -> cells (laid_heap s) token = Some None ->
  construct_reserved_buffer fresh x (Some ex) s = Raised s ex /\
  construct_reserved_buffer fresh y None s = Returned (update_buffer s token (Some y)) tt.
Proof.
  intros A fresh token x y ex s O C. split.
  - eapply raw_constructor_failure_exact; eassumption.
  - unfold construct_reserved_buffer, owns in *. now rewrite O, C.
Qed.

(* A live constructed payload rejects every subsequent local construction,
   including one configured to throw. No well-formedness premise is needed. *)
Theorem raw_constructor_live_rejects_all : forall A fresh token (x : A)
    (s : laid_memory (option A)),
  owns (laid_heap s) fresh token -> cells (laid_heap s) token = Some (Some x) ->
  forall (y : A) f, construct_reserved_buffer fresh y f s = Undefined.
Proof.
  intros A fresh token x s O C y f.
  eapply reserved_buffer_cannot_construct_twice; eassumption.
Qed.

(* Construction is a local payload update: every owner slot is preserved,
   including empty slots, and unrelated payloads retain their exact value. *)
Theorem raw_constructor_preserves_slots : forall A fresh (x : A) f
    (s t : laid_memory (option A)),
  construct_reserved_buffer fresh x f s = Returned t tt ->
  slots (laid_heap t) = slots (laid_heap s).
Proof.
  intros A fresh x f s t E. unfold construct_reserved_buffer in E.
  destruct (slots (laid_heap s) fresh) as [[token|]|]; try discriminate.
  destruct (cells (laid_heap s) token) as [[old|]|]; try discriminate.
  destruct f; [discriminate|]. inversion E; subst t. reflexivity.
Qed.

Theorem raw_constructor_preserves_other_owner : forall A fresh other token
    (x : A) f (s t : laid_memory (option A)),
  laid_wf s -> owns (laid_heap s) other token ->
  (forall p, owns (laid_heap s) fresh p -> p <> token) ->
  construct_reserved_buffer fresh x f s = Returned t tt ->
  owns (laid_heap t) other token /\
  cells (laid_heap t) token = cells (laid_heap s) token /\
  laid_layout t token = laid_layout s token.
Proof.
  intros A fresh other token x f s t W O D E.
  destruct (construct_reserved_buffer_exact A fresh x f s t W E)
    as [p [Own [Raw [NewOwn [NewCell [Wt [Layout [Next Other]]]]]]]].
  split.
  - unfold owns in *. rewrite (raw_constructor_preserves_slots A fresh x f s t E). exact O.
  - split.
    + apply Other. intro Eq. apply (D p Own). symmetry. exact Eq.
    + now rewrite Layout.
Qed.

(* Rollback preserves the observable owner read, not only individual maps. *)
Theorem construction_transaction_rollback_reads : forall A abi n base tag fresh
    (x : A) af (s u : laid_memory (option A)) ex,
  laid_wf s -> reserve_raw_buffer abi n base tag fresh af s = Returned u tt ->
  exists t, construct_buffer_transaction abi n base tag fresh x af (Some ex) s = Raised t ex /\
    laid_wf t /\
    (forall owner, read_owned (laid_heap t) owner = read_owned (laid_heap s) owner).
Proof.
  intros A abi n base tag fresh x af s u ex W E.
  destruct (construction_transaction_full_rollback A abi n base tag fresh x af s u ex W E)
    as [t [T [Wt [L [C [Slots [Cells [Layouts Next]]]]]]]].
  exists t. split; [exact T|]. split; [exact Wt|].
  intro owner. unfold read_owned. rewrite Slots.
  destruct (slots (laid_heap s) owner) as [[token|]|]; try reflexivity.
  apply Cells.
Qed.

(* Destruction of a live reservation removes its allocation identity.
   These facts concern the model transition, not arbitrary C++ destructors. *)
Theorem frame_destroy_live_exact : forall A (s t : laid_memory A) owner token,
  laid_wf s -> owns (laid_heap s) owner token ->
  laid_destroy owner s = Returned t tt ->
  laid_wf t /\ laid_layout t token = None /\ cells (laid_heap t) token = None /\
  next_address (laid_heap t) = next_address (laid_heap s).
Proof.
  intros A s t owner token W O E.
  pose proof O as Slot. unfold owns in Slot.
  unfold laid_destroy in E. rewrite Slot in E. inversion E; subst t.
  split; [now apply laid_drop_wf|]. split.
  - cbn [laid_drop laid_layout]. rewrite Slot. apply update_same.
  - split.
    + cbn [laid_drop laid_heap]. now apply drop_cell_dead.
    + reflexivity.
Qed.

Theorem frame_destroy_other_owner : forall A (s t : laid_memory A) owner other token,
  laid_wf s -> owner <> other -> owns (laid_heap s) other token ->
  laid_destroy owner s = Returned t tt ->
  owns (laid_heap t) other token /\ cells (laid_heap t) token = cells (laid_heap s) token /\
  laid_layout t token = laid_layout s token.
Proof.
  intros A s t owner other token W N O E.
  unfold laid_destroy in E. destruct (slots (laid_heap s) owner) as [p|] eqn:D; [|discriminate].
  pose proof (proj1 W) as H.
  inversion E; subst t. split.
  - unfold owns in *. cbn [laid_drop laid_heap]. rewrite drop_slot_other by congruence. exact O.
  - split.
    + cbn [laid_drop laid_heap]. apply drop_cell_other with (j := other); auto.
    + cbn [laid_drop laid_layout]. rewrite D. destruct p as [old|]; [|reflexivity].
      apply update_other. intro Q. subst old. apply N.
      eapply unique_owner; eauto.
Qed.

Theorem frame_destroy_invalidates_read : forall A (s t : laid_memory A) owner ptr access,
  laid_wf s -> owns (laid_heap s) owner (pointer_token ptr) ->
  laid_destroy owner s = Returned t tt -> laid_read ptr access t = Undefined.
Proof.
  intros A s t owner ptr access W O E.
  destruct (frame_destroy_live_exact A s t owner (pointer_token ptr) W O E) as [_ [L _]].
  unfold laid_read. now rewrite L.
Qed.

(* Frame rule for reads through a surviving allocation. The pointer's
   identity, layout and payload are preserved, not merely its byte address. *)
Theorem frame_destroy_preserves_other_read : forall A (s t : laid_memory A) owner other ptr access x,
  laid_wf s -> owner <> other -> owns (laid_heap s) other (pointer_token ptr) ->
  laid_destroy owner s = Returned t tt ->
  laid_read ptr access s = Returned s x -> laid_read ptr access t = Returned t x.
Proof.
  intros A s t owner other ptr access x W N O E R.
  destruct (frame_destroy_other_owner A s t owner other (pointer_token ptr) W N O E)
    as [_ [C L]].
  unfold laid_read in *. rewrite L, C.
  destruct (laid_layout s (pointer_token ptr)) as [layout|]; try discriminate.
  destruct (cells (laid_heap s) (pointer_token ptr)) as [value|]; try discriminate.
  destruct (complete_accessb layout ptr access); inversion R; reflexivity.
Qed.

(* A dead allocation cannot be written through its former pointer either. *)
Theorem frame_destroy_invalidates_store : forall A (s t : laid_memory A) owner ptr access x,
  laid_wf s -> owns (laid_heap s) owner (pointer_token ptr) ->
  laid_destroy owner s = Returned t tt -> laid_store ptr access x t = Undefined.
Proof.
  intros A s t owner ptr access x W O E.
  destruct (frame_destroy_live_exact A s t owner (pointer_token ptr) W O E) as [_ [L _]].
  unfold laid_store. rewrite L. reflexivity.
Qed.

(* A surviving owner retains its observable payload after destruction. *)
Theorem frame_destroy_preserves_other_owned_read : forall A (s t : laid_memory A) owner other token,
  laid_wf s -> owner <> other -> owns (laid_heap s) other token ->
  laid_destroy owner s = Returned t tt ->
  read_owned (laid_heap t) other = read_owned (laid_heap s) other.
Proof.
  intros A s t owner other token W N O E.
  destruct (frame_destroy_other_owner A s t owner other token W N O E) as [T [C _]].
  unfold owns in O, T. unfold read_owned. rewrite T, O. exact C.
Qed.
