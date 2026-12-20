From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeExecution NativeCxxPlatform NativeCxxSyntax NativeCxxSemantics NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeCxxRepresentation
  NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideFrame.
From CppL Require Import NativeKernelBufferPointers.
From CppL Require Import NativeKernelImageStorage NativeKernelSubscriptAllocation NativeKernelBufferIndex.
From CppL Require Import NativeKernelBufferSearch NativeKernelBufferSource NativeKernelProgram.
From CppL Require Import NativeKernelBufferRange NativeKernelBufferHeader.
From CppL Require Import NativeKernelBufferResident.
From CppL Require Import NativeKernelBufferAccess NativeKernelFrameBufferShared.
Import ListNotations.
Local Open Scope Z_scope.

(* Recover only the backing-array number from an object already covered
   by the source invariant. The address and header are chosen separately. *)
Definition array_number M a :=
  match lookup a M with
  | Some (Cell _ (VObj _ (_ :: (_,VPtr d) :: _))) => Some (option_map root d)
  | _ => None
  end.

Theorem array_number_exact : forall t w M a data xs cap,
  holds t w M a data xs cap -> array_number M a = Some data.
Proof.
  intros * H. destruct (holds_object _ _ _ _ _ _ _ H) as [g Obj].
  unfold array_number. rewrite Obj. destruct data; reflexivity.
Qed.

Definition stored_blocks E t h data cap bs p :=
  match (data : option nat) with
  | None => header_region h :: bs
  | Some _ => array_region E t p cap :: header_region h :: bs
  end.

Definition place_buffer E t M a h cap bs :=
  match array_number M a with
  | Some data => option_map (fun p => (data,p,stored_blocks E t h data cap bs p))
      (place_array E t h data cap bs)
  | None => None
  end.

Theorem placed_buffer : forall E t M a data xs cap h bs p blocks m,
  holds t (object_size E t) M a data xs cap ->
  header_fits h -> disjoint (header_region h :: bs) -> data_words m ->
  place_buffer E t M a h cap bs = Some (data,p,blocks) ->
  resident_buffer E t M a data xs cap h p bs (header_set m h p (length xs) cap) /\
  blocks = stored_blocks E t h data cap bs p /\ disjoint blocks.
Proof.
  intros * H Head D W Placed.
  unfold place_buffer in Placed. rewrite (array_number_exact _ _ _ _ _ _ _ H) in Placed.
  destruct (place_array _ _ _ _ _ _) as [addr|] eqn:Pick;[|discriminate Placed].
  injection Placed as <- <-.
  pose proof (make_resident _ _ _ _ _ _ _ _ _ _ _ H Head D W Pick) as Resident.
  split;[exact Resident|]. split;[reflexivity|]. destruct data;[|exact D].
  exact (proj2 (proj1 (array_check_exact _ _ _ _ _) (proj1 (proj2 (proj2 Resident))))).
Qed.

Theorem represented_buffer : forall E t a c s u xs cap data h bs p blocks m,
  buffer_rep E t a c s u xs cap ->
  header_fits h -> disjoint (header_region h :: bs) -> data_words m ->
  place_buffer E t (memory s) a h cap bs = Some (data,p,blocks) ->
  resident_buffer E t (memory s) a data xs cap h p bs (header_set m h p (length xs) cap) /\
  blocks = stored_blocks E t h data cap bs p /\ disjoint blocks /\
  exists g, lookup c (memory u) = Some (Cell g (VVec t xs)).
Proof.
  intros * [_ [[back H] Vector]] Head D W Placed.
  assert (Data : back = data).
  { unfold place_buffer in Placed. rewrite (array_number_exact _ _ _ _ _ _ _ H) in Placed.
    destruct (place_array _ _ _ _ _ _);[|discriminate Placed]. now injection Placed. }
  subst back.
  destruct (placed_buffer _ _ _ _ _ _ _ _ _ _ _ _ H Head D W Placed) as (R & B & L).
  exact (conj R (conj B (conj L Vector))).
Qed.

Theorem buffer_unplaceable : forall E t M a data xs cap h bs,
  holds t (object_size E t) M a data xs cap -> disjoint (header_region h :: bs) ->
  (place_buffer E t M a h cap bs = None <->
   exists b, data = Some b /\
    ~exists p, live_array E t p cap /\ disjoint (array_region E t p cap :: header_region h :: bs)).
Proof.
  intros * H D. unfold place_buffer. rewrite (array_number_exact _ _ _ _ _ _ _ H).
  destruct data as [b|];[|split;[discriminate|intros [b [Bad _]];discriminate Bad]].
  cbn [place_array]. split.
  - intros Missing. exists b. split;[reflexivity|]. apply (proj1 (pick_exhausted E t cap _ D)).
    destruct (pick_array _ _ _ _);[discriminate Missing|reflexivity].
  - intros [b' [_ Bad]]. rewrite (proj2 (pick_exhausted E t cap _ D) Bad). reflexivity.
Qed.
