(* For a borrowed argument, frame the initialized owner at the cut.
   Preserving just the final subobject would not preserve this witness. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxRepresentation NativeCxxLogic NativeCxxFrames NativeKernelObjects NativeKernelEncoding
  NativeKernelRepresentation KernelEntry NativeObligations NativeKernelSoundness NativeKernelOwnerStorage
  NativeKernelCallerLifetime NativeKernelCallerHistory NativeKernelArgumentOwners
  NativeKernelMemoryImage NativeKernelImageStorage.
From CppL Require Import NativeCxxOperands NativeKernelObservedInputs.
From CppL Require Import NativeKernelOwnerCuts.
From CppL Require Import NativeKernelOwnerCandidates.
From CppL Require Import NativeKernelOwnerAmbiguity.
From CppL Require Import NativeKernelPublicLocations NativeKernelBorrowFrame.
From CppL Require Import NativeKernelCallerInstruction NativeKernelCallerReplay NativeKernelCallerStackEffect NativeKernelCallerGenerations.
From CppL Require Import NativeKernelCallerExpiry NativeKernelBorrowWindow NativeKernelSlotReplacement NativeKernelSelectorReplacement.
From CppL Require Import NativeKernelPathReplacement NativeKernelPathOrder NativeKernelProjectionApart NativeKernelAssignProjection.
Import ListNotations.
Local Open Scope nat_scope.


Definition prefix_place p n := Place (root p) (version p) (firstn n (path p)).

Definition cut_frame r n ops :=
  match r with
  | RVal _ => true
  | RLoc p | RMove p => place_frame (prefix_place p n) ops
  end.

Theorem inspect_by_prefix : forall M p n,
  inspect_place M p n =
    match fetch M (prefix_place p n) with
    | Some v => option_map (fun w => (v,w)) (path_get (skipn n (path p)) v)
    | None => None
    end.
Proof.
  intros. unfold inspect_place,fetch,prefix_place,current. cbn [root path version].
  destruct (lookup (root p) M) as [c|]; [|reflexivity].
  now destruct (match version p with None => true | Some g => Nat.eqb g (generation c) end).
Qed.

Theorem inspect_before_clock : forall s p n v w,
  live s -> inspect_place (memory s) p n = Some (v,w) -> root p < next s.
Proof.
  intros * Live Read. apply inspect_fetch in Read. unfold fetch in Read.
  destruct (lookup (root p) (memory s)) as [c|] eqn:At; [|discriminate].
  exact (stacked_below _ _ Live _ _ At).
Qed.

Theorem place_cut_preserved : forall s ops t p n v w,
  live s -> replay_caller s ops = Some t ->
  inspect_place (memory s) p n = Some (v,w) ->
  place_frame (prefix_place p n) ops = true ->
  inspect_place (memory t) p n = Some (v,w).
Proof.
  intros * Live Run Read Frame. pose proof (inspect_before_clock _ _ _ _ _ Live Read) as Clock.
  rewrite inspect_by_prefix in *. rewrite (framed_replay (prefix_place p n) s ops t Clock Run Frame).
  exact Read.
Qed.

Theorem framed_argument : forall s ops t r n v w, live s -> replay_caller s ops = Some t ->
  inspect_argument (memory s) r n = Some (v,w) -> cut_frame r n ops = true ->
  inspect_argument (memory t) r n = Some (v,w).
Proof.
  intros s ops t [x|p|p] n v w Live Run Read Frame; [exact Read| |];
    exact (place_cut_preserved s ops t p n v w Live Run Read Frame).
Qed.

Theorem frame_preserves_slot : forall s ops t owners r w n i,
  live s -> replay_caller s ops = Some t ->
  slot_at (memory s) owners r w n i -> cut_frame r n ops = true ->
  slot_at (memory t) owners r w n i.
Proof.
  intros * Live Run [v [Read At]] Frame. exists v.
  exact (conj (framed_argument _ _ _ _ _ _ _ Live Run Read Frame) At).
Qed.

Theorem frame_preserves_candidate : forall s ops t owners r w n i,
  live s -> replay_caller s ops = Some t ->
  In (n,i) (owner_candidates (memory s) owners r w) -> cut_frame r n ops = true ->
  In (n,i) (owner_candidates (memory t) owners r w).
Proof.
  intros * Live Run. rewrite !owner_candidates_exact. intros [Bound At] Frame.
  split;[exact Bound|]. exact (frame_preserves_slot _ _ _ _ _ _ _ _ Live Run At Frame).
Qed.

Theorem cut_frame_firstn : forall r n ops,
  cut_frame r n ops = true -> forall k, cut_frame r n (firstn k ops) = true.
Proof.
  intros [v|p|p] n ops Frame k;[reflexivity| |];
    exact (place_frame_prefix _ _ Frame k).
Qed.

Theorem persistent_candidate : forall s ops t owners r w n i,
  live s -> replay_caller s ops = Some t ->
  In (n,i) (owner_candidates (memory s) owners r w) -> cut_frame r n ops = true ->
  forall k, exists u, replay_caller s (firstn k ops) = Some u /\
    In (n,i) (owner_candidates (memory u) owners r w).
Proof.
  intros * Live Run Hit Frame k. destruct (replay_prefix_state _ _ _ Run k) as [u [Before _]].
  exists u. split;[exact Before|].
  exact (frame_preserves_candidate _ _ _ _ _ _ _ _ Live Before Hit (cut_frame_firstn _ _ _ Frame k)).
Qed.

Definition stable_location M owners r w ops :=
  existsb (fun candidate => cut_frame r (fst candidate) ops) (owner_candidates M owners r w).

Theorem stable_location_exact : forall M owners r w ops,
  stable_location M owners r w ops = true <->
  exists n i, n <= cut_limit r /\ slot_at M owners r w n i /\ cut_frame r n ops = true.
Proof.
  intros. unfold stable_location. rewrite existsb_exists. split.
  - intros ([n i] & Hit & Frame). apply owner_candidates_exact in Hit as [Bound At].
    now exists n,i.
  - intros (n & i & Bound & At & Frame). exists (n,i). split; [now apply owner_candidates_exact|exact Frame].
Qed.

Theorem preserved_location : forall s ops t owners r w, live s -> replay_caller s ops = Some t ->
  stable_location (memory s) owners r w ops = true -> located_in (memory t) owners r w.
Proof.
  intros * Live Run Stable. apply stable_location_exact in Stable as (n & i & _ & At & Frame).
  exists n,i. exact (frame_preserves_slot _ _ _ _ _ _ _ _ Live Run At Frame).
Qed.
