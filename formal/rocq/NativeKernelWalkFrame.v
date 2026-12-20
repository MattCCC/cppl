From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxPlatform NativeKernelOrderedTable NativeX86Traversal NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelObjects NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideEmpty
  NativeWideMemory NativeWideFields NativeWideInputs NativeX86Copy NativeX86Empty
  NativeX86Registers NativeX86Result NativeX86Image NativeX86Epilogue NativeX86Stack NativeWideCaller NativeWideImage NativeWideFinish
  NativeX86Entry NativeX86Clone NativeWideFrame NativeWideInvocation NativeWideExact.
From CppL Require Import NativeKernelSysvFrames NativeKernelSysvSave NativeKernelSysvCall NativeKernelSysvBack.
From CppL Require Import NativeKernelSysvInputs.
From CppL Require Import NativeKernelSysvDispatch NativeKernelSysvTransfer.
From CppL Require Import NativeKernelSysvArrival.
From CppL Require Import NativeKernelSysvTargets NativeKernelSysvExit NativeKernelSysvInvocation NativeKernelSysvOperands NativeKernelSysvExact.
From CppL Require Import NativeKernelSysvBytes NativeKernelSysvEffects NativeKernelSysvObservation.
From CppL Require Import NativeKernelSysvFrameProof NativeKernelSysvIsolation.
From CppL Require Import NativeKernelSysvReadout.
From CppL Require Import NativeKernelSysvLayout NativeKernelSysvEncoding NativeKernelSysvInstalled NativeKernelSysvSetup.
From CppL Require Import NativeKernelSysvCompleteInputs NativeKernelSysvWrap.
From CppL Require Import NativeKernelSysvDifference NativeKernelSysvPayload.
From CppL Require Import NativeKernelSysvDirect.
From CppL Require Import NativeKernelSysvReplayEntry NativeKernelSysvFront NativeKernelSysvFollow.
From CppL Require Import NativeKernelSysvSimulator.
From CppL Require Import NativeKernelSysvDispatchKinds NativeKernelSysvInvocationReplay.
From CppL Require Import NativeKernelWalkDecode NativeKernelWalkTargets NativeKernelWalkStep NativeKernelWalkFirst.
From CppL Require Import NativeKernelWalkErase NativeKernelWalkSibling NativeKernelWalkParent NativeKernelWalkClock.
From CppL Require Import NativeKernelWalkLinks NativeKernelWalkKeep NativeKernelWalkMinimum NativeKernelWalkDescent.
From CppL Require Import NativeKernelWalkClimb NativeKernelWalkChain NativeKernelWalkInorder NativeKernelWalkStop.
From CppL Require Import NativeKernelWalkSeek NativeKernelWalkRows NativeKernelWalkScan.
From CppL Require Import NativeKernelWalkDispatch NativeKernelWalkScanExact.
Import ListNotations.
Local Open Scope Z_scope.

Definition node_frame m n place t :=
  forall p, In p (tree_order place t) -> node_extent p -> same_node_words m n p.

Definition clear_tree s place t := Forall (fun p => outside_frames s p 64) (tree_order place t).

Theorem node_frame_parts : forall m n place l a k v h r,
  node_frame m n place (Branch l a k v h r) <->
  node_frame m n place l /\ (node_extent (place a) -> same_node_words m n (place a)) /\
  node_frame m n place r.
Proof.
  unfold node_frame. intros. rewrite tree_order_branch. split.
  - intro F. split.
    + intros p I. apply F. apply in_or_app. now left.
    + split.
      * apply F. apply in_or_app. right. now left.
      * intros p I. apply F. apply in_or_app. right. now right.
  - intros (L & H & R) p I. apply in_app_or in I as [I|[<-|I]].
    + exact (L _ I).
    + exact H.
    + exact (R _ I).
Qed.

Theorem links_frame : forall m n place up t, linked_tree m place up t ->
  node_frame m n place t -> linked_tree n place up t.
Proof.
  intros m n place up t. revert up. induction t as [|l Left a k v h r Right];
    intros up T F;[exact I|].
  destruct T as (E & P & L & R & D & TL & TR). apply node_frame_parts in F as (A & B & C).
  destruct (links_preserved _ _ _ E (B E)) as (X & Y & Z).
  cbn [linked_tree]. rewrite X,Y,Z.
  exact (conj E (conj P (conj L (conj R (conj D (conj (Left _ TL A) (Right _ TR C))))))).
Qed.

Theorem dispatch_tree_frame : forall s x y dst tls m r u pc place t,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  m x = 0 -> dispatch_from s x y dst tls m r u pc -> clear_tree s place t ->
  node_frame m (mem u) place t.
Proof.
  intros * P M R G X D Tree a A F. unfold clear_tree in Tree.
  exact (dispatch_node _ _ _ _ _ _ _ _ _ P M R G X D a F
    (proj1 (Forall_forall _ _) Tree _ A)).
Qed.

Theorem dispatch_tree_links : forall s x y dst tls m r u pc place t,
  placed_arguments s x y dst -> data_words m -> data_words r -> word (tls 40) ->
  m x = 0 -> dispatch_from s x y dst tls m r u pc ->
  linked_tree m place 0 t -> clear_tree s place t -> linked_tree (mem u) place 0 t.
Proof.
  intros * P M R G X D T A.
  exact (links_frame _ _ _ _ _ T (dispatch_tree_frame _ _ _ _ _ _ _ _ _ _ _ P M R G X D A)).
Qed.

Theorem linked_extent : forall m place up t, linked_tree m place up t ->
  Forall node_extent (tree_order place t).
Proof.
  intros m place up t. revert up. induction t as [|l L a k v h r R];intros up T;[constructor|].
  destruct T as (E & _ & _ & _ & _ & A & B).
  rewrite tree_order_branch,Forall_app. split;[exact (L _ A)|]. constructor;[exact E|exact (R _ B)].
Qed.

Theorem framed_coefficients : forall m n place up t,
  linked_tree m place up t -> node_frame m n place t ->
  map (read_wide n) (tree_order place t) = map (read_wide m) (tree_order place t).
Proof.
  intros * T Frame. apply map_ext_in. intros p I.
  pose proof (proj1 (Forall_forall _ _) (linked_extent _ _ _ _ T) _ I) as E.
  exact (payload_preserved _ _ _ E (Frame _ I E)).
Qed.
