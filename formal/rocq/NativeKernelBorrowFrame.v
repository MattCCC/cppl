(* A syntactic frame guarantees that fetch is unchanged, even if the
   original read failed. It requires the root to predate the replay. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeCxxFrames NativeCxxOperands NativeKernelCallerLifetime NativeKernelCallerHistory.
From CppL Require Import NativeKernelCallerInstruction NativeKernelCallerReplay.
From CppL Require Import NativeKernelCallerStackEffect NativeKernelCallerGenerations.
From CppL Require Import NativeKernelCallerExpiry.
From CppL Require Import NativeKernelBorrowWindow NativeKernelSlotReplacement NativeKernelSelectorReplacement NativeKernelPathReplacement NativeKernelPathOrder NativeKernelProjectionApart.
From CppL Require Import NativeKernelAssignProjection.
Import ListNotations.
Local Open Scope nat_scope.

Definition preserves_place q op :=
  match op with
  | EnterScope _ | RequestSpace _ _ _ => true
  | LeaveScope key => negb (Nat.eqb (root q) key)
  | ChangeObject b p _ => misses_place b p q
  end.

Definition place_frame q ops := forallb (preserves_place q) ops.

Theorem place_frame_join : forall q xs ys, place_frame q (xs ++ ys) = true <->
  place_frame q xs = true /\ place_frame q ys = true.
Proof. intros. unfold place_frame. now rewrite forallb_app,andb_true_iff. Qed.

Theorem place_frame_prefix : forall q ops, place_frame q ops = true ->
  forall k, place_frame q (firstn k ops) = true.
Proof.
  intros * Frame k. rewrite <- (firstn_skipn k ops) in Frame. now apply place_frame_join in Frame as [Before _].
Qed.

Theorem preserves_validity : forall q op, preserves_place q op = true -> invalidates q op = false.
Proof.
  intros q [v|key|b p v|E ds reply]; cbn [preserves_place invalidates rewrites_root].
  - now destruct (version q).
  - now rewrite negb_true_iff.
  - unfold misses_place,moves_version. destruct (Nat.eqb (root q) (root p));
      destruct (version q),b; cbn [negb andb]; intro H; try discriminate; reflexivity.
  - now destruct (version q).
Qed.

Theorem place_frame_retained : forall q ops, place_frame q ops = true ->
  first_loss q ops = None.
Proof.
  intros q ops Frame. apply first_loss_none. unfold loses_borrow,place_frame in *.
  rewrite forallb_forall in Frame. rewrite <- not_true_iff_false,existsb_exists.
  intros (op & At & Lost). rewrite (preserves_validity _ _ (Frame op At)) in Lost. discriminate.
Qed.

Theorem preserves_read : forall q s op t, root q < next s -> caller_step s op = Some t ->
  preserves_place q op = true -> fetch (memory t) q = fetch (memory s) q.
Proof.
  intros q s [v|key|b p v|E ds reply] t Old Run Frame.
  - injection Run as <-. unfold fetch. cbn [memory lookup].
    assert (Ne : (root q =? next s) = false) by (apply Nat.eqb_neq;lia).
    now rewrite Ne.
  - cbn [preserves_place] in Frame. rewrite negb_true_iff,Nat.eqb_neq in Frame.
    unfold fetch. now rewrite (release_elsewhere s t key _ Run Frame).
  - exact (change_misses _ _ _ _ _ Run _ Frame).
  - apply request_exact in Run as [_ ->]. reflexivity.
Qed.

Theorem framed_replay : forall q s ops t, root q < next s ->
  replay_caller s ops = Some t -> place_frame q ops = true ->
  fetch (memory t) q = fetch (memory s) q.
Proof.
  intros q s ops. revert s. induction ops as [|op rest IH]; intros s t Old Run Frame.
  - injection Run as <-. reflexivity.
  - cbn [replay_caller] in Run. destruct (caller_step s op) as [u|] eqn:Step; [|discriminate].
    unfold place_frame in Frame. cbn [forallb] in Frame. apply andb_true_iff in Frame as [One More].
    pose proof (proj1 (caller_totals s [op] u (proj2 (replay_caller_one _ _ _) Step))) as Time.
    assert (Later : root q < next u) by lia.
    rewrite (IH _ _ Later Run More). exact (preserves_read _ _ _ _ Old Step One).
Qed.

Theorem framed_prefixes : forall q s ops t, root q < next s ->
  replay_caller s ops = Some t -> place_frame q ops = true ->
  forall k, exists u, replay_caller s (firstn k ops) = Some u /\
    fetch (memory u) q = fetch (memory s) q.
Proof.
  intros * Old Run Frame k. destruct (replay_prefix_state _ _ _ Run k) as [u [Before _]].
  exists u. split;[exact Before|].
  exact (framed_replay _ _ _ _ Old Before (place_frame_prefix _ _ Frame k)).
Qed.

Theorem changed_read_instruction : forall q s ops t, root q < next s ->
  replay_caller s ops = Some t -> fetch (memory t) q <> fetch (memory s) q ->
  exists op, In op ops /\ preserves_place q op = false.
Proof.
  intros * Old Run Diff. assert (Bad : place_frame q ops = false).
  { rewrite <- not_true_iff_false. intro Frame. exact (Diff (framed_replay _ _ _ _ Old Run Frame)). }
  unfold place_frame in Bad. clear -Bad. induction ops as [|op rest IH];[discriminate|].
  cbn [forallb] in Bad. apply andb_false_iff in Bad as [Here|Later].
  - exists op. split;[now left|exact Here].
  - destruct (IH Later) as (x & Hit & Fault). exists x. split;[now right|exact Fault].
Qed.

Theorem intervening_write : forall q s ops t, root q < next s ->
  replay_caller s ops = Some t -> fetch (memory t) q <> fetch (memory s) q ->
  loses_borrow q ops = false ->
  exists b p w, In (ChangeObject b p w) ops /\ root q = root p /\ divergent (path p) (path q) = false.
Proof.
  intros * Old Run Diff Kept.
  destruct (changed_read_instruction _ _ _ _ Old Run Diff) as (op & Hit & Fault).
  assert (Safe : invalidates q op = false).
  { rewrite <- not_true_iff_false. intro Bad. unfold loses_borrow in Kept.
    rewrite <- not_true_iff_false,existsb_exists in Kept. apply Kept. now exists op. }
  destruct op as [v|key|b p w|E ds answer];try discriminate.
  - cbn [invalidates] in Safe. cbn [preserves_place] in Fault. rewrite Safe in Fault. discriminate.
  - exists b,p,w. split;[exact Hit|]. unfold preserves_place,misses_place in Fault.
    destruct (Nat.eqb (root q) (root p)) eqn:Test; [|discriminate].
    split;[now apply Nat.eqb_eq|]. unfold moves_version in Fault.
    cbn [invalidates rewrites_root] in Safe. rewrite Test in Safe.
    destruct (version q),b;cbn [negb andb] in *;try discriminate;assumption.
Qed.
