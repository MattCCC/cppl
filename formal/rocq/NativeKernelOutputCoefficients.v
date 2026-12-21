From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxPlatform NativeKernelOrderedTable NativeX86Traversal NativeCxxHeap NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelObjects NativeCxxSyntax NativeKernelEncoding NativeKernelCertificate NativeKernelLinearState
  NativeWideSource NativeWideCorrespondence NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideEmpty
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
From CppL Require Import NativeKernelWalkFrame NativeKernelWalkDistinct.
From CppL Require Import NativeKernelWalkProjection NativeKernelWalkIndex.
From CppL Require Import NativeKernelWalkCoefficient NativeKernelWalkRowBlock NativeKernelWalkRowExit.
From CppL Require Import NativeKernelWalkRowFrame NativeKernelWalkRowKinds.
From CppL Require Import NativeKernelSysvResultMemory NativeKernelWalkFinalBlock NativeKernelWalkTerminal.
From CppL Require Import NativeKernelWalkContinue NativeKernelWalkTerminalExact NativeKernelWalkRowSource.
From CppL Require Import NativeKernelWalkReplies.
From CppL Require Import NativeKernelWalkCycle NativeKernelWalkReplyFrame.
From CppL Require Import NativeKernelWalkCyclePost.
From CppL Require Import NativeKernelWalkLoop.
From CppL Require Import NativeKernelWalkRoute.
From CppL Require Import NativeKernelWalkLoopClock NativeKernelWalkLoopPost.
From CppL Require Import NativeKernelWalkLoopBound.
From CppL Require Import NativeKernelWalkLoopStart.
From CppL Require Import NativeKernelWalkLoopFinish NativeKernelWalkReplayScan NativeKernelWalkTerminalSource.
From CppL Require Import NativeKernelWalkPrefixState.
From CppL Require Import NativeKernelWalkMachine NativeKernelWalkOffers NativeKernelWalkGuarded NativeKernelTableStarted.
From CppL Require Import NativeKernelOutputWrites.
From CppL Require Import NativeKernelOutputWritePath.
From CppL Require Import NativeKernelWalkFresh NativeKernelWalkFrame NativeKernelWalkCyclePost NativeKernelTableLinked NativeKernelLinearState NativeKernelOutputZeros NativeKernelWalkDispatch NativeKernelWalkRowSource NativeKernelOutputMachineWrites.
Import ListNotations.
Local Open Scope Z_scope.

Definition wrote_row (row : nat * Z) w :=
  let p := write_site w in
  let s := insert_state w in
  read_pair_at (mem s) p = (VInt (KU 32) (Z.of_nat (fst row)),VInt (KI 128) 0) /\
  coefficient_delta s = -snd row /\
  read_wide (mem (row_cpu (write_exit w))) p = -snd row /\
  read_pair_at (mem (row_cpu (write_exit w))) p =
    (VInt (KU 32) (Z.of_nat (fst row)),VInt (KI 128) (-snd row)) /\
  calls_erase w = Z.eqb (snd row) 0.

Lemma fresh_write : forall answer m r w n next k v,
  inserts_zero answer -> field_fits (write_site w) -> completed_write answer m r w n next ->
  read_pair_at m (read_site w) = (VInt (KU 32) (Z.of_nat k),VInt (KI 128) v) ->
  wrote_row (k,v) w.
Proof.
  intros * Fresh Field (Source & Reply & Row & Advance & _ & Post & Fit & Erase) Pair.
  rewrite Source in Pair.
  pose proof (fresh_delta _ _ _ _ Fresh Reply) as Delta.
  pose proof (inserted_pair _ _ _ _ Fresh Reply) as Insert. rewrite Pair in Insert.
  assert (Val : read_wide m (r 15) = v).
  { unfold read_pair_at in Pair. now injection Pair. }
  rewrite Val in Delta.
  assert (Stored : read_wide (mem (row_cpu (write_exit w))) (write_site w) = -v).
  { unfold write_site. rewrite (proj1 (proj2 (proj2 Post))),(convert_in_kind _ _ Fit). exact Delta. }
  split;[exact Insert|]. split;[exact Delta|]. split;[exact Stored|]. split.
  - destruct (field_offsets _ Field) as (L & H & _).
    destruct Post as (_ & _ & _ & _ & Keep).
    unfold write_site in L,H,Stored |- *. cbv zeta. unfold read_pair_at.
    rewrite Stored,Keep by lia. unfold read_pair_at in Insert. cbn [fst] in Insert.
    injection Insert as Key. now rewrite Key.
  - rewrite Erase,Delta. cbn [snd]. apply Bool.eq_true_iff_eq.
    rewrite !Z.eqb_eq. lia.
Qed.

Lemma preserved_pairs : forall place t m n xs, linked_tree m place 0 t ->
  node_frame m n place t -> incl xs (tree_order place t) ->
  map (read_pair_at n) xs = map (read_pair_at m) xs.
Proof.
  intros * Links Frame Sub. apply map_ext_in. intros p I.
  pose proof (proj1 (Forall_forall _ _) (linked_extent _ _ _ _ Links) _ (Sub p I)) as Ext.
  pose proof (Frame _ (Sub _ I) Ext) as Same.
  pose proof (Same 0 ltac:(lia) (Z.divide_0_r 8)) as Key. rewrite Z.add_0_r in Key.
  unfold read_pair_at. rewrite Key,(NativeKernelWalkDispatch.payload_preserved _ _ _ Ext Same).
  reflexivity.
Qed.

Local Opaque run_cycle.

Theorem path_coefficients : forall place t answer limit m st ws last ret D,
  inserts_zero answer -> framed_replies place t answer ->
  write_path answer limit m st ws last ret ->
  linked_tree m place 0 t -> incl (map read_site ws) (tree_order place t) ->
  map (read_pair_at m) (map read_site ws) = enc_terms D ->
  Forall2 wrote_row D ws.
Proof.
  intros * Fresh Frame Path. revert D.
  induction Path as [|m r zf w n next u ws last ret Step Go Tail IH];
    intros [|[k v] D] Tree Sub Pairs;try discriminate Pairs;[constructor|].
  cbn [map enc_terms] in Pairs. injection Pairs as Key Val Rest.
  constructor.
  - refine (fresh_write _ _ _ _ _ _ _ _ Fresh _ Step _).
    + destruct Step as (_ & Reply & _).
      exact (proj1 (proj2 (proj2 (proj2 (Frame _ _ Reply))))).
    + unfold read_pair_at. now rewrite Key,Val.
  - destruct Step as (_ & Reply & Row & Advance & _).
    pose proof (supplied_insert _ _ _ _ _ Reply Row) as Cycle. rewrite Advance in Cycle.
    destruct (cycle_exact _ _ _ _ _ _ Frame Tree Cycle) as [_ [_ Unchanged]].
    assert (Incl : incl (map read_site ws) (tree_order place t)).
    { intros p I. apply Sub. now right. }
    apply IH;[exact (links_frame _ _ _ _ _ Tree Unchanged)|exact Incl|].
    rewrite (preserved_pairs _ _ _ _ _ Tree Unchanged Incl). exact Rest.
Qed.
