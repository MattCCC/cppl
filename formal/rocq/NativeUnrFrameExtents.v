(* The old allocation is read from the receiver. Its successor is
   justified by a grant, never by the result's shape alone. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelFrameBuffer
  NativeUnrTarget NativeUnrMachine NativeUnrAnswering NativeUnrBufferMachine
  NativeUnrBufferLogic NativeUnrBufferSource NativeUnrBufferContracts NativeUnrBufferJoin
  NativeUnrBufferAgreement NativeUnrBufferHost NativeUnrBufferEndpoint
  NativeUnrTableNames NativeUnrKernelMembers NativeUnrFrameBlocks.
From CppL Require NativeUnrFrameFunding NativeUnrFrameGrowth NativeUnrFrameAppend
  NativeUnrFrameStable NativeUnrFrameCleanup NativeUnrBufferBound.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Module Grant := NativeUnrFrameFunding.
Module G := NativeUnrFrameGrowth.
Module L := NativeUnrFrameAppend.
Module C := NativeUnrFrameCleanup.
Module S := NativeUnrFrameStable.

Local Lemma grown : forall E f h u t a g data xs cap ys n,
  numbered h -> backed E f h -> buffer_at E t a g data xs cap h ->
  G.replaced_block data h u t ys n -> length ys <= n ->
  extent_at E f (next (blocks h)) t n -> backed E f u.
Proof.
  intros * Names Fits At Swap Le Here.
  unfold backed. rewrite Swap. cbn [memory]. apply fresh; [|exact Le|exact Here].
  destruct data as [b|]; [|exact Fits].
  destruct At as (_ & _ & _ & _ & _ & gen & Read).
  pose proof (remove_cell_drop _ _ _ Read) as Out.
  exact (NativeUnrFrameBlocks.without _ _ _ _ _ Fits Out (remove_cell_gone _ _ _ (proj1 Names) Out)).
Qed.

Local Lemma kept : forall E f h u t a g g' data xs ys cap,
  backed E f h -> buffer_at E t a g data xs cap h -> buffer_at E t a g' data ys cap u ->
  (forall c, data <> Some c -> lookup c (memory (blocks u)) = lookup c (memory (blocks h))) ->
  backed E f u.
Proof.
  intros * Fits At New Other. destruct data as [b|].
  - refine (changed _ _ _ _ _ _ _ _ _ _ _ _ Fits At New _). intros. apply Other. congruence.
  - intros c cl Read. apply Fits. rewrite <- Other; [exact Read|discriminate].
Qed.

Lemma stable : forall E f own h a t g data xs cap u d,
  backed E f h -> buffer_at E t a g data xs cap h ->
  S.preserved E own h a t g data xs cap u d -> backed E f u.
Proof.
  intros * Fits At (_ & _ & _ & Other & Effect).
  destruct d; try solve [unfold backed; rewrite (proj2 Effect); exact Fits].
  - exact (kept _ _ _ _ _ _ _ _ _ _ _ _ Fits At Effect Other).
  - exact (kept _ _ _ _ _ _ _ _ _ _ _ _ Fits At (proj2 Effect) Other).
  - unfold backed. rewrite (proj2 (proj2 Effect)). exact Fits.
Qed.

Lemma disposed : forall E f own h p t g data xs cap u,
  backed E f h -> C.retired E own h p t g data xs cap u -> backed E f u.
Proof.
  intros * Fits (_ & _ & _ & _ & _ & _ & _ & _ & Released).
  destruct data as [b|].
  - exact (NativeUnrFrameBlocks.without _ _ _ _ _ Fits (proj1 Released) (proj2 Released)).
  - unfold backed. now rewrite Released.
Qed.

Lemma reserve : forall E f h t a g data xs cap n gs u r ns,
  numbered h -> backed E f h -> buffer_at E t a g data xs cap h ->
  G.reserved E t a g data xs cap h n gs u r ->
  flat_map NativeUnrBufferMachine.question gs = flat_map asking ns ->
  (next (blocks h) < next (blocks u) -> Grant.award E f (next (blocks h)) ns) ->
  backed E f u.
Proof.
  intros * Names Fits At (_ & _ & Effect) Notes GrantAt. cbv zeta in Effect.
  destruct (Nat.leb_spec n cap) as [|Gt].
  - destruct Effect as (_ & _ & Eq & _). unfold backed. now rewrite Eq.
  - destruct Effect as [Only Effect].
    destruct (serve E (next (client h)) 0 [Slots t (object_size E t) (Z.of_nat n)]) as [e|].
    + destruct Effect as (_ & Eq & _). unfold backed. now rewrite Eq.
    + destruct Effect as (_ & Swap & _).
      assert (Incr : next (blocks h) < next (blocks u)) by
        (unfold G.replaced_block in Swap; rewrite Swap; cbn [next]; lia).
      refine (grown _ _ _ _ _ _ _ _ _ _ _ _ Names Fits At Swap _ _).
      * exact (Nat.le_trans _ _ _ (proj1 (proj2 At)) (Nat.lt_le_incl _ _ Gt)).
      * exact (Grant.single _ _ _ _ _ _ _ _ _ (GrantAt Incr) Notes Only).
Qed.

Local Lemma no_claim : forall E h own t xs cap d ns c' rw,
  L.argument E h own t xs cap d ns c' rw ->
  forall c q ds, ~ In (Claimed c q ds None) ns.
Proof.
  intros * Arg c q ds. unfold L.argument in Arg. cbv zeta in Arg. destruct d; try contradiction.
  - destruct Arg as (v & w & _ & -> & _). unfold looked,copy_notes.
    destruct (is_seen _), (copy_asks _); cbn [app In]; intuition discriminate.
  - rewrite (proj1 Arg). apply in_nil.
Qed.

Lemma append : forall E f h own t a g data xs cap d ns c' rw ms u r,
  numbered h -> backed E f h -> buffer_at E t a g data xs cap h ->
  L.argument E h own t xs cap d ns c' rw ->
  L.outcome E h t a g data xs cap ns c' rw ms u r ->
  (next (blocks h) < next (blocks u) -> Grant.award E f (next (blocks h)) ms) ->
  backed E f u.
Proof.
  intros * Names Fits At Arg Out GrantAt.
  unfold L.outcome,pushed_back in Out. cbv zeta in Out. destruct Out as [n Out].
  destruct (Nat.ltb (length xs) cap).
  - destruct rw.
    + destruct Out as (_ & b & -> & _ & Eq & Now).
      refine (kept _ _ _ _ _ _ _ _ _ _ _ _ Fits At Now _).
      intros z Other. rewrite Eq. cbn [blocks memory]. apply lookup_put_other. congruence.
    + destruct Out as (_ & _ & -> & _). exact Fits.
  - destruct (Z.of_nat (length xs) =? max_frame (object_size E t))%Z.
    { destruct Out as (_ & _ & -> & _). exact Fits. }
    destruct (serve E (next (client h)) 0 [Slots t (object_size E t) (Z.of_nat (S (length xs)))]).
    { destruct Out as (_ & _ & -> & _). exact Fits. }
    destruct rw as [x|ex]; [|destruct Out as (_ & _ & -> & _); exact Fits].
    destruct Out as (_ & Log & Eq & Now).
    assert (Incr : next (blocks h) < next (blocks u)) by (rewrite Eq; cbn [blocks next]; lia).
    refine (grown E f h u t a g data xs cap (xs ++ [x]) (S (length xs)) Names Fits At _ _ _).
    + rewrite Eq. reflexivity.
    + rewrite length_app. cbn [length]. lia.
    + destruct (GrantAt Incr) as (c & q & t' & n' & Claim & Address).
      rewrite Log in Claim. cbn [In] in Claim.
      destruct Claim as [Bad|[Bad|[Same|Later]]]; try discriminate.
      * injection Same. intros. subst t'. replace (S (length xs)) with n' by lia. exact Address.
      * apply in_app_or in Later as [Later|[Bad|[]]]; [|discriminate].
        exact (False_rect _ (no_claim _ _ _ _ _ _ _ _ _ _ Arg _ _ _ Later)).
Qed.
