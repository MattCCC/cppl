(* A call with no container dispatch is replayed with exactly the picks of
   its drawing. The no-stray fact for data accesses comes from the same
   client theorem as the concrete FrameBuffer host. *)
From Stdlib Require Import List Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAdaptive
  NativeUnrEveryPlatform NativeUnrScope NativeUnrPlatforms NativeUnrKernelMembers NativeUnrBufferMachine
  NativeUnrTablePickedHost NativeUnrTableClientPath.
From CppL Require NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferSteps
  NativeUnrBufferSource NativeUnrBufferTags NativeUnrBufferJoin NativeUnrBufferDefinitions
  NativeUnrBufferClosed NativeUnrAnswering NativeUnrTableBirth NativeUnrRun NativeUnrMarks NativeUnrCalls.
Import ListNotations.
Local Open Scope nat_scope.
Module H := NativeUnrBufferHost.
Module B := NativeUnrBufferEndpoint.
Module J := NativeUnrBufferJoin.
Module D := NativeUnrBufferDefinitions.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation host_walk := (walk B.point event non_table_step).
Local Abbreviation source i := (course drawing reply event count (stepping i) (reply_at (actual i))).
Local Abbreviation caller := NativeUnrBufferSteps.outside_calls.
Local Abbreviation tags := NativeUnrBufferTags.tags.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).
Local Abbreviation text := NativeUnrBufferSource.kernel_buffer.
Local Abbreviation member_of := NativeUnrBufferJoin.member.
Local Abbreviation seen E := (H.sees E enter (text E) J.join (member_of E)).
Local Abbreviation staged E sigma own h x :=
  ((E,(sigma,replay own h x)) : NativeUnrBufferEndpoint.point).


Lemma admitted_client : forall i sigma x G own, owed i -> fit (environment i) ->
  J.led i G (sigma,x) -> B.accounts own G -> caller own x -> H.strayb J.join own x = false.
Proof.
  intros * Ow Fit Run A Out. destruct (H.strayb J.join own x) eqn:Bad; [|reflexivity].
  exfalso. destruct (D.split_call i) as [Def|Check].
  - assert (Empty : forall a, own a = false).
    { intro a. destruct (own a) eqn:In; [|reflexivity]. destruct (A _ In) as [Obj _].
      rewrite (D.definition_objects _ _ _ Ow Def Run) in Obj. contradiction. }
    destruct x as [c K s| |]; try discriminate. destruct c; cbn [H.strayb] in Bad; try discriminate Bad.
    1,2: unfold H.whole in Bad; rewrite Empty in Bad; discriminate.
    1: rewrite Empty in Bad; discriminate.
    cbn [caller] in Out. rewrite Out in Bad. discriminate.
  - pose proof (D.checking_ready i Check Ow) as Ready.
    destruct (D.led_reaches _ _ _ Ready Run) as (picks & pi & Prior).
    destruct (NativeUnrBufferSteps.stray_amiss i pi own G _ A Run Bad)
      as (fs & z & Steps & Wrong).
    pose proof (NativeUnrAnswering.course_reached _ _ _ _ _ _ Steps Prior) as After.
    destruct Wrong as [Lost|(F & There & Way)].
    + exact (proj2 (call_paces i picks Ready pi) z After Lost).
    + exact (proj1 D.stays_checks NativeUnrBufferClosed.buffer_stays i F z Check Ow Fit There Way).
Qed.

Lemma picked_client : forall i sigma own h x e tau y,
  owed i -> fit (environment i) ->
  B.client_at i (staged (actual i) sigma own h x) (sigma,x) -> caller own x ->
  on drawing reply event count (stepping i) (reply_at (actual i)) (sigma,x) = Some (e,(tau,y)) ->
  live_client y ->
  exists h', B.stepP (staged (actual i) sigma own h x) = Some (e,staged (actual i) tau own h' y) /\
    keeps_hidden own h h' /\ B.client_at i (staged (actual i) tau own h' y) (tau,y).
Proof.
  intros * Ow Fit [[_ Seen] [(G & Run & Accounts & Tags) _]] Call Move Live.
  change (seen (actual i) (replay own h x) x) in Seen.
  assert (Alive : live_client x).
  { unfold stepping in Move. destruct x; [exact I|exact I|discriminate]. }
  assert (Held : H.held (replay own h x) = own) by (destruct x; [reflexivity|reflexivity|contradiction]).
  cbn [snd] in Accounts, Tags. rewrite Held in Accounts, Tags.
  pose proof (admitted_client _ _ _ _ _ Ow Fit Run Accounts Call) as Free.
  assert (Out : H.outside J.join (replay own h x) = true).
  { destruct x; [exact (NativeUnrTableBirth.outside_host _ _ _ _ h Call)|reflexivity|contradiction]. }
  assert (Tidy : H.tidy (actual i) own h).
  { destruct x; cbn [replay] in Seen; try contradiction; inversion Seen; assumption. }
  destruct (H.pstep (actual i) enter open (text (actual i)) J.join (member_of (actual i))
    (sigma 0) (replay own h x)) as [[a p]|] eqn:Step.
  2: { destruct (H.pstep_stops _ _ _ _ _ _ _ _ Step) as [o Bad].
       destruct x; discriminate Bad || contradiction. }
  rewrite <- Held in Free.
  destruct (H.client_follows _ _ _ _ _ _ _ _ _ _ _ Seen Out Free Step) as (v & Do & Next).
  pose proof Move as One. unfold stepping in One. rewrite pace_on in One. cbn [fst snd] in One.
  change (NativeUnrMachine.step (actual i) enter open (sigma 0) x = Some (a,v)) in Do.
  change (replying (environment i) (reply_at (actual i))) with (actual i) in One. rewrite Do in One. injection One as <- <- <-.
  pose proof (proj2 (NativeUnrBufferSteps.client_cells _ _ _ _ _ _ _ _ _ _ Out Step)) as Outside.
  assert (Shape : exists own' h', p = replay own' h' v).
  { inversion Next; subst; [| |contradiction|contradiction]; do 2 eexists; reflexivity. }
  destruct Shape as (own' & h' & ->).
  rewrite Held in Free. destruct (keeps_checked_step _ _ _ _ _ _ _ _ _ Tidy Call Free Live Step) as [-> Keeps].
  exists h'. split.
  - unfold B.stepP, B.advance, H.ppace. cbn [fst snd]. rewrite Step.
    assert (Pick : H.parranges (replay own h x) = arranges x) by (destruct x; reflexivity).
    rewrite Pick. reflexivity.
  - split; [exact Keeps|]. split; [exact (conj eq_refl Next)|]. split; [|exact Outside].
    exists (J.ghosted G x). split; [exact (J.LedNext _ _ _ _ _ _ Run Move)|].
    cbn [snd]. assert (Same : H.held (replay own h' v) = own)
      by (destruct v; [reflexivity|reflexivity|contradiction]). rewrite Same.
    split; [exact (NativeUnrBufferSteps.accounts_step _ _ _ Accounts Call)|].
    rewrite <- Held. eapply NativeUnrBufferTags.tags_client;
      [exact Seen|exact Out|now rewrite Held|now rewrite Held|exact Do].
Qed.

(* Bound the prefix by the length of this call. No requirement is made of
   the saved caller's continuation, which may dispatch the next member. *)
Definition local_call x :=
  match x with
  | Running (Invoke j _ _) _ _ =>
      NativeUnrMarks.mark_at NativeUnrRun.kernel_marks j = None /\
      NativeUnrMarks.table_at NativeUnrRun.kernel_marks j = None
  | _ => True
  end.
Definition before_return i d n := forall pre y, source i d pre y ->
  length pre < n -> local_call (snd y).

Lemma still_running : forall i d es z, source i d es z ->
  live_client (snd z) -> live_client (snd d).
Proof.
  intros * Run. destruct Run as [|[p x] e w es z Move]; [trivial|].
  destruct x; [exact (fun _ => I)|exact (fun _ => I)|discriminate Move].
Qed.

Theorem client_route : forall i d es z, source i d es z -> owed i -> fit (environment i) ->
  before_return i d (length es) -> live_client (snd z) ->
  forall own h, B.client_at i (staged (actual i) (fst d) own h (snd d)) d ->
  exists h', host_walk (staged (actual i) (fst d) own h (snd d)) es
               (staged (actual i) (fst z) own h' (snd z)) /\
    keeps_hidden own h h' /\ B.client_at i (staged (actual i) (fst z) own h' (snd z)) z.
Proof.
  intros * Run. induction Run as [d|[sigma x] e [tau y] es z Move Steps IH].
  - intros Ow Fit Local Live own h Seen. exists h. split; [constructor|exact (conj (kept_here _ _) Seen)].
  - intros Ow Fit Local Live own h Seen.
    assert (Call : caller own x).
    { pose proof (Local [] (sigma,x) (Still _ _ _ _ _ _ _) (Nat.lt_0_succ _)) as Use.
      destruct x as [c K s| |]; try exact I. destruct c; try exact I.
      cbn [snd local_call] in Use. cbn [caller]. unfold J.join. now rewrite (proj1 Use). }
    destruct (picked_client _ _ _ _ _ _ _ _ Ow Fit Seen Call Move (still_running _ _ _ _ Steps Live))
      as (next & Step & Kept & After).
    assert (Later : before_return i (tau,y) (length es)).
    { intros pre w C Le. refine (Local (e :: pre) w _ (proj1 (Nat.succ_lt_mono _ _) Le)).
      econstructor; eassumption. }
    destruct (IH Ow Fit Later Live own next After) as (last & Walk & Hidden & Final).
    assert (OutsideTable : at_table (staged (actual i) sigma own h x) = false).
    { pose proof (Local [] (sigma,x) (Still _ _ _ _ _ _ _) (Nat.lt_0_succ _)) as Use.
      destruct x as [c stack s| |]; try reflexivity. destruct c; try reflexivity.
      cbn [local_call snd] in Use.
      lazymatch type of Use with _ /\ NativeUnrMarks.table_at _ ?j = None =>
        change (table_member j = false); unfold table_member; now rewrite (proj2 Use) end. }
    assert (Ordinary : non_table_step (staged (actual i) sigma own h x) =
        Some (e,staged (actual i) tau own next y)).
    { unfold non_table_step. now rewrite OutsideTable. }
    exists last. split; [econstructor;[exact Ordinary|exact Walk]|].
    exact (conj (kept_next _ _ _ _ Kept Hidden) Final).
Qed.
