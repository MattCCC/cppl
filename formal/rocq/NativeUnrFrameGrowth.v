(* Storage effects of capacity changes in the executing host. The old
   block remains owned on refusal. On a committed reallocation only
   that block is retired, and the original elements survive the move. *)
From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram NativeKernelSourceDispatch
  NativeKernelFrameBuffer NativeSourceOctets NativeUnrTarget NativeUnrMachine NativeUnrAnswering
  NativeUnrBufferMachine NativeUnrBufferLogic NativeUnrBufferSource NativeUnrBufferClient NativeUnrBufferHost
  NativeUnrBufferJoin NativeUnrBufferContracts NativeUnrBufferAgreement NativeUnrBufferAnswers
  NativeUnrBufferReserve NativeUnrBufferLength NativeUnrBufferEndpoint
  NativeUnrKernelMembers NativeUnrFreshHost NativeUnrIntegrated NativeUnrIntegratedAllocation
  NativeUnrFrameCleanup.
From CppL Require NativeUnrBufferBound NativeUnrPublishedHeap NativeUnrFrameHistory.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Module R := NativeUnrFrameHistory.
Local Abbreviation launch i sigma pi := (Calling point i sigma pi).
Local Abbreviation at_host E tau p := (Within point (E,(tau,p))).
Local Abbreviation F := kernel_anatomy.

Definition last (r : ending hrv) :=
  match r with Normal _ => Action Control | Thrown _ => Action Unwind end.
Definition resumed k K own u (r : ending hrv) :=
  match r with
  | Normal _ => PRunning (k (RVal VUnit)) K own u
  | Thrown e => PUnwound e K own u
  end.
Definition completion (go : member_continuation) k K own h gs u r :=
  go gs (last r) (resumed k K own u r) /\
  length (R.keys u) + R.releases gs + next (blocks h) =
  length (R.keys h) + next (blocks u).

Definition completed prior i sigma pi es E tau :=
  completion (resumed_at prior i sigma pi es E tau).

Lemma finish_at : forall go E tau j args k K own h gs ns u r,
  let m := Pending j args k K own h in
  delivers go E tau m ->
  bruns E (kernel_buffer E) (started_at E m) gs ns (NativeUnrBufferBound.finish u r) ->
  (forall v, r = Normal v -> v = HVal VUnit) ->
  j_back (joint_of (NativeUnrBufferJoin.member E) m) u (HVal VUnit) = Some (RVal VUnit,own,u) ->
  completion go k K own h gs u r.
Proof.
  intros go E tau j args k K own h gs ns u r m Resume Run Unit Back.
  assert (Exit : stepP (E,(tau,PInside m (NativeUnrBufferBound.finish u r))) =
      Some (last r,(E,(tau,resumed k K own u r)))).
  { destruct r as [v|e]; [rewrite (Unit _ eq_refl)|reflexivity].
    unfold stepP, NativeUnrBufferEndpoint.advance, ppace. fold m.
    cbn [fst snd NativeUnrBufferBound.finish parranges pstep pleave]. now rewrite Back. }
  destruct (deliver _ _ _ _ _ _ _ _ _ _ Resume Run Exit) as [Done Count].
  split; [exact Done|]. apply (Count u); destruct r; first [reflexivity|left;reflexivity|right;reflexivity].
Qed.

Lemma return_unit : forall prior i sigma pi es E tau j args k K own h gs ns u r,
  let H := integrated prior in let s := launch i sigma pi in
  let m := Pending j args k K own h in
  start H source_octets (symbol i) s ->
  NativeUnrTarget.path H s es (at_host E tau (PRunning (Invoke j args k) K own h)) ->
  join own j args = JMember ->
  bruns E (kernel_buffer E) (started_at E m) gs ns (NativeUnrBufferBound.finish u r) ->
  (forall v, r = Normal v -> v = HVal VUnit) ->
  j_back (joint_of (NativeUnrBufferJoin.member E) m) u (HVal VUnit) = Some (RVal VUnit,own,u) ->
  completed prior i sigma pi es E tau k K own h gs u r.
Proof.
  intros prior i sigma pi es E tau j args k K own h gs ns u r H s m Start Path J Run Unit Back.
  exact (finish_at _ _ _ _ _ _ _ _ _ _ _ _ _
    (proj2 (proj2 (integrated_call _ _ _ _ _ _ _ _ _ _ _ _ _ Start Path J))) Run Unit Back).
Qed.

Definition replaced_block data h u t ys n :=
  let b := next (blocks h) in
  blocks u = State ((b,Cell 0 (slots t ys n)) ::
    match data with Some a => drop a (memory (blocks h)) | None => memory (blocks h) end) (S b).

Definition reserved E t a g data xs cap h n gs u (r : ending hrv) :=
  let c := next (client h) in let ask := [Slots t (object_size E t) (Z.of_nat n)] in
  memory (autos u) = memory (autos h) /\ next (client u) = S c /\
  if n <=? cap then
    flat_map NativeUnrBufferMachine.question gs = [] /\
    r = Normal (HVal VUnit) /\ blocks u = blocks h /\ buffer_at E t a (S g) data xs cap u
  else
    flat_map NativeUnrBufferMachine.question gs = [(c,0,ask)] /\
    match serve E c 0 ask with
    | Some e => r = Thrown e /\ blocks u = blocks h /\ memory (client u) = memory (client h) /\
                buffer_at E t a g data xs cap u
    | None => r = Normal (HVal VUnit) /\ replaced_block data h u t xs n /\
              buffer_at E t a (S g) (Some (next (blocks h))) xs n u
    end.

Definition capacity_at go E args k K own h :=
  exists p v t g data xs cap gs u r,
    args = [RLoc p;v] /\ buffer_at E t (root p) g data xs cap h /\
    reserved E t (root p) g data xs cap h (count_at own h v) gs u r /\
    completion go k K own h gs u r.

Definition capacity prior i sigma pi es E tau :=
  capacity_at (resumed_at prior i sigma pi es E tau) E.

Lemma reserve_at : forall go E tau args k K own h,
  member_site go E tau 95 args k K own h -> join own 95 args = JMember ->
  capacity_at go E args k K own h.
Proof.
  intros go E tau args k K own [[M c] [A d] [B b] op q] [(i & draw & View) [_ Resume]] J.
  set (h := HStore (State M c) (State A d) (State B b) op q) in *.
  destruct (proj2 (observed_length _ _ _ _ _ _ _ _ _ _ View) J (or_introl eq_refl))
    as (p & v & t & g & data & xs & cap & -> & At & _ & Le).
  set (n := count_at own h v).
  change (Z.of_nat n <= max_frame (object_size E t))%Z in Le.
  pose proof (proj1 (max_frame_word' _ _ (frame_ok E t) Le)) as Word.
  set (m := Pending 95 [RLoc p;v] k K own h).
  assert (Joint : joint_of (NativeUnrBufferJoin.member E) m =
    Joint (member_call F 95 true true true (at_cell (root p)) [HVal (VSize n)] BReturn)
      (cap - length xs)
      (fun z r => option_map (fun w => (w,own,z)) (handed (root p) g data (length xs) r))).
  { unfold joint_of, m. cbn [p_held p_store p_index p_args]. unfold NativeUnrBufferJoin.member.
    rewrite reserve_marked, (proj1 At). cbn [reserve_mark Marks.mark_role].
    rewrite header_parts_header, Nat2Z.id, room_header. reflexivity. }
  destruct (NativeUnrBufferBound.ends _ _ _ _ _
    (reserve_contract E t (root p) g data xs cap n M c A d B b op q At Word))
    as (gs & ns & u & r & Run & _ & Post).
  assert (Started : bruns E (kernel_buffer E) (started_at E m) gs ns (NativeUnrBufferBound.finish u r)).
  { unfold started_at. now rewrite Joint. }
  pose proof (bruns_questions _ _ _ _ _ _ Run) as Questions.
  exists p,v,t,g,data,xs,cap,gs,u,r. split; [reflexivity|]. split; [exact At|].
  assert (Facts : reserved E t (root p) g data xs cap h n gs u r /\
                  (forall v, r = Normal v -> v = HVal VUnit)).
  { unfold reserved. cbv zeta. change (next (client h)) with c. rewrite Questions.
    cbv zeta in Post. destruct (Nat.leb n cap).
    2: rewrite (proj2 (Z.ltb_ge _ _) Le) in Post;
       destruct (serve E c 0 [Slots t (object_size E t) (Z.of_nat n)]).
    all: destruct Post as (-> & -> & -> & Valid);
      split; [repeat first [exact Valid | reflexivity | split] | intros w Eq; congruence]. }
  split; [exact (proj1 Facts)|].
  refine (finish_at _ _ _ _ _ _ _ _ _ _ _ _ _ Resume Started (proj2 Facts) _).
  fold m. rewrite Joint. reflexivity.
Qed.

Theorem reserve : forall prior i sigma pi es E tau args k K own h,
  let H := integrated prior in let s := launch i sigma pi in
  start H source_octets (symbol i) s ->
  NativeUnrTarget.path H s es (at_host E tau (PRunning (Invoke 95 args k) K own h)) ->
  join own 95 args = JMember -> capacity prior i sigma pi es E tau args k K own h.
Proof.
  intros prior i sigma pi es E tau args k K own h H s Start Path J.
  exact (reserve_at _ _ _ _ _ _ _ _ (integrated_call _ _ _ _ _ _ _ _ _ _ _ _ _ Start Path J) J).
Qed.
