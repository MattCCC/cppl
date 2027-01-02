(* Lift the member contracts to the actual caller, preserving both the
   pending continuation and the allocation history on return or unwind. *)
From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram NativeKernelSourceDispatch
  NativeSourceOctets NativeUnrTarget NativeUnrMachine NativeUnrAnswering
  NativeUnrBufferMachine NativeUnrBufferLogic NativeUnrBufferSource NativeUnrBufferClient NativeUnrBufferHost
  NativeUnrBufferJoin NativeUnrBufferContracts NativeUnrBufferAgreement NativeUnrBufferEnd
  NativeUnrBufferCalls NativeUnrBufferClosures NativeUnrBufferLength NativeUnrBufferEndpoint
  NativeUnrKernelMembers NativeUnrTableNames NativeUnrFreshHost NativeUnrIntegrated NativeUnrIntegratedAllocation.
From CppL Require NativeUnrBufferBound NativeUnrCallCoverage NativeUnrPublishedHeap
  NativeUnrFrameHistory NativeUnrMarks.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Module R := NativeUnrFrameHistory.
Local Abbreviation launch i sigma pi := (Calling point i sigma pi).
Local Abbreviation at_host E tau p := (Within point (E,(tau,p))).
Local Abbreviation F := kernel_anatomy.

Definition interval es gs e := ((es ++ [Action Control]) ++ gs) ++ [e].

Lemma call_text : forall prior i sigma pi es E tau j args k K own h gs ns u res e p,
  let H := integrated prior in let s := launch i sigma pi in
  let m := Pending j args k K own h in
  let stop := NativeUnrBufferBound.finish u res in
  start H source_octets (symbol i) s ->
  NativeUnrTarget.path H s es (at_host E tau (PRunning (Invoke j args k) K own h)) ->
  join own j args = JMember ->
  bruns E (kernel_buffer E) (started_at E m) gs ns stop ->
  stepP (E,(tau,PInside m stop)) = Some (e,(E,(tau,p))) ->
  NativeUnrTarget.path H s (interval es gs e) (at_host E tau p).
Proof.
  intros prior i sigma pi es E tau j args k K own h gs ns u res e p H s m stop Start Path Joined Run Back.
  exact (integrated_delivery _ _ _ _ _ _ _ _ _ _ _ _ _ Start Path Joined _ _ _ _ _ _ Run Back).
Qed.

Local Lemma count : forall prior i sigma pi es y h,
  start (integrated prior) source_octets (symbol i) (launch i sigma pi) ->
  NativeUnrTarget.path (integrated prior) (launch i sigma pi) es (Within point y) ->
  R.here y = Some h -> length (R.keys h) + R.releases es = next (blocks h).
Proof.
  intros prior i sigma pi es y h Start Path Here.
  destruct (R.prefix prior _ _ _ _ _ _ Start Path) as (fs & -> & _ & Balanced).
  exact (proj1 (Balanced _ Here)).
Qed.

Lemma release_count : forall prior i sigma pi es gs e y z h u,
  let H := integrated prior in let s := launch i sigma pi in
  start H source_octets (symbol i) s ->
  NativeUnrTarget.path H s es (Within point y) ->
  NativeUnrTarget.path H s (interval es gs e) (Within point z) ->
  R.here y = Some h -> R.here z = Some u ->
  e = Action Control \/ e = Action Unwind ->
  length (R.keys u) + R.releases gs + next (blocks h) =
  length (R.keys h) + next (blocks u).
Proof.
  intros prior i sigma pi es gs e y z h u H s Start Before After Old New Exit.
  pose proof (count _ _ _ _ _ _ _ Start Before Old) as Left.
  pose proof (count _ _ _ _ _ _ _ Start After New) as Right.
  unfold interval, R.releases in Right. rewrite !filter_app,!length_app in Right.
  unfold R.releases in *. destruct Exit as [->| ->]; cbn [filter length] in Right; lia.
Qed.

Definition resumed_at := resume_path.

Definition member_site go E tau j args k K own h :=
  (exists i d, observes i (E,(tau,PRunning (Invoke j args k) K own h)) d) /\
  numbered h /\ delivers go E tau (Pending j args k K own h).

Lemma integrated_call : forall prior i sigma pi es E tau j args k K own h,
  let H := integrated prior in let s := launch i sigma pi in
  start H source_octets (symbol i) s ->
  NativeUnrTarget.path H s es (at_host E tau (PRunning (Invoke j args k) K own h)) ->
  join own j args = JMember ->
  member_site (resumed_at prior i sigma pi es E tau) E tau j args k K own h.
Proof.
  intros prior i sigma pi es E tau j args k K own h H s Start Path J.
  destruct (NativeUnrIntegrated.inside prior _ _ _ _ _ _ Start Path)
    as (events & _ & _ & _ & _ & _ & [_ All] & W).
  destruct (All _ _ W) as (_ & d & View & _).
  split; [do 2 eexists; exact View|]. split.
  - exact (proj1 (proj1 (NativeUnrPublishedHeap.memory_prefix _ _ _ _ _ Start Path))).
  - intros gs ns u res e p stop Run Back.
    exact (call_text _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Start Path J Run Back).
Qed.

Local Abbreviation walks := (NativeUnrAdaptive.walk point event stepP).
Local Abbreviation inside_at E tau m x := ((E,(tau,NativeUnrBufferHost.inside m x)) : point).

Local Lemma inside_walk : forall E tau m x fs ns y,
  bruns E (kernel_buffer E) x fs ns y -> walks (inside_at E tau m x) fs (inside_at E tau m y).
Proof.
  intros * Run. induction Run as [x|x e z fs ns y Step Tail IH]; [constructor|].
  econstructor; [|exact IH]. destruct x; [| |discriminate Step];
    unfold stepP,NativeUnrBufferEndpoint.advance,ppace;
    cbn [fst snd NativeUnrBufferHost.inside parranges pstep pleave]; now rewrite Step.
Qed.

Lemma deliver : forall go E tau m gs ns u res e p,
  let stop := NativeUnrBufferBound.finish u res in
  delivers go E tau m ->
  bruns E (kernel_buffer E) (started_at E m) gs ns stop ->
  stepP (E,(tau,PInside m stop)) = Some (e,(E,(tau,p))) ->
  go gs e p /\ forall g, R.store p = Some g -> e = Action Control \/ e = Action Unwind ->
    length (R.keys g) + R.releases gs + next (blocks (p_store m)) =
    length (R.keys (p_store m)) + next (blocks g).
Proof.
  intros go E tau m gs ns u res e p stop Resume Run Back.
  split; [exact (Resume _ _ _ _ _ _ Run Back)|]. intros g Final Exit.
  pose proof (inside_walk E tau m _ _ _ _ Run) as Body.
  assert (Last : stepP (inside_at E tau m stop) = Some (e,(E,(tau,p))))
    by (unfold stop; destruct res; exact Back).
  destruct (R.interval_balance _ _ _ (R.append_step _ _ _ _ _ Body Last) g Final)
    as (h & First & Balance).
  change (Some (p_store m) = Some h) in First. injection First as <-.
  unfold R.releases in *. rewrite filter_app,length_app in Balance.
  destruct Exit as [->| ->]; cbn [filter length] in Balance; now rewrite Nat.add_0_r in Balance.
Qed.

Definition retired E own h p t g data xs cap u :=
  let a := root p in
  buffer_at E t a g data xs cap h /\ own a = true /\ without own a a = false /\
  tidy E (without own a) u /\ view F (without own a) u = view F own h /\
  autos u = autos h /\ next (blocks u) = next (blocks h) /\
  (forall b, data <> Some b -> lookup b (memory (blocks u)) = lookup b (memory (blocks h))) /\
  match data with
  | None => blocks u = blocks h
  | Some b => remove_cell b (memory (blocks h)) = Some (memory (blocks u)) /\
              lookup b (memory (blocks u)) = None
  end.

Definition disposal (go : member_continuation) E args k K own h :=
  exists p t g data xs cap gs u,
    args = [RLoc p] /\ retired E own h p t g data xs cap u /\
    flat_map NativeUnrBufferMachine.question gs = [] /\
    R.releases gs = match data with None => 0 | Some _ => 1 end /\
    go gs (Action Control) (PRunning (k (RVal VUnit)) K (without own (root p)) u).

Definition disposed prior i sigma pi es E tau args k K own h :=
  disposal (resumed_at prior i sigma pi es E tau) E args k K own h.

Local Lemma receiver : forall own args, join own 88 args = JMember ->
  exists p, args = [RLoc p] /\ whole own p = true.
Proof.
  intros own args J. unfold join in J. rewrite death_marked in J.
  cbn [death Marks.mark_role] in J.
  destruct args as [|[|p|p] rest]; try discriminate.
  - destruct (whole own p) eqn:Wh; [|discriminate]. destruct rest; [now exists p|discriminate].
  - destruct (whole own p); discriminate.
Qed.

Lemma destroy_at : forall go E tau args k K own h,
  member_site go E tau 88 args k K own h -> join own 88 args = JMember ->
  disposal go E args k K own h.
Proof.
  intros go E tau args k K own [[M c] A [B u] op q] [(i & d & View) [Names Resume]] J.
  set (h := HStore (State M c) A (State B u) op q) in *.
  destruct (receiver _ _ J) as (p & -> & Wh).
  destruct (observed_invoke _ _ _ _ _ _ _ _ _ _ View) as (Ow & Fit & _ & T & G & Ac & Led).
  destruct (live_receivers _ _ _ _ _ _ _ Ow Fit Led
    (object_held own G p (fun a X => proj1 (Ac a X)) Wh)) as [cl L].
  rewrite view_cells in L. cbn [memory] in L. rewrite lookup_cells in L.
  destruct (lookup (root p) (memory (client h))) as [[g v]|] eqn:Look; [|discriminate L].
  pose proof (proj1 (andb_prop _ _ Wh)) as Own.
  destruct (proj1 (proj2 (proj2 (proj1 T))) _ _ (lookup_in _ _ _ Look) Own)
    as (t & data & xs & cap & At). cbn [generation] in At.
  pose proof (destroyed E own t (root p) g data xs cap M c A B u op q T Own At) as [Later Same].
  destruct (NativeUnrBufferBound.ends _ _ _ _ _
    (destructor_contract E t (root p) g data xs cap M c A B u op q At))
    as (gs & ns & h' & res & Run & _ & -> & -> & Eq).
  set (m := Pending 88 [RLoc p] k K own h).
  set (v0 := header F t data (length xs) cap).
  set (out := replaced (root p) (shown F B v0) h').
  assert (Joint : joint_of (NativeUnrBufferJoin.member E) m =
    Joint (member_call F 88 false false false (at_cell (root p)) [] BReturn) (room_of v0)
      (fun z _ => Some (RVal VUnit, without own (root p), replaced (root p) (shown F B v0) z))).
  { unfold joint_of, m. cbn [p_held p_store p_index p_args]. unfold NativeUnrBufferJoin.member.
    rewrite death_marked, (proj1 At). cbn [death Marks.mark_role].
    rewrite header_parts_header. reflexivity. }
  assert (Body : bruns E (kernel_buffer E) (started_at E m) gs []
      (NativeUnrBufferBound.finish h' (Normal (HVal VUnit)))).
  { unfold started_at. fold m. rewrite Joint. exact Run. }
  assert (Back : stepP (E,(tau,PInside m (NativeUnrBufferBound.finish h' (Normal (HVal VUnit))))) =
      Some (Action Control,(E,(tau,PRunning (k (RVal VUnit)) K (without own (root p)) out)))).
  { unfold stepP, NativeUnrBufferEndpoint.advance, ppace. fold m.
    cbn [fst snd NativeUnrBufferBound.finish parranges pstep pleave]. now rewrite Joint. }
  destruct (deliver _ _ _ _ _ _ _ _ _ _ Resume Body Back) as [Done Paid].
  pose proof (Paid out eq_refl (or_introl eq_refl)) as Count.
  exists p,t,g,data,xs,cap,gs,out. split; [reflexivity|].
  assert (No : without own (root p) (root p) = false) by (unfold without; now rewrite Nat.eqb_refl).
  unfold out in Count,Done |- *. subst h'. unfold retired. cbv zeta.
  assert (Freed : forall b, data = Some b -> remove_cell b B = Some (drop b B)).
  { intros b Cell. pose proof (proj2 (proj2 (proj2 (proj2 At)))) as Stored. rewrite Cell in Stored.
    destruct Stored as [_ [gen Read]]. exact (remove_cell_drop _ _ _ Read). }
  split.
  - split; [exact At|]. split; [exact Own|]. split; [exact No|].
    split; [exact Later|]. split; [exact Same|]. split; [reflexivity|]. split; [reflexivity|].
    split.
    + intros b Other. destruct data as [a|]; [apply lookup_drop_other; congruence|reflexivity].
    + destruct data as [b|]; [|reflexivity]. split; [exact (Freed _ eq_refl)|].
      exact (remove_cell_gone _ _ _ (proj1 Names) (Freed _ eq_refl)).
  - split; [exact (bruns_questions _ _ _ _ _ _ Run)|]. split; [|exact Done].
    change (length (map fst (match data with Some b => drop b B | None => B end)) +
      R.releases gs + u = length (map fst B) + u) in Count.
    destruct data as [b|].
    + pose proof (proj1 (R.removed _ _ _ (Freed b eq_refl))). lia.
    + lia.
Qed.

Theorem destruction : forall prior i sigma pi es E tau args k K own h,
  let H := integrated prior in let s := launch i sigma pi in
  start H source_octets (symbol i) s ->
  NativeUnrTarget.path H s es (at_host E tau (PRunning (Invoke 88 args k) K own h)) ->
  join own 88 args = JMember -> disposed prior i sigma pi es E tau args k K own h.
Proof.
  intros prior i sigma pi es E tau args k K own h H s Start Path J.
  exact (destroy_at _ _ _ _ _ _ _ _
    (integrated_call _ _ _ _ _ _ _ _ _ _ _ _ _ Start Path J) J).
Qed.
