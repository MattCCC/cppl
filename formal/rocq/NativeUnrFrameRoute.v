(* A FrameBuffer call in sorted_table runs on its actual receiver,
   allocator and continuation, even with an outstanding write-through. *)
From Stdlib Require Import List ZArith Bool Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelProgram NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrPlatforms NativeUnrScope NativeUnrAnswering
  NativeUnrBufferMachine NativeUnrBufferLogic NativeUnrBufferSource NativeUnrBufferJoin NativeUnrBufferSimple
  NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableProjection NativeUnrTableLoan
  NativeUnrTableRouting NativeUnrKernelMembers.
From CppL Require NativeUnrFrameHost NativeUnrTableSorted NativeUnrIntegratedExecution
  NativeUnrBufferBound NativeUnrBufferReturn NativeUnrBufferExecution NativeUnrTableAlive NativeUnrHostWithin NativeUnrFrameCleanup.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Module T := NativeUnrTableSorted.
Module Q := NativeUnrTableRouting.
Module F := NativeUnrFrameHost.
Module X := NativeUnrIntegratedExecution.
Local Abbreviation raw p := (snd (snd (p : B.point))).
Local Abbreviation suspended v := (A.client_point (fst (v : P.point))).
Local Abbreviation path := (NativeUnrTarget.path T.sorted_table).
Local Abbreviation at_host r v := (Within Q.point (r,v)).
Local Abbreviation plain := NativeUnrTableRouting.host.

Definition reached s es p :=
  exists r v, path s es (at_host r v) /\ suspended v = p.

Definition local_step p :=
  match raw p with
  | H.PRunning (Acquire _ _) _ _ _ => False
  | _ => at_table p = false
  end.

Local Lemma advance : forall r v p e q, F.linked v -> suspended v = p ->
  Q.repaid (A.active (fst v)) -> local_step p -> B.stepP p = Some (e,q) ->
  exists t w, Q.stepP (r,v) = Some (e,(t,w)) /\ suspended w = q.
Proof.
  intros r [[[b [s x|E m ctx st|s x]] c rs u] n] p e q Link Eq Loan Local Step;
    [contradiction| |].
  all: assert (Off : at_table p = false).
  all: try solve [unfold local_step in Local; destruct (raw p) as [cmd K own h| | |];
    [destruct cmd| | |]; first [exact Local|contradiction]].
  - destruct Link as [Active _]. rewrite Eq in Active. congruence.
  - change (c = p) in Eq. change (c = x) in Link. subst c x.
    assert (One : exists a t, loan_step (b,AtClient s p) = Some (e,(a,AtClient t q))).
    { destruct b.
      - destruct (Loan eq_refl) as (gs & z & Run).
        inversion Run as [|? j [a y] fs ? First Tail]; subst.
        destruct (A.outside_move _ _ _ _ _ _ Off First) as (t & q' & -> & Move).
        rewrite Step in Move. injection Move as <- <-. now exists a,t.
      - exists false,s. cbn [loan_step]. now rewrite Off,Step. }
    destruct One as (a & t & Next).
    assert (Pick : calling (A.Point (b,AtClient s p) p rs u,n) = None).
    { destruct n; [cbn [calling]; now rewrite Off|reflexivity]. }
    assert (Prep : Q.prepare r (A.Point (b,AtClient s p) p rs u,n) = Some (fst r)).
    { unfold Q.prepare,Q.copying. destruct (fst (snd r)) as [[l z]|]; [|reflexivity].
      cbn [fst snd A.active]. unfold local_step in Local.
      destruct (raw p) as [cmd K own h| | |]; try reflexivity.
      destruct cmd; first [reflexivity|contradiction]. }
    unfold Q.stepP,Q.select. rewrite Pick,Prep.
    cbv beta iota zeta delta [P.stepP A.stepP A.active]. rewrite Next.
    do 2 eexists. split; reflexivity.
Qed.

Lemma next : forall f s es p e q, start T.sorted_table source_octets f s ->
  reached s es p -> local_step p -> B.stepP p = Some (e,q) -> reached s (es ++ [e]) q.
Proof.
  intros f s es p e q Start (r & v & Path & Eq) Here Step.
  pose proof (proj1 (T.same_table_paths _ _ Start _ _) Path) as Run.
  destruct (T.table_prefix _ _ _ _ Start Run)
    as (i & init & pi & rest & d & _ & _ & _ & _ & _ & _ & _ & [_ Loan] & _).
  destruct (F.prefix _ _ _ _ _ Start Path) as [[Link _] _].
  destruct (advance r v _ _ _ Link Eq Loan Here Step) as (t & w & Move & At).
  exists t,w. split; [|exact At].
  apply (proj2 (T.same_table_paths _ _ Start _ _)).
  refine (X.through Q.host _ _ _ _ _ Run _).
  econstructor; [exists (t,w); exact (conj Move eq_refl)|constructor].
Qed.

Local Abbreviation reached_at s es E tau p := (reached s es (E,(tau,p))).

Lemma interior : forall f s E tau m x fs ns y,
  start T.sorted_table source_octets f s ->
  bruns E (kernel_buffer E) x fs ns y ->
  forall es, reached_at s es E tau (H.inside m x) ->
    reached_at s (es ++ fs) E tau (H.inside m y).
Proof.
  intros f s E tau m x fs ns y Start Run.
  induction Run as [x | x e z fs ns y Step Run IH]; intros es Path.
  - now rewrite app_nil_r.
  - replace (es ++ e :: fs) with ((es ++ [e]) ++ fs) by now rewrite <- app_assoc.
    apply IH. refine (next _ _ _ _ _ _ Start Path _ _).
    all: destruct x; [| |discriminate Step]; first [reflexivity|
      unfold B.stepP,B.advance,H.ppace; cbn [fst snd H.inside H.parranges H.pstep H.pleave]; now rewrite Step].
Qed.

Lemma separate : forall own j args, join own j args = H.JMember -> table_member j = false.
Proof.
  intros own j args J. destruct (Pos.eq_dec j 89) as [->|Ne]; [reflexivity|].
  destruct (classified own j args Ne J) as [Shape|(mk & d & p & Kind & _)].
  - destruct Shape; reflexivity.
  - destruct Kind; reflexivity.
Qed.

Lemma enter : forall f s es E tau j args k K own h,
  start T.sorted_table source_octets f s ->
  reached_at s es E tau (H.PRunning (Invoke j args k) K own h) ->
  join own j args = H.JMember ->
  let m := H.Pending j args k K own h in
  reached_at s (es ++ [Action Control]) E tau (H.PInside m (B.started_at E m)).
Proof.
  intros * Start Path Joined m. refine (next _ _ _ _ _ _ Start Path (separate _ _ _ Joined) _).
  unfold B.stepP, B.advance,H.ppace. cbn [fst snd H.parranges H.pstep H.pperform]. now rewrite Joined.
Qed.

Definition facing p :=
  match raw p with
  | H.PRunning (Invoke _ _ _) _ _ _ | H.PRunning (Return _) _ _ _
  | H.PUnwound _ _ _ _ | H.PInside _ _ => True
  | _ => False end.

Lemma observed : forall f s es p, start T.sorted_table source_octets f s ->
  reached s es p -> facing p ->
  exists i init pi d, s = Calling Q.point i init pi /\ ready i /\ B.observes i p d /\
    forall e q, B.stepP p = Some (e,q) -> defined e.
Proof.
  intros f s es p Start (r & [y n] & Path & <-) Active.
  pose proof (proj1 (T.same_table_paths _ _ Start _ _) Path) as Run.
  destruct (T.table_prefix _ _ _ _ Start Run)
    as (i & init & pi & rest & d & First & _ & _ & Ow & Made & Match & Walk & View & _).
  destruct n as [|n].
  - destruct (proj2 Match _ _ Walk) as (gs & z & Seen & Past & _).
    pose proof (T.observed_client _ _ _ _ Seen) as Client.
    pose proof (NativeUnrHostWithin.owed_history _ Ow Made) as Ready.
    exists i,init,pi,z. split; [exact First|]. split; [exact Ready|]. split; [exact Client|].
    intros e q Move. exact (F.defined_client _ _ _ _ _ _ _ Ready Past Client Move).
  - destruct View as [View _]. cbn [snd P.observes] in View.
    destruct (snd (A.active y)) as [| |site p]; try contradiction.
    destruct View as [Eq (E & tau & own & h & cmd & K & bits & -> & _)].
    change (facing (A.client_point y)) in Active. rewrite Eq in Active. contradiction.
Qed.

Definition returned s es E tau m gs h (r : ending hrv) :=
  let finish e p := reached_at s (NativeUnrFrameCleanup.interval es gs e) E tau p in
  match r with
  | Normal a => exists v own u,
      H.j_back (H.joint_of (NativeUnrBufferJoin.member E) m) h a = Some (v,own,u) /\
      finish (Action Control) (H.PRunning (H.p_next m v) (H.p_frames m) own u)
  | Thrown ex => finish (Action Unwind) (H.PUnwound ex (H.p_frames m) (H.p_held m) h)
  end.

Lemma returned_at : forall f s es E tau j args k K own h gs ns u r,
  let m := H.Pending j args k K own h in
  start T.sorted_table source_octets f s ->
  reached_at s es E tau (H.PRunning (Invoke j args k) K own h) ->
  join own j args = H.JMember ->
  bruns E (kernel_buffer E) (B.started_at E m) gs ns (NativeUnrBufferBound.finish u r) ->
  returned s es E tau m gs u r.
Proof.
  intros f s es E tau j args k K own h gs ns u r m Start Path J Run.
  pose proof (enter _ _ _ _ _ _ _ _ _ _ _ Start Path J) as First.
  pose proof (interior _ _ _ _ m _ _ _ _ Start Run _ First) as Full.
  destruct r as [a|ex].
  - destruct (H.j_back (H.joint_of (NativeUnrBufferJoin.member E) m) u a)
      as [[[v other] z]|] eqn:Back.
    + exists v,other,z. split; [exact Back|].
      refine (next _ _ _ _ _ _ Start Full eq_refl _).
      unfold B.stepP,B.advance,H.ppace.
      cbn [fst snd H.inside H.parranges H.pstep H.pleave NativeUnrBufferBound.finish]. now rewrite Back.
    + destruct (observed _ _ _ _ Start Full I) as (i & init & pi & d & _ & _ & _ & Safe).
      exfalso. refine (Safe (Fault Control) (E,(tau,H.PStopped Undefined)) _).
      unfold B.stepP,B.advance,H.ppace.
      cbn [fst snd H.inside H.parranges H.pstep H.pleave NativeUnrBufferBound.finish]. now rewrite Back.
  - exact (next _ _ _ _ _ _ Start Full eq_refl eq_refl).
Qed.

(* The very same member run supplies the source result and the returned
   client. All prefixes, including a partial construction, are reachable. *)
Theorem invocation : forall f s es E tau j args k K own h,
  let m := H.Pending j args k K own h in
  start T.sorted_table source_octets f s ->
  reached_at s es E tau (H.PRunning (Invoke j args k) K own h) ->
  join own j args = H.JMember ->
  exists i init pi, s = Calling Q.point i init pi /\ E = allocator (environment i) /\
    NativeUnrBufferReturn.member_reply i m /\
    (forall fs ns x, bruns E (kernel_buffer E) (B.started_at E m) fs ns x ->
      reached_at s ((es ++ [Action Control]) ++ fs) E tau (H.inside m x)) /\
    exists gs ns u r,
      bruns E (kernel_buffer E) (B.started_at E m) gs ns (NativeUnrBufferBound.finish u r) /\
      Forall defined gs /\ returned s es E tau m gs u r.
Proof.
  intros f s es E tau j args k K own h m Start Path J.
  destruct (observed _ _ _ _ Start Path I) as (i & init & pi & d & First & Ready & View & _).
  pose proof (proj1 View) as Eq. cbn [fst] in Eq. subst E.
  exists i,init,pi. split; [exact First|]. split; [reflexivity|]. split.
  { exact (NativeUnrBufferExecution.member_reply_at _ _ _ _ _ _ _ _ _ Ready View J). }
  pose proof (enter _ _ _ _ _ _ _ _ _ _ _ Start Path J) as Text. split.
  { intros fs ns x Run. exact (interior _ _ _ _ m _ _ _ _ Start Run _ Text). }
  destruct (observed _ _ _ _ Start Text I) as (i' & _ & _ & [rho x] & _ & _ & Next & _).
  destruct Next as (Eq & _ & _ & [_ Seen] & _). cbn [fst snd] in Eq,Seen.
  rewrite <- Eq in Seen.
  assert (Ends : H.ends_well (allocator (environment i)) (kernel_buffer (allocator (environment i)))
    (B.started_at (allocator (environment i)) m)).
  { inversion Seen; subst; assumption. }
  destruct Ends as (gs & ns & u & r & Run & Clear).
  exists gs,ns,u,r. exact (conj Run (conj Clear (returned_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Start Path J Run))).
Qed.
