(* Counts at actual dispatch, before either successful growth or a
   refusal. Use the buffer and the allocator on this very prefix. *)
From Stdlib Require Import List ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxAddressSpace NativeKernelFrameBuffer NativeSourceOctets
  NativeUnrTarget NativeUnrMachine NativeUnrAnswering NativeUnrBufferMachine
  NativeUnrBufferHost NativeUnrBufferJoin NativeUnrBufferContracts NativeUnrBufferAnswers
  NativeUnrBufferSimple NativeUnrBufferPush NativeUnrBufferLength NativeUnrBufferEndpoint
  NativeUnrKernelMembers NativeUnrIntegrated.
Import ListNotations.
Local Open Scope nat_scope.

Lemma observed_length : forall i d E sigma j args k K own h,
  observes i (E,(sigma,PRunning (Invoke j args k) K own h)) d ->
  addressable E /\
  (join own j args = JMember -> (j = 95 \/ j = 96 \/ j = 97)%positive ->
   exists p a t g data xs cap,
     args = [RLoc p;a] /\ buffer_at E t (root p) g data xs cap h /\
     let n := if Pos.eqb j 95 then count_at own h a else S (length xs) in
     (Z.of_nat n <= max_size E t /\ Z.of_nat n <= max_frame (object_size E t))%Z).
Proof.
  intros * View.
  split.
  { pose proof (proj1 View) as Eq. cbn [fst] in Eq. subst E. apply allocator_space. }
  intros Join Growth.
  assert (Ne : j <> 89%positive) by (destruct Growth as [->|[->| ->]]; discriminate).
  destruct (classified own j args Ne Join) as [Cases|(mk & deed & p & Kind & _)].
  - destruct Cases; try solve [destruct Growth as [Hj|[Hj|Hj]]; discriminate].
    all: first [pose proof (reserve_bound_at _ _ _ _ _ _ _ _ _ _ View Join) as Bound
               |pose proof (append_bound_at _ _ _ _ _ _ _ _ _ _ _ _ View Join ltac:(constructor)) as Bound].
    all: destruct Bound as (t & g & data & xs & cap & At & Le);
      do 2 eexists; exists t,g,data,xs,cap; split; [reflexivity|];
      exact (conj At (conj Le (valid_count_frame E t _ Le))).
  - destruct Kind; destruct Growth as [Hj|[Hj|Hj]]; discriminate.
Qed.

Theorem frame_length : forall prior f s es E sigma j args k K own h,
  let G := integrated prior in
  start G source_octets f s ->
  NativeUnrTarget.path G s es (Within point (E,(sigma,PRunning (Invoke j args k) K own h))) ->
  addressable E /\
  (join own j args = JMember -> (j = 95 \/ j = 96 \/ j = 97)%positive ->
   exists p a t g data xs cap,
     args = [RLoc p;a] /\ buffer_at E t (root p) g data xs cap h /\
     let n := if Pos.eqb j 95 then count_at own h a else S (length xs) in
     (Z.of_nat n <= max_size E t /\ Z.of_nat n <= max_frame (object_size E t))%Z).
Proof.
  intros prior f [i tau pi|z] es E sigma j args k K own h G Start Path;
    [|exact (False_rect _ (proj2 Start))].
  destruct (inside prior _ _ _ _ _ _ Start Path) as (gs & _ & _ & _ & _ & _ & [_ All] & W).
  destruct (All _ _ W) as (_ & d & View & _).
  exact (observed_length _ _ _ _ _ _ _ _ _ _ View).
Qed.

(* A marked default constructor consumes the original pending call.
   Its run, including the return to client code, makes no request. *)
From CppL Require Import NativeKernelProgram NativeKernelSourceDispatch NativeUnrHost
  NativeUnrClosed NativeUnrAdaptive NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrFreshHost
  NativeUnrBufferSource NativeUnrBufferAgreement NativeUnrBufferClient NativeUnrBufferBuild NativeUnrBufferClosed.
From CppL Require NativeUnrHistory NativeUnrBufferBound NativeUnrCallCoverage NativeUnrBufferDefinitions.
Local Open Scope list_scope.
Local Abbreviation host_at E tau z := (Within point (E,(tau,z))).
Local Abbreviation launched_at i sigma pi := (Calling point i sigma pi).

Local Lemma inside_run : forall prior i sigma pi E tau m x fs ns y,
  let H := integrated prior in let s := launched_at i sigma pi in
  start H source_octets (symbol i) s ->
  bruns E (kernel_buffer E) x fs ns y ->
  forall es, NativeUnrTarget.path H s es (host_at E tau (NativeUnrBufferHost.inside m x)) ->
  NativeUnrTarget.path H s (es ++ fs) (host_at E tau (NativeUnrBufferHost.inside m y)).
Proof.
  intros prior i sigma pi E tau m first trace notes last H s Start Run.
  induction Run as [x | x e z fs ns y Step Run IH]; intros es Path.
  - now rewrite app_nil_r.
  - replace (es ++ e :: fs) with ((es ++ [e]) ++ fs) by now rewrite <- app_assoc.
    apply IH.
    refine (proj2 (NativeUnrCallCoverage.client_step prior i sigma pi es _ e _ Start Path _)).
    destruct x; [| |discriminate Step]; unfold stepP, NativeUnrBufferEndpoint.advance, ppace;
      cbn [fst snd NativeUnrBufferHost.inside parranges pstep pleave]; now rewrite Step.
Qed.

(* A caller supplies the actual resumption for a run of its pending
   member. The member, reply and exit event stay fixed together. *)
Definition member_continuation := list event -> event -> pconfig -> Prop.

Definition delivers (go : member_continuation) E tau (m : pending) :=
  forall gs ns u res e p, let stop := NativeUnrBufferBound.finish u res in
  bruns E (kernel_buffer E) (started_at E m) gs ns stop ->
  stepP (E,(tau,PInside m stop)) = Some (e,(E,(tau,p))) -> go gs e p.

Definition resume_path prior i sigma pi es E tau : member_continuation :=
  fun gs e p => NativeUnrTarget.path (integrated prior) (launched_at i sigma pi)
    (((es ++ [Action Control]) ++ gs) ++ [e]) (host_at E tau p).

Lemma integrated_delivery : forall prior i sigma pi es E tau j args k K own h,
  let H := integrated prior in let s := launched_at i sigma pi in
  start H source_octets (symbol i) s ->
  NativeUnrTarget.path H s es (host_at E tau (PRunning (Invoke j args k) K own h)) ->
  join own j args = JMember ->
  delivers (resume_path prior i sigma pi es E tau) E tau (Pending j args k K own h).
Proof.
  intros prior i sigma pi es E tau j args k K own h H s Start Path Joined gs ns u res e p stop Run Back.
  set (m := Pending j args k K own h) in *.
  assert (First : NativeUnrTarget.path H s (es ++ [Action Control])
    (host_at E tau (NativeUnrBufferHost.inside m (started_at E m)))).
  { refine (proj2 (NativeUnrCallCoverage.client_step prior _ _ _ _ _ _ _ Start Path _)).
    unfold stepP, NativeUnrBufferEndpoint.advance, ppace. cbn [fst snd parranges pstep pperform]. now rewrite Joined. }
  pose proof (inside_run prior _ _ _ _ _ m _ _ _ _ Start Run _ First) as Full.
  refine (proj2 (NativeUnrCallCoverage.client_step prior _ _ _ _ _ _ _ Start Full _)).
  destruct res; exact Back.
Qed.

Definition construction (go : member_continuation) E args k K own h :=
  exists p c g gs, let a := root p in let t := RClass c in
    let v := header kernel_anatomy t None 0 0 in let b := replaced a v h in
    args = [RLoc p] /\ join own 83 args = JMember /\
    lookup a (memory (client h)) = Some (Cell g (VVec t [])) /\
    flat_map NativeUnrBufferMachine.question gs = [] /\ tidy E (also own a) b /\
    view kernel_anatomy (also own a) b = view kernel_anatomy own h /\
    go gs (Action Control) (PRunning (k (RVal VUnit)) K (also own a) b).

Lemma birth_site : forall (own : nat -> bool) args, join own 83 args <> JLacking ->
  join own 83 args = JMember /\ exists p, args = [RLoc p] /\ own (root p) = false.
Proof.
  intros * Available.
  unfold join in Available |- *. rewrite birth_marked in Available |- *.
  cbn [birth Marks.mark_role] in Available |- *.
  destruct args as [|[|p|] [|x xs]]; try solve [contradiction Available; reflexivity].
  destruct (O.wholeb p), (own (root p)) eqn:Own; try solve [contradiction Available; reflexivity].
  split; [reflexivity|now exists p].
Qed.

Lemma construct_at : forall go j d E tau args k K own h,
  NativeUnrEveryPlatform.ready j ->
  observes j (E,(tau,PRunning (Invoke 83 args k) K own h)) d ->
  join own 83 args <> JLacking ->
  (join own 83 args = JMember -> delivers go E tau (Pending 83 args k K own h)) ->
  construction go E args k K own h.
Proof.
  intros * Ready View Available Resume.
  destruct (birth_site _ _ Available) as (Joined & p & -> & Free).
  destruct (observed_invoke _ _ _ _ _ _ _ _ _ _ View) as (Ow & Fit & Eq & T & G & A & Led).
  destruct (NativeUnrBufferDefinitions.led_reaches _ _ _ Ready Led) as (sigma & pi & Reached).
  pose proof (buffer_stays _ _ _ _ Ready Reached) as No.
  assert (Present : startable G p (view kernel_anatomy own h)).
  { destruct (may_start G p (view kernel_anatomy own h)) as [Yes|Bad]; [exact Yes|].
    destruct View as (_ & _ & _ & [Time Seen] & _). destruct d as [rho u].
    cbn [fst snd] in Time, Seen. subst rho.
    inversion Seen as [c stack holds st Valid| | |]; subst.
    apply False_rect. apply No. exists j,G. split; [exact Ow|]. split; [exact Fit|]. split; [exact Led|].
    eapply WayStarted; [vm_compute; reflexivity|exact Bad]. }
  destruct Present as ((g & c & Lookup) & One & _).
  rewrite (NativeUnrBufferClient.view_plain own h _ Free) in Lookup.
  unfold once in One. rewrite view_keys in One.
  pose proof (constructed E own h _ _ _ T Free One Lookup) as Saved.
  set (m := Pending 83 [RLoc p] k K own h).
  assert (Joint : joint_of (NativeUnrBufferJoin.member E) m =
    Joint (member_body kernel_names E kernel_functions kernel_ops (RClass c) 83 [] BReturn) 0
      (fun h' r => match r with HVal w => Some (RVal VUnit, also own (root p), replaced (root p) w h') | _ => None end)).
  { unfold joint_of, m. cbn [p_held p_store p_index p_args]. unfold NativeUnrBufferJoin.member.
    rewrite birth_marked, Lookup. reflexivity. }
  destruct (NativeUnrBufferBound.ends _ _ _ _ _ (constructor_body E (RClass c) h))
    as (gs & ns & h' & res & Run & Safe & -> & -> & ->).
  exists p,c,g,gs. cbv zeta.
  split; [reflexivity|]. split; [exact Joined|]. split; [exact Lookup|].
  split; [exact (bruns_questions _ _ _ _ _ _ Run)|]. split; [exact (proj1 Saved)|].
  split; [exact (proj2 Saved)|].
  unfold m in Joint.
  refine (Resume Joined gs [] h
    (NativeUnrBufferLogic.Normal (HVal (header kernel_anatomy (RClass c) None 0 0))) _ _ _ _).
  - unfold started_at. now rewrite Joint.
  - unfold stepP, NativeUnrBufferEndpoint.advance, ppace.
    cbn [fst snd NativeUnrBufferBound.finish parranges pstep pleave].
    now rewrite Joint.
Qed.

Definition built_frame prior i sigma pi es E tau :=
  construction (resume_path prior i sigma pi es E tau) E.

Theorem frame_construction : forall prior i sigma pi es E tau args k K own h,
  let H := integrated prior in let s := launched_at i sigma pi in
  start H source_octets (symbol i) s ->
  NativeUnrTarget.path H s es (host_at E tau (PRunning (Invoke 83 args k) K own h)) ->
  built_frame prior i sigma pi es E tau args k K own h.
Proof.
  intros prior i sigma pi es E tau args k K own h H s Start Path.
  destruct (NativeUnrIntegrated.inside prior _ _ _ _ _ _ Start Path)
    as (events & _ & _ & Ow & Fit & Made & [_ All] & W).
  destruct (All _ _ W) as (_ & d & View & _).
  set (j := prepare prior i) in *.
  assert (Ready : NativeUnrEveryPlatform.ready j).
  { apply (owed_ready _ Ow). pose proof (source_history _ Made) as M.
    destruct j; exact (NativeUnrHistory.from_ancestry _
      entered_from_callers NativeUnrClosed.simulated _ _ (NativeUnrClosed.made_history _ M _ _ eq_refl)). }
  refine (construct_at _ _ _ _ _ _ _ _ _ _ Ready View _ _).
  - intros Bad. refine (proj1 (NativeUnrCallCoverage.client_step prior _ _ _ _ _
      (Fault Control) (E,(tau,PStopped Undefined)) Start Path _)).
    unfold stepP, NativeUnrBufferEndpoint.advance, ppace. cbn [fst snd parranges pstep pperform]. now rewrite Bad.
  - exact (integrated_delivery _ _ _ _ _ _ _ _ _ _ _ _ _ Start Path).
Qed.
