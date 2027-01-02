(* Finish both exits of a local FrameBuffer. The same exception, if
   any, is resumed only after destruction and retirement of the header. *)
From Stdlib Require Import List ZArith Bool.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeSourceOctets
  NativeUnrTarget NativeUnrMachine NativeUnrAnswering NativeUnrBufferMachine
  NativeUnrBufferLogic NativeUnrBufferSource NativeUnrBufferClient NativeUnrBufferHost
  NativeUnrBufferJoin NativeUnrBufferEnd NativeUnrBufferEndpoint NativeUnrIntegrated
  NativeUnrFrameCleanup.
From CppL Require NativeUnrCallCoverage NativeUnrTableStable NativeUnrPublishedHeap
  NativeUnrFrameHistory NativeUnrBufferLength NativeUnrBufferBuild NativeUnrBufferAgreement.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Local Abbreviation launch i sigma pi := (Calling point i sigma pi).
Local Abbreviation at_host E tau p := (Within point (E,(tau,p))).

Definition destructor a k := Invoke 88 [RLoc (at_cell a)] k.
Definition closing a (r : ending command) K own h :=
  match r with
  | Normal k => PRunning (destructor a (fun _ => Leave (Leave k))) (Noexcept :: Automatic a :: K) own h
  | Thrown ex => PUnwound ex (Destructor (destructor a (fun _ => Cleaned)) :: Automatic a :: K) own h
  end.
Definition continuation (r : ending command) : rv -> command :=
  fun _ => match r with Normal k => Leave (Leave k) | Thrown _ => Cleaned end.
Definition pending_exit (r : ending command) :=
  match r with Normal _ => Noexcept | Thrown ex => Unwinding ex end.
Definition before (r : ending command) es :=
  match r with Normal _ => es | Thrown _ => es ++ [Action Destroy] end.
Definition after (r : ending command) es gs :=
  interval (before r es) gs (Action Control) ++
    [match r with Normal _ => Action Control | Thrown _ => Action Destroy end].
Definition retiring a (r : ending command) K own h :=
  match r with
  | Normal k => PRunning (Leave k) (Automatic a :: K) own h
  | Thrown ex => PUnwound ex (Automatic a :: K) own h
  end.
Definition resumed (r : ending command) K own h :=
  match r with Normal k => PRunning k K own h | Thrown ex => PUnwound ex K own h end.

Definition exiting p :=
  match p with
  | PRunning (Leave _) _ _ _ | PRunning Cleaned _ _ _ | PUnwound _ _ _ _ => True
  | _ => False
  end.

Definition finished (reach : list event -> pconfig -> Prop) es E a r K own h :=
  exists gs t g data xs cap v w,
    NativeUnrFrameCleanup.retired E own h (at_cell a) t g data xs cap v /\
    flat_map NativeUnrBufferMachine.question gs = [] /\
    NativeUnrFrameHistory.releases gs = match data with None => 0 | Some _ => 1 end /\
    NativeUnrBufferClient.retired a v = Some w /\ blocks w = blocks v /\ autos w = autos h /\
    reach (after r es gs ++ [EndCell a]) (resumed r K (without own a) w) /\
    NativeUnrTableStable.past a (client w).

Lemma finish_at : forall (reach : list event -> pconfig -> Prop) es E tau a r K own h,
  reach es (closing a r K own h) -> own a = true ->
  (forall fs p e q, reach fs p -> exiting p ->
    stepP (E,(tau,p)) = Some (e,(E,(tau,q))) -> reach (fs ++ [e]) q) ->
  (forall fs p, reach fs p -> NativeUnrPublishedHeap.permitted p) ->
  (forall fs k stack, reach fs (PRunning (destructor a k) stack own h) ->
    join own 88 [RLoc (at_cell a)] = JMember ->
    (exists i d, observes i (E,(tau,PRunning (destructor a k) stack own h)) d) /\
    disposal (fun gs e p => reach (interval fs gs e) p) E [RLoc (at_cell a)] k stack own h) ->
  finished reach es E a r K own h.
Proof.
  intros * Path Own Step Physical Dispose.
  set (next := continuation r).
  set (stack := pending_exit r :: Automatic a :: K).
  assert (Call : reach (before r es) (PRunning (destructor a next) stack own h)).
  { unfold next,stack. destruct r; [exact Path|].
    exact (Step _ _ _ _ Path I eq_refl). }
  assert (Joined : join own 88 [RLoc (at_cell a)] = JMember).
  { assert (Whole : whole own (at_cell a) = true).
    { change (own a && true = true). now rewrite Own. }
    unfold join. rewrite death_marked. cbn [death Marks.mark_role]. now rewrite Whole. }
  destruct (Dispose _ _ _ Call Joined)
    as [(i & d & View) (p & t & g & data & xs & cap & gs & v & Args & Gone & Quiet & Count & Returned)].
  injection Args as <-.
  set (free := without own a).
  assert (Retire : reach (after r es gs) (retiring a r K free v)).
  { unfold after. unfold next,stack in Returned. destruct r; exact (Step _ _ _ _ Returned I eq_refl). }
  assert (Pop : NativeUnrPublishedHeap.end_automatic free v a).
  { pose proof (Physical _ _ Retire) as Allowed. destruct r; exact Allowed. }
  destruct Pop as (w & cl & Pop & _ & Cells & _ & Later & Blocks & Autos).
  assert (Done : reach (after r es gs ++ [EndCell a]) (resumed r K free w)).
  { refine (Step _ _ _ _ Retire _ _); destruct r; try exact I;
      unfold stepP, NativeUnrBufferEndpoint.advance, ppace;
      cbn [fst snd retiring parranges pstep pperform punwind]; now rewrite Pop. }
  exists gs,t,g,data,xs,cap,v,w.
  split; [exact Gone|]. split; [exact Quiet|]. split; [exact Count|]. split; [exact Pop|].
  destruct Gone as (_ & _ & _ & _ & Same & Kept & _).
  split; [exact Blocks|]. split; [exact (eq_trans Autos Kept)|]. split; [exact Done|].
  destruct (NativeUnrBufferLength.observed_invoke _ _ _ _ _ _ _ _ _ _ View)
    as (Owed & _ & _ & [_ Lower] & G & _ & Led).
  pose proof (NativeUnrTableStable.unique_led _ _ _ Owed Led) as Unique.
  cbn [snd NativeUnrTableStable.unique_stack] in Unique.
  rewrite <- Same in Unique. unfold NativeUnrTableStable.unique_automatics,
    NativeUnrBufferAgreement.once in Unique.
  rewrite NativeUnrBufferBuild.view_keys,Cells in Unique.
  split.
  - rewrite Later. pose proof (f_equal NativeCxxValue.next Same) as Clock.
    change (NativeCxxValue.next (client v) = NativeCxxValue.next (client h)) in Clock.
    rewrite Clock. exact (Lower a Own).
  - apply (NativeUnrBufferAgreement.once_head _ cl _). unfold NativeUnrBufferAgreement.once. unfold stack,pending_exit in Unique.
    destruct r; inversion Unique; assumption.
Qed.

Definition closed prior i sigma pi es u :=
  forall E tau a r K own h, u = at_host E tau (closing a r K own h) -> own a = true ->
    finished (fun fs p => NativeUnrTarget.path (integrated prior) (launch i sigma pi)
      fs (at_host E tau p)) es E a r K own h.

Theorem both : forall prior i sigma pi es u,
  let H := integrated prior in let s := launch i sigma pi in
  start H source_octets (symbol i) s -> NativeUnrTarget.path H s es u ->
  closed prior i sigma pi es u.
Proof.
  intros prior i sigma pi es u H s Start Path E tau a r K own h Eq Own. subst u.
  refine (finish_at (fun fs p => NativeUnrTarget.path H s fs (at_host E tau p))
    es E tau a r K own h Path Own _ _ _).
  - intros fs p e q Earlier _ Move.
    exact (proj2 (NativeUnrCallCoverage.client_step prior _ _ _ _ _ _ _ Start Earlier Move)).
  - intros fs p Earlier. exact (proj2 (NativeUnrPublishedHeap.memory_prefix _ _ _ _ _ Start Earlier)).
  - intros fs k stack Call Joined.
    pose proof (integrated_call _ _ _ _ _ _ _ _ _ _ _ _ _ Start Call Joined) as Site.
    exact (conj (proj1 Site) (destroy_at _ _ _ _ _ _ _ _ Site Joined)).
Qed.
