(* Finish both exits of a local FrameBuffer. The same exception, if
   any, is resumed only after destruction and retirement of the header. *)
From Stdlib Require Import List ZArith Bool.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeSourceOctets
  NativeUnrTarget NativeUnrMachine NativeUnrAnswering NativeUnrBufferMachine
  NativeUnrBufferLogic NativeUnrBufferSource NativeUnrBufferClient NativeUnrBufferHost
  NativeUnrBufferJoin NativeUnrBufferEnd NativeUnrBufferEndpoint NativeUnrIntegrated
  NativeUnrFrameCleanup.
From CppL Require NativeUnrCallCoverage NativeUnrTableStable NativeUnrRetirement
  NativeUnrFrameHistory.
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

Definition closed prior i sigma pi es u :=
  forall E tau a r K own h, u = at_host E tau (closing a r K own h) -> own a = true ->
  exists gs t g data xs cap v w,
    let trace := after r es gs ++ [EndCell a] in
    let final := at_host E tau (resumed r K (without own a) w) in
    NativeUnrFrameCleanup.retired E own h (at_cell a) t g data xs cap v /\
    flat_map NativeUnrBufferMachine.question gs = [] /\
    NativeUnrFrameHistory.releases gs = match data with None => 0 | Some _ => 1 end /\
    NativeUnrBufferClient.retired a v = Some w /\ blocks w = blocks v /\ autos w = autos h /\
    NativeUnrTarget.path (integrated prior) (launch i sigma pi) trace final /\
    NativeUnrTableStable.past a (client w).

Theorem both : forall prior i sigma pi es u,
  let H := integrated prior in let s := launch i sigma pi in
  start H source_octets (symbol i) s -> NativeUnrTarget.path H s es u ->
  closed prior i sigma pi es u.
Proof.
  intros prior i sigma pi es u H s Start Path E tau a r K own h Eq Own. subst u.
  set (next := continuation r).
  set (stack := pending_exit r :: Automatic a :: K).
  assert (Call : NativeUnrTarget.path H s (before r es)
    (at_host E tau (PRunning (destructor a next) stack own h))).
  { unfold next,stack. destruct r; [exact Path|].
    refine (proj2 (NativeUnrCallCoverage.client_step prior _ _ _ _ _ _ _ Start Path _)). reflexivity. }
  assert (Joined : join own 88 [RLoc (at_cell a)] = JMember).
  { assert (Whole : whole own (at_cell a) = true).
    { change (own a && true = true). now rewrite Own. }
    unfold join. rewrite death_marked. cbn [death Marks.mark_role]. now rewrite Whole. }
  destruct (destruction prior _ _ _ _ _ _ _ _ _ _ _ Start Call Joined)
    as (p & t & g & data & xs & cap & gs & v & Args & Gone & Quiet & Count & Returned).
  injection Args as <-.
  set (free := without own a).
  assert (Retire : NativeUnrTarget.path H s (after r es gs) (at_host E tau (retiring a r K free v))).
  { unfold after. unfold next,stack in Returned. destruct r;
      refine (proj2 (NativeUnrCallCoverage.client_step prior _ _ _ _ _ _ _ Start Returned _)); reflexivity. }
  destruct (NativeUnrBufferClient.retired a v) as [w|] eqn:Pop.
  2: { exfalso. refine (proj1 (NativeUnrCallCoverage.client_step prior _ _ _ _ _
           (Fault Destroy) (E,(tau,PStopped Undefined)) Start Retire _)).
       destruct r; unfold stepP, NativeUnrBufferEndpoint.advance, ppace;
         cbn [fst snd retiring parranges pstep pperform punwind]; now rewrite Pop. }
  assert (Done : NativeUnrTarget.path H s (after r es gs ++ [EndCell a])
      (at_host E tau (resumed r K free w))).
  { refine (proj2 (NativeUnrCallCoverage.client_step prior _ _ _ _ _ _ _ Start Retire _)).
    destruct r; unfold stepP, NativeUnrBufferEndpoint.advance, ppace;
      cbn [fst snd retiring parranges pstep pperform punwind]; now rewrite Pop. }
  exists gs,t,g,data,xs,cap,v,w. cbv zeta.
  split; [exact Gone|]. split; [exact Quiet|]. split; [exact Count|]. split; [exact Pop|].
  pose proof Gone as (_ & _ & _ & _ & _ & Autos & _).
  assert (Store : blocks w = blocks v /\ autos w = autos h).
  { unfold NativeUnrBufferClient.retired in Pop. destruct (release _ _); [|discriminate].
    injection Pop as <-. exact (conj eq_refl Autos). }
  split; [exact (proj1 Store)|]. split; [exact (proj2 Store)|]. split; [exact Done|].
  pose proof (NativeUnrRetirement.prefix prior _ _ _ _ Start Done) as Ended.
  assert (Was : In (EndCell a) (after r es gs ++ [EndCell a])) by (apply in_or_app; right; now left).
  destruct r; exact (proj2 Ended a Was).
Qed.
