(* Stack demand of a concrete invocation. The client's waiting calls
   include the pending member itself. Count the calls inside its text
   separately, including during exceptional cleanup. *)
From Stdlib Require Import List Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrScope NativeUnrMachine NativeUnrHost NativeUnrClosed NativeUnrRun NativeUnrAdaptive
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrAnswering NativeUnrBufferMachine
  NativeUnrBufferHost NativeUnrKernelMembers NativeUnrBufferEndpoint NativeUnrBufferSorted
  NativeUnrFreshHost NativeUnrIntegrated NativeUnrIntegratedExecution NativeUnrNesting
  NativeUnrValid NativeUnrRunWithin NativeUnrHostWithin NativeUnrStopped.
Import ListNotations.
Local Open Scope nat_scope.
Local Abbreviation launch i sigma pi := (Calling point i sigma pi).

Definition waiting (p : pconfig) :=
  match p with
  | PRunning _ K _ _ | PUnwound _ K _ _ => callers K
  | PInside m _ => S (callers (p_frames m))
  | PStopped _ => 0
  end.
Fixpoint nested (K : list bframe) :=
  match K with
  | [] => 0
  | BCaller _ :: rest => S (nested rest)
  | _ :: rest => nested rest
  end.
Definition internal (p : pconfig) :=
  match p with
  | PInside _ (BRunning _ K _) | PInside _ (BUnwound _ K _) => nested K
  | _ => 0
  end.
Definition depth (u : stage point) :=
  match u with
  | Calling _ _ _ _ => 0
  | Within _ (_,(_,p)) => waiting p + internal p
  end.

(* A call adds exactly one frame and leaves the complete store in place. *)
Definition occupied (p : pconfig) :=
  match p with
  | PRunning _ _ _ h | PUnwound _ _ _ h
  | PInside _ (BRunning _ _ h) | PInside _ (BUnwound _ _ h) => Some h
  | _ => None
  end.

Definition pushes p :=
  match p with
  | PRunning (Invoke _ _ _) _ _ _ | PRunning (Apply _ _ _) _ _ _
  | PRunning (Enter (Caller _) _) _ _ _
  | PInside _ (BRunning (BCall _ _ _ _) _ _)
  | PInside _ (BRunning (BEnter (BCaller _) _) _ _) => True
  | _ => False
  end.

Local Lemma added : forall E enter open text join member pick p e q,
  pstep E enter open text join member pick p = Some (e,q) ->
  waiting p + internal p < waiting q + internal q ->
  waiting q + internal q = S (waiting p + internal p) /\
  pushes p /\ e = Action Control /\ exists h, occupied p = Some h /\ occupied q = Some h.
Proof.
  intros E enter open text join member pick [c K own h|ex K own h|m [b K h|ex K h|[h r|h ex| |]]|o] e q Step;
    cbn [pstep pleave bstep] in Step; try discriminate Step.
  all: try destruct c; try destruct b;
    unfold pperform, punwind, NativeUnrBufferMachine.perform, NativeUnrBufferMachine.unwind in Step;
    cbn beta iota zeta in Step;
    repeat match type of Step with context [match ?x with _ => _ end] =>
      lazymatch type of x with
      | prod event bconfig => fail
      | _ => destruct x; cbn iota in Step
      end
    end;
    unfold pwrong, NativeUnrBufferMachine.wrong in Step; try discriminate Step;
    injection Step as <- <-;
    cbn [NativeUnrBufferHost.inside waiting internal p_frames nested callers pushes occupied];
    repeat match goal with |- context [match ?x with _ => _ end] => destruct x end;
    first [lia | intros; split; [lia|split; [exact I|split; [reflexivity|eexists; now split]]]].
Qed.

Section Limits.
Variable prior : list value.
Local Abbreviation G := (integrated prior).
Definition with_stack := On.with_room G depth.

Local Lemma once : forall s e u e' v, transition G s e u -> transition G s e' v -> u = v.
Proof.
  intros s e u e' v [[Safe A]|[Bad [_ ->]]] [[Good B]|[Fail [_ ->]]];
    try contradiction; [|reflexivity].
  exact (proj2 (goes_once point stepP exitP initial observes NativeUnrBufferEndpoint.clock
    policy smaller reflects fit _ _ _ _ _ A B)).
Qed.

(* The bounded run stops at the last fitting frame. Identify the
   next call on the same trace, including calls inside a member. *)
Definition shortage room s es t :=
  exists fs gs E rho p q h, let y := Within point (E,(rho,p)) in let z := Within point (E,(rho,q)) in
    es = fs ++ Action Control :: gs /\
    NativeUnrTarget.path (with_stack room) s fs y /\
    observe_exit (with_stack room) y = None /\ (forall u, ~ successor (with_stack room) u y) /\
    depth y = room /\ pushes p /\ occupied p = Some h /\
    transition G y (Action Control) z /\ depth z = S room /\ occupied q = Some h /\
    NativeUnrTarget.path G z gs t.

Local Lemma budget : forall room s es t, NativeUnrTarget.path G s es t -> depth s <= room ->
  (NativeUnrTarget.path (with_stack room) s es t /\ depth t <= room) \/ shortage room s es t.
Proof.
  intros room s es t W. induction W as [s|s u t e es Step Rest IH]; intro Fits.
  - left. split; [constructor|exact Fits].
  - destruct (le_lt_dec (depth u) room) as [Safe|Over].
    + destruct (IH Safe) as [[Kept Final]|(fs & gs & E & rho & p & q & h & -> & Prefix & Stop)].
      * left. split; [|exact Final]. econstructor; [exact (conj Step Safe)|exact Kept].
      * right. exists (e :: fs),gs,E,rho,p,q,h. cbv zeta.
        split; [reflexivity|]. split; [|exact Stop]. econstructor; [exact (conj Step Safe)|exact Prefix].
    + right. clear IH.
      assert (No : forall v, ~ successor (with_stack room) v s).
      { intros v (a & Move & Allowed). pose proof (once _ _ _ _ _ Step Move) as ->. lia. }
      pose proof Step as Info.
      destruct s as [i sigma pi|[E [rho p]]].
      * destruct Info as [[_ [_ ->]]|[Bad _]]; [exact (False_rect _ (Nat.nlt_0_r _ Over))|exact (False_rect _ (Bad I))].
      * destruct Info as [[_ (y & Check & ->)]|[_ [_ ->]]]; [|exact (False_rect _ (Nat.nlt_0_r _ Over))].
        unfold stepP, advance, ppace in Check. cbn [fst snd] in Check.
        destruct (pstep _ _ _ _ _ _ _ p) as [[a q]|] eqn:One; [|discriminate].
        injection Check as <- <-.
        cbn [depth] in Fits,Over.
        destruct (added _ _ _ _ _ _ _ _ _ _ One (Nat.le_lt_trans _ _ _ Fits Over))
          as (Inc & Call & -> & h & From & To).
        assert (Quiet : parranges p = false).
        { destruct p as [c| | |]; try reflexivity. destruct c; try reflexivity; contradiction Call. }
        rewrite Quiet in Step,Rest. cbn iota in Step,Rest.
        exists [],es,E,rho,p,q,h. cbv zeta. split; [reflexivity|]. split; [constructor|].
        split; [destruct p; try reflexivity; discriminate From|].
        split; [exact No|]. split; [cbn [depth]; lia|]. split; [exact Call|].
        split; [exact From|]. split; [exact Step|]. split; [cbn [depth]; lia|]. now split.
Qed.

Definition capacity f i sigma pi := let s := launch i sigma pi in
  let j := NativeUnrEveryPlatform.answered (prepare prior i) pi in
  (exists d, ends_by j d d) /\
  (forall near D, ends_by j near D ->
    forall es E rho p, NativeUnrTarget.path G s es (Within point (E,(rho,p))) ->
      waiting p <= D * S lambdas + turns) /\
  exists gs x, NativeUnrTarget.path G s gs x /\
    finished prior f i sigma pi gs x /\
    (forall fs y, NativeUnrTarget.path G s fs y -> depth y <= depth x) /\
    forall room, let L := with_stack room in
      (at_entry L f s <-> depth x <= room) /\
      (forall es y, NativeUnrTarget.path L s es y -> finished prior f i sigma pi es y) /\
      if depth x <=? room then
        forall es y, NativeUnrTarget.path G s es y -> NativeUnrTarget.path L s es y
      else shortage room s gs x.

Theorem stack : forall f i sigma pi, let s := launch i sigma pi in
  start G source_octets f s -> capacity f i sigma pi.
Proof.
  intros f i sigma pi s Begin. cbv beta delta [capacity]. intros s0 j.
  destruct (execute prior) as [M Done].
  destruct (proj1 Begin) as (checker & a & r & l & _ & Found & O & Fit & Made & _ & Eq).
  cbn [reserve] in Eq. injection Eq as <- <- <-.
  rewrite entries_found in Found.
  assert (Pub : f = entry_point \/ f = define_point).
  { destruct (prepare prior i); injection Found as <-; first [now left|now right]. }
  assert (Ready : NativeUnrEveryPlatform.ready j).
  { apply owed_history. apply owed_every. exact O.
    pose proof (source_history _ Made) as M0. unfold j. destruct (prepare prior i); exact M0. }
  split.
  { destruct (ready_ends _ Ready) as (o & n & _ & Ends).
    exists n. unfold ends_by. specialize (Ends n (le_n n)). unfold kernel in Ends. rewrite Ends. discriminate. }
  split.
  - intros near D Depth es E rho p Prefix.
    destruct (NativeUnrIntegrated.inside prior _ _ _ _ _ _ Begin Prefix)
      as (fs & _ & _ & _ & _ & _ & [_ All] & W).
    destruct (All _ _ W) as (gs & d & [_ [_ [_ [[_ Seen] _]]]] & _ & Trace).
    pose proof (course_runs _ _ _ _ _ _ _ (shadow_course _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Trace)) as Run.
    assert (Height : nesting (snd d) <= D * S lambdas + turns).
    { apply (ready_nests _ _ _ Ready Depth gs).
      unfold j. rewrite answered_environment, symbol_answered, answered_launched. exact Run. }
    cbn [snd] in Seen. destruct d as [tau x]. cbn [snd] in Height,Seen. destruct Seen; exact Height.
  - destruct (On.demand G M depth once f s Pub Begin eq_refl) as (gs & x & Run & Bound & Peak).
    exists gs,x. split; [exact Run|]. split; [exact (Done _ _ _ _ _ _ Begin Run)|].
    split; [exact Bound|]. intros room L. split; [exact (Peak room)|].
    split.
    { intros es y Prefix. eapply Done; [exact Begin|exact (On.stopping_path _ _ _ _ _ Prefix)]. }
    destruct (Nat.leb_spec (depth x) room) as [Fits|Over].
    + intros es y Path. destruct (budget room _ _ _ Path (Nat.le_0_l _)) as [[Kept _]|Short]; [exact Kept|].
      destruct Short as (fs & rest & E & rho & p & q & h & _ & Prefix & Empty & Last & _).
      destruct (proj2 (Peak room) Fits) as (k & _ & _ & _ & _ & All).
      pose proof (proj2 (All _ _ Prefix)) as Can.
      unfold with_stack in Empty. rewrite Empty in Can.
      destruct Can as [u Move]. exact (False_rect _ (Last _ Move)).
    + destruct (budget room _ _ _ Run (Nat.le_0_l _)) as [[_ Bad]|Short]; [lia|exact Short].
Qed.
End Limits.
