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

Theorem stack : forall f i sigma pi, let s := launch i sigma pi in
  start G source_octets f s ->
  let j := NativeUnrEveryPlatform.answered (prepare prior i) pi in
  (exists d, ends_by j d d) /\
  (forall near D, ends_by j near D ->
    forall es E rho p, NativeUnrTarget.path G s es (Within point (E,(rho,p))) ->
      waiting p <= D * S lambdas + turns) /\
  exists gs x, NativeUnrTarget.path G s gs x /\
    finished prior f i sigma pi gs x /\
    (forall fs y, NativeUnrTarget.path G s fs y -> depth y <= depth x) /\
    forall room, at_entry (with_stack room) f s <-> depth x <= room.
Proof.
  intros f i sigma pi s Begin j.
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
    exists gs,x. exact (conj Run (conj (Done _ _ _ _ _ _ Begin Run) (conj Bound Peak))).
Qed.
End Limits.
