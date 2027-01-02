(* Demand for waiting calls on the routed host. Suspended client frames
   stay live while the table and its comparison callback are running. *)
From Stdlib Require Import List Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrScope NativeUnrMachine NativeUnrHost NativeUnrClosed NativeUnrRun NativeUnrAdaptive
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrAnswering NativeUnrSortedAnswering NativeUnrBufferMachine
  NativeUnrKernelMembers NativeUnrTableMachine NativeUnrTablePicks NativeUnrTableRouting
  NativeUnrNesting NativeUnrValid NativeUnrRunWithin NativeUnrHostWithin NativeUnrStopped.
From CppL Require NativeUnrFrameHost NativeUnrTableSorted NativeUnrIntegratedLimits
  NativeUnrIntegratedExecution NativeUnrProgress NativeUnrSortedHost.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Module T := NativeUnrTableSorted.
Module Q := NativeUnrTableRouting.
Module F := NativeUnrFrameHost.
Module I := NativeUnrIntegratedLimits.
Local Abbreviation G := T.sorted_table.
Local Abbreviation launch i init pi := (Calling Q.point i init pi).
Local Abbreviation at_host r v := (Within Q.point (r,v)).
Local Abbreviation raw v := (snd (snd (A.client_point (fst (v : P.point))))).

Fixpoint table_calls (K : list tframe) :=
  match K with
  | [] => 0
  | TCaller _ :: K => S (table_calls K)
  | _ :: K => table_calls K
  end.

Definition pending x :=
  match x with
  | AtText _ _ _ (InTable _ _ (TRunning _ K _))
  | AtText _ _ _ (InTable _ _ (TUnwound _ K _)) => table_calls K
  | AtText _ _ _ (InComparator _ _ K d) => table_calls K + S (nesting (snd d))
  | _ => 0
  end.

Definition depth (u : stage Q.point) :=
  match u with
  | Calling _ _ _ _ => 0
  | Within _ (_,v) => I.waiting (raw v) + I.internal (raw v) + pending (snd (A.active (fst v)))
  end.

Definition with_stack := On.with_room G depth.

Lemma deterministic : forall s e u e' v, transition G s e u -> transition G s e' v ->
  e = e' /\ u = v.
Proof.
  intros s e u e' v [[Safe A]|[Bad [-> ->]]] [[Good B]|[Fail [-> ->]]];
    try contradiction; [|now split].
  exact (goes_once Q.point Q.stepP Q.exitP Q.initial Q.observes Q.clock
    Q.policy Q.below Q.reflects fit _ _ _ _ _ A B).
Qed.

Local Lemma once : forall s e u e' v, transition G s e u -> transition G s e' v -> u = v.
Proof. intros * A B. exact (proj2 (deterministic _ _ _ _ _ A B)).
Qed.

Definition shortage room s es t :=
  exists fs e gs y z,
    es = fs ++ e :: gs /\ NativeUnrTarget.path (with_stack room) s fs y /\
    observe_exit G y = None /\ (forall u, ~ successor (with_stack room) u y) /\
    depth y <= room /\ room < depth z /\ transition G y e z /\ NativeUnrTarget.path G z gs t.

Local Lemma no_exit : forall x e y, T.valid x -> transition G x e y -> observe_exit G x = None.
Proof.
  intros [|[r v]] e y Valid Step; [reflexivity|].
  destruct Step as [[Good (z & Next & ->)]|[Bad _]]; [|contradiction].
  change (Q.exitP (r,v) = None).
  destruct (Q.exitP (r,v)) eqn:Out; [|reflexivity].
  rewrite (Q.final _ _ Out) in Next. discriminate.
Qed.

Local Lemma budget : forall room s es t, NativeUnrTarget.path G s es t ->
  NativeUnrSortedHost.live Q.host s -> depth s <= room ->
  (NativeUnrTarget.path (with_stack room) s es t /\ depth t <= room) \/ shortage room s es t.
Proof.
  intros room s es t Run. induction Run as [x|x y t e es Move Tail IH]; intros Live Fits.
  - left. split; [constructor|exact Fits].
  - pose proof (T.live_table _ Live) as Valid.
    destruct (Nat.le_gt_cases (depth y) room) as [Ok|Over].
    + assert (Next : NativeUnrSortedHost.live Q.host y).
      { apply (NativeUnrSortedHost.live_next Q.host x e y Live).
        destruct Move as [[_ Plain]|[Bad _]]; [exact Plain|contradiction]. }
      destruct (IH Next Ok) as [[Kept End]|(fs & a & gs & z & w & -> & Prefix & Rest)].
      * left. split; [econstructor; [exact (conj Move Ok)|exact Kept]|exact End].
      * right. exists (e :: fs),a,gs,z,w. split; [reflexivity|]. split; [|exact Rest].
        econstructor; [exact (conj Move Ok)|exact Prefix].
    + right. exists [],e,es,x,y. split; [reflexivity|]. split; [constructor|].
      split; [exact (no_exit _ _ _ Valid Move)|]. split.
      * intros u [a [Step Within]]. pose proof (once _ _ _ _ _ Move Step) as ->. lia.
      * exact (conj Fits (conj Over (conj Move Tail))).
Qed.

Lemma terminal : forall f s, start G source_octets f s ->
  exists gs y, NativeUnrTarget.path G s gs (Within Q.point y) /\
    forall u, ~ successor G u (Within Q.point y).
Proof.
  intros f s Start. pose proof Start as Entry.
  destruct Entry as (checker & i & init & pi & _ & _ & _ & _ & _ & [Finite _] & ->).
  destruct (finishes Q.point Q.stepP _ Finite) as (es & y & Walk & Stop).
  assert (Run : NativeUnrTarget.path G (launch i init pi) (Action Control :: es) (Within Q.point y)).
  { apply (proj2 (T.same_table_paths _ _ Start _ _)).
    exact (call_path Q.point Q.stepP Q.exitP Q.initial Q.observes Q.clock Q.policy
      Q.below Q.reflects fit _ _ _ _ _ Walk). }
  exists (Action Control :: es),y. split; [exact Run|].
  pose proof (T.live_table (Within Q.point y) (ex_intro _ f (ex_intro _ _ (ex_intro _ _
    (conj Start (proj1 (T.same_table_paths _ _ Start _ _) Run)))))) as Valid.
  intros z [e [[_ (w & Next & _)]|[Bad _]]]; [congruence|contradiction].
Qed.

(* This maximum needs only the matching prefix required at entry. *)
Lemma maximum : forall f s, start G source_octets f s ->
  exists gs x, NativeUnrTarget.path G s gs x /\
    forall es y, NativeUnrTarget.path G s es y -> depth y <= depth x.
Proof.
  intros * Start. destruct (terminal _ _ Start) as (es & y & Run & Stopped).
  exact (On.highest G depth once _ _ _ Run Stopped).
Qed.

Definition stack_bound i init pi :=
  let j := NativeUnrEveryPlatform.answered i pi in
  (exists d, ends_by j d d) /\
  forall near D, ends_by j near D ->
    forall es r v, NativeUnrTarget.path G (launch i init pi) es (at_host r v) ->
      I.waiting (raw v) <= D * S lambdas + turns.

Local Lemma height : forall i v d, P.observes i v d -> I.waiting (raw v) = nesting (snd d).
Proof.
  assert (Seen : forall i p d, B.observes i p d -> I.waiting (snd (snd p)) = nesting (snd d)).
  { intros a [E [tau p]] [rho x] (_ & _ & _ & [_ Image] & _).
    cbn [snd] in Image |- *. destruct Image; reflexivity. }
  intros i [y [|n]] d View.
  - change (if P.duration y then P.returning i y d else A.observes i y d) in View.
    destruct (P.duration y); exact (Seen _ _ _ (proj1 View)).
  - cbn [P.observes] in View.
    destruct (snd (A.active y)) as [| |site p]; try contradiction.
    destruct View as [Eq (E & tau & own & h & cmd & K & bits & -> & Pending)].
    cbn [fst]. rewrite Eq. exact (Seen _ _ _ Pending).
Qed.

Lemma source_bound : forall f i init pi, start G source_octets f (launch i init pi) ->
  stack_bound i init pi.
Proof.
  intros f i init pi Start. cbv beta delta [stack_bound]. intro j.
  pose proof Start as Entry.
  destruct Entry as (checker & a & r & l & _ & Found & Ow & Fit & Made & _ & Eq).
  injection Eq as <- <- <-.
  assert (Ready : ready j).
  { apply owed_history. apply owed_every. exact Ow.
    pose proof (NativeUnrIntegrated.matching_history Q.point Q.stepP Q.exitP Q.initial Q.observes
      Q.clock Q.policy Q.below Q.reflects fit
      (fun i y d o View => P.exits i (snd y) d o (proj1 View)) _ Made) as M.
    unfold j. destruct i; exact M. }
  split.
  - destruct (ready_ends _ Ready) as (o & n & _ & Ends).
    exists n. unfold ends_by. specialize (Ends n (le_n n)). unfold kernel in Ends. rewrite Ends. discriminate.
  - intros near D Depth es r v Path.
    destruct (T.table_prefix _ _ _ _ Start (proj1 (T.same_table_paths _ _ Start _ _) Path))
      as (a & sigma & rho & rest & d & First & _ & _ & _ & _ & [_ All] & Walk & _).
    injection First as <- <- <-.
    destruct (All _ _ Walk) as (gs & z & [View _] & _ & Trace).
    rewrite (height _ v _ View).
    apply (ready_nests _ _ _ Ready Depth gs).
    unfold j. rewrite answered_environment,symbol_answered,answered_launched.
    exact (course_runs _ _ _ _ _ _ _ (shadow_course _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Trace)).
Qed.

Definition guarded f s gs x room :=
  let L := with_stack room in
  if depth x <=? room then
    (forall es y, NativeUnrTarget.path G s es y -> NativeUnrTarget.path L s es y) /\
    (at_entry G f s -> at_entry L f s)
  else shortage room s gs x /\ ~ at_entry L f s.

Local Lemma guards : forall f s gs x, start G source_octets f s ->
  NativeUnrTarget.path G s gs x ->
  (forall es y, NativeUnrTarget.path G s es y -> depth y <= depth x) ->
  forall room, guarded f s gs x room.
Proof.
  intros f s gs x Start Run Peak room.
  assert (Live : NativeUnrSortedHost.live Q.host s)
    by exact (NativeUnrSortedHost.live_start Q.host _ _ Start).
  assert (Zero : depth s = 0).
  { destruct Start as (checker & i & init & pi & _ & _ & _ & _ & _ & _ & ->). reflexivity. }
  unfold guarded. destruct (Nat.leb_spec (depth x) room) as [Fits|Short].
  - assert (All : forall es y, NativeUnrTarget.path G s es y ->
        NativeUnrTarget.path (with_stack room) s es y).
    { intros es y Path. destruct (budget room _ _ _ Path Live ltac:(lia)) as [[Ok _]|Bad]; [exact Ok|].
      destruct Bad as (fs & e & rest & u & v & _ & Pre & _ & _ & _ & Over & Step & _).
      pose proof (On.stopping_path G _ _ _ _ Pre) as Before.
      pose proof (Peak _ _ (On.one_more G _ _ _ _ _ Before Step)). lia. }
    split; [exact All|].
    intros (i & Args & Sym & Rep & Ends & Safe).
    exists i. split; [exact Args|]. split; [exact Sym|]. split; [exact Rep|].
    split; [exact (On.stopping_ends G _ _ Ends)|].
    intros es u Path. pose proof (On.stopping_path G _ _ _ _ Path) as Plain.
    destruct (Safe _ _ Plain) as [Def Done]. split; [exact Def|].
    change (observe_exit (with_stack room) u) with (observe_exit G u).
    destruct (observe_exit G u) as [o|].
    + exact (conj (On.stopping_last G _ _ (proj1 Done)) (proj2 Done)).
    + destruct Done as (v & e & Step). exists v,e. split; [exact Step|].
      exact (Nat.le_trans _ _ _ (Peak _ _ (On.one_more G _ _ _ _ _ Plain Step)) Fits).
  - destruct (budget room _ _ _ Run Live ltac:(lia)) as [[_ Fit]|Bad]; [lia|].
    split; [exact Bad|]. intros (i & _ & _ & _ & _ & Safe).
    destruct Bad as (fs & e & rest & y & z & _ & Path & Out & Last & _).
    pose proof (proj2 (Safe fs y Path)) as Next.
    change (observe_exit G y) with (observe_exit (with_stack room) y) in Out.
    rewrite Out in Next. destruct Next as [u Move]. exact (Last _ Move).
Qed.

Definition accounted (x : stage Q.point) :=
  match x with Calling _ _ _ _ => True | Within _ (_,v) => F.physical v end.

Theorem capacity : forall f i init pi,
  let s := launch i init pi in start G source_octets f s ->
  stack_bound i init pi /\
  exists gs x, NativeUnrTarget.path G s gs x /\
    (forall es y, NativeUnrTarget.path G s es y -> depth y <= depth x) /\
    forall room, guarded f s gs x room /\
      forall es y, NativeUnrTarget.path (with_stack room) s es y ->
        Forall defined es /\ accounted y.
Proof.
  intros f i init pi s Start.
  split; [exact (source_bound _ _ _ _ Start)|].
  destruct (maximum _ _ Start) as (gs & x & Run & Peak).
  exists gs,x. split; [exact Run|]. split; [exact Peak|]. intro room.
  split; [exact (guards _ _ _ _ Start Run Peak room)|].
  intros es y Path. pose proof (On.stopping_path G _ _ _ _ Path) as Plain.
  destruct y as [|[r v]].
  - split; [|exact I]. destruct es as [|a fs]; [constructor|].
    pose proof (proj1 (T.same_table_paths _ _ Start _ _) Plain) as Back.
    inversion Back as [|? w' ? e rest Move More]; subst.
    destruct Move as [_ ->].
    destruct (walking Q.point Q.stepP Q.exitP Q.initial Q.observes Q.clock Q.policy
      Q.below Q.reflects fit _ _ _ More) as (z & Eq & _). discriminate.
  - split; [|exact (F.prefix _ _ _ _ _ Start Plain)].
    destruct (T.table_prefix _ _ _ _ Start (proj1 (T.same_table_paths _ _ Start _ _) Plain))
      as (a & sigma & rho & rest & d & _ & -> & _ & Ow & Made & [_ All] & Walk & _).
    destruct (All _ _ Walk) as (hs & z & _ & _ & Shadow).
    constructor; [exact I|].
    exact (NativeUnrAnswering.beside_defined Q.point Q.stepP Q.observes Q.clock Q.policy
      Q.below Q.reflects Q.safe a rho (begun a sigma) _ _ _ _ _ _ Shadow
      (NativeUnrAdaptive.Reached _ _ _ _ _ _ _) (proj2 (call_paces a sigma (owed_history _ Ow Made) rho))).
Qed.
