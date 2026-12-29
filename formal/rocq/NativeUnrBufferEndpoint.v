(* The instance of NativeUnrAnswering for the machine of FrameBuffer.
   Its platform is the caller's, with the allocator of NativeUnrKernelMembers.
   The machine never reads a proof, a ghost or the label of the run. *)
From Stdlib Require Import List ZArith Bool Arith Lia Wellfounded.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelArgumentOwners NativeKernelPublicStack NativeKernelOpenCaller NativeKernelSourceDispatch
  NativeSourceOctets NativeUnrTarget
  NativeUnrMachine NativeUnrAdaptive NativeUnrPlatforms NativeUnrHost NativeUnrEveryPlatform
  NativeUnrScope NativeUnrAnswering NativeUnrBufferMachine NativeUnrBufferSource
  NativeUnrBufferHost NativeUnrBufferJoin NativeUnrKernelMembers NativeUnrBufferReply.
From CppL Require NativeCxxLogic NativeKernelReachedTokens NativeUnrOpaque NativeUnrBufferBound.
From CppL Require Import NativeUnrBufferTags.
Import ListNotations.
Local Open Scope nat_scope.
Module H := NativeUnrBufferHost.
Module O := NativeUnrOpaque.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).

Definition point : Type := platform * pdrawing.
Definition advance (E : platform) :=
  ppace E enter open (kernel_buffer E) join (member E).
Definition stepP (y : point) : option (event * point) :=
  match advance (fst y) (snd y) with
  | Some (e,z) => Some (e,(fst y,z))
  | None => None
  end.
Definition exitP (y : point) : option (outcome state rv) :=
  match snd (snd y) with PStopped o => Some o | _ => None end.
Definition initial (i : invocation) (sigma : nat -> nat) : point :=
  (allocator (environment i), (sigma,
    PRunning (Invoke (symbol i) (arguments i) Return) [] (fun _ => false) (bare (store_at i)))).
Definition clock (y : point) := H.time (snd y).
(* Invoke is deaf and does not tick. Use the same reply there as inside
   the member. A bad argument may only be read if growth succeeded. *)
Definition policy (y : point) :=
  let E := fst y in
  match snd (snd y) with
  | PRunning (Invoke j args k) K own h =>
      match join own j args with
      | JMember => member_pol E (next (client h)) (j_room (member E own h j args))
      | _ => reply_at E
      end
  | _ => H.pol E (member E) (snd y)
  end.
Definition inside_call (y : point) := H.inner (fst y) (snd y).
Definition smaller := NativeUnrBufferBound.below kernel_buffer point inside_call.

(* Client code has no grant to perform a library operation on an owned cell.
   A destructor can relinquish a cell still in the ghost. *)
Definition accounts (own : nat -> bool) (G : O.ghost) : Prop :=
  forall a, own a = true -> In a (O.objects G) /\ ~ In (Some a) (map fst (O.grants G)).
Definition call_site (m : pending) : config :=
  Running (Invoke (p_index m) (p_args m) (p_next m)) (p_frames m)
    (view kernel_anatomy (p_held m) (p_store m)).
Definition tracked (i : invocation) (p : pconfig) (d : drawing) : Prop :=
  exists G, led i G d /\ accounts (held p) G /\ tags (held p) (snd d).

(* During a member the concrete trace contains its entire run so far.
   The notes identify the requests that actually ran, including on unwind. *)
Definition started_at (E : platform) (m : pending) :=
  BRunning (j_text (joint_of (member E) m)) [] (p_store m).
Definition recorded (y : point) (es : list event) : Prop :=
  match snd (snd y) with
  | PInside m x => exists before fs ns, es = before ++ fs /\
      bruns (fst y) (kernel_buffer (fst y)) (started_at (fst y) m) fs ns x
  | _ => True
  end.

Lemma record_step : forall y es e z, recorded y es -> stepP y = Some (e,z) -> recorded z (es ++ [e]).
Proof.
  intros [E [sigma p]] es e z Rec St. unfold stepP, advance, ppace in St. cbn [fst snd] in St.
  destruct (pstep _ _ _ _ _ _ _ p) as [[a q]|] eqn:Step; [|discriminate St].
  injection St as <- <-. unfold recorded in *. cbn [fst snd] in *.
  destruct q as [| |m x|]; try exact I.
  destruct p as [c K own h|ex K own h|m0 bx|o]; cbn [pstep] in Step; try discriminate Step.
  - destruct c; cbn [pperform] in Step;
      repeat match type of Step with context [match ?t with _ => _ end] => destruct t eqn:? end;
      try discriminate Step.
    injection Step as _ <- <-. exists (es ++ [a]), [], []. split; [rewrite app_nil_r; reflexivity | constructor].
  - unfold punwind in Step.
    repeat match type of Step with context [match ?t with _ => _ end] => destruct t eqn:? end; discriminate Step.
  - destruct Rec as (before & fs & ns & -> & Run).
    destruct bx as [c K h|ex K h|[h r|h ex| |]]; cbn [pleave] in Step;
      try discriminate Step.
    3: destruct (j_back _ _ _) as [[[v own] h']|]; discriminate Step.
    all: match type of Step with context [bstep ?E ?text ?b] =>
      destruct (bstep E text b) as [[a' b']|] eqn:B; [|discriminate Step];
      injection Step as <- Is;
      assert (Eq : m0 = m /\ b' = x) by
        (destruct b' as [| |[]]; cbn [inside] in Is; try discriminate Is; injection Is as -> ->; split; reflexivity);
      destruct Eq as [<- <-]; exists before, (fs ++ [a']), (ns ++ noted E b);
      split; [symmetry; apply app_assoc | exact (bruns_trans E text _ _ _ _ _ _ _ Run (bruns_one E text _ _ _ B))]
    end.
Qed.

(* Requests of a shown course are in the interval of the step. A refusal
   must have an actual request in that interval in the concrete trace.
   The needs can differ, e.g. Reserve in A and Slots in the text. *)
Definition reflects (y : point) (e : event) (fs : list event) : Prop :=
  fs = [e] \/ forall z, stepP y = Some (e,z) ->
    (forall n q ds, In (RequestAt n q ds) fs -> clock y <= n < clock z) /\
    forall es x, recorded y es -> caused (replying (fst y) (policy y)) fs x ->
      exists n q ds, In (RequestAt n q ds) es /\ clock y <= n < clock z /\
        serve (replying (fst y) (policy y)) n q ds = Some x.

(* Only the simulation carries this postcondition. It is established once
   at entry, for the actual run to a stop, and used on the last step. *)
Definition raw (i : invocation) (y : point) (d : drawing) :=
  let E := allocator (environment i) in
  H.seen_as E enter (kernel_buffer E) join (member E) (snd y) d.
Definition client_at (i : invocation) (y : point) (d : drawing) :=
  raw i y d /\ tracked i (snd (snd y)) d /\
  match snd (snd y) with PInside _ _ => False | _ => True end.
Definition returns (i : invocation) (sigma : nat -> nat) (m : pending) (d : drawing) :=
  let E := allocator (environment i) in
  forall gs ns o, bruns E (kernel_buffer E) (started_at E m) gs ns (BStopped o) ->
  let y := (E,(sigma,PInside m (BStopped o))) in
  forall e z, stepP y = Some (e,z) ->
  exists fs d', fs <> [] /\ course drawing reply event count (stepping i) (policy y) d fs d' /\
    client_at i z d' /\ reflects y e fs.
Definition observes (i : invocation) (y : point) (d : drawing) : Prop :=
  fst y = allocator (environment i) /\ owed i /\ fit (environment i) /\ raw i y d /\
  match snd (snd y) with
  | PInside m _ => returns i (fst (snd y)) m d
  | p => tracked i p d
  end.

Lemma reflected : forall i pi y es e z d fs x, recorded y es -> observes i y d ->
  stepP y = Some (e,z) -> reflects y e fs ->
  (forall n, clock y <= n < clock z -> pi n = policy y n) ->
  caused (replying (environment i) pi) fs x -> caused (replying (environment i) pi) (es ++ [e]) x.
Proof.
  intros i pi y es e z d fs x Rec [Eq _] St [->|R] Same C.
  - pose proof (caused_more _ es [e] [] x C) as More. rewrite app_nil_r in More. exact More.
  - destruct (R z St) as [Range Pay].
    assert (Ag : forall n q ds, clock y <= n < clock z ->
      serve (replying (environment i) pi) n q ds = serve (replying (fst y) (policy y)) n q ds).
    { intros n q ds B. rewrite Eq, (serve_now (environment i) pi n ds q),
        (serve_now (allocator (environment i)) (policy y) n ds q), (Same n B). reflexivity. }
    destruct C as (n & q & ds & I & S). rewrite (Ag n q ds (Range n q ds I)) in S.
    destruct (Pay es x Rec (ex_intro _ n (ex_intro _ q (ex_intro _ ds (conj I S))))) as (m & j & rs & J & B & F).
    exists m, j, rs. split; [apply in_or_app; left; exact J | rewrite (Ag m j rs B); exact F].
Qed.

Lemma first : forall i sigma, owed i -> fit (environment i) -> observes i (initial i sigma) (begun i sigma).
Proof.
  intros i sigma Owed Fits. split; [reflexivity|]. split; [exact Owed|]. split; [exact Fits|]. split.
  - apply bare_sees. intros a c I.
    assert (Bel : NativeCxxLogic.below (next (store_at i)) (memory (store_at i))).
    { destruct i as [c0 im|x|c0 im|x].
      - exact (proj1 (caller_supplied c0 im (proj1 Owed))).
      - exact (proj1 Owed).
      - exact (proj1 (open_caller_supplied c0 im (proj1 Owed))).
      - exact (proj1 Owed). }
    destruct (NativeKernelReachedTokens.root_lookup a _ (in_map fst _ (a,c) I)) as [cl L]. exact (Bel a cl L).
  - exists (O.Ghost (next (store_at i)) [] [(None,O.Shared)]). split; [constructor|].
    split; [intros a Fa; discriminate Fa|]. intros a cl _ Fa. discriminate Fa.
Qed.
Lemma on_time : forall i y d, observes i y d -> count d = clock y.
Proof. intros i y d (_ & _ & _ & Sn & _). exact (timed _ _ _ _ _ _ _ Sn). Qed.
Lemma final : forall y o, exitP y = Some o -> stepP y = None.
Proof.
  intros [E [sigma p]] o Ex. unfold exitP in Ex. cbn [snd] in Ex. destruct p; try discriminate Ex. reflexivity.
Qed.
Lemma stopped : forall y, stepP y = None -> exists o, exitP y = Some o.
Proof.
  intros [E [sigma p]] St. unfold stepP, advance, ppace in St. cbn [fst snd] in St.
  destruct (pstep _ _ _ _ _ _ _ p) as [[a q]|] eqn:S; [discriminate St|].
  destruct (pstep_stops _ _ _ _ _ _ _ _ S) as [o ->]. exists o. reflexivity.
Qed.
Lemma exits : forall i y d o, observes i y d -> exitP y = Some o -> snd d = Stopped o.
Proof.
  intros i [E [sigma p]] d o (_ & _ & _ & Sn & _) Ex. unfold exitP in Ex. cbn [snd] in Ex.
  apply (stopped_seen _ _ _ _ _ _ _ o Sn). cbn [snd]. destruct p; try discriminate Ex. injection Ex as ->. reflexivity.
Qed.
Lemma safe : forall i y e z d, stepP y = Some (e,z) -> observes i z d -> ~ lost d -> defined e.
Proof.
  intros i [E [sigma p]] e z d St Sn Ok. destruct e; try exact I.
  unfold stepP, advance, ppace in St. cbn [fst snd] in St.
  destruct (pstep _ _ _ _ _ _ _ p) as [[e q]|] eqn:S; [|discriminate St]. injection St as -> <-.
  apply Ok. left. eapply exits; [exact Sn|]. rewrite (pfault_stops _ _ _ _ _ _ _ _ _ _ S). reflexivity.
Qed.

Definition host : semantics := answering_host point stepP exitP initial observes clock policy smaller reflects fit.
Definition follows (i : invocation) (y : point) (d : drawing) (e : event) (z : point) :=
  doomed drawing reply event count (stepping i) (amiss strays) point policy y d \/
  silent drawing point (observes i) smaller y z d \/
  NativeUnrAdaptive.shown drawing reply event count (stepping i) point event (observes i) reflects (policy y) y e z d.
Definition simulates := forall i y d e z, observes i y d -> stepP y = Some (e,z) -> follows i y d e z.
Definition stays := forall i sigma pi d, ready i ->
  reaches drawing reply event count (stepping i) pi (begun i sigma) d -> ~ strays d.

Local Ltac compose_with theorem sim keep :=
  exact (theorem point stepP exitP initial observes clock policy smaller reflects strays fit recorded
    (NativeUnrBufferBound.below_ends kernel_buffer point inside_call) on_time
    (fun i _ _ _ _ y d e z _ _ => sim i y d e z) first keep final
    (fun _ _ _ _ y _ _ _ _ _ => stopped y) exits safe (fun _ _ => I) record_step
    (fun i pi y es e z d fs _ x Rec Sn St R _ => reflected i pi y es e z d fs x Rec Sn St R)
    plain_fit plain_fit).

Theorem from_steps : simulates -> stays -> m7 host.
Proof. intros Sim Keep. compose_with answering_refined Sim Keep. Qed.

(* In particular no invocation is lost by labelling, even on a Context
   built by earlier, unlabelled runs of this same machine. *)
Theorem starts_from_steps : simulates -> stays ->
  forall i sigma, owed i -> fit (environment i) ->
  made_plainly point stepP exitP initial fit (context_given i) ->
  exists pi, start host source_octets (symbol i) (Calling point i sigma pi).
Proof. intros Sim Keep. compose_with every_start_labelled Sim Keep. Qed.

Theorem calls_from_steps : simulates -> stays ->
  forall i sigma, owed i -> fit (environment i) ->
  made_plainly point stepP exitP initial fit (context_given i) ->
  exists pi, represented (NativeUnrEveryPlatform.answered i pi) /\
    completes host (NativeUnrEveryPlatform.answered i pi) (Calling point i sigma pi).
Proof. intros Sim Keep. compose_with every_call_refined Sim Keep. Qed.
