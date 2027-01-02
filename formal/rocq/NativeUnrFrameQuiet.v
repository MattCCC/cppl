(* In a client interval that cannot allocate, each member entered
   brings the rest of its concrete run, including its release steps. *)
From Stdlib Require Import List.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrHost
  NativeUnrBufferMachine NativeUnrBufferHost NativeUnrBufferSource NativeUnrBufferJoin
  NativeUnrKernelMembers NativeUnrBufferEndpoint.
Import ListNotations.
Module B := NativeUnrBufferEndpoint.
Module H := NativeUnrBufferHost.
Local Abbreviation one E := (H.pstep E (NativeUnrHost.entered captured)
  (NativeUnrHost.opened captured) (kernel_buffer E) join (member E)).
Local Abbreviation asks := NativeUnrBufferMachine.question.

Definition quiet E x :=
  exists es ns o, bruns E (kernel_buffer E) x es ns (BStopped o) /\ flat_map asks es = [].

Definition remaining E p :=
  match p with PInside _ x => quiet E x | _ => True end.

Definition permitted E p :=
  match p with
  | PRunning (Acquire _ _) _ _ _ => False
  | PRunning (Invoke j args k) K own h =>
      join own j args = JMember -> quiet E (B.started_at E (Pending j args k K own h))
  | _ => remaining E p
  end.

Local Lemma advance : forall E m x e y,
  quiet E x -> bstep E (kernel_buffer E) x = Some (e,y) ->
  asks e = [] /\ remaining E (H.inside m y).
Proof.
  intros E m x e y (es & ns & o & Run & NoneAsked) Step.
  inversion Run as [|? f v fs ms ? Move Rest]; subst; [discriminate Step|].
  rewrite Step in Move. injection Move as <- <-.
  cbn [flat_map] in NoneAsked. apply app_eq_nil in NoneAsked as [Free Later]. split; [exact Free|].
  assert (Safe : quiet E y) by (exists fs,ms,o; auto).
  destruct y as [| |[]]; first [exact Safe|exact I].
Qed.

Local Ltac close_step Ready Step :=
  repeat match type of Step with context [match ?r with _ => _ end] => destruct r eqn:? end;
  unfold pwrong in Step; injection Step as <- <-;
  (split; [reflexivity|try exact I; apply Ready; first [assumption|reflexivity]]).

Local Lemma step : forall E pick p e q, permitted E p ->
  one E pick p = Some (e,q) -> asks e = [] /\ remaining E q.
Proof.
  intros E pick [c K own h|ex K own h|m x|o] e q Ready Step;
    cbn [pstep] in Step; [| | |discriminate].
  - destruct c; cbn [permitted] in Ready; try contradiction;
      cbn [pperform] in Step; close_step Ready Step.
  - unfold punwind in Step. close_step Ready Step.
  - destruct x as [b K h|ex K h|[h r|h ex| |]]; cbn [pleave] in Step.
    1,2: destruct (bstep _ _ _) as [[op y]|] eqn:Move; [|discriminate Step];
      injection Step as <- <-; exact (advance E m _ _ _ Ready Move).
    all: close_step Ready Step.
Qed.

Lemma progress : forall p e q, permitted (fst p) (snd (snd p)) ->
  B.stepP p = Some (e,q) -> asks e = [] /\ remaining (fst q) (snd (snd q)).
Proof.
  intros [E [tau p]] e q Ready Step.
  unfold B.stepP,B.advance,H.ppace in Step. cbn [fst snd] in Step.
  destruct (one E (tau 0) p) as [[op v]|] eqn:One; [|discriminate Step].
  injection Step as <- <-. exact (step _ _ _ _ _ Ready One).
Qed.
