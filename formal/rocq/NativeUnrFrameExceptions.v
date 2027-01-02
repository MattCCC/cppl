(* Storage exceptions cross the caller's handlers unchanged. A second
   storage failure cannot occur during a destructor on that path, even
   under an alternative allocator reply at the next question. *)
From Stdlib Require Import List Arith ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrPlatforms NativeUnrScope NativeUnrAnswering NativeUnrBufferJoin NativeUnrBufferDefinitions
  NativeUnrBufferReview NativeUnrBufferStack NativeUnrBufferClosures NativeUnrBufferHandlers.
From CppL Require NativeUnrCheckUnwind.
Import ListNotations.
Local Open Scope list_scope.
Local Abbreviation clear_path := (Forall NativeUnrCheckUnwind.can_unwind).
Local Abbreviation source i := (course drawing reply event count (stepping i)).

Lemma stack : forall i G tau ex K t, owed i ->
  led i G (tau,Unwound ex K t) -> Forall handler_or_cleanup K.
Proof.
  intros * Ow Run.
  destruct (@frames_from with_exits with_closures i Ow (include_all _ _) (@entry_reviewed with_exits)
    G _ Run) as [g [Stack _]].
  clear - Stack. induction K as [|f K IH]; [constructor|].
  constructor; [exact (saved_exit _ _ (proj1 Stack))|exact (IH (proj2 Stack))].
Qed.

Fixpoint saved K :=
  match K with
  | [] => True
  | Unwinding e :: tail => (storage_failure e = true -> clear_path tail) /\ saved tail
  | _ :: tail => saved tail
  end.
Definition safe x :=
  match x with
  | Running _ K _ => saved K
  | Unwound e K _ => saved (Unwinding e :: K)
  | Stopped Undefined | Stopped Terminated => False
  | Stopped _ => True
  end.
Definition pending ex x :=
  match x with
  | Running _ K _ => In (Unwinding ex) K
  | Unwound e K _ => e = ex \/ In (Unwinding ex) K
  | Stopped (Raised _ e) => e = ex
  | Stopped _ => False
  end.
Definition bypass x :=
  match x with
  | Unwound ex (Handler h :: _) _ => storage_failure ex = true -> h ex = None
  | _ => True
  end.

Local Lemma before : forall E enter open pick x ev y,
  NativeUnrMachine.step E enter open pick x = Some (ev,y) -> bypass x -> safe y -> safe x.
Proof.
  intros E enter open pick [c K s|ex K s|o] ev y One Pass After; [| |discriminate].
  - destruct c; cbn [NativeUnrMachine.step NativeUnrMachine.perform] in One.
    all: repeat match type of One with context [match ?r with _ => _ end] => destruct r end;
      unfold NativeUnrMachine.wrong in One; injection One as <- <-;
      first [exact After|exact (proj2 After)|contradiction|exact I|idtac].
    match goal with |- safe (Running (Enter ?f _) _ _) => destruct f end;
      first [exact After|exact (proj2 After)].
  - cbn [NativeUnrMachine.step] in One. unfold NativeUnrMachine.unwind in One.
    destruct K as [|[a|h| |last|u| |] K]; [split; [intros; constructor|exact I]|..].
    all: repeat match type of One with context [match ?r with _ => _ end] => destruct r eqn:? end;
      unfold NativeUnrMachine.wrong in One; injection One as <- <-; try contradiction.
    all: split; [intro Fail; constructor; [exact I|]|];
      first [exact After|exact (proj2 After)|apply (proj1 After); assumption
        |specialize (Pass Fail); congruence].
Qed.

Local Lemma guard : forall i G d, owed i -> led i G d -> bypass (snd d).
Proof.
  intros i G [rho [|ex K t|]] Ow Run; try exact I.
  destruct K as [|f K]; [exact I|].
  pose proof (Forall_inv (stack _ _ _ _ _ _ Ow Run)) as Exit.
  destruct f; try exact I. exact (Exit ex).
Qed.

Local Lemma advance : forall E enter open pick x ev y ex,
  NativeUnrMachine.step E enter open pick x = Some (ev,y) -> bypass x -> safe y ->
  storage_failure ex = true -> pending ex x -> pending ex y.
Proof.
  intros E enter open pick [c K s|u K s|o] ev y ex One Pass After Fail Due; [| |discriminate].
  - destruct c; cbn [NativeUnrMachine.step NativeUnrMachine.perform] in One.
    all: repeat match type of One with context [match ?r with _ => _ end] => destruct r end;
      unfold NativeUnrMachine.wrong in One; injection One as <- <-; try contradiction;
      cbn [pending In] in Due |- *;
      first [exact Due | right; exact Due | solve [destruct Due as [Eq|Kept];
        [injection Eq as ->; now left|first [exact Kept|now right]]]
        | destruct Due as [Eq|Kept]; [discriminate|exact Kept]].
  - cbn [NativeUnrMachine.step] in One. unfold NativeUnrMachine.unwind in One.
    destruct K as [|[a|h| |last|w| |] K];
      repeat match type of One with context [match ?r with _ => _ end] => destruct r eqn:? end;
      unfold NativeUnrMachine.wrong in One; injection One as <- <-; try contradiction;
      cbn [pending In bypass] in Pass,Due |- *.
    all: first [solve [intuition congruence] | destruct Due as [Eq|[Eq|Kept]];
      [subst u; specialize (Pass Fail); congruence|discriminate|exact Kept]].
Qed.

Lemma reachable : forall i G d, owed i -> ready i -> led i G d -> safe (snd d).
Proof.
  intros i G d Ow Ready Led.
  destruct (led_reaches _ _ _ Ready Led) as (sigma & pi & Prior).
  destruct (call_paces i sigma Ready pi) as [Ends Good].
  assert (Later : Acc (after drawing reply event count (stepping i) pi) d).
  { clear Led. induction Prior as [|v ev w Reach IH One]; [exact Ends|].
    apply (Acc_inv IH). now exists ev. }
  revert G Prior Led.
  induction Later as [[rho x] Later IH]. intros G Prior Led.
  destruct (on drawing reply event count (stepping i) pi (rho,x)) as [[e d]|] eqn:Step.
  - pose proof (IH d (ex_intro _ e Step) _
      (Further _ _ _ _ _ _ _ _ _ _ Prior Step) (LedNext _ _ _ _ _ _ Led Step)) as End.
    pose proof (guard _ _ _ Ow Led) as No.
    unfold on,stepping,pace in Step. cbn [fst snd] in Step.
    match type of Step with context [NativeUnrMachine.step ?E ?f ?g ?k ?x] =>
      destruct (NativeUnrMachine.step E f g k x) as [[tag q]|] eqn:Act end; [|discriminate].
    injection Step as <- <-. exact (before _ _ _ _ _ _ _ Act No End).
  - specialize (Good _ Prior).
    unfold on,stepping,pace in Step. cbn [fst snd] in Step.
    destruct x as [c K s|ex K s|[| | |]]; try exact I;
      cbn [NativeUnrMachine.step] in Step.
    + destruct (NativeUnrMachine.perform _ _ _ _ c K s); discriminate.
    + destruct (NativeUnrMachine.unwind ex K s); discriminate.
    + apply Good. now left.
    + apply Good. now right.
Qed.

Lemma carried : forall i pi d fs z,
  source i pi d fs z -> forall G ex, owed i -> ready i -> led i G d ->
    storage_failure ex = true -> pending ex (snd d) -> pending ex (snd z).
Proof.
  intros i pi d fs z Run. induction Run as [|[rho x] e y es z One Tail IH];
    intros G ex Ow Ready Led Fail Due; [exact Due|].
  pose proof (LedNext _ _ _ _ _ _ Led One) as Next.
  apply (IH _ _ Ow Ready Next Fail).
  pose proof (reachable _ _ _ Ow Ready Next) as End.
  pose proof (guard _ _ _ Ow Led) as No.
  unfold on,stepping,pace in One. cbn [fst snd] in One.
  match type of One with context [NativeUnrMachine.step ?E ?f ?g ?k ?x] =>
    destruct (NativeUnrMachine.step E f g k x) as [[tag q]|] eqn:Act end; [|discriminate].
  injection One as <- <-. exact (advance _ _ _ _ _ _ _ _ Act No End Fail Due).
Qed.

Lemma single : forall i G sigma ex K t, owed i -> ready i -> led i G (sigma,Unwound ex K t) ->
  storage_failure ex = true -> clear_path K.
Proof. intros * Ow Ready Led Fail. exact (proj1 (reachable _ _ _ Ow Ready Led) Fail). Qed.

(* This argument does not assume that the platform will grant any
   request. A failing alternative would unwind through Unwinding. *)
Lemma available : forall i G sigma ds k K t ex, owed i -> ready i ->
  led i G (sigma,Running (Acquire ds k) K t) -> In (Unwinding ex) K ->
  forall pi, serve (replying (environment i) pi) (next t) 0 ds = None.
Proof.
  intros * Ow Ready Led During pi. rewrite serve_now.
  set (a := pi (next t)).
  destruct (serve (replying (environment i) (fun _ => a)) (next t) 0 ds) as [e|] eqn:Denied;
    [|reflexivity].
  assert (Go : stepping i a (sigma,Running (Acquire ds k) K t) =
      Some (RequestAt (next t) 0 ds,(sigma,Unwound e K (tick t)))).
  { unfold stepping,pace. cbn [fst snd NativeUnrMachine.step NativeUnrMachine.perform].
    rewrite Denied. reflexivity. }
  pose proof (single _ _ _ _ _ _ Ow Ready (LedNext _ _ _ _ _ _ Led Go)
    (serve_kind _ _ _ _ _ Denied)) as Pass.
  exact (False_rect _ (proj1 (Forall_forall _ _) Pass _ During)).
Qed.

Definition enough E n ds :=
  forall pi, Forall (fun d => demand_of (replying E pi) n d = Enough) ds.

Lemma no_demand : forall i G sigma ds k K t ex, owed i -> ready i ->
  led i G (sigma,Running (Acquire ds k) K t) -> In (Unwinding ex) K ->
  enough (environment i) (next t) ds.
Proof.
  intros * Ow Ready Led During pi.
  pose (deny := fun n => let a := pi n in
    Reply (r_spare a) (r_grown a) (r_buffer a) (fun _ _ => true) (r_turn a) (r_natural a)).
  pose proof (available _ _ _ _ _ _ _ _ Ow Ready Led During deny) as Grant.
  clear - Grant. induction ds as [|d ds IH]; [constructor|].
  cbn [serve] in Grant.
  change (demand_of (replying (environment i) deny) (next t) d) with
    (demand_of (replying (environment i) pi) (next t) d) in Grant.
  destruct (demand_of (replying (environment i) pi) (next t) d) as [a l| |r] eqn:How;
    [discriminate|constructor; [exact How|exact (IH Grant)]|].
  destruct (difference_max <? bytes r)%Z; discriminate.
Qed.
