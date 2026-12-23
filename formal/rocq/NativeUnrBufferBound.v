(* How far a member function of FrameBuffer is from its end.

   Place under the M7 theorem. The host that runs frame_buffer.hpp from its
   text shows a whole member call as one library operation of source_host
   (tools/formal/UNR.md, "The host of a container's text"). Every step of
   the member function but its last is a step client code does not see, and
   NativeUnrAdaptive.adaptive asks for a well-founded order in which each
   such step goes down. This module gives that order for the configurations
   of NativeUnrBufferMachine.

   `ends_in x n`: the run from x stops after exactly n steps. The machine has
   a step function, so there is at most one such n (`ends_in_unique`), a step
   takes one off it (`ends_after`), and `nearer y x`, one step less to go,
   is well-founded on all configurations (`nearer_ends`).

   Nothing is assumed to end. A configuration whose run does not stop has no
   n, and nothing is nearer than it. That the run of a member function has
   one is what its contract proves: `ends` turns a contract of
   NativeUnrBufferLogic.bwp, which speaks of a program before any
   continuation, into the complete run of a call that returns to no frame.
   It stops with the result and the store of the contract, or with its
   exception, and `bounded` reads the number of its steps off it.

   `below` carries the order to the configurations of a host that runs
   member calls among the steps of client code: it is `nearer` between two
   of them inside a member call, and well-founded on all of them
   (`below_ends`). That is the `below` NativeUnrAdaptive.adaptive asks of
   the host. *)
From Stdlib Require Import List ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeUnrTarget NativeUnrBufferMachine NativeUnrBufferLibrary NativeUnrBufferLogic.
Import ListNotations.
Local Open Scope list_scope.

(* Where a call that returns to no frame stops. *)
Definition finish (h : hstore) (r : ending hrv) : bconfig :=
  BStopped match r with Normal a => Returned h a | Thrown e => Raised h e end.

Section Bound.
Variable E : platform.
Variable enter : rty -> positive -> list hrv -> bcommand.
Local Abbreviation step := (bstep E enter).
Local Abbreviation runs := (bruns E enter).

Definition ends_in (x : bconfig) (n : nat) : Prop :=
  exists es ns z, runs x es ns z /\ step z = None /\ List.length es = n.

Lemma ends_in_unique : forall x n m, ends_in x n -> ends_in x m -> n = m.
Proof.
  intros x n m (es & ns & z & R & N & <-) (fs & ms & w & S & M & <-).
  destruct (bruns_split E enter _ _ _ _ R N _ _ _ S) as (rest & more & -> & _ & T).
  inversion T; subst; [rewrite app_nil_r; reflexivity | congruence].
Qed.
(* Only a configuration that has stopped has no step to go. *)
Lemma ends_now : forall x, ends_in x 0 <-> exists o, x = BStopped o.
Proof.
  intros x. split.
  - intros (es & ns & z & R & N & Len). destruct es; [|discriminate Len]. inversion R; subst.
    destruct (bprogress E enter z) as [Stop|(e & y & S)]; [exact Stop | congruence].
  - intros (o & ->). exists [], [], (BStopped o). split; [constructor|]. split; reflexivity.
Qed.
Lemma ends_before : forall x e y n, step x = Some (e, y) -> ends_in y n -> ends_in x (S n).
Proof.
  intros x e y n S (es & ns & z & R & N & <-). exists (e :: es), (noted E x ++ ns), z.
  split; [eapply BNext; eassumption|]. split; [exact N | reflexivity].
Qed.
Lemma ends_after : forall x e y n, step x = Some (e, y) -> ends_in x n -> exists k, n = S k /\ ends_in y k.
Proof.
  intros x e y n S (es & ns & z & R & N & <-). inversion R as [w|w a v rs qs w' S' R']; subst; [congruence|].
  rewrite S in S'. injection S' as <- <-. exists (List.length rs). split; [reflexivity|]. exists rs, qs, z. auto.
Qed.

(* y has one step less to go than x. *)
Definition nearer (y x : bconfig) : Prop := exists n, ends_in x (S n) /\ ends_in y n.

Theorem nearer_ends : well_founded nearer.
Proof.
  assert (H : forall n y, ends_in y n -> Acc nearer y).
  { induction n as [|n IH]; intros y L; constructor; intros z (k & Ly & Lz).
    - discriminate (ends_in_unique _ _ _ L Ly).
    - injection (ends_in_unique _ _ _ L Ly) as <-. exact (IH z Lz). }
  intros x. constructor. intros y (n & _ & Ly). exact (H n y Ly).
Qed.
(* A step of a run that stops goes down. *)
Theorem nearer_step : forall x e y n, step x = Some (e, y) -> ends_in x n -> nearer y x.
Proof. intros x e y n S L. destruct (ends_after _ _ _ _ S L) as (k & -> & Ly). exists k. split; assumption. Qed.

(* A contract as the complete run of a call that returns to no frame. *)
Theorem ends : forall (m : bprog hrv) h (Q : list note -> hstore -> ending hrv -> Prop), bwp E enter m h Q ->
  exists es ns h' r, runs (BRunning (m BReturn) [] h) es ns (finish h' r) /\ Forall defined es /\ Q ns h' r.
Proof.
  intros m h Q H. destruct (H BReturn []) as (es & ns & y & R & D & h' & r & -> & HQ).
  exists (es ++ [match r with Normal _ => Action Control | Thrown _ => Action Unwind end]), ns, h', r.
  split; [|split; [|exact HQ]].
  - rewrite <- (app_nil_r ns). eapply bruns_trans; [exact R|].
    destruct r as [a|e]; cbn [lands finish].
    + exact (bruns_one E enter (BRunning (BReturn a) [] h') _ _ eq_refl).
    + exact (bruns_one E enter (BUnwound e [] h') _ _ eq_refl).
  - apply Forall_app. split; [exact D|]. constructor; [destruct r; exact I | constructor].
Qed.
Theorem bounded : forall (m : bprog hrv) h (Q : list note -> hstore -> ending hrv -> Prop), bwp E enter m h Q ->
  exists n, ends_in (BRunning (m BReturn) [] h) n.
Proof.
  intros m h Q H. destruct (ends m h Q H) as (es & ns & h' & r & R & _ & _).
  exists (List.length es), es, ns, (finish h' r). split; [exact R|]. split; reflexivity.
Qed.
(* A run that stops still stops after any part of it, with that many steps
   less to go. *)
Lemma ends_along : forall x es ns y n, runs x es ns y -> ends_in x n ->
  exists k, n = List.length es + k /\ ends_in y k.
Proof.
  intros x es ns y n R. revert n. induction R as [x|x e y es ns z S _ IH]; intros n L; [exists n; split; [reflexivity | exact L]|].
  destruct (ends_after _ _ _ _ S L) as (k & -> & Ly). destruct (IH _ Ly) as (j & -> & Lz).
  exists j. split; [reflexivity | exact Lz].
Qed.

End Bound.

(* ------------------------------------------------------------------------ *)
(* The order of a host.

   A host that runs member calls among the steps of client code has
   configurations Y of its own. `inner y` is the member call y is inside,
   as a configuration of this machine with the platform its text runs on;
   None while client code runs. `below` is `nearer` between two
   configurations inside a call on the same platform. It is well-founded on
   all of Y, whatever `inner` is, and a step inside a call that stops goes
   down (`below_step`). A configuration outside a call has nothing below
   it, and neither has one inside a call that does not stop. *)
Section Below.
Variable enter : platform -> rty -> positive -> list hrv -> bcommand.
Variable Y : Type.
Variable inner : Y -> option (platform * bconfig).

Definition below (y' y : Y) : Prop :=
  exists E x x', inner y = Some (E, x) /\ inner y' = Some (E, x') /\ nearer E (enter E) x' x.

Theorem below_ends : well_founded below.
Proof.
  assert (H : forall E x, Acc (nearer E (enter E)) x -> forall y, inner y = Some (E, x) -> Acc below y).
  { intros E x A. induction A as [x _ IH]. intros y Iy. constructor. intros y' (E' & x0 & x' & Iy0 & Iy' & N).
    rewrite Iy in Iy0. injection Iy0 as <- <-. exact (IH x' N y' Iy'). }
  intros y. constructor. intros y' (E & x & x' & _ & Iy' & _).
  exact (H E x' (nearer_ends E (enter E) x') y' Iy').
Qed.
(* A step inside a call that stops goes down, and the call still stops. *)
Theorem below_step : forall y y' E x e x' n, inner y = Some (E, x) -> inner y' = Some (E, x') ->
  bstep E (enter E) x = Some (e, x') -> ends_in E (enter E) x n ->
  below y' y /\ exists k, n = S k /\ ends_in E (enter E) x' k.
Proof.
  intros y y' E x e x' n Iy Iy' S L. destruct (ends_after E (enter E) _ _ _ _ S L) as (k & -> & Lx').
  split; [|exists k; split; [reflexivity | exact Lx']].
  exists E, x, x'. split; [exact Iy|]. split; [exact Iy'|]. exists k. split; assumption.
Qed.
(* Nothing is below a configuration outside a call. *)
Lemma below_outside : forall y y', inner y = None -> ~ below y' y.
Proof. intros y y' N (E & x & x' & Iy & _). rewrite N in Iy. discriminate Iy. Qed.

End Below.
