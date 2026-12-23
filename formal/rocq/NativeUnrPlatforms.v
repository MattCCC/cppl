(* The machine of NativeUnrMachine as the machine A of NativeUnrAdaptive.

   A platform is its ABI and library limits, which no run changes, and what it
   says at each count of the clock: the spare capacity an operation finds, the
   capacity it asks for, whether the container is the kernel's buffer, what
   the allocator refuses and which operand of a group comes first. `reply` is
   what is said at one count, `replying E pi` the platform with the ABI of E
   that says `pi n` at count n, and every platform is one (`replying_same`).

   A step of the machine reads the platform at the count of the store it is
   in and nowhere else (`step_now`). Only a request for storage and a question
   about an order read it, and both move the count on; every other step is the
   same on every platform, and unless it ends the run badly it leaves the
   count where it was or moves it on (`pace_local`). That is the premise
   `local` of NativeUnrAdaptive.adaptive.

   The picks, the orders the platform is not asked for, come from a sequence
   of which a step that arranges takes the first. So two machines that arrange
   at the same commands use the same picks however many other steps each
   takes. Where every run of the machine ends (`leads`), the machine with a
   sequence of picks ends on that platform and reaches no bad configuration
   (`paces_end`, `paces_safe`): the premises `ends` and `safe`.

   Under M7 (NativeUnrScope.m7): a host that runs a container of the kernel
   from its text answers these questions itself. This module is the half of
   that proof that is about the host proven so far; nothing here is about a
   container or about the kernel's text. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import NativeUnrTarget NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeUnrMachine NativeUnrAdaptive.
Import ListNotations.
Local Open Scope nat_scope.

(* What a platform says at one count of the clock. *)
Record reply : Type := Reply {
  r_spare : Z;
  r_grown : Z -> Z;
  r_buffer : bool;
  r_refuses : nat -> request -> bool;
  r_turn : nat;
  r_natural : (0 <= r_spare)%Z
}.
Definition reply_at (E : platform) (n : nat) : reply :=
  Reply (spare E n) (grown E n) (buffer E n) (refuses E n) (turn E n) (spare_natural E n).
Definition replying (E : platform) (pi : nat -> reply) : platform :=
  {| object_size := object_size E; object_alignment := object_alignment E; row_size := row_size E;
     row_alignment := row_alignment E; shared_size := shared_size E; shared_alignment := shared_alignment E;
     max_size := max_size E; text_limit := text_limit E; inline_text := inline_text E;
     spare := fun n => r_spare (pi n); grown := fun n => r_grown (pi n); buffer := fun n => r_buffer (pi n);
     refuses := fun n => r_refuses (pi n); turn := fun n => r_turn (pi n);
     object_positive := object_positive E; object_aligned := object_aligned E; object_multiple := object_multiple E;
     row_positive := row_positive E; row_aligned := row_aligned E; row_holds := row_holds E;
     shared_positive := shared_positive E; shared_aligned := shared_aligned E; object_bounded := object_bounded E;
     max_size_bytes := max_size_bytes E; max_size_distance := max_size_distance E;
     max_size_largest := max_size_largest E; text_limit_bytes := text_limit_bytes E;
     inline_text_fits := inline_text_fits E; spare_natural := fun n => r_natural (pi n) |}.

(* Every platform says what it says. *)
Lemma replying_same : forall E, replying E (reply_at E) = E.
Proof. intros []. reflexivity. Qed.

(* A request is answered by what is said at the count of its operation. *)
Lemma serve_now : forall E pi n ds i, serve (replying E pi) n i ds = serve (replying E (fun _ => pi n)) n i ds.
Proof.
  intros E pi n ds. induction ds as [|d ds IH]; intros i; [reflexivity|]. cbn [serve].
  change (demand_of (replying E pi) n d) with (demand_of (replying E (fun _ => pi n)) n d).
  destruct (demand_of (replying E (fun _ => pi n)) n d) as [a l| |r]; [reflexivity | apply IH |].
  destruct (difference_max <? bytes r)%Z; [reflexivity|].
  change (refuses (replying E pi) n i r) with (refuses (replying E (fun _ => pi n)) n i r).
  destruct (refuses (replying E (fun _ => pi n)) n i r); [reflexivity | apply IH].
Qed.

Lemma release_next : forall a s t, release a s = Some t -> next t = next s.
Proof.
  intros a s t H. unfold release in H. destruct (memory s) as [|[b c] m]; [discriminate H|].
  destruct (Nat.eqb a b); [|discriminate H]. injection H as <-. reflexivity.
Qed.

Section Machine.
Variable E : platform.
Variable enter : positive -> list rv -> command.
Variable open : lambda -> list rv -> command.

(* The count of the store a configuration is in. A run that ended without a
   store ended badly. *)
Definition clock_of (x : config) : nat :=
  match x with
  | Running _ _ s | Unwound _ _ s | Stopped (Returned s _) | Stopped (Raised s _) => next s
  | Stopped _ => 0
  end.
Definition spoiled (x : config) : Prop := x = Stopped Undefined \/ x = Stopped Terminated.
(* The two steps that read the platform. *)
Definition consults (x : config) : bool :=
  match x with Running (Acquire _ _) _ _ | Running (Choose _) _ _ => true | _ => false end.

Lemma step_now : forall pi pick x,
  step (replying E pi) enter open pick x = step (replying E (fun _ => pi (clock_of x))) enter open pick x.
Proof.
  intros pi pick [c K s|e K s|o]; [|reflexivity|reflexivity]. cbn [step clock_of]. f_equal.
  destruct c; try reflexivity. cbn [perform]. rewrite (serve_now E pi (next s)). reflexivity.
Qed.
Lemma step_deaf : forall F G pick x, consults x = false -> step F enter open pick x = step G enter open pick x.
Proof. intros F G pick [c K s|e K s|o] H; [|reflexivity|reflexivity]. destruct c; try discriminate H; reflexivity. Qed.

(* A step moves the count on, or reads no platform and then, unless the run
   ends badly there, leaves the count where it was. *)
Lemma step_clock : forall F pick x e y, step F enter open pick x = Some (e, y) ->
  clock_of x < clock_of y \/ (consults x = false /\ (spoiled y \/ clock_of y = clock_of x)).
Proof.
  intros F pick [c K s|ex K s|o] e y H; cbn [step] in H; [| |discriminate H]; injection H as H.
  - destruct c; cbn [perform] in H;
      repeat match type of H with context [match ?t with _ => _ end] => destruct t eqn:? end;
      unfold wrong in H; injection H as <- <-; cbn [clock_of consults tick born next];
      first [ left; lia
            | right; split; [reflexivity|];
              first [ left; left; reflexivity | left; right; reflexivity | right; reflexivity
                    | right; eapply release_next; eassumption ] ].
  - unfold unwind in H;
      repeat match type of H with context [match ?t with _ => _ end] => destruct t eqn:? end;
      unfold wrong in H; injection H as <- <-; cbn [clock_of consults next];
      (right; split; [reflexivity|];
       first [ left; left; reflexivity | left; right; reflexivity | right; reflexivity
             | right; eapply release_next; eassumption ]).
Qed.

(* The machine with the picks it has left. A step that arranges takes the
   first of them; no other step takes one. *)
Definition arranges (x : config) : bool := match x with Running (Arrange _) _ _ => true | _ => false end.
Definition rest_of (x : config) (sigma : nat -> nat) : nat -> nat := if arranges x then fun n => sigma (S n) else sigma.
Definition drawing : Type := (nat -> nat) * config.
Definition count (d : drawing) : nat := clock_of (snd d).
Definition pace (a : reply) (d : drawing) : option (event * drawing) :=
  match step (replying E (fun _ => a)) enter open (fst d 0) (snd d) with
  | Some (e, y) => Some (e, (rest_of (snd d) (fst d), y))
  | None => None
  end.
Definition lost (d : drawing) : Prop := spoiled (snd d).

(* On a platform the machine takes the step of that platform. *)
Lemma pace_on : forall pi d,
  on drawing reply event count pace pi d =
  match step (replying E pi) enter open (fst d 0) (snd d) with
  | Some (e, y) => Some (e, (rest_of (snd d) (fst d), y))
  | None => None
  end.
Proof. intros pi [sigma x]. unfold on, pace, count. cbn [fst snd]. rewrite (step_now pi (sigma 0) x). reflexivity. Qed.

Theorem pace_local : forall a d e d', pace a d = Some (e, d') ->
  count d < count d' \/ ((forall b, pace b d = Some (e, d')) /\ (lost d' \/ count d' = count d)).
Proof.
  intros a [sigma x] e [tau y] H. unfold pace in H. cbn [fst snd] in H.
  destruct (step (replying E (fun _ => a)) enter open (sigma 0) x) as [[e0 y0]|] eqn:S; [|discriminate H].
  injection H as <- <- <-. unfold count, lost. cbn [snd].
  destruct (step_clock _ _ _ _ _ S) as [Up|[Deaf Same]]; [left; exact Up|]. right. split; [|exact Same].
  intros b. unfold pace. cbn [fst snd].
  rewrite (step_deaf (replying E (fun _ => b)) (replying E (fun _ => a)) (sigma 0) x Deaf), S. reflexivity.
Qed.

(* What the machine with its picks does is a run of the machine. *)
Lemma course_runs : forall pi d es d', course drawing reply event count pace pi d es d' ->
  runs (replying E pi) enter open (snd d) es (snd d').
Proof.
  intros pi d es d' C. induction C as [d|d e d1 es d' St _ IH]; [constructor|]. rewrite pace_on in St.
  destruct (step (replying E pi) enter open (fst d 0) (snd d)) as [[e0 y0]|] eqn:S; [|discriminate St].
  injection St as <- <-. exact (Next _ _ _ _ _ _ _ _ _ S IH).
Qed.
Lemma reaches_runs : forall pi d0 d, reaches drawing reply event count pace pi d0 d ->
  exists es, runs (replying E pi) enter open (snd d0) es (snd d).
Proof.
  intros pi d0 d R. induction R as [|d e d' _ [es IH] St]; [exists []; constructor|]. rewrite pace_on in St.
  destruct (step (replying E pi) enter open (fst d 0) (snd d)) as [[e0 y0]|] eqn:S; [|discriminate St].
  injection St as <- <-. exists (es ++ [e0]).
  exact (runs_trans _ _ _ _ _ _ _ _ IH (runs_one _ _ _ _ _ _ _ S)).
Qed.

(* Where every run of the machine ends, the machine with its picks ends, on
   that platform, and has been nowhere bad. *)
Theorem paces_end : forall pi P x o, leads (replying E pi) enter open P x (Stopped o) ->
  forall sigma, Acc (after drawing reply event count pace pi) (sigma, x).
Proof.
  intros pi P x o L. pose proof (leads_finite _ _ _ _ _ _ L) as A. clear L. induction A as [x _ IH]. intros sigma.
  constructor. intros [tau y] [e St]. rewrite pace_on in St. cbn [fst snd] in St.
  destruct (step (replying E pi) enter open (sigma 0) x) as [[e0 y0]|] eqn:S; [|discriminate St].
  injection St as <- <- <-. apply IH. now exists (sigma 0), e0.
Qed.
Theorem paces_safe : forall pi P x o, leads (replying E pi) enter open P x (Stopped o) ->
  o <> Undefined -> o <> Terminated ->
  forall sigma d, reaches drawing reply event count pace pi (sigma, x) d -> ~ lost d.
Proof.
  intros pi P x o L NU NT sigma d R Bad. destruct (reaches_runs _ _ _ R) as [es Run]. cbn [snd] in Run.
  pose proof (leads_along _ _ _ _ _ _ L _ _ Run) as M. unfold lost, spoiled in Bad.
  destruct Bad as [B|B]; rewrite B in M; apply stopped_leads in M; injection M as ->; [exact (NU eq_refl) | exact (NT eq_refl)].
Qed.
End Machine.
