(* A machine that settles its own questions, against one whose questions a
   platform settles.

   A is a machine with a platform. Its step reads the platform at one place
   only, the answer at the time (`clock`) of the configuration it is in:
   `stepA (pi (clock x)) x`. A step that leaves the time where it is, is the
   same step whatever the answer (`local`), and a step that depends on the
   answer moves the time on, so no answer is read at two steps. P is a machine
   with a step function and no platform. A step of P shows in A, through `abs`,
   either as no step at all, and then P gets smaller in a well-founded order so
   that it cannot go on unseen for ever, or as the step A takes when the answer
   is `pol y`, which P reads off its own configuration (`simulated`).

   That gives no platform: what P answers at a time depends on how it got
   there, and a platform says it beforehand. `adaptive` makes the platform. If
   A ends on every platform and reaches no configuration in `bad` on any, there
   is ONE platform on which every step of P is no step or the step of A; P ends
   too, and every configuration it gets to is seen as one A reaches there.

   Why this is not immediate. A platform that has the answers of a beginning
   of P's run exists for every beginning (`table`), but that A ends on each of
   them bounds nothing: the platforms differ, and so do the runs of A. The
   answer at a time is known only once P has left that time, and that P leaves
   it follows from the end of A on a platform that has all earlier answers
   already. So `passes` goes time by time, and only then is the platform
   defined, by a search for the step at which P leaves a time
   (`ConstructiveEpsilon`; no axiom of choice, and no excluded middle).

   A may be stricter than P: where A's step leads into `bad`, nothing is asked
   of P's (`doomed`). Since A reaches nothing bad, P never stands there.

   Under M7 (NativeUnrScope.m7): the host proven so far lets the platform
   choose what a library sequence finds, its spare capacity, its growth and
   each answer of the allocator. A host that runs the kernel's own container
   from its source has those as facts of its state. With A the proven host, P
   such a host, `abs` the reading of P's objects as the sequences they hold
   and `pol` the capacity P has, this theorem turns the statement about all
   platforms into one about P. Nothing in this module is about the kernel. *)
From Stdlib Require Import List Arith Lia Wellfounded ConstructiveEpsilon.
Import ListNotations.

Section Adaptive.
(* The machine with a platform: configurations, what a platform says at one
   time, the events of a step, and the configurations it must not reach. *)
Variables X Ans EA : Type.
Variable clock : X -> nat.
Variable stepA : Ans -> X -> option (EA * X).
Variable bad : X -> Prop.
(* The machine without one, how it is seen, and the answer it gives itself. *)
Variables Y EP : Type.
Variable stepP : Y -> option (EP * Y).
Variable abs : Y -> X.
Variable pol : Y -> Ans.
Variable below : Y -> Y -> Prop.
(* What holds of P as long as its steps are seen, and how an event of P stands
   to the event of A's step. Both are for the use of the theorem; neither is
   constrained here. *)
Variable kept : Y -> Prop.
Variable seen : Y -> EP -> EA -> Prop.

Definition on (pi : nat -> Ans) (x : X) : option (EA * X) := stepA (pi (clock x)) x.
Definition after (pi : nat -> Ans) (x' x : X) : Prop := exists e, on pi x = Some (e, x').
Inductive reaches (pi : nat -> Ans) (x0 : X) : X -> Prop :=
| Reached : reaches pi x0 x0
| Further x e x' : reaches pi x0 x -> on pi x = Some (e, x') -> reaches pi x0 x'.
Inductive course (pi : nat -> Ans) : X -> list EA -> X -> Prop :=
| Still x : course pi x [] x
| Go x e x' es z : on pi x = Some (e, x') -> course pi x' es z -> course pi x (e :: es) z.

Definition later (y' y : Y) : Prop := exists e, stepP y = Some (e, y').
Inductive gets (y0 : Y) : Y -> Prop :=
| Got : gets y0 y0
| Onward y e y' : gets y0 y -> stepP y = Some (e, y') -> gets y0 y'.
Inductive walk : Y -> list EP -> Y -> Prop :=
| Stay y : walk y [] y
| Move y e y' es z : stepP y = Some (e, y') -> walk y' es z -> walk y (e :: es) z.

(* The three ways a step of P stands to A. *)
Definition silent (y y' : Y) : Prop := abs y' = abs y /\ below y' y.
Definition shown (a : Ans) (y : Y) (e : EP) (y' : Y) : Prop :=
  exists f, stepA a (abs y) = Some (f, abs y') /\ seen y e f.
Definition doomed (y : Y) : Prop := exists f x, stepA (pol y) (abs y) = Some (f, x) /\ bad x.

(* A run of P beside the run of A on one platform: the events of the steps
   that show, in order. A step that moved the time read the answer P gave. *)
Inductive shadow (pi : nat -> Ans) : Y -> list EP -> list EA -> Y -> Prop :=
| Dark y : shadow pi y [] [] y
| Unseen y e y' es fs z : stepP y = Some (e, y') -> silent y y' -> shadow pi y' es fs z ->
    shadow pi y (e :: es) fs z
| Seen y e y' f es fs z : stepP y = Some (e, y') -> on pi (abs y) = Some (f, abs y') -> seen y e f ->
    (clock (abs y) < clock (abs y') -> pi (clock (abs y)) = pol y) ->
    shadow pi y' es fs z -> shadow pi y (e :: es) (f :: fs) z.

Lemma shadow_course : forall pi y es fs z, shadow pi y es fs z -> course pi (abs y) fs (abs z).
Proof.
  intros pi y es fs z H. induction H as [y|y e y' es fs z _ [Same _] _ IH|y e y' f es fs z _ Step _ _ _ IH].
  - constructor.
  - rewrite <- Same. exact IH.
  - exact (Go pi _ _ _ _ _ Step IH).
Qed.

(* A step of A either moves the time on, or is the same on every answer and
   then, unless it ends badly, leaves the time where it was. *)
Hypothesis local : forall a x e x', stepA a x = Some (e, x') ->
  clock x < clock x' \/ ((forall b, stepA b x = Some (e, x')) /\ (bad x' \/ clock x' = clock x)).
Hypothesis below_ends : well_founded below.
Hypothesis simulated : forall y e y', kept y -> stepP y = Some (e, y') ->
  doomed y \/ (kept y' /\ (silent y y' \/ shown (pol y) y e y')).

Variable y0 : Y.
Hypothesis kept_first : kept y0.
Hypothesis ends : forall pi, Acc (after pi) (abs y0).
Hypothesis safe : forall pi x, reaches pi (abs y0) x -> ~ bad x.

(* The run of P, which stays where it stops. *)
Definition onward (y : Y) : Y := match stepP y with Some (_, y') => y' | None => y end.
Fixpoint run (k : nat) : Y := match k with 0 => y0 | S k => onward (run k) end.
Local Abbreviation time k := (clock (abs (run k))).

Lemma run_step : forall k e y', stepP (run k) = Some (e, y') -> run (S k) = y'.
Proof. intros k e y' H. cbn [run]. unfold onward. rewrite H. reflexivity. Qed.
Lemma run_stop : forall k, stepP (run k) = None -> run (S k) = run k.
Proof. intros k H. cbn [run]. unfold onward. rewrite H. reflexivity. Qed.
Lemma run_stays : forall k, stepP (run k) = None -> forall j, k <= j -> run j = run k.
Proof.
  intros k H j L. induction L as [|j L IH]; [reflexivity|].
  rewrite (run_stop j); [exact IH | rewrite IH; exact H].
Qed.
Lemma gets_run : forall y, gets y0 y -> exists k, run k = y.
Proof.
  intros y G. induction G as [|y e y' _ [k <-] St]; [now exists 0 | exists (S k); exact (run_step _ _ _ St)].
Qed.

Lemma reaches_ends : forall pi x, reaches pi (abs y0) x -> Acc (after pi) x.
Proof.
  intros pi x R. induction R as [|x e x' _ IH St]; [apply ends|]. apply (Acc_inv IH). now exists e.
Qed.

(* What A reaches on a platform it reaches on every platform that says the same
   before the time it has got to: the answer at that time has not been used. *)
Lemma reaches_alike : forall pi pi' x, reaches pi (abs y0) x -> (forall m, m < clock x -> pi' m = pi m) ->
  reaches pi' (abs y0) x.
Proof.
  intros pi pi' x R. induction R as [|x e x' R IH St]; intros Same; [constructor|].
  pose proof (safe pi x' (Further _ _ _ _ _ R St)) as Good. unfold on in St.
  destruct (local _ _ _ _ St) as [Lt|[Free [Bad|Eq]]]; [| contradiction |].
  - apply (Further pi' _ x e x'); [apply IH; intros m L; apply Same; lia|].
    unfold on. rewrite (Same (clock x) Lt). exact St.
  - apply (Further pi' _ x e x'); [apply IH; intros m L; apply Same; lia|]. unfold on. apply Free.
Qed.

Definition put (pi : nat -> Ans) (n : nat) (a : Ans) : nat -> Ans := fun m => if Nat.eqb m n then a else pi m.
Lemma put_here : forall pi n a, put pi n a n = a.
Proof. intros. unfold put. now rewrite Nat.eqb_refl. Qed.
Lemma put_else : forall pi n a m, m <> n -> put pi n a m = pi m.
Proof. intros pi n a m N. unfold put. destruct (Nat.eqb_spec m n); [contradiction | reflexivity]. Qed.

(* One step of P, on a platform that says at this time what P does if the step
   moves the time. A doomed step would be a bad end of A on the platform that
   says `pol` here, which reaches this configuration as well. *)
Lemma follows : forall pi k e y', kept (run k) -> reaches pi (abs y0) (abs (run k)) ->
  (time k < time (S k) -> pi (time k) = pol (run k)) -> stepP (run k) = Some (e, y') ->
  kept y' /\ (silent (run k) y' \/ shown (pi (time k)) (run k) e y').
Proof.
  intros pi k e y' K R Heed St.
  destruct (simulated _ _ _ K St) as [(f & x & Wrong & Bad)|[K' [Quiet|(f & Step & Seen')]]].
  - exfalso. apply (safe (put pi (time k) (pol (run k))) x); [|exact Bad].
    apply (Further _ _ (abs (run k)) f x).
    + apply (reaches_alike pi); [exact R|]. intros m L. apply put_else. lia.
    + unfold on. rewrite put_here. exact Wrong.
  - split; [exact K' | left; exact Quiet].
  - split; [exact K'|right]. exists f. split; [|exact Seen'].
    destruct (local _ _ _ _ Step) as [Lt|[Free _]]; [|apply Free].
    rewrite Heed; [exact Step|]. rewrite (run_step _ _ _ St). exact Lt.
Qed.

Lemma advance : forall pi k, kept (run k) -> reaches pi (abs y0) (abs (run k)) ->
  (time k < time (S k) -> pi (time k) = pol (run k)) ->
  kept (run (S k)) /\ reaches pi (abs y0) (abs (run (S k))) /\ time k <= time (S k).
Proof.
  intros pi k K R Heed. destruct (stepP (run k)) as [[e y']|] eqn:St.
  - destruct (follows pi k e y' K R Heed St) as [K' Shape]. rewrite (run_step _ _ _ St).
    split; [exact K'|]. destruct Shape as [[Same _]|(f & Step & _)].
    + rewrite Same. split; [exact R | lia].
    + assert (R' : reaches pi (abs y0) (abs y')) by exact (Further _ _ _ _ _ R Step).
      split; [exact R'|].
      destruct (local _ _ _ _ Step) as [Lt|[_ [Bad|Eq]]]; [lia | exfalso; exact (safe _ _ R' Bad) | lia].
  - rewrite (run_stop _ St). split; [exact K|]. split; [exact R | lia].
Qed.

(* The answers of the first k steps, each where P gave it. The time never goes
   back, so no later answer takes the place of an earlier one. *)
Fixpoint table (k : nat) : nat -> Ans :=
  match k with
  | 0 => fun _ => pol y0
  | S j => if time j <? time (S j) then put (table j) (time j) (pol (run j)) else table j
  end.
Definition heeds (pi : nat -> Ans) (k : nat) : Prop :=
  forall j, j < k -> time j < time (S j) -> pi (time j) = pol (run j).
Definition rising (k : nat) : Prop := forall j, j < k -> time j <= time (S j).
Lemma rising_le : forall k, rising k -> forall i j, i <= j -> j <= k -> time i <= time j.
Proof.
  intros k Up i j L. induction L as [|j L IH]; intros B; [lia|].
  specialize (Up j ltac:(lia)). specialize (IH ltac:(lia)). lia.
Qed.

Lemma prefix : forall k,
  heeds (table k) k /\ kept (run k) /\ reaches (table k) (abs y0) (abs (run k)) /\ rising k.
Proof.
  induction k as [|k (Heeds & K & R & Up)].
  - split; [intros j L; lia|]. split; [exact kept_first|]. split; [constructor | intros j L; lia].
  - cbn [table]. destruct (Nat.ltb_spec (time k) (time (S k))) as [Lt|Ge]; cbv iota.
    + assert (R' : reaches (put (table k) (time k) (pol (run k))) (abs y0) (abs (run k))).
      { apply (reaches_alike (table k)); [exact R|]. intros m L. apply put_else. lia. }
      destruct (advance _ k K R' (fun _ => put_here _ _ _)) as (K' & R'' & Le).
      split; [|split; [exact K'|split; [exact R''|]]].
      * intros j L Tick. destruct (Nat.eq_dec j k) as [->|N]; [apply put_here|].
        rewrite put_else; [apply Heeds; [lia | exact Tick]|].
        pose proof (rising_le k Up (S j) k ltac:(lia) (le_n _)). lia.
      * intros j L. destruct (Nat.eq_dec j k) as [->|N]; [exact Le | apply Up; lia].
    + destruct (advance (table k) k K R ltac:(intros; lia)) as (K' & R' & Le).
      split; [|split; [exact K'|split; [exact R'|]]].
      * intros j L Tick. destruct (Nat.eq_dec j k) as [->|N]; [lia | apply Heeds; [lia | exact Tick]].
      * intros j L. destruct (Nat.eq_dec j k) as [->|N]; [exact Le | apply Up; lia].
Qed.

(* P does not stay at one time for ever. While it stays, the steps of A it
   shows are the same on every platform, so they are steps on a platform that
   has the earlier answers, and on that one A ends. *)
Lemma waits : forall pi x, Acc (after pi) x -> forall y, Acc below y -> forall k, run k = y -> abs y = x ->
  heeds pi k -> reaches pi (abs y0) x ->
  exists k', stepP (run k') = None \/ clock x < time k'.
Proof.
  intros pi x A. induction A as [x _ IHx]. intros y B. induction B as [y _ IHy].
  intros k Run Abs Heeds R. subst y x.
  destruct (stepP (run k)) as [[e y']|] eqn:St; [|exists k; left; exact St].
  destruct (lt_dec (time k) (time (S k))) as [Lt|Ge]; [exists (S k); right; exact Lt|].
  destruct (prefix k) as (_ & K & _ & _).
  assert (Heeds' : heeds pi (S k)).
  { intros j L Tick. destruct (Nat.eq_dec j k) as [->|N]; [lia | apply Heeds; [lia | exact Tick]]. }
  destruct (follows pi k e y' K R ltac:(intros; lia) St) as [_ [[Same Less]|(f & Step & _)]].
  - exact (IHy y' Less (S k) (run_step _ _ _ St) Same Heeds' R).
  - assert (Up : time k <= clock (abs y')).
    { destruct (prefix (S k)) as (_ & _ & _ & Up). specialize (Up k (le_n _)).
      rewrite (run_step _ _ _ St) in Up. exact Up. }
    destruct (IHx (abs y') (ex_intro _ f Step) y' (below_ends y') (S k) (run_step _ _ _ St) eq_refl Heeds'
                (Further _ _ _ _ _ R Step)) as [k' [Stop|Lt]]; exists k'; [left; exact Stop | right; lia].
Qed.

Lemma passes : forall n, exists k, stepP (run k) = None \/ n <= time k.
Proof.
  induction n as [|n [k [Stop|Le]]]; [exists 0; right; lia | exists k; left; exact Stop |].
  destruct (le_lt_dec (S n) (time k)) as [Far|Near]; [exists k; right; exact Far|].
  destruct (prefix k) as (Heeds & _ & R & _).
  destruct (waits (table k) (abs (run k)) (reaches_ends _ _ R) (run k) (below_ends _) k eq_refl eq_refl Heeds R)
    as [k' [Stop|Lt]]; exists k'; [left; exact Stop | right; lia].
Qed.

(* The platform: at a time n, what P answered at the step with which it left
   n. The step is found by search, which ends because P passes every time. *)
Definition passed (n k : nat) : Prop := stepP (run k) = None \/ n < time k.
Lemma passed_dec : forall n k, {passed n k} + {~ passed n k}.
Proof.
  intros n k. unfold passed. destruct (stepP (run k)) as [p|]; [|left; left; reflexivity].
  destruct (lt_dec n (time k)) as [L|G]; [left; right; exact L | right; intros [D|L]; [discriminate D | exact (G L)]].
Defined.
Lemma passes_all : forall n, exists k, passed n k.
Proof. intros n. destruct (passes (S n)) as [k [Stop|Le]]; exists k; [left; exact Stop | right; exact Le]. Qed.
Definition leaving (n : nat) : nat := proj1_sig (epsilon_smallest (passed n) (passed_dec n) (passes_all n)).
Definition chosen (n : nat) : Ans := pol (run (pred (leaving n))).

Lemma heeds_chosen : forall j, time j < time (S j) -> chosen (time j) = pol (run j).
Proof.
  intros j Tick. unfold chosen, leaving.
  destruct (epsilon_smallest (passed (time j)) (passed_dec (time j)) (passes_all (time j))) as [k [Is Least]].
  cbn [proj1_sig].
  assert (Most : k <= S j) by (apply Least; right; exact Tick).
  assert (More : j < k).
  { destruct (le_lt_dec k j) as [Le|Lt]; [exfalso | exact Lt]. destruct Is as [Stop|Past].
    - pose proof (run_stays k Stop j Le) as A. pose proof (run_stays k Stop (S j) ltac:(lia)) as B.
      rewrite A, B in Tick. lia.
    - destruct (prefix j) as (_ & _ & _ & Up). pose proof (rising_le j Up k j Le (le_n _)). lia. }
  replace k with (S j) by lia. reflexivity.
Qed.

Lemma along : forall k, kept (run k) /\ reaches chosen (abs y0) (abs (run k)).
Proof.
  induction k as [|k [K R]]; [split; [exact kept_first | constructor]|].
  destruct (advance chosen k K R (heeds_chosen k)) as (K' & R' & _). exact (conj K' R').
Qed.

Lemma ends_too : forall x, Acc (after chosen) x -> forall y, Acc below y -> forall k, run k = y -> abs y = x ->
  Acc later y.
Proof.
  intros x A. induction A as [x _ IHx]. intros y B. induction B as [y _ IHy]. intros k Run Abs. subst y x.
  constructor. intros y' [e St]. destruct (along k) as [K R].
  destruct (follows chosen k e y' K R (heeds_chosen k) St) as [_ [[Same Less]|(f & Step & _)]].
  - exact (IHy y' Less (S k) (run_step _ _ _ St) Same).
  - exact (IHx (abs y') (ex_intro _ f Step) y' (below_ends y') (S k) (run_step _ _ _ St) eq_refl).
Qed.

(* One platform for the whole run of P. *)
Theorem adaptive : exists pi,
  Acc later y0 /\
  forall y, gets y0 y ->
    kept y /\ reaches pi (abs y0) (abs y) /\
    forall e y', stepP y = Some (e, y') ->
      (clock (abs y) < clock (abs y') -> pi (clock (abs y)) = pol y) /\
      (silent y y' \/ shown (pi (clock (abs y))) y e y').
Proof.
  exists chosen. split.
  - exact (ends_too (abs y0) (ends chosen) y0 (below_ends y0) 0 eq_refl eq_refl).
  - intros y G. destruct (gets_run y G) as [k <-]. destruct (along k) as [K R].
    split; [exact K|]. split; [exact R|]. intros e y' St. split.
    + intros Tick. apply heeds_chosen. rewrite (run_step _ _ _ St). exact Tick.
    + exact (proj2 (follows chosen k e y' K R (heeds_chosen k) St)).
Qed.

(* The same with the events: every run of P has its shadow on that platform. *)
Theorem adaptive_shadow : exists pi,
  Acc later y0 /\
  forall es y, walk y0 es y -> kept y /\ exists fs, shadow pi y0 es fs y.
Proof.
  destruct adaptive as (pi & Ends & All). exists pi. split; [exact Ends|].
  assert (From : forall y1 es y, walk y1 es y -> gets y0 y1 -> gets y0 y /\ exists fs, shadow pi y1 es fs y).
  { intros y1 es y W. induction W as [y|y1 e y' es z St W IH]; intros G.
    - split; [exact G | exists []; constructor].
    - destruct (IH (Onward _ _ _ _ G St)) as [G' [fs Sh]]. split; [exact G'|].
      destruct (All _ G) as (_ & _ & Each). destruct (Each _ _ St) as [Tick [Quiet|(f & Step & Seen')]].
      + exists fs. exact (Unseen pi _ _ _ _ _ _ St Quiet Sh).
      + exists (f :: fs). exact (Seen pi _ _ _ _ _ _ _ St Step Seen' Tick Sh). }
  intros es y W. destruct (From _ _ _ W (Got y0)) as [G Sh]. split; [exact (proj1 (All _ G)) | exact Sh].
Qed.
End Adaptive.

(* The premises are met by some machines, and the platform is made of what P
   says. A counts down, moving the time at each step, and its event is the
   answer it was given. P counts down too, waits twice before each step that
   shows, and answers with a bit that it flips. So the platform says true at
   time 0 and false at time 1, which no rule about platforms would yield. *)
Module Example.
Definition config : Type := nat * nat * (nat * bool).
Definition stepA (a : bool) (x : nat * nat) : option (bool * (nat * nat)) :=
  match snd x with 0 => None | S f => Some (a, (S (fst x), f)) end.
Definition stepP (y : config) : option (unit * config) :=
  match y with
  | (n, f, (S c, b)) => Some (tt, (n, f, (c, b)))
  | (n, S f, (0, b)) => Some (tt, (S n, f, (2, negb b)))
  | (_, 0, (0, _)) => None
  end.
Definition seen_as (y : config) : nat * nat := fst y.
Definition answer (y : config) : bool := snd (snd y).
Definition waiting (y' y : config) : Prop := fst (snd y') < fst (snd y).

Lemma counts_down : forall pi f n, Acc (after (nat * nat) bool bool fst stepA pi) (n, f).
Proof.
  intros pi f. induction f as [|f IH]; intros n; constructor; intros x' [e St]; unfold on, stepA in St; cbn in St.
  - discriminate St.
  - injection St as _ <-. apply IH.
Qed.

Theorem premises_met : exists pi : nat -> bool,
  pi 0 = true /\ pi 1 = false /\ Acc (later config unit stepP) (0, 2, (2, true)).
Proof.
  destruct (adaptive (nat * nat) bool bool fst stepA (fun _ => False) config unit stepP seen_as answer waiting
    (fun _ => True) (fun _ _ _ => True)) with (y0 := (0, 2, (2, true)) : config) as (pi & Ends & All).
  - intros a [n f] e x' St. unfold stepA in St. cbn in St. destruct f as [|f]; [discriminate St|].
    injection St as _ <-. left. cbn. lia.
  - exact (wf_inverse_image config nat lt (fun y => fst (snd y)) lt_wf).
  - intros [[n f] [c b]] e y' _ St. right. split; [exact I|]. destruct c as [|c]; destruct f as [|f]; cbn in St.
    + discriminate St.
    + injection St as _ <-. right. exists b. split; [reflexivity | exact I].
    + injection St as _ <-. left. split; [reflexivity | unfold waiting; cbn; lia].
    + injection St as _ <-. left. split; [reflexivity | unfold waiting; cbn; lia].
  - exact I.
  - intros pi. apply counts_down.
  - intros pi x _ Bad. exact Bad.
  - exists pi.
    assert (G2 : gets config unit stepP (0, 2, (2, true)) (0, 2, (0, true))).
    { eapply Onward; [eapply Onward; [apply Got|]|]; reflexivity. }
    assert (G5 : gets config unit stepP (0, 2, (2, true)) (1, 1, (0, false))).
    { eapply Onward; [eapply Onward; [eapply Onward; [exact G2|]|]|]; reflexivity. }
    destruct (All _ G2) as (_ & _ & Each2). destruct (All _ G5) as (_ & _ & Each5).
    split; [exact (proj1 (Each2 tt (1, 1, (2, false)) eq_refl) ltac:(cbn; lia))|].
    split; [exact (proj1 (Each5 tt (2, 0, (2, true)) eq_refl) ltac:(cbn; lia)) | exact Ends].
Qed.
End Example.
