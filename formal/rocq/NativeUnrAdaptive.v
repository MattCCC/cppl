(* A machine that settles its own questions, against one whose questions a
   platform settles.

   A is a machine with a platform. Its step reads the platform at one place
   only, the answer at the time (`clock`) of the configuration it is in:
   `stepA (pi (clock x)) x`. A step that leaves the time where it is, is the
   same step whatever the answer (`local`), and a step that depends on the
   answer moves the time on, so no answer is read at two steps. P is a machine
   with a step function and no platform. `seen_as y x` says that P at y is seen
   as A at x. A step of P shows in A either as no step at all, and then P gets
   smaller in a well-founded order so that it cannot go on unseen for ever, or
   as a run of one or more steps that A takes when the answers are `pol y`,
   which P reads off its own configuration (`simulated`). One step of P may
   stand for a whole operation of A: the step with which P leaves a function
   it ran from its text, say.

   That gives no platform: what P answers at a time depends on how it got
   there, and a platform says it beforehand. `adaptive` makes the platform. If
   A ends on every platform and reaches no configuration in `bad` on any, there
   is ONE platform on which every step of P is no step or that run of A; P ends
   too, and every configuration it gets to is seen as one A reaches there.

   Why this is not immediate. A platform that has the answers of a beginning
   of P's run exists for every beginning (`table`), but that A ends on each of
   them bounds nothing: the platforms differ, and so do the runs of A. The
   answer at a time is known only once P has left that time, and that P leaves
   it follows from the end of A on a platform that has all earlier answers
   already. So `passes` goes time by time, and only then is the platform
   defined, by a search for the step at which P leaves a time
   (`ConstructiveEpsilon`; no axiom of choice, and no excluded middle).

   A may be stricter than P: where A's run leads into `bad`, nothing is asked
   of P's step (`doomed`). Since A reaches nothing bad, P never stands there.

   `seen_as` is a relation, not a function. A configuration holds what is left
   to do as a function of Rocq, and two machines whose values differ, in the
   places they name for instance, have no function between such
   configurations, only a relation that says the two do the same to related
   values. What must be functions of P's configuration alone are the time A is
   at (`time`) and the answers (`pol`). Where they need more than the machine
   holds, the answers an operation was given so far for instance, P is taken
   with that record added to its configurations. Nothing is assumed of
   `seen_as` but `timed` and `simulated`: one configuration of P may be seen as
   several of A, and the theorem speaks of each that A reaches.

   Under M7 (NativeUnrScope.m7): the host proven so far lets the platform
   choose what a library sequence finds, its spare capacity, its growth and
   each answer of the allocator. A host that runs the kernel's own container
   from its source has those as facts of its state. With A the proven host, P
   such a host, `seen_as` the reading of P's objects as the sequences they hold
   and `pol` the capacity P has, this theorem turns the statement about all
   platforms into one about P. Nothing in this module is about the kernel. *)
From Stdlib Require Import List Arith Lia Wellfounded Relation_Operators ConstructiveEpsilon.
Import ListNotations.

Section Adaptive.
(* The machine with a platform: configurations, what a platform says at one
   time, the events of a step, and the configurations it must not reach. *)
Variables X Ans EA : Type.
Variable clock : X -> nat.
Variable stepA : Ans -> X -> option (EA * X).
Variable bad : X -> Prop.
(* The machine without one, how it is seen, the time of A it is at, and the
   answers it gives itself. *)
Variables Y EP : Type.
Variable stepP : Y -> option (EP * Y).
Variable seen_as : Y -> X -> Prop.
Variable time : Y -> nat.
Variable pol : Y -> nat -> Ans.
Variable below : Y -> Y -> Prop.
(* How an event of P stands to the events of A's run. It is for the use of the
   theorem and is not constrained here. *)
Variable seen : Y -> EP -> list EA -> Prop.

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

(* The three ways a step of P from y stands to A at x. *)
Definition silent (y y' : Y) (x : X) : Prop := seen_as y' x /\ below y' y.
Definition shown (pi : nat -> Ans) (y : Y) (e : EP) (y' : Y) (x : X) : Prop :=
  exists fs x', fs <> [] /\ course pi x fs x' /\ seen_as y' x' /\ seen y e fs.
Definition doomed (y : Y) (x : X) : Prop := exists fs x', course (pol y) x fs x' /\ bad x'.

(* A run of P beside the run of A on one platform: the events of the steps
   that show, in order. Where a step moved the time, the platform said at the
   times it passed what P said. *)
Inductive shadow (pi : nat -> Ans) : Y -> X -> list EP -> list EA -> Y -> X -> Prop :=
| Dark y x : shadow pi y x [] [] y x
| Unseen y x e y' es gs z w : stepP y = Some (e, y') -> silent y y' x -> shadow pi y' x es gs z w ->
    shadow pi y x (e :: es) gs z w
| Seen y x e y' x' fs es gs z w : stepP y = Some (e, y') -> fs <> [] -> course pi x fs x' -> seen_as y' x' ->
    seen y e fs -> (forall n, time y <= n < time y' -> pi n = pol y n) ->
    shadow pi y' x' es gs z w -> shadow pi y x (e :: es) (fs ++ gs) z w.

Lemma course_app : forall pi x es y fs z, course pi x es y -> course pi y fs z -> course pi x (es ++ fs) z.
Proof.
  intros pi x es y fs z H G. induction H as [x|x e x' es y St _ IH]; [exact G|].
  cbn [app]. exact (Go pi _ _ _ _ _ St (IH G)).
Qed.
Lemma shadow_course : forall pi y x es gs z w, shadow pi y x es gs z w -> course pi x gs w.
Proof.
  intros pi y x es gs z w H.
  induction H as [y x|y x e y' es gs z w _ _ _ IH|y x e y' x' fs es gs z w _ _ Run _ _ _ _ IH].
  - constructor.
  - exact IH.
  - exact (course_app _ _ _ _ _ _ Run IH).
Qed.
Lemma shadow_seen : forall pi y x es gs z w, shadow pi y x es gs z w -> seen_as y x -> seen_as z w.
Proof.
  intros pi y x es gs z w H.
  induction H as [y x|y x e y' es gs z w _ [Still' _] _ IH|y x e y' x' fs es gs z w _ _ _ Next _ _ _ IH]; intros Sn.
  - exact Sn.
  - exact (IH Still').
  - exact (IH Next).
Qed.
Lemma course_after : forall pi x fs x', course pi x fs x' -> fs <> [] -> clos_trans X (after pi) x' x.
Proof.
  intros pi x fs x' H. induction H as [x|x e x1 es z St Rest IH]; intros NE; [contradiction|].
  assert (One : clos_trans X (after pi) x1 x) by (apply t_step; now exists e).
  destruct es as [|f es]; [inversion Rest; subst; exact One|].
  exact (t_trans _ _ _ _ _ (IH ltac:(discriminate)) One).
Qed.

(* A step of A either moves the time on, or is the same on every answer and
   then, unless it ends badly, leaves the time where it was. *)
Hypothesis local : forall a x e x', stepA a x = Some (e, x') ->
  clock x < clock x' \/ ((forall b, stepA b x = Some (e, x')) /\ (bad x' \/ clock x' = clock x)).
Hypothesis below_ends : well_founded below.
(* P knows the time of what it is seen as. *)
Hypothesis timed : forall y x, seen_as y x -> clock x = time y.
Variable y0 : Y.
Variable x0 : X.
(* At a local step both prefixes already exist. In particular a client
   need only identify receivers and stored objects on actual paths. *)
Hypothesis simulated : forall pi es y x e y', walk y0 es y -> reaches pi x0 x ->
  seen_as y x -> stepP y = Some (e, y') ->
  doomed y x \/ silent y y' x \/ shown (pol y) y e y' x.
Hypothesis first : seen_as y0 x0.
Hypothesis ends : forall pi, Acc (after pi) x0.
Hypothesis safe : forall pi x, reaches pi x0 x -> ~ bad x.

(* The run of P, which stays where it stops. *)
Definition onward (y : Y) : Y := match stepP y with Some (_, y') => y' | None => y end.
Fixpoint run (k : nat) : Y := match k with 0 => y0 | S k => onward (run k) end.
Local Abbreviation moment k := (time (run k)).

Lemma run_step : forall k e y', stepP (run k) = Some (e, y') -> run (S k) = y'.
Proof. intros k e y' H. cbn [run]. unfold onward. rewrite H. reflexivity. Qed.
Lemma run_stop : forall k, stepP (run k) = None -> run (S k) = run k.
Proof. intros k H. cbn [run]. unfold onward. rewrite H. reflexivity. Qed.
Lemma run_stays : forall k, stepP (run k) = None -> forall j, k <= j -> run j = run k.
Proof.
  intros k H j L. induction L as [|j L IH]; [reflexivity|].
  rewrite (run_stop j); [exact IH | rewrite IH; exact H].
Qed.
Lemma run_prefix : forall k, exists es, walk y0 es (run k).
Proof.
  induction k as [|k [es Path]];[exists [];constructor|].
  destruct (stepP (run k)) as [[e z]|] eqn:Step.
  - rewrite (run_step _ _ _ Step). exists (es ++ [e]).
    remember (run k) as y. clear Heqy simulated first. induction Path as [y|y f u fs v One Tail IH].
    + eapply Move;[exact Step|constructor].
    + eapply Move;[exact One|exact (IH Step)].
  - rewrite (run_stop _ Step). now exists es.
Qed.
Lemma gets_run : forall y, gets y0 y -> exists k, run k = y.
Proof.
  intros y G. induction G as [|y e y' _ [k <-] St]; [now exists 0 | exists (S k); exact (run_step _ _ _ St)].
Qed.

Lemma reaches_ends : forall pi x, reaches pi x0 x -> Acc (after pi) x.
Proof.
  intros pi x R. induction R as [|x e x' _ IH St]; [apply ends|]. apply (Acc_inv IH). now exists e.
Qed.
Lemma course_reaches : forall pi x fs x', course pi x fs x' -> reaches pi x0 x -> reaches pi x0 x'.
Proof.
  intros pi x fs x' H. induction H as [x|x e x1 es z St _ IH]; intros R; [exact R|].
  exact (IH (Further _ _ _ _ _ R St)).
Qed.

(* What A reaches on a platform it reaches on every platform that says the same
   before the time it has got to: the answer at that time has not been used. *)
Lemma reaches_alike : forall pi pi' x, reaches pi x0 x -> (forall m, m < clock x -> pi' m = pi m) ->
  reaches pi' x0 x.
Proof.
  intros pi pi' x R. induction R as [|x e x' R IH St]; intros Same; [constructor|].
  pose proof (safe pi x' (Further _ _ _ _ _ R St)) as Good. unfold on in St.
  destruct (local _ _ _ _ St) as [Lt|[Free [Bad|Eq]]]; [| contradiction |].
  - apply (Further pi' _ x e x'); [apply IH; intros m L; apply Same; lia|].
    unfold on. rewrite (Same (clock x) Lt). exact St.
  - apply (Further pi' _ x e x'); [apply IH; intros m L; apply Same; lia|]. unfold on. apply Free.
Qed.

(* A run of A from a configuration that some platform reaches is a run on every
   platform that says the same from that time on, and time does not go back. *)
Lemma course_above : forall a a' x fs x', course a x fs x' -> reaches a' x0 x ->
  (forall n, clock x <= n -> a' n = a n) -> course a' x fs x' /\ clock x <= clock x'.
Proof.
  intros a a' x fs x' H. induction H as [x|x e x1 es z St _ IH]; intros R Same; [split; [constructor | lia]|].
  assert (St' : on a' x = Some (e, x1)) by (unfold on in *; rewrite (Same (clock x) (le_n _)); exact St).
  pose proof (Further _ _ _ _ _ R St') as R1. pose proof (safe _ _ R1) as Good.
  assert (Up : clock x <= clock x1).
  { unfold on in St. destruct (local _ _ _ _ St) as [Lt|[_ [Bad|Eq]]]; [lia | contradiction | lia]. }
  destruct (IH R1 ltac:(intros n L; apply Same; lia)) as [C Le]. split; [exact (Go a' _ _ _ _ _ St' C) | lia].
Qed.
Lemma course_rises : forall a a' x fs x', course a x fs x' -> reaches a' x0 x -> clock x <= clock x'.
Proof.
  intros a a' x fs x' C R.
  refine (proj2 (course_above a (fun n => if n <? clock x then a' n else a n) x fs x' C _ _)).
  - apply (reaches_alike a'); [exact R|]. intros m L. destruct (Nat.ltb_spec m (clock x)); [reflexivity | lia].
  - intros n L. destruct (Nat.ltb_spec n (clock x)); [lia | reflexivity].
Qed.
(* It is also a run on every platform that says the same at the times it
   passes: the answers from its last time on have not been used. *)
Lemma course_within : forall a a' x fs x', course a x fs x' -> reaches a' x0 x ->
  (forall n, clock x <= n < clock x' -> a' n = a n) -> course a' x fs x'.
Proof.
  intros a a' x fs x' H. induction H as [x|x e x1 es z St Rest IH]; intros R Same; [constructor|].
  assert (St' : on a' x = Some (e, x1)).
  { unfold on in *. destruct (local _ _ _ _ St) as [Lt|[Free _]]; [|apply Free].
    rewrite Same; [exact St|]. split; [lia|].
    assert (R1 : reaches (fun n => if n <? clock x then a' n else a n) x0 x1).
    { apply (Further _ _ x e x1).
      - apply (reaches_alike a'); [exact R|]. intros m L. destruct (Nat.ltb_spec m (clock x)); [reflexivity | lia].
      - unfold on. destruct (Nat.ltb_spec (clock x) (clock x)); [lia | exact St]. }
    pose proof (course_rises _ _ _ _ _ Rest R1). lia. }
  pose proof (Further _ _ _ _ _ R St') as R1. pose proof (safe _ _ R1) as Good.
  assert (Up : clock x <= clock x1).
  { unfold on in St. destruct (local _ _ _ _ St) as [Lt|[_ [Bad|Eq]]]; [lia | contradiction | lia]. }
  exact (Go a' _ _ _ _ _ St' (IH R1 ltac:(intros n L; apply Same; lia))).
Qed.

(* One step of P, on a platform that says what P does at the times the step
   passes. A doomed step would be a bad end of A on the platform that says `pol`
   from here on, which reaches this configuration as well. *)
Lemma follows : forall pi k x e y', seen_as (run k) x -> reaches pi x0 x ->
  (forall n, moment k <= n < moment (S k) -> pi n = pol (run k) n) -> stepP (run k) = Some (e, y') ->
  silent (run k) y' x \/ shown pi (run k) e y' x.
Proof.
  intros pi k x e y' Sn R Heed St. pose proof (timed _ _ Sn) as Now.
  destruct (run_prefix k) as (es & Prefix).
  destruct (simulated pi es _ _ _ _ Prefix R Sn St) as [(fs & w & Wrong & Bad)|[Quiet|(fs & x' & NE & Run & Next & Seen')]].
  - exfalso. set (pi' := fun n => if n <? clock x then pi n else pol (run k) n).
    assert (R' : reaches pi' x0 x).
    { apply (reaches_alike pi); [exact R|]. intros m L. unfold pi'. destruct (Nat.ltb_spec m (clock x)); [reflexivity | lia]. }
    destruct (course_above _ pi' _ _ _ Wrong R') as [C _].
    { intros n L. unfold pi'. destruct (Nat.ltb_spec n (clock x)); [lia | reflexivity]. }
    exact (safe pi' w (course_reaches _ _ _ _ C R') Bad).
  - left. exact Quiet.
  - right. exists fs, x'. split; [exact NE|]. split; [|exact (conj Next Seen')].
    apply (course_within (pol (run k))); [exact Run | exact R|].
    intros n L. apply Heed. rewrite (run_step _ _ _ St), <- (timed _ _ Next), <- Now. exact L.
Qed.

Lemma advance : forall pi k x, seen_as (run k) x -> reaches pi x0 x ->
  (forall n, moment k <= n < moment (S k) -> pi n = pol (run k) n) ->
  (exists x', seen_as (run (S k)) x' /\ reaches pi x0 x') /\ moment k <= moment (S k).
Proof.
  intros pi k x Sn R Heed. pose proof (timed _ _ Sn) as Now. destruct (stepP (run k)) as [[e y']|] eqn:St.
  - destruct (follows pi k x e y' Sn R Heed St) as [[Still' _]|(fs & x' & _ & Run & Next & _)];
      rewrite (run_step _ _ _ St).
    + split; [exists x; exact (conj Still' R)|]. rewrite <- (timed _ _ Still'), <- Now. lia.
    + split; [exists x'; exact (conj Next (course_reaches _ _ _ _ Run R))|].
      rewrite <- (timed _ _ Next), <- Now. exact (course_rises _ _ _ _ _ Run R).
  - rewrite (run_stop _ St). split; [exists x; exact (conj Sn R) | lia].
Qed.

(* The answers of the first k steps, each at the times its step passed. The
   time never goes back, so no later answer takes the place of an earlier one. *)
Fixpoint table (k : nat) : nat -> Ans :=
  match k with
  | 0 => pol y0
  | S j => fun n => if andb (moment j <=? n) (n <? moment (S j)) then pol (run j) n else table j n
  end.
Lemma table_in : forall k n, moment k <= n < moment (S k) -> table (S k) n = pol (run k) n.
Proof.
  intros k n H. cbn [table]. destruct (Nat.leb_spec (moment k) n), (Nat.ltb_spec n (moment (S k))); cbn [andb];
    first [reflexivity | exfalso; lia].
Qed.
Lemma table_out : forall k n, ~ (moment k <= n < moment (S k)) -> table (S k) n = table k n.
Proof.
  intros k n H. cbn [table]. destruct (Nat.leb_spec (moment k) n), (Nat.ltb_spec n (moment (S k))); cbn [andb];
    first [reflexivity | exfalso; lia].
Qed.
Definition heeds (pi : nat -> Ans) (k : nat) : Prop :=
  forall j, j < k -> forall n, moment j <= n < moment (S j) -> pi n = pol (run j) n.
Definition rising (k : nat) : Prop := forall j, j < k -> moment j <= moment (S j).
Lemma rising_le : forall k, rising k -> forall i j, i <= j -> j <= k -> moment i <= moment j.
Proof.
  intros k Up i j L. induction L as [|j L IH]; intros B; [lia|].
  specialize (Up j ltac:(lia)). specialize (IH ltac:(lia)). lia.
Qed.

Lemma prefix : forall k,
  heeds (table k) k /\ (exists x, seen_as (run k) x /\ reaches (table k) x0 x) /\ rising k.
Proof.
  induction k as [|k (Heeds & (x & Sn & R) & Up)].
  - split; [intros j L; lia|]. split; [exists x0; exact (conj first (Reached _ _)) | intros j L; lia].
  - assert (R' : reaches (table (S k)) x0 x).
    { apply (reaches_alike (table k)); [exact R|]. intros m L. apply table_out. rewrite (timed _ _ Sn) in L. lia. }
    destruct (advance _ k x Sn R' (table_in k)) as (Next & Le).
    split; [|split; [exact Next|]].
    + intros j L n In. destruct (Nat.eq_dec j k) as [->|N]; [exact (table_in k n In)|].
      rewrite table_out; [apply Heeds; [lia | exact In]|].
      pose proof (rising_le k Up (S j) k ltac:(lia) (le_n _)). lia.
    + intros j L. destruct (Nat.eq_dec j k) as [->|N]; [exact Le | apply Up; lia].
Qed.

(* P does not stay at one time for ever. While it stays, the runs of A it
   shows are the same on every platform, so they are runs on a platform that
   has the earlier answers, and on that one A ends. *)
Lemma waits : forall pi x, Acc (clos_trans X (after pi)) x -> forall y, Acc below y -> forall k, run k = y ->
  seen_as y x -> heeds pi k -> reaches pi x0 x ->
  exists k', stepP (run k') = None \/ clock x < moment k'.
Proof.
  intros pi x A. induction A as [x _ IHx]. intros y B. induction B as [y _ IHy].
  intros k Run Sn Heeds R. subst y. pose proof (timed _ _ Sn) as Now.
  destruct (stepP (run k)) as [[e y']|] eqn:St; [|exists k; left; exact St].
  destruct (lt_dec (moment k) (moment (S k))) as [Lt|Ge]; [exists (S k); right; lia|].
  assert (Heeds' : heeds pi (S k)).
  { intros j L n In. destruct (Nat.eq_dec j k) as [->|N]; [lia | apply Heeds; [lia | exact In]]. }
  destruct (follows pi k x e y' Sn R ltac:(intros; lia) St) as [[Still' Less]|(fs & x' & NE & Course & Next & _)].
  - exact (IHy y' Less (S k) (run_step _ _ _ St) Still' Heeds' R).
  - pose proof (course_rises _ _ _ _ _ Course R) as Up.
    destruct (IHx x' (course_after _ _ _ _ Course NE) y' (below_ends y') (S k) (run_step _ _ _ St) Next
                Heeds' (course_reaches _ _ _ _ Course R)) as [k' [Stop|Lt]];
      exists k'; [left; exact Stop | right; lia].
Qed.

Lemma passes : forall n, exists k, stepP (run k) = None \/ n <= moment k.
Proof.
  induction n as [|n [k [Stop|Le]]]; [exists 0; right; lia | exists k; left; exact Stop |].
  destruct (le_lt_dec (S n) (moment k)) as [Far|Near]; [exists k; right; exact Far|].
  destruct (prefix k) as (Heeds & (x & Sn & R) & _). pose proof (timed _ _ Sn) as Now.
  destruct (waits (table k) x (Acc_clos_trans _ _ _ (reaches_ends _ _ R)) (run k) (below_ends _) k
              eq_refl Sn Heeds R) as [k' [Stop|Lt]]; exists k'; [left; exact Stop | right; lia].
Qed.

(* The platform: at a time n, what P said for n at the step with which it left
   n. The step is found by search, which ends because P passes every time. *)
Definition passed (n k : nat) : Prop := stepP (run k) = None \/ n < moment k.
Lemma passed_dec : forall n k, {passed n k} + {~ passed n k}.
Proof.
  intros n k. unfold passed. destruct (stepP (run k)) as [p|]; [|left; left; reflexivity].
  destruct (lt_dec n (moment k)) as [L|G]; [left; right; exact L | right; intros [D|L]; [discriminate D | exact (G L)]].
Defined.
Lemma passes_all : forall n, exists k, passed n k.
Proof. intros n. destruct (passes (S n)) as [k [Stop|Le]]; exists k; [left; exact Stop | right; exact Le]. Qed.
Definition leaving (n : nat) : nat := proj1_sig (epsilon_smallest (passed n) (passed_dec n) (passes_all n)).
Definition chosen (n : nat) : Ans := pol (run (pred (leaving n))) n.

Lemma heeds_chosen : forall j n, moment j <= n < moment (S j) -> chosen n = pol (run j) n.
Proof.
  intros j n In. unfold chosen, leaving.
  destruct (epsilon_smallest (passed n) (passed_dec n) (passes_all n)) as [k [Is Least]]. cbn [proj1_sig].
  assert (Most : k <= S j) by (apply Least; right; lia).
  assert (More : j < k).
  { destruct (le_lt_dec k j) as [Le|Lt]; [exfalso | exact Lt]. destruct Is as [Stop|Past].
    - pose proof (run_stays k Stop j Le) as A. pose proof (run_stays k Stop (S j) ltac:(lia)) as B.
      rewrite A, B in In. lia.
    - destruct (prefix j) as (_ & _ & Up). pose proof (rising_le j Up k j Le (le_n _)). lia. }
  replace k with (S j) by lia. reflexivity.
Qed.

Lemma along : forall k, exists x, seen_as (run k) x /\ reaches chosen x0 x.
Proof.
  induction k as [|k (x & Sn & R)]; [exists x0; exact (conj first (Reached _ _))|].
  exact (proj1 (advance chosen k x Sn R (heeds_chosen k))).
Qed.

Lemma ends_too : forall x, Acc (clos_trans X (after chosen)) x -> forall y, Acc below y -> forall k, run k = y ->
  seen_as y x -> reaches chosen x0 x -> Acc later y.
Proof.
  intros x A. induction A as [x _ IHx]. intros y B. induction B as [y _ IHy]. intros k Run Sn R. subst y.
  constructor. intros y' [e St].
  destruct (follows chosen k x e y' Sn R (heeds_chosen k) St) as [[Still' Less]|(fs & x' & NE & Course & Next & _)].
  - exact (IHy y' Less (S k) (run_step _ _ _ St) Still' R).
  - exact (IHx x' (course_after _ _ _ _ Course NE) y' (below_ends y') (S k) (run_step _ _ _ St) Next
             (course_reaches _ _ _ _ Course R)).
Qed.

(* One platform for the whole run of P. Every configuration P gets to is seen
   as one A reaches on it, and from each such one the next step of P is no step
   of A or the run of A that the platform gives. *)
Theorem adaptive : exists pi,
  Acc later y0 /\
  forall y, gets y0 y ->
    (exists x, seen_as y x /\ reaches pi x0 x) /\
    forall x e y', seen_as y x -> reaches pi x0 x -> stepP y = Some (e, y') ->
      (forall n, time y <= n < time y' -> pi n = pol y n) /\
      (silent y y' x \/ shown pi y e y' x).
Proof.
  exists chosen. split.
  - exact (ends_too x0 (Acc_clos_trans _ _ _ (ends chosen)) y0 (below_ends y0) 0 eq_refl first (Reached _ _)).
  - intros y G. destruct (gets_run y G) as [k <-]. split; [exact (along k)|].
    intros x e y' Sn R St. split.
    + intros n In. apply heeds_chosen. rewrite (run_step _ _ _ St). exact In.
    + exact (follows chosen k x e y' Sn R (heeds_chosen k) St).
Qed.

(* The same with the events: every run of P has its shadow on that platform. *)
Theorem adaptive_shadow : exists pi,
  Acc later y0 /\
  forall es y, walk y0 es y -> exists gs x, seen_as y x /\ reaches pi x0 x /\ shadow pi y0 x0 es gs y x.
Proof.
  destruct adaptive as (pi & Ends & All). exists pi. split; [exact Ends|].
  assert (From : forall y1 es y, walk y1 es y -> gets y0 y1 -> forall x1, seen_as y1 x1 -> reaches pi x0 x1 ->
            exists gs x, seen_as y x /\ reaches pi x0 x /\ shadow pi y1 x1 es gs y x).
  { intros y1 es y W. induction W as [y|y1 e y' es z St W IH]; intros G x1 Sn R.
    - exists [], x1. split; [exact Sn|]. split; [exact R | constructor].
    - destruct (proj2 (All _ G) x1 e y' Sn R St) as [Said [Quiet|(fs & x' & NE & Run & Next & Seen')]].
      + destruct (IH (Onward _ _ _ _ G St) x1 (proj1 Quiet) R) as (gs & x & Sx & Rx & Sh).
        exists gs, x. split; [exact Sx|]. split; [exact Rx|]. exact (Unseen pi _ _ _ _ _ _ _ _ St Quiet Sh).
      + destruct (IH (Onward _ _ _ _ G St) x' Next (course_reaches _ _ _ _ Run R)) as (gs & x & Sx & Rx & Sh).
        exists (fs ++ gs), x. split; [exact Sx|]. split; [exact Rx|].
        exact (Seen pi _ _ _ _ _ _ _ _ _ _ St NE Run Next Seen' Said Sh). }
  intros es y W. exact (From _ _ _ W (Got y0) x0 first (Reached _ _)).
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
Definition view (y : config) (x : nat * nat) : Prop := x = fst y.
Definition hour (y : config) : nat := fst (fst y).
Definition answer (y : config) (n : nat) : bool := snd (snd y).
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
  destruct (adaptive (nat * nat) bool bool fst stepA (fun _ => False) config unit stepP view hour answer waiting
    (fun _ _ _ => True)) with (y0 := (0, 2, (2, true)) : config) (x0 := (0, 2)) as (pi & Ends & All).
  - intros a [n f] e x' St. unfold stepA in St. cbn in St. destruct f as [|f]; [discriminate St|].
    injection St as _ <-. left. cbn. lia.
  - exact (wf_inverse_image config nat lt (fun y => fst (snd y)) lt_wf).
  - intros [[n f] cb] x ->. reflexivity.
  - intros pi es [[n f] [c b]] x e y' _ _ -> St. right. destruct c as [|c]; destruct f as [|f]; cbn in St.
    + discriminate St.
    + injection St as _ <-. right. exists [b], (S n, f). split; [discriminate|]. split; [|split; [reflexivity | exact I]].
      eapply Go; [reflexivity | constructor].
    + injection St as _ <-. left. split; [reflexivity | unfold waiting; cbn; lia].
    + injection St as _ <-. left. split; [reflexivity | unfold waiting; cbn; lia].
  - reflexivity.
  - intros pi. apply counts_down.
  - intros pi x _ Bad. exact Bad.
  - exists pi.
    assert (G2 : gets config unit stepP (0, 2, (2, true)) (0, 2, (0, true))).
    { eapply Onward; [eapply Onward; [apply Got|]|]; reflexivity. }
    assert (G5 : gets config unit stepP (0, 2, (2, true)) (1, 1, (0, false))).
    { eapply Onward; [eapply Onward; [eapply Onward; [exact G2|]|]|]; reflexivity. }
    destruct (All _ G2) as ((x2 & S2 & R2) & Each2). destruct (All _ G5) as ((x5 & S5 & R5) & Each5).
    split; [exact (proj1 (Each2 x2 tt (1, 1, (2, false)) S2 R2 eq_refl) 0 ltac:(cbn; lia))|].
    split; [exact (proj1 (Each5 x5 tt (2, 0, (2, true)) S5 R5 eq_refl) 1 ltac:(cbn; lia)) | exact Ends].
Qed.
End Example.
