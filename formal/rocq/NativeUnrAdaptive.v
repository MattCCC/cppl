(* A machine that settles its own questions, against one whose questions a
   platform settles.

   A is a machine with a platform. Its step reads the platform at one place
   only, the answer at the time (`clock`) of the configuration it is in:
   `stepA (pi (clock x)) x`. A step that leaves the time where it is, is the
   same step whatever the answer (`local`), and a step that depends on the
   answer moves the time on, so no answer is read at two steps. P is a machine
   with a step function and no platform. A step of P shows in A, through `abs`,
   either as no step at all, and then P gets smaller in a well-founded order so
   that it cannot go on unseen for ever, or as a run of one or more steps that A
   takes when the answers are `pol y`, which P reads off its own configuration
   (`simulated`). One step of P may stand for a whole operation of A: the step
   with which P leaves a function it ran from its text, say.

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

   `abs` and `pol` are functions of P's configuration. Where they need more
   than the machine holds, what an operation began with for instance, P is
   taken with that record added to its configurations.

   Under M7 (NativeUnrScope.m7): the host proven so far lets the platform
   choose what a library sequence finds, its spare capacity, its growth and
   each answer of the allocator. A host that runs the kernel's own container
   from its source has those as facts of its state. With A the proven host, P
   such a host, `abs` the reading of P's objects as the sequences they hold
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
(* The machine without one, how it is seen, and the answers it gives itself. *)
Variables Y EP : Type.
Variable stepP : Y -> option (EP * Y).
Variable abs : Y -> X.
Variable pol : Y -> nat -> Ans.
Variable below : Y -> Y -> Prop.
(* What holds of P as long as its steps are seen, and how an event of P stands
   to the events of A's run. Both are for the use of the theorem; neither is
   constrained here. *)
Variable kept : Y -> Prop.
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

(* The three ways a step of P stands to A. *)
Definition silent (y y' : Y) : Prop := abs y' = abs y /\ below y' y.
Definition shown (pi : nat -> Ans) (y : Y) (e : EP) (y' : Y) : Prop :=
  exists fs, fs <> [] /\ course pi (abs y) fs (abs y') /\ seen y e fs.
Definition doomed (y : Y) : Prop := exists fs x, course (pol y) (abs y) fs x /\ bad x.

(* A run of P beside the run of A on one platform: the events of the steps
   that show, in order. Where a step moved the time, the platform said at the
   times it passed what P said. *)
Inductive shadow (pi : nat -> Ans) : Y -> list EP -> list EA -> Y -> Prop :=
| Dark y : shadow pi y [] [] y
| Unseen y e y' es gs z : stepP y = Some (e, y') -> silent y y' -> shadow pi y' es gs z ->
    shadow pi y (e :: es) gs z
| Seen y e y' fs es gs z : stepP y = Some (e, y') -> fs <> [] -> course pi (abs y) fs (abs y') -> seen y e fs ->
    (forall n, clock (abs y) <= n < clock (abs y') -> pi n = pol y n) ->
    shadow pi y' es gs z -> shadow pi y (e :: es) (fs ++ gs) z.

Lemma course_app : forall pi x es y fs z, course pi x es y -> course pi y fs z -> course pi x (es ++ fs) z.
Proof.
  intros pi x es y fs z H G. induction H as [x|x e x' es y St _ IH]; [exact G|].
  cbn [app]. exact (Go pi _ _ _ _ _ St (IH G)).
Qed.
Lemma shadow_course : forall pi y es gs z, shadow pi y es gs z -> course pi (abs y) gs (abs z).
Proof.
  intros pi y es gs z H. induction H as [y|y e y' es gs z _ [Same _] _ IH|y e y' fs es gs z _ _ Run _ _ _ IH].
  - constructor.
  - rewrite <- Same. exact IH.
  - exact (course_app _ _ _ _ _ _ Run IH).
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
Lemma course_reaches : forall pi x fs x', course pi x fs x' -> reaches pi (abs y0) x -> reaches pi (abs y0) x'.
Proof.
  intros pi x fs x' H. induction H as [x|x e x1 es z St _ IH]; intros R; [exact R|].
  exact (IH (Further _ _ _ _ _ R St)).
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

(* A run of A from a configuration that some platform reaches is a run on every
   platform that says the same from that time on, and time does not go back. *)
Lemma course_above : forall a a' x fs x', course a x fs x' -> reaches a' (abs y0) x ->
  (forall n, clock x <= n -> a' n = a n) -> course a' x fs x' /\ clock x <= clock x'.
Proof.
  intros a a' x fs x' H. induction H as [x|x e x1 es z St _ IH]; intros R Same; [split; [constructor | lia]|].
  assert (St' : on a' x = Some (e, x1)) by (unfold on in *; rewrite (Same (clock x) (le_n _)); exact St).
  pose proof (Further _ _ _ _ _ R St') as R1. pose proof (safe _ _ R1) as Good.
  assert (Up : clock x <= clock x1).
  { unfold on in St. destruct (local _ _ _ _ St) as [Lt|[_ [Bad|Eq]]]; [lia | contradiction | lia]. }
  destruct (IH R1 ltac:(intros n L; apply Same; lia)) as [C Le]. split; [exact (Go a' _ _ _ _ _ St' C) | lia].
Qed.
Lemma course_rises : forall a a' x fs x', course a x fs x' -> reaches a' (abs y0) x -> clock x <= clock x'.
Proof.
  intros a a' x fs x' C R.
  refine (proj2 (course_above a (fun n => if n <? clock x then a' n else a n) x fs x' C _ _)).
  - apply (reaches_alike a'); [exact R|]. intros m L. destruct (Nat.ltb_spec m (clock x)); [reflexivity | lia].
  - intros n L. destruct (Nat.ltb_spec n (clock x)); [lia | reflexivity].
Qed.
(* It is also a run on every platform that says the same at the times it
   passes: the answers from its last time on have not been used. *)
Lemma course_within : forall a a' x fs x', course a x fs x' -> reaches a' (abs y0) x ->
  (forall n, clock x <= n < clock x' -> a' n = a n) -> course a' x fs x'.
Proof.
  intros a a' x fs x' H. induction H as [x|x e x1 es z St Rest IH]; intros R Same; [constructor|].
  assert (St' : on a' x = Some (e, x1)).
  { unfold on in *. destruct (local _ _ _ _ St) as [Lt|[Free _]]; [|apply Free].
    rewrite Same; [exact St|]. split; [lia|].
    assert (R1 : reaches (fun n => if n <? clock x then a' n else a n) (abs y0) x1).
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
Lemma follows : forall pi k e y', kept (run k) -> reaches pi (abs y0) (abs (run k)) ->
  (forall n, time k <= n < time (S k) -> pi n = pol (run k) n) -> stepP (run k) = Some (e, y') ->
  kept y' /\ (silent (run k) y' \/ shown pi (run k) e y').
Proof.
  intros pi k e y' K R Heed St.
  destruct (simulated _ _ _ K St) as [(fs & x & Wrong & Bad)|[K' [Quiet|(fs & NE & Run & Seen')]]].
  - exfalso. set (pi' := fun n => if n <? time k then pi n else pol (run k) n).
    assert (R' : reaches pi' (abs y0) (abs (run k))).
    { apply (reaches_alike pi); [exact R|]. intros m L. unfold pi'. destruct (Nat.ltb_spec m (time k)); [reflexivity | lia]. }
    destruct (course_above _ pi' _ _ _ Wrong R') as [C _].
    { intros n L. unfold pi'. destruct (Nat.ltb_spec n (time k)); [lia | reflexivity]. }
    exact (safe pi' x (course_reaches _ _ _ _ C R') Bad).
  - split; [exact K' | left; exact Quiet].
  - split; [exact K'|right]. exists fs. split; [exact NE|]. split; [|exact Seen'].
    apply (course_within (pol (run k))); [exact Run | exact R|].
    intros n L. apply Heed. rewrite (run_step _ _ _ St). exact L.
Qed.

Lemma advance : forall pi k, kept (run k) -> reaches pi (abs y0) (abs (run k)) ->
  (forall n, time k <= n < time (S k) -> pi n = pol (run k) n) ->
  kept (run (S k)) /\ reaches pi (abs y0) (abs (run (S k))) /\ time k <= time (S k).
Proof.
  intros pi k K R Heed. destruct (stepP (run k)) as [[e y']|] eqn:St.
  - destruct (follows pi k e y' K R Heed St) as [K' Shape]. rewrite (run_step _ _ _ St).
    split; [exact K'|]. destruct Shape as [[Same _]|(fs & _ & Run & _)].
    + rewrite Same. split; [exact R | lia].
    + split; [exact (course_reaches _ _ _ _ Run R) | exact (course_rises _ _ _ _ _ Run R)].
  - rewrite (run_stop _ St). split; [exact K|]. split; [exact R | lia].
Qed.

(* The answers of the first k steps, each at the times its step passed. The
   time never goes back, so no later answer takes the place of an earlier one. *)
Fixpoint table (k : nat) : nat -> Ans :=
  match k with
  | 0 => pol y0
  | S j => fun n => if andb (time j <=? n) (n <? time (S j)) then pol (run j) n else table j n
  end.
Lemma table_in : forall k n, time k <= n < time (S k) -> table (S k) n = pol (run k) n.
Proof.
  intros k n H. cbn [table]. destruct (Nat.leb_spec (time k) n), (Nat.ltb_spec n (time (S k))); cbn [andb];
    first [reflexivity | exfalso; lia].
Qed.
Lemma table_out : forall k n, ~ (time k <= n < time (S k)) -> table (S k) n = table k n.
Proof.
  intros k n H. cbn [table]. destruct (Nat.leb_spec (time k) n), (Nat.ltb_spec n (time (S k))); cbn [andb];
    first [reflexivity | exfalso; lia].
Qed.
Definition heeds (pi : nat -> Ans) (k : nat) : Prop :=
  forall j, j < k -> forall n, time j <= n < time (S j) -> pi n = pol (run j) n.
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
  - assert (R' : reaches (table (S k)) (abs y0) (abs (run k))).
    { apply (reaches_alike (table k)); [exact R|]. intros m L. apply table_out. lia. }
    destruct (advance _ k K R' (table_in k)) as (K' & R'' & Le).
    split; [|split; [exact K'|split; [exact R''|]]].
    + intros j L n In. destruct (Nat.eq_dec j k) as [->|N]; [exact (table_in k n In)|].
      rewrite table_out; [apply Heeds; [lia | exact In]|].
      pose proof (rising_le k Up (S j) k ltac:(lia) (le_n _)). lia.
    + intros j L. destruct (Nat.eq_dec j k) as [->|N]; [exact Le | apply Up; lia].
Qed.

(* P does not stay at one time for ever. While it stays, the runs of A it
   shows are the same on every platform, so they are runs on a platform that
   has the earlier answers, and on that one A ends. *)
Lemma waits : forall pi x, Acc (clos_trans X (after pi)) x -> forall y, Acc below y -> forall k, run k = y ->
  abs y = x -> heeds pi k -> reaches pi (abs y0) x ->
  exists k', stepP (run k') = None \/ clock x < time k'.
Proof.
  intros pi x A. induction A as [x _ IHx]. intros y B. induction B as [y _ IHy].
  intros k Run Abs Heeds R. subst y x.
  destruct (stepP (run k)) as [[e y']|] eqn:St; [|exists k; left; exact St].
  destruct (lt_dec (time k) (time (S k))) as [Lt|Ge]; [exists (S k); right; exact Lt|].
  destruct (prefix k) as (_ & K & _ & _).
  assert (Heeds' : heeds pi (S k)).
  { intros j L n In. destruct (Nat.eq_dec j k) as [->|N]; [lia | apply Heeds; [lia | exact In]]. }
  destruct (follows pi k e y' K R ltac:(intros; lia) St) as [_ [[Same Less]|(fs & NE & Course & _)]].
  - exact (IHy y' Less (S k) (run_step _ _ _ St) Same Heeds' R).
  - pose proof (course_rises _ _ _ _ _ Course R) as Up.
    destruct (IHx (abs y') (course_after _ _ _ _ Course NE) y' (below_ends y') (S k) (run_step _ _ _ St) eq_refl
                Heeds' (course_reaches _ _ _ _ Course R)) as [k' [Stop|Lt]];
      exists k'; [left; exact Stop | right; lia].
Qed.

Lemma passes : forall n, exists k, stepP (run k) = None \/ n <= time k.
Proof.
  induction n as [|n [k [Stop|Le]]]; [exists 0; right; lia | exists k; left; exact Stop |].
  destruct (le_lt_dec (S n) (time k)) as [Far|Near]; [exists k; right; exact Far|].
  destruct (prefix k) as (Heeds & _ & R & _).
  destruct (waits (table k) (abs (run k)) (Acc_clos_trans _ _ _ (reaches_ends _ _ R)) (run k) (below_ends _) k
              eq_refl eq_refl Heeds R) as [k' [Stop|Lt]]; exists k'; [left; exact Stop | right; lia].
Qed.

(* The platform: at a time n, what P said for n at the step with which it left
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
Definition chosen (n : nat) : Ans := pol (run (pred (leaving n))) n.

Lemma heeds_chosen : forall j n, time j <= n < time (S j) -> chosen n = pol (run j) n.
Proof.
  intros j n In. unfold chosen, leaving.
  destruct (epsilon_smallest (passed n) (passed_dec n) (passes_all n)) as [k [Is Least]]. cbn [proj1_sig].
  assert (Most : k <= S j) by (apply Least; right; lia).
  assert (More : j < k).
  { destruct (le_lt_dec k j) as [Le|Lt]; [exfalso | exact Lt]. destruct Is as [Stop|Past].
    - pose proof (run_stays k Stop j Le) as A. pose proof (run_stays k Stop (S j) ltac:(lia)) as B.
      rewrite A, B in In. lia.
    - destruct (prefix j) as (_ & _ & _ & Up). pose proof (rising_le j Up k j Le (le_n _)). lia. }
  replace k with (S j) by lia. reflexivity.
Qed.

Lemma along : forall k, kept (run k) /\ reaches chosen (abs y0) (abs (run k)).
Proof.
  induction k as [|k [K R]]; [split; [exact kept_first | constructor]|].
  destruct (advance chosen k K R (heeds_chosen k)) as (K' & R' & _). exact (conj K' R').
Qed.

Lemma ends_too : forall x, Acc (clos_trans X (after chosen)) x -> forall y, Acc below y -> forall k, run k = y ->
  abs y = x -> Acc later y.
Proof.
  intros x A. induction A as [x _ IHx]. intros y B. induction B as [y _ IHy]. intros k Run Abs. subst y x.
  constructor. intros y' [e St]. destruct (along k) as [K R].
  destruct (follows chosen k e y' K R (heeds_chosen k) St) as [_ [[Same Less]|(fs & NE & Course & _)]].
  - exact (IHy y' Less (S k) (run_step _ _ _ St) Same).
  - exact (IHx (abs y') (course_after _ _ _ _ Course NE) y' (below_ends y') (S k) (run_step _ _ _ St) eq_refl).
Qed.

(* One platform for the whole run of P. *)
Theorem adaptive : exists pi,
  Acc later y0 /\
  forall y, gets y0 y ->
    kept y /\ reaches pi (abs y0) (abs y) /\
    forall e y', stepP y = Some (e, y') ->
      (forall n, clock (abs y) <= n < clock (abs y') -> pi n = pol y n) /\
      (silent y y' \/ shown pi y e y').
Proof.
  exists chosen. split.
  - exact (ends_too (abs y0) (Acc_clos_trans _ _ _ (ends chosen)) y0 (below_ends y0) 0 eq_refl eq_refl).
  - intros y G. destruct (gets_run y G) as [k <-]. destruct (along k) as [K R].
    split; [exact K|]. split; [exact R|]. intros e y' St. split.
    + intros n In. apply heeds_chosen. rewrite (run_step _ _ _ St). exact In.
    + exact (proj2 (follows chosen k e y' K R (heeds_chosen k) St)).
Qed.

(* The same with the events: every run of P has its shadow on that platform. *)
Theorem adaptive_shadow : exists pi,
  Acc later y0 /\
  forall es y, walk y0 es y -> kept y /\ exists gs, shadow pi y0 es gs y.
Proof.
  destruct adaptive as (pi & Ends & All). exists pi. split; [exact Ends|].
  assert (From : forall y1 es y, walk y1 es y -> gets y0 y1 -> gets y0 y /\ exists gs, shadow pi y1 es gs y).
  { intros y1 es y W. induction W as [y|y1 e y' es z St W IH]; intros G.
    - split; [exact G | exists []; constructor].
    - destruct (IH (Onward _ _ _ _ G St)) as [G' [gs Sh]]. split; [exact G'|].
      destruct (All _ G) as (_ & _ & Each). destruct (Each _ _ St) as [Said [Quiet|(fs & NE & Run & Seen')]].
      + exists gs. exact (Unseen pi _ _ _ _ _ _ St Quiet Sh).
      + exists (fs ++ gs). exact (Seen pi _ _ _ _ _ _ _ St NE Run Seen' Said Sh). }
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
  destruct (adaptive (nat * nat) bool bool fst stepA (fun _ => False) config unit stepP seen_as answer waiting
    (fun _ => True) (fun _ _ _ => True)) with (y0 := (0, 2, (2, true)) : config) as (pi & Ends & All).
  - intros a [n f] e x' St. unfold stepA in St. cbn in St. destruct f as [|f]; [discriminate St|].
    injection St as _ <-. left. cbn. lia.
  - exact (wf_inverse_image config nat lt (fun y => fst (snd y)) lt_wf).
  - intros [[n f] [c b]] e y' _ St. right. split; [exact I|]. destruct c as [|c]; destruct f as [|f]; cbn in St.
    + discriminate St.
    + injection St as _ <-. right. exists [b]. split; [discriminate|]. split; [|exact I].
      eapply Go; [reflexivity | constructor].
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
    split; [exact (proj1 (Each2 tt (1, 1, (2, false)) eq_refl) 0 ltac:(cbn; lia))|].
    split; [exact (proj1 (Each5 tt (2, 0, (2, true)) eq_refl) 1 ltac:(cbn; lia)) | exact Ends].
Qed.
End Example.
