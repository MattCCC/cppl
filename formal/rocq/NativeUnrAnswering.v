(* The refinement theorem for a host that settles itself what a platform
   settles for the host of NativeUnrHost.

   P is a machine without the answers of a library: what a sequence finds when
   it grows is a fact of P's state, the text of the kernel's own container run
   step by step, say. Client code it runs as NativeUnrMachine does, so P is
   seen as that machine (A, `stepping i`) under the answers P reads off its own
   configuration, in the sense of NativeUnrAdaptive.

   The statement to prove, NativeUnrScope.m7, speaks of the platform of the
   invocation that a start shows: an exception must be one that this platform
   gives at a request of this run, and Context::define must end as the model
   ends on it. For P that platform is known only when its run is over. So a
   start of the host carries it as a label: `Calling i sigma pi` is the call i
   with the picks sigma, shown as the call on the platform that has the ABI of
   i and says pi (`answered i pi`). No transition reads the label. A start
   exists for the labels that match the run (`matching`): P ends, and all of
   its run is the run of A under pi.

   Nothing is left out by that. `every_start_labelled`: a call that owes what
   a caller of NativeUnrHost owes, on a Context made by any runs of P, has a
   label, whatever the picks; NativeUnrAdaptive.adaptive finds it, from
   NativeUnrEveryPlatform.call_paces. `every_call_refined` is the theorem read
   without labels.

   What is asked of P, all of it premises of the section and proved of no
   machine here:
   - `simulated`, `timed`, `below_ends`, `first`: the premises of the lemma;
   - `kept`: A does not get to a configuration in `strays`. P may be stricter
     than A where client code does to a container what its class does not
     offer. That the kernel's text does no such thing is a fact about that
     text and stays to be proved where P is given;
   - `fit`: what a platform must meet for P to be seen as A at all. It is a
     premise of every start and of nothing else;
   - an exit of P is A's, P stops nowhere else, an event of P that is a Fault
     shows as a lost configuration of A, and a request that A's platform
     refuses is one P made (`traced`, `cause_seen`). *)
From Stdlib Require Import List ZArith Bool Arith Lia Wellfounded.
From CppL Require Import NativeUnrTarget NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelEncoding NativeKernelRepresentation NativeKernelImageStorage NativeKernelPublicStack
  NativeKernelArgumentOwners NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations NativeKernelAdmittedContexts
  NativeKernelOpenCaller NativeUnrProgress NativeUnrMachine NativeUnrCheck NativeUnrGap NativeUnrCompose NativeUnrHistory NativeUnrScope NativeUnrWitness
  NativeUnrHost NativeUnrCalls NativeUnrContexts NativeUnrAdaptive NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrClosed.
Import ListNotations.
Local Open Scope nat_scope.

(* ------------------------------------------------------------------------ *)
(* A call on the platform that says pi is the same call.                     *)

Lemma stepping_answered : forall i pi, stepping (answered i pi) = stepping i.
Proof. intros [c im|x|c im|x] pi; reflexivity. Qed.
Lemma begun_answered : forall i pi sigma, begun (answered i pi) sigma = begun i sigma.
Proof. intros [c im|x|c im|x] pi sigma; reflexivity. Qed.
Lemma symbol_answered : forall i pi, symbol (answered i pi) = symbol i.
Proof. intros [c im|x|c im|x] pi; reflexivity. Qed.
Lemma owed_every : forall i pi, owed i -> owed (answered i pi).
Proof. intros [c im|x|c im|x] pi O; exact O. Qed.
Lemma ready_back : forall i pi, ready (answered i pi) -> ready i.
Proof.
  intros [c im|x|c im|x] pi; cbn [answered ready].
  - intros (B & A1 & A2 & A3 & A4 & R1 & R2 & R3 & R4).
    exact (conj B (conj A1 (conj A2 (conj A3 (conj A4 (conj R1 (conj R2 (conj R3 R4)))))))).
  - intros (B & F & A & Arg & Apart & H1 & H2). exact (conj B (conj F (conj A (conj Arg (conj Apart (conj H1 H2)))))).
  - intros [(B & A1 & A2 & A3 & A4 & R1 & R2 & R3 & R4) Gap].
    exact (conj (conj B (conj A1 (conj A2 (conj A3 (conj A4 (conj R1 (conj R2 (conj R3 R4)))))))) Gap).
  - intros [(B & F & A & Arg & Apart & H1 & H2) Gap]. exact (conj (conj B (conj F (conj A (conj Arg (conj Apart (conj H1 H2)))))) Gap).
Qed.
Lemma answered_ends : forall i pi P o, ends (answered i pi) P o ->
  leads (replying (environment i) pi) (entered captured) (opened captured) P (launched i (symbol i)) (Stopped o).
Proof. intros [c im|x|c im|x] pi P o L; exact L. Qed.

(* The definitions of the Context a call is given. *)
Definition given (i : invocation) : list definition :=
  match i with
  | Check c _ => definitions c
  | Define x => context_definitions x
  | CheckGap c _ => open_definitions c
  | DefineGap x => open_held x
  end.
Lemma inputs_ready : forall i, step_inputs i -> ready i.
Proof.
  intros [c im|x|c im|x] R; [exact R | exact (represented_from_inputs built_admitted (Define x) R) | exact R |
    exact (represented_from_inputs built_admitted (DefineGap x) R)].
Qed.
Lemma owed_ready : forall i, owed i -> define_builds (given i) -> ready i.
Proof.
  intros i O B. pose proof (owed_physical i O) as Raw. destruct i as [c im|x|c im|x]; cbn [given] in B.
  - exact (caller_supplied c im (proj1 Raw)).
  - exact (represented_from_inputs built_admitted (Define x) (conj (proj1 Raw) (conj B (proj2 Raw)))).
  - exact (conj (open_caller_supplied c im (proj1 Raw)) (proj1 (proj2 Raw))).
  - exact (represented_from_inputs built_admitted (DefineGap x) (conj (proj1 Raw) (conj (proj1 (proj2 Raw)) (conj B (proj2 (proj2 Raw)))))).
Qed.

(* A run that ends, against what every run does. *)
Lemma run_meets : forall E enter open (P : list event -> Prop) x o o' gs,
  leads E enter open P x (Stopped o') -> runs E enter open x gs (Stopped o) -> o = o' /\ P gs.
Proof.
  intros E enter open P x o o' gs L R.
  destruct (leads_run _ _ _ _ _ _ (leads_along _ _ _ _ _ _ L gs (Stopped o) R)) as (rest & Left & Good).
  destruct (stopped_rests _ _ _ _ _ _ Left) as [-> Same]. rewrite app_nil_r in Good.
  injection Same as <-. split; [reflexivity | exact Good].
Qed.
Lemma caused_more : forall E before es after x, caused E es x -> caused E (before ++ es ++ after) x.
Proof.
  intros E before es after x (op & part & ds & In' & Said). exists op, part, ds.
  split; [apply in_or_app; right; apply in_or_app; left; exact In' | exact Said].
Qed.

Section Answering.
(* The machine that answers itself: its step, the outcome it shows, and where a
   caller enters it. *)
Variable Y : Type.
Variable stepP : Y -> option (event * Y).
Variable exitP : Y -> option (outcome state rv).
Variable initial : invocation -> (nat -> nat) -> Y.
(* How it is seen as the machine with a platform, as in NativeUnrAdaptive. *)
Variable seen_as : invocation -> Y -> drawing -> Prop.
Variable time : Y -> nat.
Variable pol : Y -> nat -> reply.
Variable below : Y -> Y -> Prop.
Variable seen : Y -> event -> list event -> Prop.
(* What the machine with a platform must not do for P to follow it, the
   platforms P is defined on, and what P's events so far hold where it is. *)
Variable strays : drawing -> Prop.
Variable fit : platform -> Prop.
Variable traced : Y -> list event -> Prop.

Definition amiss (d : drawing) : Prop := lost d \/ strays d.

Local Abbreviation walks := (walk Y event stepP).
Local Abbreviation course_of i := (course drawing reply event count (stepping i)).
Local Abbreviation reached i := (reaches drawing reply event count (stepping i)).
Local Abbreviation beside i := (shadow drawing reply event count (stepping i) Y event stepP (seen_as i) time pol below seen).

Hypothesis below_ends : well_founded below.
Hypothesis timed : forall i y d, seen_as i y d -> count d = time y.
Hypothesis simulated : forall i sigma, ready i -> forall pi es y d e y',
  walks (initial i sigma) es y -> reached i pi (begun i sigma) d ->
  seen_as i y d -> stepP y = Some (e, y') ->
  doomed drawing reply event count (stepping i) amiss Y pol y d \/
  silent drawing Y (seen_as i) below y y' d \/
  shown drawing reply event count (stepping i) Y event (seen_as i) seen (pol y) y e y' d.
Hypothesis first : forall i sigma, owed i -> fit (environment i) -> seen_as i (initial i sigma) (begun i sigma).
Hypothesis kept : forall i sigma pi d, ready i -> reached i pi (begun i sigma) d -> ~ strays d.
(* The outcomes. *)
Hypothesis exit_last : forall y o, exitP y = Some o -> stepP y = None.
Hypothesis stops_exit : forall i sigma pi es y d, ready i ->
  walks (initial i sigma) es y -> seen_as i y d -> reached i pi (begun i sigma) d ->
  stepP y = None -> exists o, exitP y = Some o.
Hypothesis exits_seen : forall i y d o, seen_as i y d -> exitP y = Some o -> snd d = Stopped o.
(* The events. *)
Hypothesis sound : forall i y e y' d', stepP y = Some (e, y') -> seen_as i y' d' -> ~ lost d' -> defined e.
Hypothesis traced_first : forall i sigma, traced (initial i sigma) [].
Hypothesis traced_step : forall y es e y', traced y es -> stepP y = Some (e, y') -> traced y' (es ++ [e]).
Hypothesis cause_seen : forall i pi y es e y' d fs d' x,
  traced y es -> seen_as i y d -> stepP y = Some (e, y') -> seen y e fs -> course_of i pi d fs d' ->
  (forall n, time y <= n < time y' -> pi n = pol y n) ->
  caused (replying (environment i) pi) fs x -> caused (replying (environment i) pi) (es ++ [e]) x.

(* ------------------------------------------------------------------------ *)
(* The platform of a run.                                                    *)

(* pi matches the run of the call i with the picks sigma: the run ends, and
   beside it goes the run of A under pi. *)
Definition matching (i : invocation) (sigma : nat -> nat) (pi : nat -> reply) : Prop :=
  Acc (later Y event stepP) (initial i sigma) /\
  forall es y, walks (initial i sigma) es y -> exists gs d,
    seen_as i y d /\ reached i pi (begun i sigma) d /\ beside i pi (initial i sigma) (begun i sigma) es gs y d.

Lemma local : forall i a d e d', stepping i a d = Some (e, d') ->
  count d < count d' \/ ((forall b, stepping i b d = Some (e, d')) /\ (amiss d' \/ count d' = count d)).
Proof.
  intros i a d e d' St. destruct (pace_local _ _ _ a d e d' St) as [Up|[Same [L|Eq]]].
  - left. exact Up.
  - right. split; [exact Same | left; left; exact L].
  - right. split; [exact Same | right; exact Eq].
Qed.

(* Every call that may be made has one. *)
Theorem label_exists : forall i sigma, owed i -> fit (environment i) -> ready i -> exists pi, matching i sigma pi.
Proof.
  intros i sigma O F R.
  refine (adaptive_shadow drawing reply event count (stepping i) amiss Y event stepP (seen_as i) time pol below seen
    (local i) below_ends (timed i) (initial i sigma) (begun i sigma) (simulated i sigma R) (first i sigma O F)
    (fun pi => proj1 (call_paces i sigma R pi)) _).
  intros pi d Re [L|S]; [exact (proj2 (call_paces i sigma R pi) d Re L) | exact (kept i sigma pi d R Re S)].
Qed.

(* ------------------------------------------------------------------------ *)
(* The host.                                                                 *)

Inductive stage : Type :=
| Calling (i : invocation) (sigma : nat -> nat) (pi : nat -> reply)
| Within (y : Y).

(* The Contexts there are: as in NativeUnrHost, made by runs of this machine. *)
Inductive made_here : value -> Prop :=
| Fresh : made_here (enc_context [] None)
| Extended x sigma pi es y o t v :
    made_here (context_before x) -> owed (Define x) -> fit (environment (Define x)) -> matching (Define x) sigma pi ->
    walks (initial (Define x) sigma) es y -> exitP y = Some o ->
    final_store o = Some t -> fetch (memory t) (context_place x) = Some v -> made_here v
| Declined x sigma pi es y o t v :
    made_here (open_context_before x) -> owed (DefineGap x) -> fit (environment (DefineGap x)) -> matching (DefineGap x) sigma pi ->
    walks (initial (DefineGap x) sigma) es y -> exitP y = Some o ->
    final_store o = Some t -> fetch (memory t) (open_context_place x) = Some v -> made_here v.

Definition enters (octets : list (list N * list N)) (f : positive) (s : stage) : Prop :=
  exists checker i sigma pi, load_dispatch octets = Some (captured, checker) /\ entry captured i = Some f /\
    owed i /\ fit (environment i) /\ made_here (context_given i) /\ matching i sigma pi /\ s = Calling i sigma pi.
Definition goes (s : stage) (e : event) (t : stage) : Prop :=
  match s with
  | Calling i sigma _ => e = Action Control /\ t = Within (initial i sigma)
  | Within y => exists y', stepP y = Some (e, y') /\ t = Within y'
  end.

Definition answering_host : semantics := {|
  configuration := stage;
  start := enters;
  observe_arguments := fun s => match s with Calling i _ pi => Some (answered i pi) | Within _ => None end;
  transition := goes;
  observe_exit := fun s => match s with Within y => exitP y | Calling _ _ _ => None end |}.

Lemma goes_once : forall s e t e' t', transition answering_host s e t -> transition answering_host s e' t' -> e = e' /\ t = t'.
Proof.
  intros [i sigma pi|y] e t e' t'; cbn [transition answering_host goes].
  - intros [-> ->] [-> ->]. split; reflexivity.
  - intros (z & St & ->) (z' & St' & ->). rewrite St in St'. injection St' as -> ->. split; reflexivity.
Qed.
Lemma exit_ends : forall s o t, observe_exit answering_host s = Some o -> ~ successor answering_host t s.
Proof.
  intros [i sigma pi|y] o t Exit; [discriminate Exit|]. intros [e (z & St & _)].
  cbn [observe_exit answering_host] in Exit. rewrite (exit_last y o Exit) in St. discriminate St.
Qed.
Lemma walk_path : forall y es z, walks y es z -> NativeUnrTarget.path answering_host (Within y) es (Within z).
Proof.
  intros y es z W. induction W as [y|y e y' es z St _ IH]; [constructor|].
  econstructor; [|exact IH]. exists y'. split; [exact St | reflexivity].
Qed.
Lemma call_path : forall i sigma pi es y, walks (initial i sigma) es y ->
  NativeUnrTarget.path answering_host (Calling i sigma pi) (Action Control :: es) (Within y).
Proof. intros i sigma pi es y W. econstructor; [split; reflexivity | exact (walk_path _ _ _ W)]. Qed.
(* A run that ends has a last configuration. *)
Lemma finishes : forall y, Acc (later Y event stepP) y -> exists es z, walks y es z /\ stepP z = None.
Proof.
  intros y A. induction A as [y _ IH]. destruct (stepP y) as [[e y']|] eqn:St.
  - destruct (IH y' (ex_intro _ e St)) as (es & z & W & Stop). exists (e :: es), z.
    split; [exact (Move Y event stepP y e y' es z St W) | exact Stop].
  - exists [], y. split; [constructor | exact St].
Qed.

(* ------------------------------------------------------------------------ *)
(* What the run of A beside it says of the run of P.                         *)

Lemma course_reached : forall i pi d0 d fs d', course_of i pi d fs d' -> reached i pi d0 d -> reached i pi d0 d'.
Proof.
  intros i pi d0 d fs d' C. induction C as [d|d e d1 es z St _ IH]; intros R; [exact R|].
  exact (IH (Further _ _ _ _ _ _ _ _ _ _ R St)).
Qed.
(* No event of P is a Fault where A reaches nothing lost. *)
Lemma beside_defined : forall i pi d0 y d es gs z w, beside i pi y d es gs z w -> reached i pi d0 d ->
  (forall x, reached i pi d0 x -> ~ lost x) -> Forall defined es.
Proof.
  intros i pi d0 y d es gs z w Sh Safe'. revert Safe'.
  induction Sh as [y d|y d e y' es gs z w St [Sn' _] _ IH|y d e y' d' fs es gs z w St _ Run Next _ _ _ IH]; intros Re Safe.
  - constructor.
  - constructor; [exact (sound i y e y' d St Sn' (Safe d Re)) | exact (IH Re Safe)].
  - pose proof (course_reached i pi d0 d fs d' Run Re) as Re'.
    constructor; [exact (sound i y e y' d' St Next (Safe d' Re')) | exact (IH Re' Safe)].
Qed.
(* A request that the platform of A refuses is one that P made. *)
Lemma beside_caused : forall i pi y d es gs z w, beside i pi y d es gs z w ->
  forall before, traced y before -> seen_as i y d ->
  forall x, caused (replying (environment i) pi) gs x -> caused (replying (environment i) pi) (before ++ es) x.
Proof.
  intros i pi y d es gs z w Sh.
  induction Sh as [y d|y d e y' es gs z w St [Sn' _] _ IH|y d e y' d' fs es gs z w St _ Run Next Seen' Said _ IH];
    intros before Tr Sn x Cause.
  - destruct Cause as (op & part & ds & [] & _).
  - replace (before ++ e :: es) with ((before ++ [e]) ++ es) by (rewrite <- app_assoc; reflexivity).
    exact (IH _ (traced_step y before e y' Tr St) Sn' x Cause).
  - replace (before ++ e :: es) with ((before ++ [e]) ++ es) by (rewrite <- app_assoc; reflexivity).
    destruct Cause as (op & part & ds & In' & Said'). apply in_app_or in In' as [Here|There].
    + pose proof (cause_seen i pi y before e y' d fs d' x Tr Sn St Seen' Run Said (ex_intro _ op (ex_intro _ part
        (ex_intro _ ds (conj Here Said'))))) as Now.
      pose proof (caused_more _ [] _ es x Now) as More. exact More.
    + exact (IH _ (traced_step y before e y' Tr St) Next x (ex_intro _ op (ex_intro _ part (ex_intro _ ds (conj There Said'))))).
Qed.

(* ------------------------------------------------------------------------ *)
(* The two rules of NativeUnrHistory.                                        *)

Theorem answering_simulated : native_transition_simulation answering_host.
Proof.
  intros j s (checker & i & sigma & pi & _ & _ & O & F & _ & [Ends All] & ->) Args Ready.
  cbn [observe_arguments answering_host] in Args. injection Args as <-.
  pose proof (inputs_ready _ Ready) as Rj. pose proof (ready_back i pi Rj) as Ri.
  destruct (finishes _ Ends) as (es & y & W & Stop). destruct (All es y W) as (gs & d & Sn & Re & Sh).
  destruct (stops_exit i sigma pi es y d Ri W Sn Re Stop) as [o Exit]. pose proof (exits_seen i y d o Sn Exit) as Last.
  (* The run of A beside it is a run of the call as it is shown. *)
  pose proof (course_runs _ _ _ _ _ _ _ (shadow_course _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Sh)) as Run.
  rewrite Last in Run. cbn [begun snd] in Run.
  assert (Safe : forall x, reached i pi (begun i sigma) x -> ~ lost x).
  { intros x Rx. pose proof (proj2 (call_paces (answered i pi) sigma Rj pi) x) as Sf.
    rewrite stepping_answered, begun_answered in Sf. exact (Sf Rx). }
  pose proof (beside_defined i pi (begun i sigma) _ _ _ _ _ _ Sh (Reached _ _ _ _ _ _ _) Safe) as Defined.
  pose proof (beside_caused i pi _ _ _ _ _ _ Sh [] (traced_first i sigma) (first i sigma O F)) as Causes. cbn [app] in Causes.
  assert (Later : forall x, caused (replying (environment i) pi) gs x ->
            caused (replying (environment i) pi) (Action Control :: es) x).
  { intros x C. pose proof (caused_more _ [Action Control] _ [] x (Causes x C)) as More.
    rewrite app_nil_r in More. exact More. }
  refine (NativeUnrClosed.follows answering_host goes_once exit_ends (boundary (answered i pi)) _ _ _ o
    (call_path i sigma pi es y W) Exit (Forall_cons (Action Control) (I : defined (Action Control)) Defined) _).
  destruct i as [c im|x|c im|x]; cbn [answered] in *.
  - destruct (check_ends _ im Rj) as (o' & L). destruct (run_meets _ _ _ _ _ _ _ _ (answered_ends (Check c im) pi _ _ L) Run) as [<- Good].
    cbn [boundary]. destruct o as [t r|t e| |]; try contradiction; [exact Good|].
    destruct Good as [Store Cause]. split; [exact Store | exact (Later e Cause)].
  - destruct (define_ends _ Rj) as (o' & L & _).
    destruct (run_meets _ _ _ _ _ _ _ _ (answered_ends (Define x) pi _ _ L) Run) as [<- [Ran Cause]].
    split; [exact Ran|]. destruct o as [t r|t e| |]; try exact I. exact (Later e Cause).
  - destruct (check_gap_ends _ im (proj1 Rj) (proj2 Rj)) as (o' & L).
    destruct (run_meets _ _ _ _ _ _ _ _ (answered_ends (CheckGap c im) pi _ _ L) Run) as [<- Good].
    cbn [boundary]. destruct o as [t r|t e| |]; try contradiction; [exact Good|].
    destruct Good as [Store Cause]. split; [exact Store | exact (Later e Cause)].
  - destruct (define_gap_ends _ (proj1 Rj) (proj2 Rj)) as (o' & L).
    destruct (run_meets _ _ _ _ _ _ _ _ (answered_ends (DefineGap x) pi _ _ L) Run) as [<- [Left Cause]].
    split; [exact Left|]. destruct o as [t r|t e| |]; try exact I. exact (Later e Cause).
Qed.

(* How a Context was made is its history of calls of this host. *)
Lemma made_history : forall v, made_here v -> forall ds token, v = enc_context ds token -> ancestry answering_host ds token.
Proof.
  intros v M. induction M as [|x sigma pi es y o t v M IH O F Match W Exit Store Read|x sigma pi es y o t v M IH O F Match W Exit Store Read];
    intros ds token E.
  - destruct (context_unique _ _ _ _ E) as [<- <-]. constructor.
  - subst v.
    refine (After answering_host (on_host x (replying (host x) pi)) (Calling (Define x) sigma pi) (Action Control :: es)
      (Within y) o t ds token (IH _ _ eq_refl) _ eq_refl (call_path (Define x) sigma pi es y W) Exit Store Read).
    exists entry_point, (Define x), sigma, pi.
    exact (conj dispatch_exact (conj (entries_found (Define x)) (conj O (conj F (conj M (conj Match eq_refl)))))).
  - subst v.
    refine (AfterGap answering_host (open_on_host x (replying (open_host x) pi)) (Calling (DefineGap x) sigma pi) (Action Control :: es)
      (Within y) o t ds token (IH _ _ eq_refl) _ eq_refl (call_path (DefineGap x) sigma pi es y W) Exit Store Read).
    exists entry_point, (DefineGap x), sigma, pi.
    exact (conj dispatch_exact (conj (entries_found (DefineGap x)) (conj O (conj F (conj M (conj Match eq_refl)))))).
Qed.

(* The platform both witnesses are on is one P is defined on. *)
Hypothesis fits_check : fit (machine sample).
Hypothesis fits_define : fit (host offer).

Lemma may_enter : forall i sigma pi, owed i -> fit (environment i) -> made_here (context_given i) -> matching i sigma pi ->
  start answering_host source_octets (symbol i) (Calling i sigma pi).
Proof.
  intros i sigma pi O F M Match. exists entry_point, i, sigma, pi.
  exact (conj dispatch_exact (conj (entries_found i) (conj O (conj F (conj M (conj Match eq_refl)))))).
Qed.

Theorem answering_entered : native_entry_contract answering_host.
Proof.
  intros f Public. split.
  - destruct Public as [->| ->].
    + destruct sample_input as [im (Image & _ & Tables)].
      destruct (label_exists (Check sample im) (fun _ => 0) (conj Image Tables) fits_check (caller_supplied sample im Image))
        as [pi Match].
      exists (Calling (Check sample im) (fun _ => 0) pi).
      exact (may_enter (Check sample im) (fun _ => 0) pi (conj Image Tables) fits_check Fresh Match).
    + assert (B : define_builds (given (Define offer))) by constructor.
      destruct (label_exists (Define offer) (fun _ => 0) offer_owed fits_define (owed_ready _ offer_owed B)) as [pi Match].
      exists (Calling (Define offer) (fun _ => 0) pi).
      exact (may_enter (Define offer) (fun _ => 0) pi offer_owed fits_define Fresh Match).
  - intros s (checker & i & sigma & pi & _ & Found & O & F & M & _ & ->).
    rewrite entries_found in Found. injection Found as <-. exists (answered i pi).
    split; [reflexivity|]. split; [exact (symbol_answered i pi)|].
    split; [exact (owed_physical _ (owed_every i pi O))|].
    destruct i as [c im|x|c im|x]; exact (made_history _ M _ _ eq_refl).
Qed.

(* The host that answers itself refines the checker of the model. *)
Theorem answering_refined : m7 answering_host.
Proof. exact (m7_from_local_rules answering_host answering_entered answering_simulated). Qed.

(* ------------------------------------------------------------------------ *)
(* No call is left without a label.                                          *)

(* The Contexts made by runs of P, of which nothing is asked but that they
   end: no platform is named. *)
Inductive made_plainly : value -> Prop :=
| Plain : made_plainly (enc_context [] None)
| Longer x sigma es y o t v :
    made_plainly (context_before x) -> owed (Define x) -> fit (environment (Define x)) ->
    walks (initial (Define x) sigma) es y -> exitP y = Some o ->
    final_store o = Some t -> fetch (memory t) (context_place x) = Some v -> made_plainly v
| As_long x sigma es y o t v :
    made_plainly (open_context_before x) -> owed (DefineGap x) -> fit (environment (DefineGap x)) ->
    walks (initial (DefineGap x) sigma) es y -> exitP y = Some o ->
    final_store o = Some t -> fetch (memory t) (open_context_place x) = Some v -> made_plainly v.

Lemma history_ready : forall i, owed i -> made_here (context_given i) -> ready i.
Proof.
  intros i O M. apply (owed_ready i O).
  destruct i as [c im|x|c im|x];
    exact (from_ancestry answering_host answering_entered answering_simulated _ _ (made_history _ M _ _ eq_refl)).
Qed.
Theorem every_context_labelled : forall v, made_plainly v -> made_here v.
Proof.
  intros v M. induction M as [|x sigma es y o t v _ IH O F W Exit Store Read|x sigma es y o t v _ IH O F W Exit Store Read]; [constructor| |].
  - destruct (label_exists (Define x) sigma O F (history_ready (Define x) O IH)) as [pi Match].
    exact (Extended x sigma pi es y o t v IH O F Match W Exit Store Read).
  - destruct (label_exists (DefineGap x) sigma O F (history_ready (DefineGap x) O IH)) as [pi Match].
    exact (Declined x sigma pi es y o t v IH O F Match W Exit Store Read).
Qed.
Theorem every_start_labelled : forall i sigma, owed i -> fit (environment i) -> made_plainly (context_given i) ->
  exists pi, start answering_host source_octets (symbol i) (Calling i sigma pi).
Proof.
  intros i sigma O F M. pose proof (every_context_labelled _ M) as M'.
  destruct (label_exists i sigma O F (history_ready i O M')) as [pi Match].
  exists pi. exact (may_enter i sigma pi O F M' Match).
Qed.
(* The theorem without labels: every call of P, with any picks, is the call on
   one platform with the caller's ABI, and there it does what the model does. *)
Theorem every_call_refined : forall i sigma, owed i -> fit (environment i) -> made_plainly (context_given i) ->
  exists pi, represented (answered i pi) /\ completes answering_host (answered i pi) (Calling i sigma pi).
Proof.
  intros i sigma O F M. destruct (every_start_labelled i sigma O F M) as [pi Begins]. exists pi.
  assert (Public : symbol i = entry_point \/ symbol i = define_point) by (destruct i; [left | right | left | right]; reflexivity).
  destruct (proj2 (proj1 answering_refined (symbol i) Public) _ Begins) as (j & Args & _ & Rep & Done).
  cbn [observe_arguments answering_host] in Args. injection Args as <-. exact (conj Rep Done).
Qed.
End Answering.

(* ------------------------------------------------------------------------ *)
(* The premises can be met: the machine of NativeUnrHost is such a P.        *)

(* P is that machine on the platform of the call. It answers itself what the
   platform says, so each of its steps is the step of A, nothing strays and
   every platform fits. The host is the one of NativeUnrHost with the platform
   written beside each start. *)
Module Plainly.
Definition own : Type := platform * drawing.
Definition own_step (y : own) : option (event * own) :=
  match pace (fst y) (entered captured) (opened captured) (reply_at (fst y) (count (snd y))) (snd y) with
  | Some (e, d) => Some (e, (fst y, d))
  | None => None
  end.
Definition own_exit (y : own) : option (outcome state rv) :=
  match snd (snd y) with Stopped o => Some o | _ => None end.
Definition own_start (i : invocation) (sigma : nat -> nat) : own := (environment i, begun i sigma).
Definition own_seen (i : invocation) (y : own) (d : drawing) : Prop := y = (environment i, d).
Definition own_time (y : own) : nat := count (snd y).
Definition own_pol (y : own) (n : nat) : reply := reply_at (fst y) n.
Definition never (y' y : own) : Prop := False.
Definition alone (y : own) (e : event) (fs : list event) : Prop := fs = [e].
Definition nowhere (d : drawing) : Prop := False.
Definition anywhere (E : platform) : Prop := True.
Definition whatever (y : own) (es : list event) : Prop := True.

Definition plain_host : semantics :=
  answering_host own own_step own_exit own_start own_seen own_time own_pol never alone anywhere.

Lemma pace_stopped : forall E a d, pace E (entered captured) (opened captured) a d = None -> exists o, snd d = Stopped o.
Proof.
  intros E a [tau x] St. unfold pace in St. cbn [fst snd] in St.
  destruct (step _ _ _ _ x) as [[e y]|] eqn:Machine; [discriminate St|].
  destruct x as [c K s|e K s|o]; [..|exists o; reflexivity]; cbv beta iota delta [step] in Machine; discriminate Machine.
Qed.

Theorem plain_refined : m7 plain_host.
Proof.
  apply (answering_refined own own_step own_exit own_start own_seen own_time own_pol never alone nowhere anywhere whatever).
  - intros y. constructor. intros y' [].
  - intros i y d ->. reflexivity.
  - intros i sigma _ pi es [E d] d0 e y' _ _ Sn St. injection Sn as -> ->. right. right.
    unfold own_step in St. cbn [fst snd] in St.
    destruct (pace (environment i) (entered captured) (opened captured) (reply_at (environment i) (count d0)) d0)
      as [[e' d']|] eqn:Step; [|discriminate St].
    injection St as <- <-. exists [e'], d'. split; [discriminate|]. split; [|split; reflexivity].
    econstructor; [exact Step | constructor].
  - intros i sigma _ _. reflexivity.
  - intros i sigma pi d _ _ [].
  - intros [E [tau x]] o Exit. unfold own_exit in Exit. cbn [fst snd] in Exit.
    destruct x as [c K s|e K s|p]; try discriminate Exit. reflexivity.
  - intros i sigma pi es [E d0] d _ _ _ _ Stop. unfold own_step in Stop. cbn [fst snd] in Stop.
    destruct (pace E (entered captured) (opened captured) (reply_at E (count d0)) d0) as [[e d']|] eqn:Step; [discriminate Stop|].
    destruct (pace_stopped _ _ _ Step) as [o Is]. exists o. unfold own_exit. cbn [fst snd]. rewrite Is. reflexivity.
  - intros i [E [tau x]] d o Sn Exit. injection Sn as _ <-. unfold own_exit in Exit. cbn [fst snd] in Exit.
    destruct x as [c K s|e K s|p]; try discriminate Exit. injection Exit as ->. reflexivity.
  - intros i [E d0] e y' d' St Sn Safe. unfold own_step in St. cbn [fst snd] in St.
    destruct (pace E (entered captured) (opened captured) (reply_at E (count d0)) d0) as [[e1 d1]|] eqn:Step; [|discriminate St].
    injection St as <- <-. injection Sn as _ <-. destruct e1; try exact I.
    unfold pace in Step. destruct (step _ _ _ _ (snd d0)) as [[e2 z]|] eqn:Machine; [|discriminate Step].
    injection Step as -> <-. rewrite (fault_stops _ _ _ _ _ _ _ Machine) in Safe. apply Safe. left. reflexivity.
  - intros i sigma. exact I.
  - intros y es e y' _ _. exact I.
  - intros i pi y es e y' d fs d' x _ _ _ -> _ _ C. pose proof (caused_more _ es [e] [] x C) as More.
    rewrite app_nil_r in More. exact More.
  - exact I.
  - exact I.
Qed.
End Plainly.
