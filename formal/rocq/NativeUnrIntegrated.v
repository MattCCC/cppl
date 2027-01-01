(* The label follows the actual allocator from the reserved clock. The
   caller's objects, picks and incoming clock remain visible at entry. *)
From Stdlib Require Import List ZArith Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelSourceDispatch NativeKernelEncoding NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrScope NativeUnrMachine NativeUnrHost NativeUnrClosed NativeUnrAdaptive
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrAnswering NativeUnrSortedAnswering
  NativeUnrKernelMembers NativeUnrBufferEndpoint NativeUnrBufferExecution NativeUnrBufferSorted
  NativeUnrImportedHistory NativeUnrFreshHost NativeKernelReachedTokens NativeUnrPublicationHistory.
From CppL Require NativeCxxTokens NativeUnrOwnedPublication NativeUnrReturnMoves NativeUnrPublicationReturn.
From CppL Require NativeUnrWitness.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Abbreviation matched :=
  (matching point stepP initial observes clock policy smaller reflects).
Local Abbreviation history :=
  (made_here point stepP exitP initial observes clock policy smaller reflects fit).

(* The matching label provided by an actual launch supplies the
   history of calls which built its Context. The same derivation works
   for the buffer and the table, with their respective exit projections. *)
Section Matching.
Variable Y : Type.
Variable move : Y -> option (event * Y).
Variable result : Y -> option (outcome state rv).
Variable first : invocation -> (nat -> nat) -> Y.
Variable seen : invocation -> Y -> drawing -> Prop.
Variable time : Y -> nat.
Variable reply_at_step : Y -> nat -> reply.
Variable descends : Y -> Y -> Prop.
Variable reports : Y -> event -> list event -> Prop.
Variable fits : platform -> Prop.

Lemma matching_exit :
  (forall i y d o, seen i y d -> result y = Some o -> snd d = Stopped o) ->
  forall i sigma pi es y o, matching Y move first seen time reply_at_step descends reports i sigma pi ->
  walk Y event move (first i sigma) es y -> result y = Some o ->
  exists gs, runs (replying (environment i) pi) (entered captured) (opened captured)
    (launched i (symbol i)) gs (Stopped o).
Proof.
  intros Ends i sigma pi es y o [_ All] Walk End.
  destruct (All _ _ Walk) as (gs & d & View & _ & Shadow).
  pose proof (course_runs _ _ _ _ _ _ _ (shadow_course _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Shadow)) as Run.
  rewrite (Ends i y d o View End) in Run. now exists gs.
Qed.

Lemma matching_history :
  (forall i y d o, seen i y d -> result y = Some o -> snd d = Stopped o) ->
  forall v, made_here Y move result first seen time reply_at_step descends reports fits v -> made captured v.
Proof.
  intros Ends v M. induction M as
    [|x sigma pi es y o t v _ IH O _ Match W Exit Store Read
     |x sigma pi es y o t v _ IH O _ Match W Exit Store Read].
  - constructor.
  - destruct (matching_exit Ends _ _ _ _ _ _ Match W Exit) as [gs Run].
    exact (Defined captured (on_host x (replying (NativeObligations.host x) pi))
      define_point gs o t v IH O (entries_found (Define x)) Run Store Read).
  - destruct (matching_exit Ends _ _ _ _ _ _ Match W Exit) as [gs Run].
    exact (Refused captured (NativeUnrEveryPlatform.open_on_host x (replying (environment (DefineGap x)) pi))
      define_point gs o t v IH O (entries_found (DefineGap x)) Run Store Read).
Qed.

Local Abbreviation actual :=
  (answering_host Y move result first seen time reply_at_step descends reports fits).
Lemma matching_walk : forall f s trace y,
  start actual source_octets f s -> NativeUnrTarget.path actual s trace (Within Y y) ->
  exists i sigma pi es, s = Calling Y i sigma pi /\ trace = Action Control :: es /\
    symbol i = f /\ owed i /\ fits (environment i) /\
    made_here Y move result first seen time reply_at_step descends reports fits (context_given i) /\
    matching Y move first seen time reply_at_step descends reports i sigma pi /\
    walk Y event move (first i sigma) es y.
Proof.
  intros f s trace y (checker & i & sigma & pi & _ & Found & Ow & Fit & M & Match & ->) Path.
  rewrite entries_found in Found. injection Found as <-.
  remember (Calling Y i sigma pi) as a eqn:A in Path.
  remember (Within Y y) as b eqn:B in Path.
  destruct Path as [a|a u b e rest Step Steps]; subst a; [discriminate B|].
  destruct Step as [-> ->]. subst b.
  destruct (walking Y move result first seen time reply_at_step descends reports fits _ _ _ Steps)
    as (z & Eq & W). injection Eq as <-.
  exists i,sigma,pi,rest. split; [reflexivity|]. split; [reflexivity|].
  exact (conj eq_refl (conj Ow (conj Fit (conj M (conj Match W))))).
Qed.
End Matching.

Lemma source_exit : forall i sigma pi es y o, matched i sigma pi ->
  walk point event stepP (initial i sigma) es y -> exitP y = Some o ->
  exists gs, runs (replying (environment i) pi) (entered captured) (opened captured)
    (launched i (symbol i)) gs (Stopped o).
Proof.
  exact (matching_exit point stepP exitP initial observes clock policy smaller reflects
    NativeUnrBufferEndpoint.exits).
Qed.

Lemma source_history : forall v, history v -> made captured v.
Proof.
  exact (matching_history point stepP exitP initial observes clock policy smaller reflects fit
    NativeUnrBufferEndpoint.exits).
Qed.

Section Integrated.
Variable prior : list value.

Definition reserve (s : stage point) :=
  match s with
  | Calling _ i sigma pi => Calling point (prepare prior i) sigma pi
  | Within _ _ => s
  end.
Definition enters octets f (s : stage point) :=
  start sorted_buffer octets f (reserve s) /\
  match s with Calling _ i _ _ => owed i | Within _ _ => False end.
Definition integrated := at_launch sorted_buffer enters reserve.

Lemma fixed : forall s e t, transition sorted_buffer s e t -> reserve t = t.
Proof.
  intros [i sigma pi|y] e t [[_ T]|[Bad [_ ->]]].
  - destruct T as [_ ->]. reflexivity.
  - contradiction Bad. exact I.
  - destruct T as (z & _ & ->). reflexivity.
  - destruct y as [E [sigma p]]. reflexivity.
Qed.

Lemma exits : forall s, observe_exit sorted_buffer (reserve s) = observe_exit sorted_buffer s.
Proof. intros []; reflexivity. Qed.

Theorem starts : forall i sigma, owed i -> fit (environment i) ->
  made_plainly point stepP exitP initial fit (context_given i) ->
  exists pi, start integrated source_octets (symbol i) (Calling point i sigma pi).
Proof.
  intros i sigma O F M.
  destruct (buffer_starts (prepare prior i) sigma (prepare_owed prior i O) ltac:(destruct i; exact F)
    ltac:(destruct i; exact M)) as (pi & S).
  exists pi. split; [destruct i; exact S|exact O].
Qed.

Lemma original : forall f s, start integrated source_octets f s ->
  exists i, observe_arguments integrated s = Some i /\ symbol i = f /\ represented i /\
    observe_arguments sorted_buffer (reserve s) = Some (prepare prior i).
Proof.
  intros f [i sigma pi|y] [S O]; [|contradiction].
  destruct S as (checker & j & tau & rho & _ & Found & _ & _ & M & _ & Eq).
  cbn [reserve] in Eq. injection Eq as <- <- <-.
  rewrite entries_found in Found.
  assert (Sym : symbol (answered i pi) = f).
  { rewrite symbol_answered. destruct i; now injection Found. }
  assert (Made : made captured (context_given (answered i pi))).
  { apply source_history. destruct i; exact M. }
  pose proof (may_begin (answered i pi) sigma (owed_every i pi O) Made) as Begin.
  assert (Pub : symbol (answered i pi) = entry_point \/ symbol (answered i pi) = define_point)
    by (destruct (answered i pi); first [left; reflexivity|right; reflexivity]).
  destruct (proj2 (proj1 (fresh_refined prior) _ Pub) _ Begin) as (k & Read & _ & Rep & _).
  change (Some (answered i pi) = Some k) in Read. injection Read as <-.
  exists (answered i pi). split; [reflexivity|]. split; [exact Sym|].
  split; [exact Rep|destruct i; reflexivity].
Qed.

Theorem integrated_refined : m7 integrated.
Proof.
  destruct sorted_buffer_refined as [Ref [Checks Gaps]]. split; [|split].
  - intros f Pub. split.
    + destruct Pub as [->| ->].
      * destruct NativeUnrWitness.sample_input as [im (Image & _ & Tables)].
        destruct (starts (Check NativeUnrWitness.sample im) (fun _ => 0)
          (conj Image Tables) plain_fit (Plain _ _ _ _ _)) as [pi S].
        eexists. exact S.
      * destruct (starts (Define offer) (fun _ => 0) offer_owed plain_fit (Plain _ _ _ _ _)) as [pi S].
        eexists. exact S.
    + intros s S. destruct (original _ _ S) as (i & A & Sym & R & Read).
      destruct (proj2 (Ref f Pub) _ (proj1 S)) as (j & B & _ & _ & Done).
      rewrite Read in B. injection B as <-. exists i.
      exact (conj A (conj Sym (conj R (launch_transfer sorted_buffer enters reserve fixed exits
        s _ _ Done (post_original prior i))))).
  - intros c im s S A Call. destruct (original _ _ S) as (i & B & _ & _ & Read).
    rewrite A in B. injection B as <-.
    exact (launch_transfer sorted_buffer enters reserve fixed exits s (callable_post c) _
      (Checks c im _ (proj1 S) Read Call) (fun _ _ h => h)).
  - intros c im s S A Call. destruct (original _ _ S) as (i & B & _ & _ & Read).
    rewrite A in B. injection B as <-.
    eapply (launch_transfer sorted_buffer enters reserve fixed exits);
      [exact (Gaps c im _ (proj1 S) Read Call)|auto].
Qed.

Theorem ready_call : forall i sigma, owed i -> fit (environment i) ->
  made_plainly point stepP exitP initial fit (context_given i) ->
  exists pi, let s := Calling point i sigma pi in
    start integrated source_octets (symbol i) s /\ completes integrated (answered i pi) s.
Proof.
  intros i sigma O F M. destruct (starts _ sigma O F M) as (pi & S).
  assert (Pub : symbol i = entry_point \/ symbol i = define_point)
    by (destruct i; first [left; reflexivity|right; reflexivity]).
  destruct (proj2 (proj1 integrated_refined _ Pub) _ S) as (a & Read & _ & _ & Done).
  change (Some (answered i pi) = Some a) in Read. injection Read as <-.
  exists pi. exact (conj S Done).
Qed.

(* The concrete prefix including all member steps, with its original
   allocator label and the Context history used at this launch. *)
Lemma inside : forall f i sigma pi trace y,
  start integrated source_octets f (Calling point i sigma pi) ->
  NativeUnrTarget.path integrated (Calling point i sigma pi) trace (Within point y) ->
  let j := prepare prior i in
  exists es, trace = Action Control :: es /\ symbol j = f /\
    owed j /\ fit (environment j) /\ history (context_given j) /\
    matched j sigma pi /\ walk point event stepP (initial j sigma) es y.
Proof.
  intros f i sigma pi trace y [Begin _] Run j.
  pose proof (launch_paths sorted_buffer enters reserve fixed _ _ _ Run) as Path.
  apply (proj1 (same_buffer_paths f _ Begin _ _)) in Path.
  destruct (matching_walk point stepP exitP initial observes clock policy smaller reflects fit
    _ _ _ _ Begin Path) as (a & r & l & es & Eq & Trace & More).
  cbn [reserve] in Eq. injection Eq as <- <- <-.
  exists es. exact (conj Trace More).
Qed.

(* The abstract run consumes a pick at each step. The concrete
   machine consumes one only at Arrange. runs_drawn indexes the
   choices already present in the single matching run by step. *)
Theorem project_exit : forall f s i es u o,
  start integrated source_octets f s -> observe_arguments integrated s = Some i ->
  NativeUnrTarget.path integrated s es u -> observe_exit integrated u = Some o ->
  exists a gs b, start (fresh_host prior) source_octets f a /\
    observe_arguments (fresh_host prior) a = Some i /\
    NativeUnrTarget.path (fresh_host prior) a gs b /\ observe_exit (fresh_host prior) b = Some o.
Proof.
  intros f [i sigma pi|z] j trace [a r l|y] o Start Args Run End; try discriminate End;
    [|exact (False_rect _ (proj2 Start))].
  change (Some (answered i pi) = Some j) in Args. injection Args as <-.
  destruct (inside _ _ _ _ _ _ Start Run) as (es & _ & <- & _ & _ & M & Match & W).
  pose proof (proj2 Start) as O.
  destruct (source_exit _ _ _ _ _ _ Match W End) as (gs & Trace).
  assert (R : runs (environment (prepare prior (answered i pi))) (entered captured) (opened captured)
    (launched (prepare prior (answered i pi)) (symbol (answered i pi))) gs (Stopped o)).
  { destruct i; exact Trace. }
  destruct (runs_drawn _ _ _ _ _ _ R 0 sigma) as (tau & _ & D).
  exists (before_call (answered i pi) tau), (Action Control :: gs),
    (At captured (environment (prepare prior (answered i pi))) tau (length gs) (Stopped o)).
  replace (symbol (prepare prior i)) with (symbol (answered i pi)) by (destruct i; reflexivity).
  split.
  + apply may_begin; [exact (owed_every i pi O)|]. apply source_history. destruct i; exact M.
  + split; [reflexivity|]. split; [|reflexivity].
    econstructor; [split; reflexivity|].
    apply (proj2 (body_paths prior _ eq_refl _ _)). exact (NativeUnrClosed.walks _ _ _ _ _ _ _ D).
Qed.

(* The allocation failure, if any, is attributed to the actual request
   trace. On publication recover and destroy the same returned storage. *)
Theorem check_storage : forall c im s es u o,
  start integrated source_octets entry_point s ->
  observe_arguments integrated s = Some (Check c im) ->
  NativeUnrTarget.path integrated s es u -> observe_exit integrated u = Some o ->
  post (Check c im) es o /\
  match o with
  | Returned t r => forall v, verdict_of r = Publishes v ->
      NativeUnrOwnedPublication.owned c r v t /\ NativeUnrPublicationReturn.returned_publication c r v t
  | Raised _ _ => True
  | _ => False
  end.
Proof.
  intros c im s es u o Begin Args Path End.
  destruct (proj2 (proj1 integrated_refined _ (or_introl eq_refl)) _ Begin)
    as (i & Read & _ & _ & _ & Finish).
  rewrite Args in Read. injection Read as <-.
  destruct (Finish _ _ Path) as [_ Tail]. rewrite End in Tail. split; [exact (proj2 Tail)|].
  destruct Tail as [_ [_ [_ Facts]]].
  destruct o as [t r|t e| |]; try contradiction; [|exact I].
  intros v V. destruct Facts as (_ & _ & _ & _ & Published).
  pose proof (Published v V) as Pub.
  exact (conj (NativeUnrOwnedPublication.publication_owned _ _ _ Pub t)
    (NativeUnrPublicationReturn.return_then_recover _ _ _ t (NativeUnrReturnMoves.publication_return _ _ _ Pub))).
Qed.
End Integrated.

(* Success, refusal and allocation failure all advance the very same
   history. A later call can change allocator and reset its input clock. *)
Theorem define_storage : forall n past extra x s es u o t,
  let H := integrated (watermark n :: extra) in
  NativeUnrFreshHost.history n past ->
  start H source_octets define_point s -> observe_arguments H s = Some (Define x) ->
  NativeUnrTarget.path H s es u -> observe_exit H u = Some o -> ends_on o t ->
  NativeCxxTokens.later (bring_in (store_before x) (watermark n :: extra)) t /\
  extends_well (imported x (watermark n :: extra)) (Some o) /\
  NativeUnrFreshHost.history (next t) (exit_context x t ++ incoming (store_before x) extra ++ past) /\
  (o = Returned t success -> exists d token, denoted x d /\
    fetch (memory t) (context_place x) = Some (enc_context (context_definitions x ++ [d]) (Some token)) /\
    n <= token < next t /\ earlier_than (store_before x) (extra ++ past) token).
Proof.
  intros n past extra x s es u o t H History S A P End At.
  destruct (project_exit _ _ _ _ _ _ _ S A P End) as (a & gs & b & Begin & Read & Path & Exit).
  destruct (live_exit _ _ _ _ _ _ _ Begin Read Path Exit At) as [Frame Result].
  split; [exact Frame|]. split; [exact Result|]. split.
  - exact (NativeUnrFreshHost.After n past extra x a gs b o t History Begin Read Path Exit At).
  - intros ->. exact (session_fresh n past extra x a gs b t History Begin Read Path Exit).
Qed.
