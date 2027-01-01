(* Keep the events of the observed check, including the actual picks
   of operand order. The caller wraps that run in its own frames. *)
From Stdlib Require Import List ZArith Arith Bool.
From CppL Require Import Syntax NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeCxxLogic
  NativeKernelObjects NativeKernelProgram NativeKernelEncoding NativeKernelArgumentOwners NativeKernelPublicStack
  NativeSourceOctets KernelEntry NativeObligations NativeKernelLent NativeKernelLentPlaces
  NativeKernelLentCalls NativeKernelLentDefine NativeKernelLentCheck NativeKernelReachedTokens
  NativeUnrTarget NativeUnrMachine NativeUnrRun NativeUnrHost NativeUnrCheck NativeUnrOutcomes
  NativeUnrLentMachine NativeUnrLentGaps NativeUnrLentPublication NativeUnrContextBoundary
  NativeUnrRepeatedPublication NativeUnrCallerHistory.
From CppL Require NativeUnrAdequacy NativeUnrCalls NativeUnrPublicationReturn
  NativeUnrOwnedPublication NativeUnrReturnMoves.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Section ReturnFrame.
Variable E : platform.
Variable enter : positive -> list rv -> command.
Variable open : lambda -> list rv -> command.
Variable k : rv -> command.
Variable K : list frame.

Inductive inside : config -> config -> Prop :=
| InBody c L s : inside (Running c (L ++ [Caller Return]) s)
                         (Running c (L ++ Caller k :: K) s)
| InUnwind e L s : inside (Unwound e (L ++ [Caller Return]) s)
                          (Unwound e (L ++ Caller k :: K) s).

Inductive after_step : config -> config -> Prop :=
| More x y : inside x y -> after_step x y
| Ret s r : after_step (Running (Return r) [] s) (Running (k r) K s)
| Throw s e : after_step (Unwound e [] s) (Unwound e K s).

Lemma same_step : forall x u, inside x u -> forall pick e y,
  step E enter open pick x = Some (e,y) ->
  y <> Stopped Undefined -> y <> Stopped Terminated ->
  exists v, step E enter open pick u = Some (e,v) /\ after_step y v.
Proof.
  intros x u Frame pick a y Move Safe Ends. destruct Frame as [c L s|e L s].
  2: destruct L as [|[] L]; cbn [step unwind app] in Move |- *.
  1: destruct c; cbn [step perform] in Move |- *.
  all: try match type of Move with context [match ?ls ++ _ with _ => _ end] =>
    destruct ls as [|[] L]; cbn [app] in Move |- * end.
  all: repeat match type of Move with context [match ?r with _ => _ end] => destruct r end;
    unfold wrong in Move; injection Move as <- <-; try contradiction;
    (eexists; split; [reflexivity|first [apply Ret|apply Throw|apply More]]).
  all: first [exact (InBody _ L _)|exact (InBody _ (_ :: L) _)|
              exact (InUnwind _ L _)|exact (InUnwind _ (_ :: L) _)].
Qed.

Definition last_event (o : outcome state rv) :=
  match o with Raised _ _ => Action Unwind | _ => Action Control end.
Definition continuation o :=
  match o with
  | Returned t r => Running (k r) K t
  | Raised t e => Unwound e K t
  | _ => Stopped o
  end.

Lemma same_body : forall x es o, runs E enter open x es (Stopped o) ->
  o <> Undefined -> o <> Terminated ->
  forall u, inside x u -> exists body, es = body ++ [last_event o] /\
    runs E enter open u body (continuation o).
Proof.
  intros x es o Run. remember (Stopped o) as z eqn:Out in Run.
  induction Run as [x|pick x e y es z Move Tail IH]; intros Safe Ends u Frame.
  - subst. inversion Frame.
  - subst z.
    assert (Good : forall bad, o <> bad -> y <> Stopped bad).
    { intros bad Ne ->. destruct (stopped_rests _ _ _ _ _ _ Tail) as [_ Eq]. congruence. }
    destruct (same_step _ _ Frame _ _ _ Move (Good _ Safe) (Good _ Ends)) as (v & Step & NextFrame).
    assert (Done : exists body, es = body ++ [last_event o] /\ runs E enter open v body (continuation o)).
    { destruct NextFrame as [y v More|s r|s e'].
      1: exact (IH eq_refl Safe Ends _ More).
      all: inversion Tail as [|j w a b fs z' Stop Rest]; subst; injection Stop as <- <-;
        destruct (stopped_rests _ _ _ _ _ _ Rest) as [-> Eq]; injection Eq as ->;
        exists []; (split; [reflexivity|constructor]). }
    destruct Done as (body & -> & R). exists (e :: body). split; [reflexivity|eapply Next; eassumption].
Qed.

Lemma same_invocation : forall i args s es o,
  runs E enter open (Running (Invoke i args Return) [] s) es (Stopped o) ->
  o <> Undefined -> o <> Terminated ->
  exists body, es = body ++ [last_event o] /\
    runs E enter open (Running (Invoke i args k) K s) body (continuation o).
Proof.
  intros i args s es o Run Safe Ends.
  inversion Run as [|j x a b fs z Step Tail]; subst. injection Step as <- <-.
  destruct (same_body _ _ _ Tail Safe Ends _ (InBody _ [] _)) as (body & -> & R).
  exists (Action Control :: body). split; [reflexivity|eapply Next with (pick := j); [reflexivity|exact R]].
Qed.
End ReturnFrame.

Definition checking c p f :=
  let v := under f (context_held c) in
  if is_lent p v then
    let pass := for_loan (before c) p f v in
    Call (machine c) (low_byte_first c) (depth c) (with_loan (before c) v)
      (definitions c) (revision c) (model_context c) (goal c) (evidence c) (limits c)
      (pass (context_argument c)) (pass (goal_argument c))
      (pass (evidence_argument c)) (pass (limits_argument c))
  else c.

Definition delivered_to c (o : outcome state rv) :=
  let restore t := State (memory (before c)) (next t) in
  match o with
  | Returned t r => Returned (restore t) r
  | Raised t e => Raised (restore t) e
  | _ => o
  end.

Definition frames beyond c d im o :=
  let E := machine c in
  exists k K,
    comes E kernel_enter kernel_open (check_start beyond c)
      (Running (Invoke entry_point (arguments (Check d im)) k) K (before d)) /\
    comes E kernel_enter kernel_open (continuation k K o) (Stopped (delivered_to c o)).

Lemma check_frames : forall beyond c p f C im es o, reads_at c p f ->
  let d := NativeUnrAdequacy.read_under C (checking c p f) in
  check_facts d es o -> frames beyond c d im o.
Proof.
  intros beyond c p f C im es o Read. unfold checking. cbn zeta.
  destruct Read as [[Ref Call]|(-> & Plain & Ref & Call)].
  - destruct Call as (B & Tables & _ & F & Loan & A2 & A3 & A4 & _).
    change (is_lent p (under f (context_held c)) = true) in Loan. rewrite Loan.
    unfold context_held in F, Loan. cbn [as_reference before goal evidence limits definitions revision
      goal_argument evidence_argument limits_argument] in *.
    destruct (no_context c) as (Np & Ne & _).
    destruct (prepare_check _ _ _ _ _ _ _ _ _ _ _ _ Ref B F Loan A2 A3 A4 Np Ne
      ltac:(discriminate) ltac:(discriminate)) as (Loans & Name & _).
    set (s := before c) in *. set (v := under f (enc_context (definitions c) (revision c))) in *.
    intro Facts. exists (NativeUnrContextBoundary.finish beyond s p f v Return), (stack beyond s p f v []).
    split.
    + eapply comes_step.
      * intros pick. cbn [step perform check_start at_caller Remember]. fold s. rewrite Loans. reflexivity.
      * cbn [lending_all]. unfold lending. rewrite Name.
        eapply comes_step; [intros pick; reflexivity|]. eapply comes_step; [intros pick; reflexivity|].
        eapply comes_one. intros pick. reflexivity.
    + assert (Resume : resume_at beyond s p f v (machine c) kernel_enter kernel_open o (delivered_to c o)).
      { apply (settle_runs _ _ _ _ _ _ _ _ 0); destruct o as [t r|t e| |]; try contradiction Facts;
          try exact I; destruct Facts as [[Mem _] Out].
        - rewrite (proj1 (settled_unchanged beyond s p f v 0 t (memory s) Mem)).
          destruct Out as [(u & P & a & -> & _)|(u & ->)]; reflexivity.
        - exact (proj2 (settled_unchanged beyond s p f v 0 t (memory s) Mem) e). }
      specialize (Resume Return []).
      destruct o; try contradiction Facts; (eapply comes_trans; [exact Resume|eapply comes_one; intros; reflexivity]).
  - assert (F : fetch (memory (before c)) p = Some (context_held c)).
    { destruct Call as (_ & _ & Read & _). apply argument_reads. destruct Ref as [->| ->] in Read; auto. }
    destruct Call as (_ & _ & _ & B & G & D & _).
    assert (No : is_lent p (context_held c) = false) by (unfold is_lent; rewrite Plain; reflexivity).
    change (under F_definitions (context_held c)) with (context_held c). rewrite No.
    intro Facts. exists Return, []. split.
    + destruct (no_context c) as (Np & Ne & _).
      eapply comes_one. intros pick. cbn [step perform check_start at_caller Remember].
      assert (Rest : loans (memory (before c)) [goal_argument c; evidence_argument c; limits_argument c] = []).
      { rewrite (none_lent _ _ _ _ B Np), (none_lent _ _ _ _ G Ne), (none_lent _ _ _ _ D eq_refl). reflexivity. }
      cbn [map]. rewrite (no_rename _ _ _ B Np), (no_rename _ _ _ G Ne), (no_rename _ _ _ D eq_refl).
      cbn [loans] in Rest. cbn [arguments NativeUnrAdequacy.read_under context_argument].
      destruct Ref as [->| ->]; cbn [loans]; rewrite F, Rest, No; reflexivity.
    + destruct o as [t r|t e| |]; try contradiction Facts; destruct Facts as [[M _] _];
        change (memory t = memory (before c)) in M; unfold delivered_to; rewrite <- M; destruct t;
        eapply comes_one; intros; reflexivity.
Qed.

(* The entry marker and the last transition to Stopped belong to
   the isolated host. Every intervening event occurs unchanged, in
   order, between the caller's setup and cleanup. *)
Definition recorded es o trace :=
  exists body pre post, es = Action Control :: body ++ [last_event o] /\
    trace = pre ++ body ++ post.

Theorem observed_check : forall beyond c p f C im es o, reads_at c p f ->
  let d := NativeUnrAdequacy.read_under C (checking c p f) in
  observed (Check d im) es o ->
  exists trace t, recorded es o trace /\ ends_on (delivered_to c o) t /\
    runs (machine c) kernel_enter kernel_open (check_start beyond c) trace (Stopped (delivered_to c o)).
Proof.
  intros beyond c p f C im es o Read d Obs.
  destruct (observed_steps _ _ _ Obs) as (O & fs & Eq & Run).
  destruct (NativeUnrCalls.check_ends d im (caller_supplied _ _ (proj1 O))) as (reply & All).
  unfold NativeUnrCalls.ends in All. rewrite NativeUnrCalls.same_entered, NativeUnrCalls.same_opened in All.
  destruct (leads_ends _ _ _ _ _ _ All _ _ Run) as [<- Facts].
  destruct (check_frames beyond _ _ _ C im _ _ Read Facts) as (k & K & StartCall & Resume).
  assert (Safe : o <> Undefined /\ o <> Terminated) by (destruct o; try contradiction Facts; split; discriminate).
  assert (E : NativeUnrTarget.environment (Check d im) = machine c).
  { unfold d, checking. destruct (is_lent _ _); reflexivity. }
  rewrite E in Run.
  destruct (same_invocation _ _ _ k K _ _ _ _ _ Run (proj1 Safe) (proj2 Safe)) as (body & -> & Call).
  destruct (leads_run _ _ _ _ _ _ StartCall) as (pre & Begin & _).
  destruct (leads_run _ _ _ _ _ _ Resume) as (post & End & _).
  exists (pre ++ body ++ post). destruct o as [t r|t e| |]; try contradiction Facts;
    exists (State (memory (before c)) (next t));
    (split; [exists body, pre, post; now split|split; [reflexivity|]]);
    (eapply runs_trans; [exact Begin|eapply runs_trans; [exact Call|exact End]]).
Qed.

(* The caller can keep or discard a publication. The storage proof
   starts at the caller's restored store, with the loan already gone. *)
Theorem record_check : forall s seen c p f C im es o,
  checked_since s seen (before c) -> reads_at c p f ->
  observed (Check (NativeUnrAdequacy.read_under C (checking c p f)) im) es o ->
  exists trace t, let out := delivered_to c o in let log := (c,trace,out) :: seen in
    recorded es o trace /\ ends_on out t /\ checked_since s log t /\
    forall inner r, o = Returned inner r ->
      (forall w, r = accepted_result w -> checked_since s log (born w t)) /\
      forall v, verdict_of r = Publishes v ->
        publication c r v /\ NativeUnrPublicationReturn.returned_publication c r v t /\
        forall token w, revision c = Some token -> r = accepted_result w ->
          published (definitions c) token log w v.
Proof.
  intros s seen c p f C im es o Earlier Read Obs.
  destruct (observed_check kernel_beyond _ _ _ _ _ _ _ Read Obs) as (trace & t & Events & End & Run).
  exists trace, t. cbn zeta. split; [exact Events|]. split; [exact End|].
  pose proof (fun u => Checked _ _ _ _ _ _ _ _ _ u Earlier Read Run End) as Add.
  split; [apply Add; now left|]. intros inner r Eq. subst o.
  cbn [ends_on delivered_to] in End. subst t. split.
  - intros w ->. apply Add. right. exists w. now split.
  - intros v Verdict. destruct Obs as (a & b & Start & Args & Path & Exit).
    assert (Pub : publication c r v).
    { pose proof (proj1 (NativeUnrReturnMoves.source_returns _ _ _ _ _ _ _ _ Start Args Path Exit Verdict)) as Pub.
      unfold checking in Pub. destruct (is_lent _ _) in Pub; exact Pub. }
    pose proof (NativeUnrReturnMoves.publication_return _ _ _ Pub) as Ret.
    split; [exact Pub|]. split; [exact (NativeUnrPublicationReturn.return_then_recover _ _ _ _ Ret)|].
    intros token w Rev ->. exists c, trace, (State (memory (before c)) (next inner)).
    split; [now left|]. split; [reflexivity|]. split; [exact Rev|].
    split; [exact Pub|]. split; [exact (NativeUnrOwnedPublication.publication_owned _ _ _ Pub _)|].
    split; [exact Ret|]. left. exists p,f,kernel_beyond. now split.
Qed.
