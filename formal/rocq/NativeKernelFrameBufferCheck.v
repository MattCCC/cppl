(* Continue with the captured check_under after a stack history. The
   schedule chooses source requests only for that history. It leaves
   the allocator policy for all subsequent checker operations intact. *)
From Stdlib Require Import String List ZArith Lia.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelTrees NativeKernelInterface NativeKernelChecker
  NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory
  NativeKernelFrameBufferIsolation NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence
  NativeKernelFrameBufferCopy NativeKernelFrameBufferShared NativeKernelFrameBufferContext NativeKernelPropositions
  NativeKernelCheckRefinement.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition prefix_schedule (m : nat) (events : list event) : schedule :=
  fun i => if andb (Nat.leb m i) (Nat.ltb i (m + length events))
           then replay m events i else (i, None).

Lemma prefix_covers : forall m events, covers (prefix_schedule m events) m events.
Proof.
  intros m events. pose proof (replay_covers m events) as F.
  assert (Go : forall i es, m <= i -> i + length es = m + length events ->
    covers (replay m events) i es -> covers (prefix_schedule m events) i es).
  { intros i es. revert i. induction es as [|e es IH]; intros i L U H; [exact I|].
    destruct H as [Head Tail]. cbn [length] in U. split.
    - unfold prefix_schedule. rewrite (proj2 (Nat.leb_le _ _) L), (proj2 (Nat.ltb_lt i (m + length events)) ltac:(lia)).
      exact Head.
    - eapply IH; [lia|lia|exact Tail]. }
  apply Go; auto.
Qed.

Lemma after_prefix : forall E m events i part ds, m + length events <= i ->
  serve (scheduled E (prefix_schedule m events)) i part ds = serve E i part ds.
Proof.
  intros E m events i part ds Past. apply scheduled_copy.
  unfold prefix_schedule. rewrite (proj2 (Nat.ltb_ge _ _) Past).
  destruct (Nat.leb m i); reflexivity.
Qed.

Definition reaches pl pa G H cs G' H' :=
  exists last cl ca, interleaving (initial_stacks pl pa G H) cs last /\
    forall i, last i = stacks pl pa G' H' cl ca i.

Definition next_check E pc pl pa b c pd depth :=
  kernel E (check_function "check_under" 0)
    [pc; RLoc (at_cell pl); RLoc (at_cell pa); b; c; pd; RVal (VInt (KU 32) (Z.of_nat depth))].

Definition ready E ds L G H pc pd pl pa b c depth P e s V m cs :=
  exists events cl ca,
    chronological 4 (next s) events /\
    let policy := scheduled E (prefix_schedule m events) in
    wp (run_edits (checker_call E (prefix_schedule m events)) cs)
      (fun u _ => next u = m + length events /\
        together E s u (stacks pl pa G H cl ca) /\
        proof_state ds L G H pc pd pl pa (memory u) (next u) /\
        wp (next_check policy pc pl pa b c pd depth)
          (fun t r => next u <= next t /\ framed (memory u) pl pa (locals_value G) (premises_value H) t /\
            checked_under ds L G H P e r)
          (fun t x => next u <= next t /\ disturbed (memory u) pl pa t /\ substitution_fails x) u)
      (fun _ _ => False) (State V m).

Theorem stacks_then_check : forall E ds L G H pc pd pl pa V m cs G' H' b c depth P e,
  proof_state ds L G H pc pd pl pa V m ->
  fits_storage E binders (length G) -> fits_storage E hypotheses (length H) ->
  reaches pl pa G H cs G' H' -> every ty_fits G' -> every premise_fits H' ->
  gives V b (enc_of_prop P) -> prop_fits P -> away b pl pa ->
  gives V c (enc_evid e) -> fits_evid e -> away c pl pa -> (Z.of_nat depth < 4294967296)%Z ->
  wp (run_edits (source_call E) cs)
    (fun s _ => ready E ds L G' H' pc pd pl pa b c depth P e s V m cs)
    (fun s d => exists last, stopped E (initial_stacks pl pa G H) cs last 4 V m s d)
    (State (stack_heap G H) 4).
Proof.
  intros E ds L G H pc pd pl pa V m cs G' H' b c depth P e State0 BL BA
    [last [cl [ca [Path End]]]] TG TH Goal FitP AwayP Evidence FitE AwayE Depth.
  pose proof (stack_representation E _ _ _ _ _ _ _ _ _ _ State0 BL BA) as Rep.
  eapply wp_mono; [exact (shared_history E _ _ _ Path _ _ _ _ (stacks_below G H) Rep)| |].
  - intros s _ [_ [events [Time Run]]]. exists events, cl, ca. split; [exact Time|].
    eapply wp_mono; [exact (Run _ (prefix_covers _ _))| |intros ? ? []].
    intros [W l] _ [EndTime [Keep [Cells Sep]]]. cbn [memory next] in EndTime, Keep.
    assert (New : together E s (State W l) (stacks pl pa G' H' cl ca)).
    { split.
      - intros i v A. apply Cells. now rewrite End.
      - intros i v j w A B Ne. apply (Sep i v j w); [now rewrite End|now rewrite End|exact Ne]. }
    pose proof (resume_state E _ _ _ _ _ _ _ _ _ _ s W l _ _ _ _ State0 ltac:(lia) Keep New TG TH) as Start.
    split; [exact EndTime|]. split; [exact New|]. split; [exact Start|].
    pose proof (still_given _ _ _ _ _ _ Keep) as K.
    exact (check_under_holds _ ds L G' H' pc pl pa b c pd depth P e W l Start
      (K _ _ AwayP Goal) FitP AwayP (K _ _ AwayE Evidence) FitE AwayE Depth).
  - intros s d Stopped. now exists last.
Qed.

Definition close_scopes pl pa :=
  [CallBuffer 2 pa hypotheses Pop; CallBuffer 0 pl binders Pop].

Lemma pop_reaches : forall pl pa T G h H,
  reaches pl pa (T :: G) (h :: H) (close_scopes pl pa) G H.
Proof.
  intros pl pa T G h H.
  eexists. exists (length (T :: G)), (length (h :: H)). split.
  - eapply invoke.
    + eapply issue with (b := Buffer pa hypotheses (assumptions_of (h :: H)) (length (h :: H)));
        [reflexivity|]. apply pop. cbn [elements]. unfold assumptions_of.
      rewrite <- premises_push. intros Eq. symmetry in Eq. now apply app_cons_not_nil in Eq.
    + eapply invoke.
      * eapply issue with (b := Buffer pl binders (types_of (T :: G)) (length (T :: G)));
          [reflexivity|]. apply pop. cbn [elements]. unfold types_of.
        rewrite <- locals_push. intros Eq. symmetry in Eq. now apply app_cons_not_nil in Eq.
      * constructor.
  - intros [|[|[|i]]]; unfold replace_buffer; cbn [Nat.eq_dec elements];
      unfold types_of, assumptions_of; rewrite ?(eq_sym (locals_push T G)),
        ?(eq_sym (premises_push h H)), ?removelast_last; reflexivity.
Qed.

Lemma no_pop_failure : forall E bs last pl pa n V m s d,
  stopped E bs (close_scopes pl pa) last n V m s d -> False.
Proof.
  intros E bs last pl pa n V m s d
    [_ [prefix [bad [rest [before [after [events [Cut [_ [_ [_ [Throws _]]]]]]]]]]]].
  assert (Member : In bad (close_scopes pl pa)).
  { rewrite Cut. apply in_or_app. right. now left. }
  destruct Member as [<-|[<-|[]]]; exact Throws.
Qed.

(* Leave an implication inside a quantifier. Both pop operations are
   nonthrowing in this state. check_under sees the two outer scopes. *)
Theorem pop_then_check : forall E ds L T G h H pc pd pl pa V m b c depth P e,
  proof_state ds L (T :: G) (h :: H) pc pd pl pa V m ->
  fits_storage E binders (S (length G)) -> fits_storage E hypotheses (S (length H)) ->
  gives V b (enc_of_prop P) -> prop_fits P -> away b pl pa ->
  gives V c (enc_evid e) -> fits_evid e -> away c pl pa -> (Z.of_nat depth < 4294967296)%Z ->
  wp (run_edits (source_call E) (close_scopes pl pa))
    (fun s _ => ready E ds L G H pc pd pl pa b c depth P e s V m (close_scopes pl pa))
    (fun _ _ => False) (State (stack_heap (T :: G) (h :: H)) 4).
Proof.
  intros E ds L T G h H pc pd pl pa V m b c depth P e Start BL BA Goal FitP AwayP Given FitE AwayE Depth.
  pose proof Start as [_ [_ [_ [_ [_ [_ [_ [[_ TG] [_ [[_ TH] _]]]]]]]]]].
  eapply wp_mono; [exact (stacks_then_check E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Start BL BA (pop_reaches pl pa T G h H) TG TH Goal FitP AwayP Given FitE AwayE Depth)|auto|].
  intros s d [last Stopped]. eapply no_pop_failure; exact Stopped.
Qed.
