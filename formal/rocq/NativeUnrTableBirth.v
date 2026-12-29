(* The complete host walk for the Builder declaration in arithmetic_system.
   From Invoke through its nested fuel constructor to Begin, the physical
   client and the marked source have the same events, no allocation
   requests, and the same remaining picks. Match this walk to the
   builder_placed source witness and recover the physical table link
   in the actual final store. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelEncoding NativeKernelLinearState NativeKernelOrderedTable
  NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost
  NativeUnrAdaptive NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrKernelMembers
  NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableTree NativeUnrTableStored
  NativeUnrTableSearch NativeUnrTableAgreement NativeUnrSpecialSource
  NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTableBuilder.
From CppL Require NativeCxxLogic NativeUnrCalls NativeUnrRun NativeUnrMarks NativeUnrRunWithin
  NativeUnrBufferSource NativeUnrBufferHost NativeUnrBufferJoin NativeUnrBufferClient
  NativeUnrBufferAgreement NativeUnrBufferEndpoint NativeUnrBufferSteps NativeUnrBufferTags.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation run_entry := NativeUnrRun.kernel_enter.
Local Abbreviation run_open := NativeUnrRun.kernel_open.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation stepP := non_table_step.
Local Abbreviation running := NativeUnrBufferHost.PRunning.
Local Abbreviation point := NativeUnrBufferEndpoint.point.
Local Abbreviation join := NativeUnrBufferJoin.join.
Local Abbreviation strayb := (NativeUnrBufferHost.strayb join).
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).
Local Abbreviation text := NativeUnrBufferSource.kernel_buffer.
Local Abbreviation member_of := NativeUnrBufferJoin.member.
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,running cmd K own h)) : point).
Local Abbreviation host_walk := (walk point event stepP).
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation shown i sigma own h cmd K s :=
  (client_at i (at_host i sigma own h cmd K) (sigma,Running cmd K s)).
Local Abbreviation caller := NativeUnrBufferSteps.outside_calls.
Local Abbreviation tagged := NativeUnrBufferTags.tagged.
Local Abbreviation whole := NativeUnrBufferHost.whole.

(* Neither a read of an object or span, nor a successful write into
   a field of an object, can operate on a whole FrameBuffer. *)
Lemma reads_value : forall own M p v,
  tagged own M -> fetch M p = Some v ->
  (forall c xs, v <> VVec (RClass c) xs) -> whole own p = false.
Proof.
  intros own M p v Tags F Plain. unfold NativeUnrBufferHost.whole.
  destruct (own (root p)) eqn:Owned; [|reflexivity].
  unfold fetch in F. destruct (lookup _ M) as [cl|] eqn:Read; [|discriminate].
  destruct (current p cl); [|discriminate].
  destruct (NativeCxxValue.path p) as [|st tail]; [|reflexivity].
  destruct (Tags _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Read) Owned) as [c [xs Has]].
  injection F as <-. exfalso. exact (Plain c xs Has).
Qed.

Lemma writes_field : forall own b M p f tail v N,
  tagged own M -> NativeCxxValue.path p = PField f :: tail ->
  assign b M p v = Some N -> own (root p) = false.
Proof.
  intros own b M p f tail v N Tags Field Write.
  destruct (own (root p)) eqn:Owned; [|reflexivity].
  unfold assign in Write. destruct (lookup _ M) as [cl|] eqn:Read; [|discriminate].
  destruct (current p cl); [|discriminate].
  destruct (Tags _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Read) Owned) as [c [xs Has]].
  rewrite Field, Has in Write. discriminate.
Qed.

(* For all ordinary commands, pperform keeps exactly the current
   ownership flags whenever both endpoints are running. *)
Lemma holds_same : forall E enter' open' how member pick cmd K own h e cmd' K' own' h',
  NativeUnrBufferHost.pperform E enter' open' how member pick cmd K own h =
    (e,running cmd' K' own' h') -> own' = own.
Proof.
  intros E enter' open' how member pick cmd K own h e cmd' K' own' h' Step.
  destruct cmd; cbn [NativeUnrBufferHost.pperform] in Step;
    repeat match type of Step with context [match ?r with _ => _ end] => destruct r end;
    try discriminate Step; injection Step; congruence.
Qed.

Lemma outside_host : forall own c K s h, caller own (Running c K s) ->
  NativeUnrBufferHost.outside join (running c K own h) = true.
Proof.
  intros own [] K s h Outside; try reflexivity.
  cbn [NativeUnrBufferHost.outside]. rewrite Outside. reflexivity.
Qed.

Definition ordinary_at check_members cmd K s :=
  (arranges (Running cmd K s) || (calls_table cmd && check_members))%bool = false /\
  forall own, tagged own (memory s) ->
    caller own (Running cmd K s) /\ strayb own (Running cmd K s) = false.

Abbreviation ordinary := (ordinary_at true).

Definition fixed cmd K s e cmd' K' s' :=
  forall E pick, step E run_entry run_open pick (Running cmd K s) = Some (e,Running cmd' K' s').

Lemma exact_step : forall cmd K s e cmd' K' s', fixed cmd K s e cmd' K' s' ->
  forall E pick, step E enter open pick (Running cmd K s) = Some (e,Running cmd' K' s').
Proof. intros. rewrite NativeUnrCalls.same_entered, NativeUnrCalls.same_opened. apply H. Qed.

(* Client_follows recovers the source step of the actual host, including
   its projected store. Here the source step is fixed on every platform
   and every pick. Its result therefore determines the next command,
   frames and client view independently of any reply policy. *)
Lemma host_head : forall i sigma own h cmd K s e cmd' K' s',
  ordinary cmd K s -> fixed cmd K s e cmd' K' s' -> shown i sigma own h cmd K s ->
  exists h', stepP (at_host i sigma own h cmd K) = Some (e,at_host i sigma own h' cmd' K') /\
    (forall a, stepping i a (sigma,Running cmd K s) = Some (e,(sigma,Running cmd' K' s'))) /\
    shown i sigma own h' cmd' K' s'.
Proof.
  intros i sigma own h cmd K s e cmd' K' s' [Pick Safe] Fixed
    ((_ & Seen) & (G & Lead & Accounts & Tags) & _).
  apply Bool.orb_false_iff in Pick as [Pick Local].
  rewrite Bool.andb_true_r in Local.
  cbn [snd] in Seen, Tags.
  destruct (Safe own Tags) as [Outside Clean].
  pose proof (outside_host _ _ _ _ h Outside) as Out.
  set (E := actual i) in *.
  destruct (NativeUnrBufferHost.pperform E enter open join (member_of E) (sigma 0) cmd K own h)
    as [a q] eqn:Do.
  assert (Performed : NativeUnrBufferHost.pstep E enter open (text E) join (member_of E)
      (sigma 0) (running cmd K own h) = Some (a,q)).
  { cbn [NativeUnrBufferHost.pstep]. rewrite Do. reflexivity. }
  destruct (NativeUnrBufferHost.client_follows E enter open (text E) join (member_of E)
    _ _ _ _ _ Seen Out Clean Performed) as (x & Step & Seen').
  rewrite (exact_step _ _ _ _ _ _ _ Fixed) in Step. injection Step as <- <-.
  destruct (NativeUnrBufferSteps.client_cells _ _ _ _ _ _ _ _ _ _ Out Performed) as [_ Client].
  destruct q as [after K0 own' h'| | |]; try contradiction; try solve [inversion Seen'].
  pose proof (holds_same _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Do) as ->.
  assert (Cmd : after = cmd' /\ K0 = K') by (inversion Seen'; auto).
  destruct Cmd as [-> ->].
  assert (Source : forall a, stepping i a (sigma,Running cmd K s) = Some (e,(sigma,Running cmd' K' s'))).
  { intros r. unfold stepping, pace, rest_of. cbn [fst snd].
    rewrite (exact_step _ _ _ _ _ _ _ Fixed), Pick. reflexivity. }
  exists h'. split.
  - unfold stepP. cbn [at_table fst snd]. rewrite Local.
    unfold NativeUnrBufferEndpoint.stepP, NativeUnrBufferEndpoint.advance, NativeUnrBufferHost.ppace. cbn [fst snd].
    rewrite Performed.
    assert (No : NativeUnrBufferHost.parranges (running cmd K own h) = false)
      by (destruct cmd; exact Pick).
    rewrite No. reflexivity.
  - split; [exact Source|].
    split; [exact (conj eq_refl Seen')|]. split; [|exact I].
    eexists. split; [exact (NativeUnrBufferJoin.LedNext _ _ _ (reply_at E 0) _ _ Lead (Source _))|].
    split.
    + exact (NativeUnrBufferSteps.accounts_step _ _ _ Accounts Outside).
    + exact (NativeUnrBufferTags.tags_client E E _ _ (sigma 0) e _ Seen Out Clean Tags
        (exact_step _ _ _ _ _ _ _ Fixed E _)).
Qed.

(* A single event list and an unchanged pick sequence on both machines.
   A continuation may start with any command, including an exception.
   The prefix itself performs no allocation request. *)
Definition paired c K s d L t :=
  forall i sigma own h, shown i sigma own h c K s ->
  exists es h', requests es = [] /\
    host_walk (at_host i sigma own h c K) es (at_host i sigma own h' d L) /\
    (forall pi, source i pi (sigma,Running c K s) es (sigma,Running d L t)) /\
    shown i sigma own h' d L t.

Lemma paired_rest : forall c K s, paired c K s c K s.
Proof.
  intros c K s i sigma own h Before. exists [],h. split; [reflexivity|].
  split; [constructor|]. split; [intro; constructor|exact Before].
Qed.

Lemma paired_step : forall c K s e d L t last F u,
  ordinary c K s -> fixed c K s e d L t -> question e = [] ->
  paired d L t last F u -> paired c K s last F u.
Proof.
  intros c K s e d L t last F u Good Fixed Free Tail i sigma own h Client.
  destruct (host_head _ _ _ _ _ _ _ _ _ _ _ Good Fixed Client) as (h1 & Physical & Logical & C).
  destruct (Tail i sigma own h1 C) as (es & h' & Paid & H & A & End).
  exists (e :: es),h'. split.
  - unfold requests in *. cbn [flat_map]. now rewrite Free, Paid.
  - split; [econstructor; eassumption|]. split; [|exact End].
    intro pi. econstructor; [exact (Logical _)|apply A].
Qed.

Lemma paired_peek : forall p v k K s last F u,
  fetch (memory s) p = Some v -> (forall c xs, v <> VVec (RClass c) xs) ->
  paired (k v) K s last F u -> paired (Peek p k) K s last F u.
Proof.
  intros p v k K s last F u Read Plain Tail.
  refine (paired_step _ _ _ (Action Access) _ _ _ _ _ _ _ _ eq_refl Tail).
  - split; [reflexivity|]. intros own T. exact (conj I (reads_value _ _ _ _ T Read Plain)).
  - intros E pick. cbn [step NativeUnrMachine.perform]. rewrite Read. reflexivity.
Qed.

Lemma paired_load : forall p v k K s last F u,
  fetch (memory s) p = Some v -> NativeCxxLogic.proper v = true ->
  (forall c xs, v <> VVec (RClass c) xs) ->
  paired (k v) K s last F u -> paired (Load p k) K s last F u.
Proof.
  intros p v k K s last F u Read Live Plain Tail.
  refine (paired_step _ _ _ (Action Access) _ _ _ _ _ _ _ _ eq_refl Tail).
  - split; [reflexivity|]. intros own T. exact (conj I (reads_value _ _ _ _ T Read Plain)).
  - intros E pick. cbn [step NativeUnrMachine.perform]. rewrite Read.
    destruct v; try reflexivity; discriminate Live.
Qed.

Lemma paired_write : forall b p f tail v M k K s last F u,
  NativeCxxValue.path p = PField f :: tail ->
  assign b (memory s) p v = Some M ->
  paired k K (State M (next s)) last F u -> paired (Write b p v k) K s last F u.
Proof.
  intros b p f tail v M k K s last F u Path Write Tail.
  refine (paired_step _ _ _ (ChangeCell b p v) _ _ _ _ _ _ _ _ eq_refl Tail).
  - split; [reflexivity|]. intros own T. exact (conj I (writes_field _ _ _ _ _ _ _ _ T Path Write)).
  - intros E pick. cbn [step NativeUnrMachine.perform]. rewrite Write. reflexivity.
Qed.

Lemma paired_begin : forall v k K s last F u,
  paired (k (at_cell (next s))) (Automatic (next s) :: K) (born v s) last F u ->
  paired (Begin v k) K s last F u.
Proof.
  intros v k K s last F u Tail.
  refine (paired_step _ _ _ (BeginCell v) _ _ _ _ _ _ _ _ eq_refl Tail).
  - split; [reflexivity|intros; exact (conj I eq_refl)].
  - intros E pick. reflexivity.
Qed.

Lemma paired_leave : forall a cl M n k K last F u,
  paired k K (State M n) last F u ->
  paired (Leave k) (Automatic a :: K) (State ((a,cl) :: M) n) last F u.
Proof.
  intros a cl M n k K last F u Tail.
  refine (paired_step _ _ _ (EndCell a) _ _ _ _ _ _ _ _ eq_refl Tail).
  - split; [reflexivity|intros; exact (conj I eq_refl)].
  - intros E pick. cbn [step NativeUnrMachine.perform release memory next]. rewrite Nat.eqb_refl. reflexivity.
Qed.

(* Expose only the outer command of the captured function. In particular
   the constructor's span and its reference arguments are read at their
   real places, with the temporary Builder already on the stack. *)
Local Ltac body_at n args :=
  let decl := eval vm_compute in (kernel_function n) in
  let code := match decl with Some ?f => f end in
  let Decl := fresh "Decl" in
  let Entry := fresh "Entry" in
  assert (Decl : kernel_function n = Some code) by (vm_compute; reflexivity);
  pose proof (NativeUnrRunWithin.entered_function n code 0%N args Decl) as Entry;
  cbn [NativeUnrMarks.variant] in Entry;
  rewrite Entry; clear Entry Decl.

Local Ltac head_command :=
  lazymatch goal with |- paired ?c ?K ?s ?last ?F ?u =>
    let cmd := eval hnf in c in change (paired cmd K s last F u)
  end.

Local Ltac control_step :=
  refine (paired_step _ _ _ (Action Control) _ _ _ _ _ _ _ _ eq_refl _);
    [split; [reflexivity|intros; split; first [exact I|reflexivity]]
    |intros E pick; reflexivity|].

Local Ltac place_field :=
  head_command; eapply paired_write;
    [reflexivity
    |cbn [born memory next]; eapply NativeCxxLogic.assign_there;
      [cbn [root member at_cell]; lia|eapply NativeCxxLogic.assign_here; reflexivity]|].
Local Ltac peek_object :=
  head_command; eapply paired_peek;
    [cbn [born memory next]; rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell]; lia);
      unfold fetch; cbn [root at_cell lookup]; rewrite Nat.eqb_refl; reflexivity|intros; discriminate|].
Local Ltac read_parameter :=
  head_command; eapply paired_load;
    [unfold fetch; cbn [born memory next root at_cell lookup]; rewrite Nat.eqb_refl; reflexivity
    |reflexivity|intros; discriminate|].

Lemma paired_fuel : forall M n k K last F u,
  paired (k (RVal (enc_fuel fuel_bound))) K (State M (S (S n))) last F u ->
  paired (Invoke 20 [] k) K (State M n) last F u.
Proof.
  intros M n k K last F u Tail.
  control_step. body_at 20%positive (@nil rv). control_step.
  head_command. apply paired_begin. head_command. apply paired_begin.
  read_parameter. place_field. peek_object.
  head_command. cbn [born memory next]. apply paired_leave. apply paired_leave.
  control_step. control_step. exact Tail.
Qed.

Theorem paired_builder : forall M n K pc pl ps goal facts kind current k ret q first count fc fl,
  NativeCxxLogic.below n M ->
  fetch M pc = Some (VObj C_Context fc) ->
  fetch M ps = Some (VSpan q first count) ->
  fetch M pl = Some (VObj C_CoreLimits fl) ->
  let v := empty_builder pc pl q first count in
  paired (declaring_builder pc pl ps goal facts kind current k ret) K (State M n)
    (Begin v (builder_live pc pl ps goal facts k ret)) K (State M (S (S (S (S n))))).
Proof.
  intros M n K pc pl ps goal facts kind current k ret q first count fc fl Low ReadC ReadP ReadL v.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ ReadC Low) as C.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ ReadL Low) as L.
  destruct (builder_invoke pc pl ps goal facts kind current k ret q first count)
    as (read & Start & Loaded).
  rewrite Start. eapply paired_load; [exact ReadP|reflexivity|intros; discriminate|].
  rewrite Loaded. control_step.
  body_at 434%positive ([RLoc pc; RVal (VSpan q first count); RLoc pl]).
  head_command. apply paired_begin. head_command. eapply paired_peek.
  { cbn [born memory next]. rewrite NativeCxxLogic.fetch_there by lia. exact ReadC. }
  { intros; discriminate. }
  head_command. apply paired_begin. head_command. eapply paired_peek.
  { cbn [born memory next]. rewrite !NativeCxxLogic.fetch_there by lia. exact ReadL. }
  { intros; discriminate. }
  place_field. read_parameter. place_field. place_field.
  head_command. cbn [memory next born]. apply paired_fuel.
  place_field. place_field. place_field. place_field. place_field. place_field.
  peek_object. head_command. cbn [memory next]. apply paired_leave. apply paired_leave.
  control_step. apply paired_rest.
Qed.

(* A source course ending at a particular Begin cannot be extended by
   another course ending at the same clock. Begin advances the clock,
   even when the object asks its allocator for nothing. *)
Lemma begin_advances : forall i a d v z,
  stepping i a d = Some (BeginCell v,z) -> count d < count z.
Proof.
  intros i a [sigma x] v z Clock.
  unfold stepping, pace in Clock. cbn [fst snd] in Clock.
  destruct (step _ _ _ _ _) as [[ev y]|] eqn:Step; [|discriminate].
  injection Clock as -> <-.
  destruct x as [c K s|e K s|o]; cbn [step] in Step;
    [destruct c; cbn [NativeUnrMachine.perform] in Step|unfold NativeUnrMachine.unwind in Step|discriminate].
  all: repeat match type of Step with context [match ?r with _ => _ end] => destruct r end;
    unfold NativeUnrMachine.wrong in Step; try discriminate Step.
  injection Step as <- <-. exact (Nat.lt_succ_diag_r _).
Qed.

Lemma birth_later : forall i pi es d v z,
  source i pi d (es ++ [BeginCell v]) z -> ~ lost z -> count d < count z.
Proof.
  intros i pi es. induction es as [|e es IH]; intros d v z Run Live;
    cbn [app] in Run; inversion Run as [|? ? mid ? ? Step More]; subst.
  - inversion More; subst. exact (begin_advances _ _ _ _ _ Step).
  - destruct (course_interval _ _ _ _ _ More Live) as [Good _].
    assert (One : source i pi d [e] mid) by (econstructor; [exact Step|constructor]).
    destruct (course_interval _ _ _ _ _ One Good) as [_ [Le _]].
    exact (Nat.le_lt_trans _ _ _ Le (IH _ _ _ More Live)).
Qed.

Lemma same_birth : forall i pi es fs d v z w,
  source i pi d (es ++ [BeginCell v]) z -> source i pi d (fs ++ [BeginCell v]) w ->
  ~ lost z -> ~ lost w -> count z = count w -> es = fs /\ z = w.
Proof.
  intros i pi es. induction es as [|e es IH]; intros [|f fs] d v z w Left Right A B Clock;
    cbn [app] in Left, Right;
    inversion Left as [|? ? x ? ? Step More]; inversion Right as [|? ? y ? ? Step' More']; subst;
    assert (Same : x = y) by congruence; subst y.
  - inversion More; inversion More'; subst. split; reflexivity.
  - inversion More; subst. pose proof (birth_later _ _ _ _ _ _ More' B). lia.
  - inversion More'; subst. pose proof (birth_later _ _ _ _ _ _ More A). lia.
  - assert (Eq : e = f) by congruence. subst f.
    destruct (IH _ _ _ _ _ More More' A B Clock) as [-> ->]. split; reflexivity.
Qed.

Lemma running_below : forall i sigma own h c K M n,
  shown i sigma own h c K (State M n) -> NativeCxxLogic.below n M.
Proof.
  intros i sigma own h c K M n ([_ Seen] & _). cbn [snd] in Seen.
  eapply caller_below with (E := actual i) (own := own) (h := h);
    [inversion Seen; assumption|inversion Seen; reflexivity].
Qed.

(* Transfer the table link to the physical store reached by this walk.
   The map is read at the same place in the final client's view. *)
Lemma running_link : forall i area old gq t dt g sigma own h c K M n,
  linked area old gq t dt g ->
  shown i sigma own h c K (State M n) ->
  map_at T_divisions (rows t) g (State M n) (receiver area) ->
  linked area h gq t dt g.
Proof.
  intros i area old gq t dt g sigma own h c K M n
    (Table & Nodes & Rows & Fit & _ & Own)
    ((_ & Seen) & (G & _ & _ & Tags) & _) Map.
  cbn [snd] in Seen.
  assert (View : view NativeUnrBufferSource.kernel_anatomy own h = State M n)
    by (inversion Seen; reflexivity).
  split; [exact Table|]. split; [exact Nodes|]. split; [exact Rows|]. split; [exact Fit|].
  split; [|exact Own]. exact (projected_map _ _ _ _ _ _ _ Map View (separate_map _ _ _ _ _ _ _ Tags Map Own)).
Qed.

Lemma walk_last : forall y es z, host_walk y es z ->
  forall e w, stepP z = Some (e,w) -> host_walk y (es ++ [e]) w.
Proof.
  intros y es z Run. induction Run as [y|y e z es w Head _ Tail]; intros a final Step.
  - econstructor; [exact Step|constructor].
  - econstructor; [exact Head|exact (Tail a final Step)].
Qed.

(* Complete the constructor prefix of builder_placed. The same trace
   works on every reply policy. Every witness of the source course to
   this declaration has that trace and those unused picks. *)
Theorem builder_birth : forall i sigma own h k ret K M c pc pl ps goal facts kind current q first count fc fl,
  let run := declaring_builder pc pl ps goal facts kind current k ret in
  let start := (sigma, Running run K (State M c)) in
  let initial := at_host i sigma own h run K in
  client_at i initial start ->
  fetch M pc = Some (VObj C_Context fc) ->
  fetch M ps = Some (VSpan q first count) ->
  fetch M pl = Some (VObj C_CoreLimits fl) ->
  let v := empty_builder pc pl q first count in
  let a := S (S (S (S c))) in
  let live := builder_live pc pl ps goal facts k ret in
  let after := born v (State M a) in
  let K' := Automatic a :: K in
  let call := live (at_cell a) in
  let target := (sigma, Running call K' after) in
  exists es saved,
    let trace := es ++ [BeginCell v] in
    let before := at_host i sigma own saved (Begin v live) K in
    let final := at_host i sigma own (NativeUnrBufferClient.declared v saved) call K' in
    requests es = [] /\ host_walk initial es before /\
    client_at i before (sigma,Running (Begin v live) K (State M a)) /\
    stepP before = Some (BeginCell v,final) /\ host_walk initial trace final /\
    (forall pi, through_call i start pi trace target) /\
    (forall pi fs tau, source i pi start (fs ++ [BeginCell v]) (tau,Running call K' after) ->
      fs = es /\ tau = sigma) /\
    client_at i final target /\
    truns (actual i) kernel_special
      (TRunning (TCall false T_divisions 127 [] TReturn) [] (header_storage (S a)))
      [Action Control; Action Control] []
      (TRunning (TReturn (HVal (table_object Leaf))) [] (header_storage (S a))) /\
    linked (first_site a) (NativeUnrBufferClient.declared v saved) 0 Leaf [] 0 /\
    map_at T_divisions (rows Leaf) 0 after (divisions_field a) /\
    NativeCxxLogic.below (next after) (memory after).
Proof.
  intros i sigma own h k ret K M c pc pl ps goal facts kind current q first count fc fl
    run start initial Client ReadC ReadP ReadL v a live after K' call target.
  pose proof (running_below i sigma own h run K M c Client) as Low.
  destruct (paired_builder M c K pc pl ps goal facts kind current k ret q first count fc fl
    Low ReadC ReadP ReadL i sigma own h Client) as (es & saved & Paid & Walk & Course & Before).
  destruct (declares_cell i sigma own saved v live K M a Before) as (Step & Source & Client').
  assert (End : forall pi, source i pi start (es ++ [BeginCell v]) target).
  { intro pi. eapply course_app; [exact (Course pi)|]. econstructor; [exact (Source _)|constructor]. }
  assert (Same : forall pi fs tau, source i pi start (fs ++ [BeginCell v]) (tau,Running call K' after) ->
      fs = es /\ tau = sigma).
  { intros pi fs tau Other.
    destruct (same_birth _ _ _ _ _ _ _ _ Other (End pi))
      as [Trace Eq]; [intros [Bad|Bad]; discriminate|intros [Bad|Bad]; discriminate|reflexivity|].
    split; [exact Trace|exact (f_equal fst Eq)]. }
  pose proof (builder_placed i sigma own h k ret K M c pc pl ps goal facts kind current q first count fc fl
    Client ReadC ReadP ReadL) as Placed.
  exists es,saved. split; [exact Paid|]. split; [exact Walk|]. split; [exact Before|].
  split; [exact Step|]. split; [exact (walk_last _ _ _ Walk _ _ Step)|].
  split.
  - intro pi. destruct (Placed pi) as (fs & tau & _ & _ & Path & _).
    destruct (Same _ _ _ (proj1 Path)) as [-> ->]. exact Path.
  - split; [exact Same|]. split; [exact Client'|].
    destruct (Placed (reply_at (actual i))) as (fs & tau & old & _ & _ & _ & _ & Table & Link & Map & Bound).
    split; [exact Table|]. split; [|exact (conj Map Bound)].
    exact (running_link i (first_site a) _ _ _ _ _ sigma own _ call K' (memory after) (next after)
      Link Client' Map).
Qed.
