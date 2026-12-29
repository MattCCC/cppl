From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTableCompared NativeUnrTablePickedPolicy NativeUnrTablePickedWalk NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrTableBuilder NativeUnrTableBirth NativeUnrTableArguments NativeUnrTableDepth NativeUnrTableRegistration
  NativeUnrTableRegistrationInput NativeUnrTableRegistrationFlow NativeUnrTableRegistrationBound
  NativeUnrTableRegistrationClient NativeUnrTableRegistrationConstrain NativeUnrTableRegistrationTerms
  NativeUnrTableRegistrationHost NativeUnrTableRegistrationPhysical NativeUnrTableRegistrationNext
  NativeUnrTableClientPath
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableInsertCalls NativeUnrTableParked NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues NativeKernelLinearMembers
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource NativeUnrTableDispatch
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeUnrTableSource NativeUnrTableRank NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeCxxOrderBridge NativeUnrCalls NativeUnrBufferTags.
From CppL Require Import NativeUnrTablePathStep NativeUnrTablePathRecurse NativeUnrTablePathFind NativeUnrTablePathMove.
From CppL Require Import NativeUnrTableIterators NativeUnrTablePathEmplace NativeUnrTableValuesPhysical NativeUnrTableValuesClient NativeUnrTableRecorded.
From CppL Require NativeUnrTableValues.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation compare_key := (NativeUnrTableDispatch.key_order C_TypedTermOrder).
Local Abbreviation turning := NativeCxxOrderBridge.turning.
Local Abbreviation entry := NativeUnrRun.kernel_enter.
Local Abbreviation opening := NativeUnrRun.kernel_open.
Local Abbreviation row_need := ([Row (i_key T_values) (i_value T_values)]).
Local Abbreviation key_by n := (Auto (at_cell n)).
Local Abbreviation at_exit M f r := (Stopped (NativeUnrTableStack.returned (State M f) r)).

(* The abstract copy asks for a list. A failing request appears among
   the individual physical claims at exactly the same allocator offset. *)
Lemma claimed_cause : forall E c ds j e, serve E c j ds = Some e ->
  exists k d, In (c,k,[d]) (wanted (NativeUnrTableValues.each_asked E c j ds)) /\
    serve E c k [d] = Some e.
Proof.
  intros E c ds. induction ds as [|d ds IH]; intros j e Answer; [discriminate|].
  change (d :: ds) with ([d] ++ ds) in Answer.
  rewrite NativeUnrTableValues.serve_app in Answer.
  cbn [NativeUnrTableValues.each_asked].
  destruct (serve E c j [d]) as [err|] eqn:One.
  - exists j,d. split; [now left|now rewrite One].
  - destruct (IH _ _ Answer) as (k & need & In & Fail).
    exists k,need. split; [now right|exact Fail].
Qed.

Lemma request_start : forall E enter open x es y,
  NativeUnrMachine.runs E enter open x es y ->
  forall c j ds, In (RequestAt c j ds) es -> j = 0.
Proof.
  intros E enter open x es y Run.
  induction Run as [x|pick x event y es z Step Run IH]; intros c j ds At; [contradiction|].
  destruct At as [->|At]; [|exact (IH _ _ _ At)].
  destruct x as [cmd K s|ex K s|o]; cbn [NativeUnrMachine.step] in Step;
    [| |discriminate Step]; injection Step as Step.
  - destruct cmd; cbn [NativeUnrMachine.perform] in Step;
      repeat match type of Step with context [match ?t with _ => _ end] => destruct t end;
      try discriminate Step; now injection Step.
  - unfold NativeUnrMachine.unwind in Step.
    repeat match type of Step with context [match ?t with _ => _ end] => destruct t end;
      discriminate Step.
Qed.

Definition accounted E fs rs :=
  forall c q ds, In (RequestAt c q ds) fs -> forall x, serve E c q ds = Some x ->
    exists k needs, In (c,k,needs) rs /\ serve E c k needs = Some x.

Lemma copy_accounted : forall E E' enter open x es y fs,
  NativeUnrMachine.runs E' enter open x es y -> copy_cost E es fs ->
  accounted E es (requests fs).
Proof.
  intros * Run (common & copies & Src & Bill) c q ds At ex Refused.
  pose proof (request_start _ _ _ _ _ _ Run _ _ _ At) as ->.
  assert (Member : In (c,0,ds) (requests es)).
  { apply in_flat_map. exists (RequestAt c 0 ds). split;[exact At|now left]. }
  rewrite Src in Member. rewrite Bill. apply in_app_or in Member. destruct Member as [Same|Copy].
  - exists 0,ds. split;[apply in_or_app;now left|exact Refused].
  - destruct (claimed_cause _ _ _ _ _ Refused) as (k & d & Item & Fail).
    exists k,[d]. split;[|exact Fail]. apply in_or_app. right.
    apply in_flat_map. exists (c,0,ds). split;[exact Copy|now right].
Qed.

Lemma refused_copy : forall E E' enter open x es y fs,
  NativeUnrMachine.runs E' enter open x es y -> copy_cost E es fs ->
  forall e, caused E es e -> caused E fs e.
Proof.
  intros E E' enter open x es y fs Run Cost e (c & j & ds & At & Serve).
  destruct (copy_accounted _ _ _ _ _ _ _ _ Run Cost c j ds At e Serve)
    as (k & needs & In & Fail).
  exists c,k,needs. split;[now apply asked_for|exact Fail].
Qed.

(* Choose the outside policy only after the actual exit clock is
   known. Either copy can throw before the extra comparisons. *)
Lemma values_policy : forall i u base x es y c f,
  source i (table_reply i u) x es y -> ~ lost y ->
  count x = c -> count y = f ->
  exists policy, outside c f base policy /\ c <= f /\ through_call i x (table_reply i policy) es y.
Proof.
  intros i u base x es y c f Run Live <- <-.
  set (policy := fun j => if (count x <=? j) && (j <? count y) then u j else base j).
  destruct (course_interval _ _ _ _ _ Run Live) as (_ & Le & Move).
  exists policy. split.
  - intros j H. unfold policy. destruct (Nat.leb_spec0 (count x) j),
      (Nat.ltb_spec0 j (count y)); cbn [andb]; first [reflexivity|lia].
  - split; [exact Le|]. apply keep_course; [|exact Live]. apply Move. intros j Range.
    unfold table_reply, reply_at. cbn [NativeCxxOrderBridge.turning turn].
    unfold policy. now rewrite (proj2 (Nat.leb_le _ _) (proj1 Range)), (proj2 (Nat.ltb_lt _ _) (proj2 Range)).
Qed.

Definition values_saved own h saved rs t M p g row rs' t' N g' f full r :=
  let same := saved = h /\ rs' = rs /\ t' = t /\ N = M /\ g' = g /\ f = next (client full) in
  match r with
  | Normal a => exists j made, a = put_answer (stamped g' p) j made /\
      if made then
        NativeUnrBufferClient.assigned own true h p (map_value T_values rs') = Some saved /\
        rs' = insert_at j row rs /\ g' = S g /\
        assign true M p (map_value T_values rs') = Some N /\
        f = next (client full) + digits (List.length rs) /\
        exists b, cells t' = insert_at j b (cells t)
      else same
  | Thrown _ => same
  end.

Local Abbreviation client_view := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy).

Lemma values_written : forall E own h M c rs t p g row rs' t' N g' f full r,
  NativeUnrBufferHost.tidy E own h -> client_view own h = State M c ->
  NativeUnrBufferTags.tagged own M -> own (root p) = false ->
  values_update rs t M p g row rs' t' N g' f full r -> c <= f ->
  exists saved,
    values_saved own h saved rs t M p g row rs' t' N g' f full r /\
    NativeUnrBufferHost.tidy E own (at_clock saved f) /\
    client_view own (at_clock saved f) = State N f /\ NativeUnrBufferTags.tagged own N.
Proof.
  intros * T View Tags Free Update Time.
  assert (Write : exists saved, values_saved own h saved rs t M p g row rs' t' N g' f full r /\
      NativeUnrBufferHost.tidy E own saved /\ client_view own saved = State N c /\
      NativeUnrBufferTags.tagged own N).
  { destruct r as [a|err].
    - destruct Update as (j & [|] & Eq & Change).
      + destruct Change as (Rows & Gen & Assign & Rest).
        destruct (plain_store _ _ _ _ _ _ _ _ _ T View Tags Free Assign) as (saved & Written & Done).
        exists saved. split; [|exact Done]. exists j,true.
        exact (conj Eq (conj Written (conj Rows (conj Gen (conj Assign Rest))))).
      + destruct Change as (-> & -> & -> & -> & EqClock).
        exists h. split; [|exact (conj T (conj View Tags))].
        exists j,false. repeat split; assumption.
    - destruct Update as (-> & -> & -> & -> & EqClock).
      exists h. split; [|exact (conj T (conj View Tags))]. repeat split; assumption. }
  destruct Write as (saved & Change & Ready & Same & Marked).
  destruct (digits_preserve saved (f-c)) as (_ & End & Last).
  specialize (End E own Ready). specialize (Last own). rewrite digits_store in End, Last.
  assert (Clock : next (client saved) + (f-c) = f).
  { rewrite <- (NativeUnrBufferHost.view_next own saved), Same. cbn [next]. lia. }
  rewrite Clock in End, Last. rewrite Same in Last.
  exists saved. exact (conj Change (conj End (conj Last Marked))).
Qed.

(* Builder::value calls emplace with two lvalues. The logical expression
   describes the physical terms tree at the second argument. *)
Theorem values_emplace_ranked : forall i a ds L G budget st rs A M c B m op part cq gq t w s v addr idx g
    x te rows sigma own h k K base,
  let p := values_field a in let key := at_cell addr in let expr := at_cell idx in
  let kv := enc_typed w s v in let ex := enc_expression rows x in
  let cmd := Invoke 137 [RLoc p;RLoc key;RLoc expr] k in
  let start := (sigma,Running cmd K (State M c)) in
  NativeKernelLinear.builder_at M a ds L G budget st ->
  table_in B cq gq t -> (depth t < 2 ^ 28)%Z -> values_kept B t rs ->
  map_at T_values rs g (State M c) p -> NativeCxxLogic.below m B ->
  VKeys.key_fits (w,s,v) -> fetch M key = Some kv -> fetch A key = Some kv ->
  fetch M expr = Some ex -> fetch A expr = Some (expression_at te x) -> holds_terms B te rows ->
  client_at i (at_host i sigma own h cmd K) start ->
  exists full physical policy es fs tau clock saved N f r rs' t' g',
    let called := values_start [] A c B m op part cq key expr TReturn [] in
    let target := (tau,ends k K (State N f) r) in
    value_position t (enc_typed w s v) r /\
    through_call i start (table_reply i (finish_code
      (collected (actual i) (Context addr t M p key g) (InTable c sigma called) fs (turn (actual i))) clock)) es target /\
    walk cursor event (table_step (actual i) (Context addr t M p key g))
      (InTable c sigma called) fs (InTable clock tau (lands TReturn [] full physical)) /\
    Forall defined fs /\ copy_cost (actual i) es fs /\
    (forall e, caused (actual i) es e -> caused (actual i) fs e) /\
    ends_alike t' (stamped g' p) physical r /\
    memory (autos full) = A /\ c <= next (autos full) /\
    NativeCxxLogic.below (next (blocks full)) (memory (blocks full)) /\
    (forall donor ys, holds_terms B donor ys -> holds_terms (memory (blocks full)) donor ys) /\
    outside c f base policy /\ c <= f /\
    NativeUnrTableStack.charged (actual i) r (requests es) /\
    NativeUnrTableStack.charged (actual i) r (requests fs) /\
    through_call i start (table_reply i policy) es target /\
    client_at i (response_point (actual i) tau own (at_clock saved f) k K r 0) target /\
    table_in (memory (blocks full)) cq gq t' /\
    values_kept (memory (blocks full)) t' rs' /\
    map_at T_values rs' g' (State N f) p /\
    values_saved own h saved rs t M p g (kv,ex) rs' t' N g' f full r.
Proof.
  intros i a ds L G budget st rs A M c B m op part cq gq t w s v addr idx g x te rows sigma own h k K base
    p key expr kv ex cmd start Builder Table Depth Kept Map Bound Fit Key Phys Expr Physical Terms At.
  destruct (proj1 (builder_values _ _ _ _ _ _ _ _ _ _ Builder Map)) as (names & Names & Good).
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  assert (Own : own_object p) by (split; [reflexivity|constructor; [eexists; reflexivity|constructor]]).
  destruct (values_body_ranked i sigma c M A p g cq gq t rs names B m op part addr idx w s v x te rows
    Table Depth Kept Names Good Fit Low Bound Key Phys Expr Physical Terms Map Own)
    as (u & ns & tau & N & f & r & fs & clock & full & physical & Run & Walk & Safe & Price & Cost & Recorded & Position &
       Autos & Later & Below & Keep & rs' & t' & g' & Table' & Kept' & Map' & Alike & Update).
  destruct (scheduled_invocation _ _ _ _ _ _ _ _ _ _ Run k K) as [Through Restore].
  set (target := (tau,ends k K (State N f) r)).
  set (es := Action Control :: ns).
  assert (Live : ~ lost target) by (intros [Bad|Bad]; destruct r; discriminate).
  assert (End : count target = f) by (destruct r; reflexivity).
  destruct (values_policy i u base start es target c f (proj1 Through) Live eq_refl End)
    as (policy & Out & Time & Call).
  destruct (entering _ _ _ _ _ _ _ _ _ _ At) as (T & View & Tags & ghost & Led & Account).
  destruct (values_written _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T View Tags
    (separate_map _ _ _ _ _ _ _ Tags Map Own) Update Time) as (saved & Written & Ready & New & Marked).
  pose proof (returning _ _ _ _ _ _ _ _ _ Ready New Marked (Restore own ghost Led Account)) as Back.
  assert (Cause : forall e, caused (actual i) es e -> caused (actual i) fs e).
  { exact (refused_copy _ _ _ _ _ _ _ _ (course_runs _ _ _ _ _ _ _ (proj1 Through)) Cost). }
  exists full,physical,policy,es,fs,tau,clock,saved,N,f,r,rs',t',g'. split; [exact Position|].
  split; [rewrite Recorded in Through;exact Through|].
  split; [exact Walk|]. split; [exact Safe|]. split; [exact Cost|]. split; [exact Cause|].
  split; [exact Alike|]. split; [exact Autos|]. split; [exact Later|]. split; [exact Below|].
  split; [exact Keep|]. split; [exact Out|]. split; [exact Time|]. split; [exact Price|]. split.
  - intros e Eq Storage. destruct (Price _ Eq Storage) as (z & j & needs & In & Fail).
    destruct (Cause e (ex_intro _ z (ex_intro _ j (ex_intro _ needs
      (conj (asked_for es z j needs In) Fail))))) as (d & q & ds' & Asked & Denied).
    exists d,q,ds'. split; [|exact Denied]. apply in_flat_map. exists (RequestAt d q ds').
    split; [exact Asked|now left].
  - exact (conj Call (conj Back (conj Table' (conj Kept' (conj Map' Written))))).
Qed.

Theorem values_emplace : forall i a ds L G budget st rs A M c B m op part cq gq t w s v addr idx g
    x te rows sigma own h k K base,
  let p := values_field a in let key := at_cell addr in let expr := at_cell idx in
  let kv := enc_typed w s v in let ex := enc_expression rows x in
  let cmd := Invoke 137 [RLoc p;RLoc key;RLoc expr] k in
  let start := (sigma,Running cmd K (State M c)) in
  NativeKernelLinear.builder_at M a ds L G budget st ->
  table_in B cq gq t -> (depth t < 2 ^ 28)%Z -> values_kept B t rs ->
  map_at T_values rs g (State M c) p -> NativeCxxLogic.below m B ->
  VKeys.key_fits (w,s,v) -> fetch M key = Some kv -> fetch A key = Some kv ->
  fetch M expr = Some ex -> fetch A expr = Some (expression_at te x) -> holds_terms B te rows ->
  client_at i (at_host i sigma own h cmd K) start ->
  exists full physical policy es fs tau clock saved N f r rs' t' g',
    let called := values_start [] A c B m op part cq key expr TReturn [] in
    let target := (tau,ends k K (State N f) r) in
    walk cursor event (table_step (actual i) (Context addr t M p key g))
      (InTable c sigma called) fs (InTable clock tau (lands TReturn [] full physical)) /\
    Forall defined fs /\ copy_cost (actual i) es fs /\
    (forall e, caused (actual i) es e -> caused (actual i) fs e) /\
    ends_alike t' (stamped g' p) physical r /\
    memory (autos full) = A /\ c <= next (autos full) /\
    NativeCxxLogic.below (next (blocks full)) (memory (blocks full)) /\
    (forall donor ys, holds_terms B donor ys -> holds_terms (memory (blocks full)) donor ys) /\
    outside c f base policy /\ c <= f /\
    NativeUnrTableStack.charged (actual i) r (requests es) /\
    NativeUnrTableStack.charged (actual i) r (requests fs) /\
    through_call i start (table_reply i policy) es target /\
    client_at i (response_point (actual i) tau own (at_clock saved f) k K r 0) target /\
    table_in (memory (blocks full)) cq gq t' /\
    values_kept (memory (blocks full)) t' rs' /\
    map_at T_values rs' g' (State N f) p /\
    values_saved own h saved rs t M p g (kv,ex) rs' t' N g' f full r.
Proof.
  intros * Builder Table Depth Kept Map Bound Fit Key Phys Expr Physical Terms At.
  destruct (values_emplace_ranked i a ds L G budget st rs A M c B m op part cq gq t w s v addr idx g
    x te rows sigma own h k K base
    Builder Table Depth Kept Map Bound Fit Key Phys Expr Physical Terms At)
    as (full & physical & policy & es & fs & tau & clock & saved & N & f & r & rs' & t' & g' & _ & _ & Run).
  exists full,physical,policy,es,fs,tau,clock,saved,N,f,r,rs',t',g'. exact Run.
Qed.
