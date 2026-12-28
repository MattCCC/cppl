(* Variable lookup at the marked OrderedTable::find. *)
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
From CppL Require Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource NativeUnrTableDispatch
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeCxxOrderBridge NativeKernelCells NativeUnrTableSource NativeCxxInteger.
From CppL Require Import NativeUnrTablePathStep NativeUnrTablePathRecurse.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation turning := NativeCxxOrderBridge.turning.
Local Abbreviation outside := NativeUnrTableTurns.outside.
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation fuel_place a := (NativeCxxValue.member (at_cell a) F_fuel_).

Definition lookup_keys t :=
  exists keys, map fst (rows t) = map NativeKernelLinearValues.enc_key keys /\
    every NativeKernelLinearValues.key_fits keys.

Lemma inserted_keys : forall t w s u ix i t',
  lookup_keys t -> NativeKernelLinearValues.key_fits (w,s,u) ->
  rows t' = insert_at i (enc_typed w s u,V_index ix) (rows t) ->
  lookup_keys t'.
Proof.
  intros * (keys & Rows & Fit) Key More.
  exists (insert_at i (w,s,u) keys). split.
  - rewrite More. unfold insert_at. rewrite !map_app.
    cbn [map]. rewrite <- !firstn_map, <- !skipn_map, Rows. reflexivity.
  - exact (NativeKernelLinearValues.every_insert_at _ _ _ _ _ Fit Key).
Qed.

Definition location t (res : ending (nat * bool)) :=
  match res with
  | Normal (index,true) => Normal index
  | Normal (_,false) => Normal (List.length (cells t))
  | Thrown e => Thrown e
  end.
Definition found_at t g p res :=
  match location t res with
  | Normal index => Normal (RVal (VIter (stamped g p) index))
  | Thrown e => Thrown e
  end.

Definition lookup_start C M c B m op j slot_id key k K :=
  TRunning (TCall false T_variables 135 [HLoc (Slot (at_cell slot_id));HLoc (Auto key)] k) K
    (HStore (State C c) (State M c) (State B m) op j).

Lemma lookup_search : forall E C M c B m op j slot_id root_id t w s u a key g k K,
  let p := vars a in let ks := Auto key in let kv := enc_typed w s u in
  let X := eq (Some kv) in
  let x := lookup_start C M c B m op j slot_id key k K in
  table_in B slot_id root_id t -> lookup_keys t -> NativeKernelLinearValues.key_fits (w,s,u) ->
  NativeCxxLogic.below c M -> fetch M key = Some kv ->
  map_at T_variables (rows t) g (State M c) p ->
  exists ms h r res,
    let y := lands k K h r in
    find_result T_variables (State C c) M c B m op j ks X t k K ms y /\
    picked_walk E ks t M p key g c x ms y /\
    blocks h = State B m /\ memory (autos h) = M /\
    search_result ks X t ms res /\ ends_alike t (stamped g p) r (found_at t g p res) /\
    search_leads E ks t M p key g c ms res (next (client h)).
Proof.
  intros * Table (keys & Names & Fit) Key Low Read Map.
  set (h0 := HStore (State C c) (State M c) (State B m) op j).
  assert (Both : key_at_both h0 ks M key).
  { exists (w,s,u). exact (conj Key (conj Read Read)). }
  pose proof (entry_table_keys T_variables h0 ks t M p key g plain_shown (rows t)
    keys Both Low (proj1 (proj2 Table)) (proj2 (shown_plain B t (rows t)) eq_refl)
    Map Names Fit) as Data.
  pose proof (searching_find E T_variables (State C c) M c B m op j slot_id root_id t ks X
    M p key g k K eq_refl Table (NativeCxxLogic.fetch_root _ _ _ _ Read Low) (fun _ => eq_sym Read)
    Data) as Search.
  destruct (finish_find E T_variables x h0 ks X t M p key g (State C c) M c B m op j k K
    Search (fun _ Same => eq_trans Read Same)) as (ms & y & Result & Walk).
  destruct Result as (h & r & -> & End). exists ms,h,r.
  assert (Outcome : exists res, search_result ks X t ms res /\
      ends_alike t (stamped g p) r (found_at t g p res)).
  { destruct End as (_ & _ & _ & _ & _ & _ & Last). destruct r as [v|e].
    2: { exists (Thrown e). exact (conj Last eq_refl). }
    destruct Last as (index & [node|] & Descent & ->).
    - exists (Normal (index,true)). split; [now exists node|].
      pose proof (descent_here _ _ _ _ _ _ Descent) as Here.
      cbn [ends_alike found_at location]. rewrite <- Here.
      apply HandedIterator, Nat.lt_le_incl, nth_error_Some. rewrite Here. discriminate.
    - exists (Normal (index,false)). split; [exact Descent|].
      cbn [ends_alike found_at location].
      rewrite <- (proj2 (nth_error_None (cells t) (List.length (cells t))) (le_n _)).
      apply HandedIterator, le_n. }
  destruct Outcome as (res & Found & Match). exists res.
  split; [exists h,r; exact (conj eq_refl End)|]. split; [exact Walk|].
  split; [exact (proj1 End)|]. split; [exact (proj1 (proj2 End))|].
  split; [exact Found|]. split; [exact Match|].
  refine (picked_source E T_variables h0 ks X t _ _ _ _ _ x ms [] _ res _
    Data I _ eq_refl Found _ (or_introl (conj eq_refl _))).
  - exact (proj2 (proj1 (NoDup_cons_iff _ _) (proj1 (proj2 (proj2 Table))))).
  - rewrite app_nil_r. exact Walk.
  - destruct r; reflexivity.
Qed.

Lemma lookup_report : forall E M c a key w s u t g ks X ms res d base,
  let p := vars a in let kv := enc_typed w s u in
  fetch M key = Some kv -> map_at T_variables (rows t) g (State M c) p ->
  search_result ks X t ms res -> search_leads E ks t M p key g c ms res d ->
  exists policy qs last,
    let trace := search_trace E M (List.length (cells t)) p key g c qs last d in
    outside c d base policy /\ c <= d /\ script ks (cells t) ms qs last /\
    (forall rs, trace rs -> NativeUnrTableStack.charged E (found_at t g p res) rs) /\
    reports (turning E policy) (Invoke 135 [RLoc p;RLoc key]) (State M c) trace
      (State M d) (found_at t g p res).
Proof.
  intros * Get Map Search (qs & last & Script & Le & Pick).
  destruct (Pick base) as (policy & Out & Use). exists policy,qs,last.
  split; [exact Out|]. split; [exact Le|]. split; [exact Script|]. split.
  { intros rs Trace. destruct res as [[index [|]]|e]; try (intros err Bad; discriminate).
    destruct (refused_last _ _ _ _ _ _ _ Search Script) as [z ->].
    exact (charged_trace _ _ _ _ _ _ _ _ _ _ _ _ Trace). }
  pose proof (proj2 (Use policy (fun _ _ => eq_refl))) as Find.
  assert (Given : key_given T_variables kv (RLoc key) (State M c) (RLoc key) key (State M c)).
  { split; [exact (conj Get (conj eq_refl eq_refl))|repeat split; reflexivity]. }
  eapply reports_ordered with (T := T_variables) (o := C_TypedTermOrder)
    (m := "find") (g := g) (rows := rows t);
    [exact (NativeUnrTableDispatch.find_entry _)|now left|reflexivity|exact Map|].
  change (reports (turning E policy) (compared_find kernel_layout (NativeUnrTableDispatch.key_order C_TypedTermOrder)
    p (RLoc key)) (State M c) (search_trace E M (List.length (cells t)) p key g c qs last d) (State M d) (found_at t g p res)).
  unfold compared_find. eapply reports_next; [exact (as_map_arrives _ _ _ _ _ _ _ _ Map)|].
  cbv beta iota. eapply reports_keyed; [exact Given|reflexivity|].
  rewrite NativeUnrTableInsert.rows_cells. intros k K. unfold sequel.
  eapply silent_suffix; [exact (Find _ K)|]. destruct res as [[index hit]|e].
  - cbn [ends fst snd].
    pose proof (iterator_arrives (turning E policy) NativeUnrRun.kernel_enter NativeUnrRun.kernel_open
      _ _ _ _ _ (if hit then index else List.length (cells t))
      (map_clock _ _ _ _ _ d Map) (fun it => k (RVal it)) K) as Finish.
    destruct hit; exact Finish.
  - apply goes_here.
Qed.

(* A method with an unchanged caller heap can resume with every
   allocator request and pick consumed by the actual method. *)
Definition read_return i origin policy history tau own h k K M d r
    a pending D m slot_id root_id vt cq gq tree dt gen A B method j :=
  let target := (tau, ends k K (State M d) r) in
  through_call i origin (table_reply i policy) history target /\
  client_at i (response_point (actual i) tau own h k K r 0) target /\
  linked (Site (divisions_field a) cq A B method j) h gq tree dt gen /\
  registered a tree M pending /\ variable_link a M D m slot_id root_id vt.

Lemma member_read : forall i origin pre base sigma own h id args k K M c
    a pending D m slot_id root_id vt cq gq tree dt gen A B method j P d r policy,
  let cmd := Invoke id args k in let start := (sigma,Running cmd K (State M c)) in
  let target tau := (tau,ends k K (State M d) r) in
  carrying i origin base pre sigma own h cmd K M c
    a pending D m slot_id root_id vt cq gq tree dt gen A B method j ->
  outside c d base policy -> c <= d ->
  reports (turning (actual i) policy) (Invoke id args) (State M c) P (State M d) r ->
  exists es tau,
    P (requests es) /\ through_call i start (table_reply i policy) es (target tau) /\
    read_return i origin policy (pre ++ es) tau own (at_clock h d) k K M d r
      a pending D m slot_id root_id vt cq gq tree dt gen A B method j.
Proof.
  intros * (Before & At & Link & Count & Table) Out Later Method.
  rewrite <- (reply_table i policy) in Method.
  destruct (invocation_course _ _ _ _ _ _ _ _ Method sigma k K)
    as (notes & tau & _ & Price & Call & Restore).
  destruct (entering _ _ _ _ _ _ _ _ _ _ At) as (Tidy & View & Tags & G & Led & Accounts).
  destruct (digits_preserve h (d-c)) as (_ & End & Last).
  specialize (End (actual i) own Tidy). specialize (Last own).
  rewrite digits_store in End, Last. rewrite View in Last.
  assert (Clock : next (client h) + (d-c) = d).
  { rewrite <- (NativeUnrBufferHost.view_next own h), View. cbn [next]. lia. }
  rewrite Clock in End, Last. cbn [memory] in Last.
  pose proof (returning _ _ _ _ _ _ _ _ _ End Last Tags (Restore own G Led Accounts)) as Back.
  assert (Prior : source i (table_reply i policy) origin pre start).
  { eapply (proj2 (proj2 (course_interval _ _ _ _ _ (proj1 Before)
      ltac:(intros [Bad|Bad]; discriminate)))).
    intros z [_ Bound]. unfold table_reply,reply_at. cbn [turning turn].
    rewrite Out; [reflexivity|left; exact Bound]. }
  exists (Action Control :: notes),tau. split; [exact Price|]. split; [exact Call|].
  split.
  { apply keep_course; [eapply course_app; [exact Prior|exact (proj1 Call)]|].
    destruct r; intros [Bad|Bad]; discriminate. }
  split; [exact Back|]. split; [|exact (conj Count Table)].
  destruct Link as (In & Below & Rows & Fit & Map & Owned).
  exact (conj In (conj Below (conj Rows (conj Fit (conj (map_clock _ _ _ _ _ d Map) Owned))))).
Qed.

Definition lookup_response i origin pre base sigma own h k K M c
    a pending D m slot_id root_id vt cq gq tree dt gen A B method j
    w s u f C op part resume stack :=
  let p := vars a in let key := at_cell f in let ks := Auto key in
  let x := lookup_start C M c D m op part slot_id key resume stack in
  let X := eq (Some (enc_typed w s u)) in
  let start := (sigma,Running (find_call a f k) K (State M c)) in
  exists vg ms full physical res policy qs last es tau,
    let y := lands resume stack full physical in
    let d := next (client full) in let r := found_at vt vg p res in
    let target := (tau,ends k K (State M d) r) in
    map_at T_variables (rows vt) vg (State M c) p /\
    find_result T_variables (State C c) M c D m op part ks X vt resume stack ms y /\
    picked_walk (actual i) ks vt M p key vg c x ms y /\
    blocks full = State D m /\ memory (autos full) = M /\
    search_result ks X vt ms res /\ ends_alike vt (stamped vg p) physical r /\
    outside c d base policy /\ c <= d /\ script ks (cells vt) ms qs last /\
    search_trace (actual i) M (List.length (cells vt)) p key vg c qs last d (requests es) /\
    NativeUnrTableStack.charged (actual i) r (requests es) /\
    through_call i start (table_reply i policy) es target /\
    read_return i origin policy (pre ++ es) tau own (at_clock h d) k K M d r
      a pending D m slot_id root_id vt cq gq tree dt gen A B method j.

Lemma variable_find : forall i origin pre base sigma own h k K M c
    a pending D m slot_id root_id vt cq gq tree dt gen A B method j w s u f
    C op part resume stack,
  carrying i origin base pre sigma own h (find_call a f k) K M c
    a pending D m slot_id root_id vt cq gq tree dt gen A B method j ->
  fetch M (at_cell f) = Some (enc_typed w s u) ->
  lookup_keys vt -> NativeKernelLinearValues.key_fits (w,s,u) ->
  lookup_response i origin pre base sigma own h k K M c
    a pending D m slot_id root_id vt cq gq tree dt gen A B method j
    w s u f C op part resume stack.
Proof.
  intros * Before Get Keys Fit.
  destruct Before as (Through & At & Link & Count & Table & Low & Vars).
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
  destruct (NativeUnrTableStable.current_map T_variables (rows vt) (State M c) (vars a) eq_refl)
    as [[vg Map]|Gone]; [|contradiction].
  destruct (lookup_search (actual i) C M c D m op part slot_id root_id vt w s u
    a (at_cell f) vg resume stack Table Keys Fit Below Get Map)
    as (ms & full & physical & res & Result & Walk & Blocks & Autos & Search & Same & Leads).
  destruct (lookup_report _ _ _ _ _ w s u _ _ _ _ _ _ _ base Get Map Search Leads)
    as (policy & qs & last & Out & Time & Script & Paid & Call).
  destruct (member_read i origin pre base sigma own h 135 [RLoc (vars a);RLoc (at_cell f)]
    k K M c a pending D m slot_id root_id vt cq gq tree dt gen A B method j _ _ _ policy
    (conj Through (conj At (conj Link (conj Count (conj Table (conj Low Vars)))))) Out Time Call)
    as (es & tau & Price & Path & Return).
  exists vg,ms,full,physical,res,policy,qs,last,es,tau.
  split; [exact Map|]. split; [exact Result|]. split; [exact Walk|]. split; [exact Blocks|].
  split; [exact Autos|]. split; [exact Search|]. split; [exact Same|].
  split; [exact Out|]. split; [exact Time|]. split; [exact Script|]. split; [exact Price|].
  exact (conj (Paid _ Price) (conj Path Return)).
Qed.

Definition read_value c v := match c with Load _ k => k v | _ => c end.
Definition enter_at c p := match c with Begin _ k => k p | _ => c end.

Definition search_after a p q n tail w s x y f :=
  let call := key_code a p q n (SSeq find_stmt tail) in
  let copied := resolver call (RVal (quotient_value w s x y)) in
  let started := read_value copied (type_value w s) in
  resolver (enter_at started (at_cell f)).

Lemma exact_find : forall a p q n tail w s x y f ret search,
  let ty := NativeCxxValue.member p F_type in
  key_code a p q n (SSeq find_stmt tail) = render_call ty q ret ->
  key_resume a ty w s x y ret f search ->
  search = search_after a p q n tail w s x y f.
Proof.
  intros * Step (load & enter & Read & Born & Call). unfold search_after. rewrite Step.
  cbn [resolver render_call]. rewrite Read. cbn [read_value].
  rewrite Born. cbn [enter_at]. now rewrite Call.
Qed.

Local Ltac head_command :=
  lazymatch goal with |- paired ?c ?K ?s ?last ?F ?u =>
    let cmd := eval hnf in c in change (paired cmd K s last F u)
  end.

Definition after_find M c i g a := tick (born (VIter (stamped g (vars a)) i) (State M c)).
Definition end_call a k := Invoke 134 [RLoc (vars a)] k.

Definition missing_key a p q n f tail :=
  run_statement variable_kind None
    [("key",LObj (RClass C_TypedTerm) (at_cell f));
     ("frame",LObj (RClass 9%positive) (at_cell (S n)));
     ("factors",LRef (RVec (RClass C_Term)) (at_cell q));
     ("type",LRef (RClass C_IntType) (NativeCxxValue.member p F_type)); ("this",LRef RAny (at_cell a))]
    tail (fun _ => done CNext) (fun u => Leave (after_frame n u)).

Definition found_key c k := Invoke 124 [RLoc (at_cell c)] k.

Definition as_index ix := RVal (VExp (RInt (KU 32)) (RClass C_CoreError) true
  (VInt (KU 32) (NativeCxxInteger.convert (KU 32) (Z.of_nat ix)))).
Definition index_result n (next : rv -> command) :=
  forall selected, exists load,
    next (RLoc selected) = Load (NativeCxxValue.member selected F_second) load /\
    forall ix, load (V_index ix) = Leave (Leave (after_frame n (CReturn (as_index ix)))).

Lemma find_branch : forall a p q n tail w s x y f i g M c K rows,
  map_at T_variables rows g (State M c) (vars a) -> a < c ->
  let it := stamped g (vars a) in let top := Automatic c :: K in let slot_state := after_find M c i g a in
  exists k,
    paired (search_after a p q n tail w s x y f (RVal (VIter it i))) K (State M c)
      (end_call a k) top slot_state /\
    let cmd := k (RVal (VIter it (List.length rows))) in
    if Nat.eqb i (List.length rows)
    then paired cmd top slot_state (missing_key a p q n f tail) K (State M (S (S c)))
    else exists next, paired cmd top slot_state (found_key c next) top slot_state /\
      index_result n next.
Proof.
  intros * Map Bound.
  unfold search_after,key_code,run_statement.
  remember NativeUnrRun.kernel_marks as marks eqn:Marks.
  assert (Mark : NativeUnrMarks.table_here marks division_scope (EId "variables_" []) = true)
    by (rewrite Marks; vm_compute; reflexivity).
  assert (Find : forall arg, NativeUnrMarks.table_entry marks (NativeUnrMarks.Calls "find")
    (NativeUnrSource.forms [arg]) = Some 135%positive)
    by (rewrite Marks; exact NativeUnrTableDispatch.find_entry).
  assert (Past : NativeUnrMarks.table_entry marks (NativeUnrMarks.Calls "end")
    (NativeUnrSource.forms []) = Some 134%positive)
    by (rewrite Marks; exact (proj1 (proj2 (proj2 (proj2 range_marks))))).
  eexists. split.
  - lazymatch goal with |- context [resolver ?c] =>
      let cmd := eval hnf in c in change c with cmd end.
    rewrite Mark. head_command. rewrite Find. head_command. apply paired_begin.
    head_command. apply paired_choice.
    { intro choice. cbv beta.
      assert (Order : choice mod 2 = 0 \/ choice mod 2 = 1)
        by (pose proof (Nat.mod_upper_bound choice 2 ltac:(discriminate)); lia).
      unfold in_any_order. cbn [map List.length NativeCxxOperands.indexed NativeCxxOperands.ordered].
      destruct Order as [-> | ->]; cbn [NativeCxxOperands.taken_out];
        rewrite Nat.mod_1_r; reflexivity. }
    head_command.
    refine (paired_step _ _ _ (Action Access) _ _ _ _ _ _ _ _ eq_refl _);
      [split; [reflexivity|intros; exact (conj I eq_refl)]|intros E pick; reflexivity|].
    head_command. rewrite Mark. head_command. rewrite Past. head_command. apply paired_rest.
  - cbv zeta. destruct (Nat.eqb i (List.length rows)) eqn:Test;
      [|eexists; split].
    1,2: head_command; refine (paired_step _ _ _ (Action Access) _ _ _ _ _ _ _ _ eq_refl _);
      [split; [reflexivity|intros; exact (conj I eq_refl)]
      |intros E pick; cbn [step NativeUnrMachine.perform]; unfold after_find;
        rewrite (proj2 (NativeCxxOperands.heap_same_iff _ _) eq_refl); reflexivity|].
    1,2: head_command; eapply paired_load;
        [unfold fetch; cbn [tick born memory next root at_cell lookup]; rewrite Nat.eqb_refl; reflexivity
        |reflexivity|intros; discriminate|].
    1,2: head_command; eapply paired_peek;
        [cbn [born memory next tick]; rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Bound);
          exact (map_fetch _ _ _ _ _ (map_stamped _ _ _ _ _ Map))|intros; discriminate|].
    1,2: head_command; eapply paired_peek;
        [cbn [born memory next tick]; rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Bound);
          exact (map_fetch _ _ _ _ _ (map_stamped _ _ _ _ _ Map))|intros; discriminate|].
    1,2: head_command; rewrite NativeKernelCells.same_place_refl; head_command; rewrite Test; head_command.
    + cbn [tick born memory next]. apply paired_leave. subst marks. apply paired_rest.
    + assert (Ptr : NativeUnrMarks.iterator_here marks division_scope (EId "found" []) = true)
        by (rewrite Marks; vm_compute; reflexivity).
      assert (Deref : NativeUnrMarks.table_entry marks NativeUnrMarks.Follows
        (NativeUnrSource.forms []) = Some 124%positive)
        by (rewrite Marks; vm_compute; reflexivity).
      rewrite Ptr. head_command. rewrite Deref. head_command. apply paired_rest.
    + intro selected. eexists. split; [reflexivity|]. intro ix. reflexivity.
Qed.

Definition test_key slot_id k it :=
  TCall false T_variables 134 [HLoc (Slot (at_cell slot_id))] (fun past =>
    TCall false T_variables 126 [it;past] (k it)).

(* On the physical tree, execute end and iterator equality after the
   actual search, including any calls to the comparator on this path. *)
Lemma physical_test : forall E ks t M p q g c x ms h r slot_id root_id k K z,
  table_in (memory (blocks h)) slot_id root_id t ->
  map_at T_variables (rows t) g (State M c) p ->
  handed t (stamped g p) r (RVal (VIter (stamped g p) z)) ->
  picked_walk E ks t M p q g c x ms (TRunning (test_key slot_id k r) K h) ->
  exists final, aged h final /\
    picked_walk E ks t M p q g c x ms
      (TRunning (k r (HVal (VBool (Nat.eqb z (List.length (rows t)))))) K final).
Proof.
  intros * Table Map Sent Walk.
  set (target := k r (HVal (VBool (Nat.eqb z (List.length (rows t)))))).
  assert (There : reach E kernel_special (TRunning (test_key slot_id k r) K h)
    (fun ns y => ns = [] /\ exists h', aged h h' /\ y = TRunning target K h')).
  { unfold test_key. destruct h as [C [A b] B op j].
    eapply table_called; [reflexivity|apply enters_134|
      exact (end_does E false T_variables C A b B op j _)|].
    intros ns h1 past (-> & Age & ->).
    assert (Ready : table_in (memory (blocks h1)) slot_id root_id t).
    { rewrite (proj1 (proj2 Age)). exact Table. }
    assert (Ranked : ranked T_variables t g (State M c) p).
    { exists (rows t). exact (conj Map (NativeUnrTableInsert.rows_cells _)). }
    inversion Sent as [index Bound| | | | |]; subst.
    pose proof (equal_agrees E E NativeUnrRun.kernel_enter NativeUnrRun.kernel_open
      _ _ _ _ _ _ _ _ z (List.length (cells t)) Ready Ranked Bound (le_n _)) as Equal.
    rewrite (proj2 (nth_error_None (cells t) (List.length (cells t))) (le_n _)) in Equal.
    eapply table_called; [reflexivity|apply enters_126|exact Equal|].
    intros ns h2 v (-> & -> & -> & _). apply NativeUnrTableLogic.reach_here.
    split; [reflexivity|]. exists h1. split; [exact Age|].
    unfold target. rewrite NativeUnrTableInsert.rows_cells. reflexivity. }
  destruct There as (es & ns & y & Run & Safe & -> & final & Age & ->).
  exists final. split; [exact Age|]. eapply finish_walk; eassumption.
Qed.

Definition holding M (c : nat) i g a := (c,Cell 0 (VIter (stamped g (vars a)) i)) :: M.

Definition chosen i origin policy own K M c a pending D m slot_id root_id vt cq gq tree dt gen A B method j
    z vg p q n f tail :=
  let d := S (S c) in
  if Nat.eqb z (List.length (rows vt))
  then exists es sigma h,
    carrying i origin policy es sigma own h (missing_key a p q n f tail) K M d
      a pending D m slot_id root_id vt cq gq tree dt gen A B method j
  else exists es sigma h further,
    index_result n further /\
    carrying i origin policy es sigma own h (found_key c further) (Automatic c :: K) (holding M c z vg a) d
      a pending D m slot_id root_id vt cq gq tree dt gen A B method j.

Lemma dispatch_end : forall i origin policy history sigma own h K M c
    a pending D m slot_id root_id vt cq gq tree dt gen A B method j z vg p q n f tail w s x y,
  let it := VIter (stamped vg (vars a)) z in
  let cmd := search_after a p q n tail w s x y f (RVal it) in
  map_at T_variables (rows vt) vg (State M c) (vars a) ->
  carrying i origin policy history sigma own h cmd K M c
    a pending D m slot_id root_id vt cq gq tree dt gen A B method j ->
  chosen i origin policy own K M c a pending D m slot_id root_id vt cq gq tree dt gen A B method j
    z vg p q n f tail.
Proof.
  intros * Map (Path & At & Link & Count & Table & Low & Vars).
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
  assert (Earlier : a < c) by exact (NativeCxxLogic.fetch_root _ _ _ _ Vars Below).
  destruct (find_branch a p q n tail w s x y f z vg M c K (rows vt) Map Earlier)
    as (k & Start & End).
  destruct (Start i sigma own h At) as (es & saved & _ & _ & Run & Ready).
  set (O := Automatic c :: K). set (N := holding M c z vg a). set (d := S (S c)).
  set (area := Site (divisions_field a) cq A B method j).
  pose proof (projected_view i sigma (fun _ => cmd) K own h M c (Normal (RVal VUnit)) At) as View.
  assert (Tidy : NativeUnrBufferHost.tidy (actual i) own h)
    by (clearbody cmd; clear - At; destruct At as ([_ Read] & _); inversion Read; assumption).
  pose proof (linked_view _ _ _ _ _ _ _ _ _ Link Tidy View) as Old.
  assert (New : map_at T_divisions (rows tree) gen (State N d) (receiver area)).
  { unfold N,holding. eapply fresh_map; [exact (Nat.lt_neq _ _ Earlier)|exact Old]. }
  assert (Next : carrying i origin policy (history ++ es) sigma own saved (end_call a k) O N d
    a pending D m slot_id root_id vt cq gq tree dt gen A B method j).
  { split.
    { apply keep_course; [|intros [Bad|Bad]; discriminate].
      eapply course_app; [exact (proj1 Path)|exact (Run _)]. }
    split; [exact Ready|]. split.
    - eapply running_link with (c := end_call a k) (K := O) (M := N) (n := d);
        [exact Link|exact Ready|exact New].
    - split; [apply registered_fresh; [exact Earlier|exact Count]|].
      split; [exact Table|]. split; [exact Low|].
      unfold N,holding. rewrite NativeCxxLogic.fetch_there; [exact Vars|exact (Nat.lt_neq _ _ Earlier)]. }
  set (past := RVal (VIter (stamped vg (vars a)) (List.length (rows vt)))).
  assert (Method : reports (turning (actual i) policy) (Invoke 134 [RLoc (vars a)]) (State N d)
    (fun rs => rs = []) (State N d) (Normal past)).
  { eapply reports_table; [exact (NativeUnrMarks.table_entry_found _ _ _ _
      (proj1 (proj2 (proj2 (proj2 range_marks)))))|].
    assert (Latest : map_at T_variables (rows vt) vg (State N d) (vars a)).
    { unfold N,holding. eapply fresh_map; [exact (Nat.lt_neq _ _ Earlier)|exact Map]. }
    exact (end_arrives (turning (actual i) policy) NativeUnrRun.kernel_enter NativeUnrRun.kernel_open
      _ _ _ _ _ Latest). }
  destruct (member_read i origin (history ++ es) policy sigma own saved 134 [RLoc (vars a)]
    k O N d a pending D m slot_id root_id vt cq gq tree dt gen A B method j _ d _ policy
    Next (fun _ _ => eq_refl) (le_n _) Method)
    as (more & tau & _ & _ & Through & Back & Last & Final).
  unfold chosen. cbv zeta in End. destruct (Nat.eqb z (List.length (rows vt))).
  - destruct (End i tau own _ Back) as (fs & final & _ & _ & Go & Seen).
    exists (((history ++ es) ++ more) ++ fs),tau,final. split.
    { apply keep_course; [|intros [Bad|Bad]; discriminate].
      eapply course_app; [exact (proj1 Through)|exact (Go _)]. }
    split; [exact Seen|]. split.
    + eapply running_link with (c := missing_key a p q n f tail) (K := K) (M := M) (n := d);
        [exact Last|exact Seen|exact (map_clock _ _ _ _ _ d Old)].
    + exact (conj Count (conj Table (conj Low Vars))).
  - destruct End as (further & End & Result). destruct (End i tau own _ Back) as (fs & final & _ & _ & Go & Seen).
    exists (((history ++ es) ++ more) ++ fs),tau,final,further. split; [exact Result|]. split.
    { apply keep_course; [|intros [Bad|Bad]; discriminate].
      eapply course_app; [exact (proj1 Through)|exact (Go _)]. }
    split; [exact Seen|]. split; [|exact Final].
    eapply running_link with (c := found_key c further) (K := O) (M := N) (n := d);
      [exact Last|exact Seen|exact New].
Qed.

Definition tested i origin a pending D m slot_id root_id vt cq gq tree w s x y fuel C op part resume stack :=
  exists own k K M n p dt g A B method j tail fields r policy vg z physical ms full final res qs last es,
    let q := S n in let start := S (S n) in let b := S (S start) in
    let f := S (S (S (S b))) in let ty := NativeCxxValue.member p F_type in
    let kv := enc_typed w s (quotient w s x y) in let key := at_cell f in let ks := Auto key in
    let F := Automatic f :: short_stack start (singleton_stack n k K) in
    let L := (f,Cell 0 kv) :: M in let d := next (client full) in
    let dispatch := test_key slot_id resume in
    let call := lookup_start C L (S f) D m op part slot_id key dispatch stack in
    let answer := RVal (VIter (stamped vg (vars a)) z) in
    let same := HVal (VBool (Nat.eqb z (List.length (rows vt)))) in
    kernel_function 443 = Some (variable_method (SSeq find_stmt tail)) /\
    fetch L (at_cell a) = Some (VObj C_Builder fields) /\
    fetch L ty = Some (type_value w s) /\ root ty <> a /\ root ty <> f /\
    lookup q L = Some (Cell 0 (singleton w s x y)) /\ own q = false /\
    copying (quotient_value w s x y) = CopyOk /\
    Nat.pred fuel = S r /\ fetch L (fuel_place a) = Some (enc_fuel r) /\
    S f <= d /\ blocks full = State D m /\ memory (autos full) = L /\ aged full final /\
    map_at T_variables (rows vt) vg (State L (S f)) (vars a) /\
    search_result ks (eq (Some kv)) vt ms res /\ location vt res = Normal z /\
    handed vt (stamped vg (vars a)) physical answer /\
    script ks (cells vt) ms qs last /\
    search_trace (actual i) L (List.length (cells vt)) (vars a) key vg (S f) qs last d (requests es) /\
    picked_walk (actual i) ks vt L (vars a) key vg (S f) call ms
      (TRunning (resume physical same) stack final) /\
    chosen i origin policy own F L d a pending D m slot_id root_id vt cq gq tree dt g A B method j
      z vg p q start f tail /\ arranged a L /\ variable_frame a n w s x y M.

Lemma reach_test : forall i origin a pending D m slot_id root_id vt cq gq tree w s x y fuel C op part resume stack,
  lookup_keys vt -> NativeKernelLinearValues.key_fits (quotient_key w s x y) ->
  (exists first, arranged a first /\
    at_lookup i origin a pending D m slot_id root_id vt cq gq tree w s x y fuel first) ->
  client_exit i origin \/
  tested i origin a pending D m slot_id root_id vt cq gq tree w s x y fuel C op part resume stack.
Proof.
  intros * Keys Fit
    (first & Layout & plan & history & sigma & own & h & k & K & M & n & p & dt & g & A & B & method & j & tail & ret &
     fields & r & search & Before & Site & Call & Resume & Obj & TypeAt & Apart & TKey & Look & Clean &
     Copy & Level & Fuel & Keep & Frame).
  set (q := S n). set (start := S (S n)). set (b := S (S start)). set (f := S (S (S (S b)))).
  set (F := Automatic f :: short_stack start (singleton_stack n k K)).
  set (kv := enc_typed w s (quotient w s x y)). set (L := (f,Cell 0 kv) :: M).
  pose proof (exact_find _ _ _ _ _ _ _ _ _ _ _ _ Call Resume) as ->.
  set (after := search_after a p q start tail w s x y f).
  destruct (variable_find i origin history plan sigma own h after F L (S f)
    a pending D m slot_id root_id vt cq gq tree dt g A B method j w s (quotient w s x y) f
    C op part (test_key slot_id resume) stack Before (NativeCxxLogic.fetch_here _ _ _ [] _) Keys Fit)
    as (vg & ms & full & physical & res & policy & qs & last & es & tau &
      Map & Result & Walk & Blocks & Autos & Found & Match & Out & Earlier & Script & Charge & Paid & Run & Return).
  unfold found_at in Match,Return.
  destruct (location vt res) as [z|e] eqn:Loc.
  2: { left. eapply client_thrown; [exact (proj1 Return)|exact (proj1 (proj2 Return))]. }
  destruct physical as [v|e]; [|contradiction].
  assert (Ready : table_in (memory (blocks full)) slot_id root_id vt).
  { rewrite Blocks. exact (proj1 (proj2 (proj2 (proj2 (proj2 Before))))). }
  destruct (physical_test _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ready Map Match Walk)
    as (final & Age & Finish).
  set (d := next (client full)).
  pose proof (dispatch_end i origin policy (history ++ es) tau own (at_clock h d) F L d
    a pending D m slot_id root_id vt cq gq tree dt g A B method j z vg p q start f tail w s x y
    (map_clock _ _ _ _ _ d Map) Return) as Client.
  right. exists own,k,K,M,n,p,dt,g,A,B,method,j,tail,fields,r,policy,vg,z,v,ms,full,final,res,qs,last,es.
  split; [exact Site|]. split; [exact Obj|]. split; [exact TypeAt|]. split; [exact Apart|].
  split; [exact TKey|]. split; [exact Look|]. split; [exact Clean|]. split; [exact Copy|].
  split; [exact Level|]. split; [exact Fuel|]. split; [exact Earlier|]. split; [exact Blocks|].
  split; [exact Autos|]. split; [exact Age|]. split; [exact Map|]. split; [exact Found|].
  split; [exact Loc|]. split; [exact Match|]. split; [exact Script|]. split; [exact Charge|].
  exact (conj Finish (conj Client (conj (Keep Layout) Frame))).
Qed.

(* The type facts and the original Builder are supplied at both
   registration sites. On insertion the key vector advances with the
   physical variable rows, so no relation for the new Builder is needed. *)
Theorem registration_find : forall i origin pre base sigma own h M n K a idx addr frame t ty factors
    kind cur conversion result yes no rest cont ret ix w s op x y fuel
    cq A B method j gq tree dt pending C D m action part slot gen vt resume stack xs ds L G St ptr branch,
  let u := Syntax.Prim op w s [x;y] in
  NativeKernelLinear.builder_at M a ds L G fuel St ->
  variable_link a M D m slot gen vt ->
  fetch M (at_cell addr) = Some (enc_typed w s u) ->
  fetch M (at_cell idx) = Some (V_index ix) -> fits_index ix ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
  registration_response i origin pre base sigma own h M n K a idx addr frame t ty factors
    kind cur conversion result yes no rest cont ret ix w s op x y fuel
    cq A B method j gq tree dt pending C D m action part slot gen vt resume stack xs ->
  client_exit i origin \/
  exists D' m' vt',
    key_present (enc_typed w s u) vt' /\ lookup_keys vt' /\
    ((D' = D /\ m' = m /\ vt' = vt) \/
     exists at_ix, m' = S m /\ cells vt' = insert_at at_ix m (cells vt) /\
       rows vt' = insert_at at_ix (enc_typed w s u,V_index ix) (rows vt)) /\
    (division_hit i origin a pending D' m' slot gen vt' cq gq tree \/
     exists t' pos,
       rows t' = insert_at pos (division_row (quotient_key w s x y)) (rows tree) /\
       tested i origin a pending D' m' slot gen vt' cq gq t' w s x y fuel C action part ptr branch).
Proof.
  intros * Builder Table Key Index Fit OK X Y Response.
  destruct (builder_variables _ _ _ _ _ _ _ _ Builder (proj2 (proj2 Table)))
    as (values & keys & fields & _ & _ & Rows & FitKeys & _).
  assert (Names : lookup_keys vt).
  { exists (map key_of keys). split; [rewrite Rows; apply NativeKernelLinearValues.var_rows_keys|exact FitKeys]. }
  destruct (registration_recurse i origin pre base sigma own h M n K a idx addr frame t ty factors
    kind cur conversion result yes no rest cont ret ix w s op x y fuel
    cq A B method j gq tree dt pending C D m action part slot gen vt resume stack xs ds L G St
    Builder Table Key Index Fit Response)
    as [Early|(D' & m' & vt' & Size & Change & Done)]; [now left|].
  assert (Now : lookup_keys vt').
  { destruct Change as [(_ & _ & ->)|(pos & _ & _ & Insert)]; [exact Names|].
    eapply inserted_keys; [exact Names| |exact Insert].
    pose proof (NativeKernelLinearValues.int_ty_ok_width _ _ OK) as Width.
    split; [exact Width|]. cbn [u NativeKernelTrees.term_fits every List.length].
    split; [exact Width|]. split; [vm_compute; reflexivity|exact (conj X (conj Y I))]. }
  destruct Done as [Hit|(t' & pos & Added & Lookup)].
  - right. exists D',m',vt'. exact (conj Size (conj Now (conj Change (or_introl Hit)))).
  - destruct (reach_test i origin a pending D' m' slot gen vt' cq gq t' w s x y fuel C action part ptr branch
      Now (quotient_fits _ _ _ _ OK X Y) Lookup) as [Early|Go]; [now left|].
    right. exists D',m',vt'. split; [exact Size|]. split; [exact Now|]. split; [exact Change|].
    right. exists t',pos. exact (conj Added Go).
Qed.
