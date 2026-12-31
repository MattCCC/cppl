(* Physical and source exit for the recursive variables_.emplace. *)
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
  NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeCxxOrderBridge NativeUnrCalls NativeUnrBufferTags.
From CppL Require Import NativeUnrTablePathStep NativeUnrTablePathRecurse NativeUnrTablePathFind NativeUnrTablePathMove.
From CppL Require Import NativeUnrTableIterators.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation fuel_place a := (NativeCxxValue.member (at_cell a) F_fuel_).

Definition emplace_start C M c D m op part slot key index k K :=
  TRunning (TCall false T_variables 137
    [HLoc (Slot (at_cell slot)); HMove (Auto key); HLoc (Auto index)] k) K
    (HStore (State C c) (State M c) (State D m) op part).

Lemma finish_return : forall E ks t M p q g c x ms h r k K,
  picked_walk E ks t M p q g c x ms (lands TReturn (TCaller k :: K) h r) ->
  picked_walk E ks t M p q g c x ms (lands k K h r).
Proof.
  intros * Walk.
  assert (Exit : reach E kernel_special (lands TReturn (TCaller k :: K) h r)
    (fun ns y => ns = [] /\ y = lands k K h r)).
  { destruct r; cbn [lands]; [apply reach_return|apply reach_unwind_caller];
      apply NativeUnrTableLogic.reach_here; split; reflexivity. }
  destruct Exit as (es & ns & y & Steps & Defined & -> & ->).
  eapply finish_walk; [exact Walk|exact Steps|exact Defined].
Qed.

Local Abbreviation compare_key := (NativeUnrTableDispatch.key_order C_TypedTermOrder).
Local Abbreviation at_exit M f r := (Stopped (NativeUnrTableStack.returned (State M f) r)).

(* A borrowed key has no temporary on the caller's stack. The first
   consultation only reads it. Move it after the row allocation, and
   get the mapped index from that same post-move heap. *)
Local Open Scope prog_scope.
Definition put_variable t p key index (r : nat * bool) :=
  (if snd r then it <- NativeUnrLibrary.iterator p (fst r) ; done (RVal (VPair it (VBool false)))
   else acquire ([Row (i_key T_variables) (i_value T_variables)]) ;;
     x <- obtain (RMove key) ;
     x <- given Construct (coerce kernel_layout conversion_depth (i_key T_variables) x) ;
     v <- obtain (RLoc index) ;
     v <- given Construct (coerce kernel_layout conversion_depth (i_value T_variables) v) ;
     _ <- again (List.length (rows t)) (ask_row compare_key p (RVal x))
       (Bounds (fst r) (fst r) (fst r) (fst r)) ;
     store true p (map_value T_variables (insert_at (fst r) (x,v) (rows t))) ;;
     it <- NativeUnrLibrary.iterator p (fst r) ; done (RVal (VPair it (VBool true)))) Return.
Local Close Scope prog_scope.

Lemma put_variable_is : forall t p key index r, put_variable t p key index r =
  library_put T_variables compare_key p (RMove key) (obtain (RLoc index))
    (rows t) (fst r) (snd r) Return.
Proof. intros. rewrite library_put_is. reflexivity. Qed.

Lemma variable_start : forall i u sigma t p key index w s v c M g rs z,
  map_at T_variables (rows t) g (State M c) p -> fetch M key = Some (enc_typed w s v) ->
  carries i u sigma (Running (find_row compare_key p (RLoc key) (List.length (cells t))
    (put_variable t p key index)) [] (State M c)) rs z ->
  carries i u sigma
    (Running (NativeUnrRun.kernel_enter 137 [RLoc p;RMove key;RLoc index]) [] (State M c)) rs z.
Proof.
  intros * Mp Read Next.
  pose proof (NativeUnrTableDispatch.insert_entry "emplace" 137 (RMove key) (RLoc index)
    (or_introl (conj eq_refl eq_refl))) as Entry.
  rewrite (NativeUnrRun.kernel_tabled _ _ _ (NativeUnrMarks.table_entry_found _ _ _ _ Entry)).
  unfold NativeUnrSource.table_program. rewrite Entry, Pos.eqb_refl.
  change (carries i u sigma
     (Running (NativeUnrSource.map_method kernel_layout (NativeCxxSemantics.functors kernel_tables)
               "emplace" (RLoc p) [RMove key;RLoc index] Return) [] (State M c)) rs z).
  unfold NativeUnrSource.map_method. cbn [located]. unfold NativeUnrSource.by_order,sequel at 1.
  eapply scheduled_map; [exact Mp|].
  change (carries i u sigma
    (Running (compared_emplace kernel_layout compare_key p (RMove key) (obtain (RLoc index)) Return)
      [] (State M c)) rs z).
  unfold compared_emplace,sequel at 1. eapply scheduled_map; [exact Mp|]. cbv beta iota.
  rewrite <- NativeUnrTableInsert.rows_cells in Next.
  eapply (carries_step _ _ _ _ (Action Access)); [reflexivity| |reflexivity|exact Next].
  cbn [keyed load sequel NativeUnrMachine.step NativeUnrMachine.perform memory]. rewrite Read.
  reflexivity.
Qed.

Lemma variable_row : forall i u sigma key index w s v ix M d P k rs z,
  let kv := enc_typed w s v in
  fetch M key = Some kv -> assign false M key (moved_from kv) = Some P ->
  fetch P index = Some (V_index ix) -> fits_index ix ->
  carries i u sigma (Running (k (kv,V_index ix)) [] (State P d)) rs z ->
  carries i u sigma (Running (library_row T_variables (RMove key) (obtain (RLoc index)) k)
    [] (State M d)) rs z.
Proof.
  intros * Read Put Value Fit Rest.
  set (load_index := obtain (RLoc index) (fun v => given Construct
    (coerce kernel_layout conversion_depth (i_value T_variables) v) (fun val => k (kv,val)))).
  eapply (carries_step _ _ _ _ (Action Access)
    (Running (Write false key (moved_from kv) load_index) [] (State M d))); [reflexivity| |reflexivity|].
  { cbn [library_row obtain sequel step NativeUnrMachine.perform load memory]. rewrite Read. reflexivity. }
  eapply (carries_step _ _ _ _ (ChangeCell false key (moved_from kv))
    (Running load_index [] (State P d))); [reflexivity| |reflexivity|].
  { cbn [step NativeUnrMachine.perform memory]. rewrite Put. reflexivity. }
  eapply (carries_step _ _ _ _ (Action Access)); [reflexivity| |reflexivity|exact Rest].
  cbn [load_index obtain sequel step NativeUnrMachine.perform load memory]. rewrite Value.
  change (Some (Action Access,Running (given Construct
    (coerce kernel_layout conversion_depth (RInt (KU 32)) (V_index ix)) (fun val => k (kv,val)))
    [] (State P d)) = Some (Action Access,Running (k (kv,V_index ix)) [] (State P d))).
  rewrite (coerce_int (KU 32) _ (index_kind ix Fit)). reflexivity.
Qed.

Lemma variable_iterator : forall i u sigma s rs g a j b,
  map_at T_variables rs g s (vars a) ->
  carries i u sigma
    (Running (NativeUnrLibrary.iterator (vars a) j
      (fun it => Return (RVal (VPair it (VBool b))))) [] s)
    [] (sigma,Stopped (NativeUnrTableStack.returned s
      (Normal (put_answer (stamped g (vars a)) j b)))).
Proof.
  intros * Map. destruct (map_current _ _ _ _ _ Map) as (cl & Look & Cur & Gen).
  eapply (carries_step _ _ _ _ (Action Access)); [reflexivity| |reflexivity|].
  { cbn [NativeUnrLibrary.iterator anchor sequel done step NativeUnrMachine.perform].
    rewrite Look,Cur,Gen. reflexivity. }
  eapply carries_step; [reflexivity|reflexivity|reflexivity|apply carries_here].
Qed.

Lemma grant_variable_row : forall i u sigma a t key index w s v ix g j M P N d f,
  let kv := enc_typed w s v in let entry := (kv,V_index ix) in let p := vars a in
  map_at T_variables (rows t) g (State P (S d)) p ->
  fetch M key = Some kv -> assign false M key (moved_from kv) = Some P ->
  fetch P index = Some (V_index ix) -> fits_index ix ->
  settles (NativeCxxOrderBridge.turning (actual i) u) (List.length (rows t))
    (State P (S d)) (State P f) ->
  assign true P p (map_value T_variables (insert_at j entry (rows t))) = Some N ->
  carries i u sigma
    (Running (library_row T_variables (RMove key) (obtain (RLoc index)) (fun row =>
      library_rest T_variables compare_key p (rows t) j row Return)) [] (State M (S d)))
    [] (sigma,at_exit N f (Normal (put_answer (stamped (S g) p) j true))).
Proof.
  intros * Map Read Move Value Fit Quiet Store.
  assert (Own : own_object p).
  { split; [reflexivity|]. constructor; [eexists; reflexivity|constructor]. }
  destruct (map_written _ _ _ _ _ Map Own (insert_at j entry (rows t))) as (R & Write & Final).
  cbn [memory] in Write. rewrite Store in Write. injection Write as <-.
  eapply variable_row; [exact Read|exact Move|exact Value|exact Fit|].
  unfold library_rest,sequel at 1.
  replace (@nil request) with (@nil request ++ []) by reflexivity.
  eapply carries_app; [eapply scheduled_again; exact Quiet|].
  eapply (carries_step _ _ _ _ (ChangeCell true p (map_value T_variables (insert_at j entry (rows t))))
    (Running (NativeUnrLibrary.iterator p j (fun it => Return (RVal (VPair it (VBool true)))))
       [] (State N f))); [reflexivity| |reflexivity|exact (variable_iterator _ _ _ _ _ _ _ _ _ (Final f))].
  cbn [store sequel step NativeUnrMachine.perform memory]. fold kv entry. rewrite Store. reflexivity.
Qed.

Lemma variable_finish : forall i u sigma a t addr idx w s v ix g c M res d extra N f r,
  let kv := enc_typed w s v in let p := vars a in let key := at_cell addr in let index := at_cell idx in
  a <> addr -> fetch M key = Some kv -> fetch M index = Some (V_index ix) -> fits_index ix ->
  map_at T_variables (rows t) g (State M c) p ->
  variable_result (actual i) M a addr t kv ix g res d extra N f r ->
  variable_turns (actual i) u M key t kv res d f ->
  carries i u sigma (ends (put_variable t p key index) [] (State M d) res)
    extra (sigma,at_exit N f r).
Proof.
  intros i u sigma a t addr idx w s v ix g c M [[j [|]]|e] d extra N f r kv p key index
    Apart Read Value Fit Map Change Turns; cbn [variable_result] in Change.
  - destruct Change as (-> & -> & -> & ->).
    cbn [ends]. rewrite put_variable_is. cbn [snd fst library_put sequel].
    exact (variable_iterator _ _ _ _ _ _ _ _ _ (map_clock _ _ _ _ _ d Map)).
  - destruct Change as (-> & Rest).
    cbn [ends]. rewrite put_variable_is. cbn [snd fst library_put sequel acquire].
    apply scheduled_acquire. destruct (serve (actual i) d 0 _) as [err|] eqn:Serve.
    + destruct Rest as (-> & -> & ->). eapply carries_step; [reflexivity|reflexivity|reflexivity|apply carries_here].
    + destruct Rest as (_ & -> & P & Move & Store).
      assert (Other : idx <> addr) by (intro Eq; unfold key,index in *; subst idx; rewrite Read in Value; discriminate).
      assert (Copy : fetch P index = Some (V_index ix)).
      { unfold fetch. change (root index) with idx. rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ _ Move Other). exact Value. }
      assert (Here : map_at T_variables (rows t) g (State P (S d)) p).
      { destruct Map as (cell & Old & Map). exists cell. split; [|exact Map].
        change (lookup a P = Some (Cell g cell)). rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ _ Move Apart).
        exact Old. }
      exact (grant_variable_row i u sigma a t key index w s v ix g j M P N d f
        Here Read Move Copy Fit (Turns j P eq_refl Serve Move) Store).
  - destruct Change as (-> & -> & -> & ->). eapply carries_step; [reflexivity|reflexivity|reflexivity|apply carries_here].
Qed.

(* No fresh order stream is introduced between the member call and
   the client code at TAsk. Off-storage keys use the same local cell
   on both sides, including the exceptional exit. *)
Lemma scheduled_variables : forall i u t a addr idx c M w s v ix g x ms y
    (Walk : picked_walk (actual i) (Auto (at_cell addr)) t M (vars a) (at_cell addr) g c x ms y)
    pre notes qs last res d extra N f r,
  let key := at_cell addr in let kv := enc_typed w s v in let p := vars a in
  NoDup (cells t) -> NativeCxxLogic.below c M -> a <> addr ->
  fetch M key = Some kv -> fetch M (at_cell idx) = Some (V_index ix) -> fits_index ix ->
  map_at T_variables (rows t) g (State M c) p ->
  ms = pre ++ noting notes -> wanted (notes_of ms) = extra ->
  search_result (Auto key) (eq (Some kv)) t pre res ->
  script (Auto key) (cells t) pre qs last ->
  taken_script (actual i) u M (List.length (cells t)) p key g c qs last d ->
  variable_result (actual i) M a addr t kv ix g res d extra N f r ->
  variable_turns (actual i) u M key t kv res d f ->
  forall sigma, exists es fs tau clock,
    walk cursor event (table_step (actual i) (Context addr t M p key g))
      (InTable c sigma x) es (InTable clock tau y) /\
    Forall defined es /\ requests es = requests fs /\
    source i (table_reply i u)
      (sigma,Running (NativeUnrRun.kernel_enter 137 [RLoc p;RMove key;RLoc (at_cell idx)]) [] (State M c)) fs
      (tau,at_exit N f r).
Proof.
  intros i u t a addr idx c M w s v ix g x ms y Walk pre notes qs last res d extra N f r key kv p
    Unique Low Apart Read Value Fit Map Split Cost Result Script Taken Change Quiet sigma.
  destruct (result_script _ _ _ _ _ Result) as (questions & other & bounds & S & W & Pin & Cons & End).
  destruct (one_script (Auto key) t _ _ _ I Unique Script _ _ S) as [<- <-].
  destruct (drawn_dialogue i u _ _ _ _ _ _ _ _ _ _ _ _ Walk I Unique Low Map pre notes qs last d
             Split Script Taken sigma) as (es & rs & tau & Follow & Price & Talk).
  pose proof (scheduled_find _ _ _ _ _ _ _ _ _ _ _ _ _ _ Talk W Pin Cons
                (put_variable t p key (at_cell idx)) []) as Search.
  rewrite End in Search.
  pose proof (variable_finish i u tau a t addr idx w s v ix g c M res d extra N f r
    Apart Read Value Fit Map Change Quiet) as Finish.
  destruct (variable_start i u sigma t p key (at_cell idx) w s v c M g _ _ Map Read
    (carries_app _ _ _ _ _ _ _ _ _ Search Finish)) as (fs & Call & Paid).
  destruct (followed_driver _ _ _ _ _ _ _ _ _ _ _ Walk _ _ _ Unique Follow) as (clock & Path).
  exists es,fs,tau,clock. split; [exact Path|]. split.
  - exact (emitted_safe _ _ _ _ _ _ _ _ _ _ _ Walk _ (followed_emitted _ _ _ _ _ _ _ _ _ _ _ Walk _ _ _ Follow)).
  - split; [|exact Call]. rewrite Split,notes_of_app,notes_of_noting,(proj1 (result_unique _ _ _ _ _ Result)) in Cost.
    rewrite Price,Paid. now rewrite <- Cost.
Qed.

(* The same sigma is threaded through the physical callbacks and the
   actual source invocation. The private walk finishes after returning
   to the requested continuation, including the exception case. *)
Theorem variables_emplace : forall i plan sigma own h k K M c
    a D m slot gen vt addr idx ix w s u C op part resume stack r fields,
  let key := at_cell addr in let index := at_cell idx in let kv := enc_typed w s u in
  let ks := Auto key in let p := vars a in
  let called := emplace_start C M c D m op part slot key index resume stack in
  let current := Invoke 137 [RLoc p;RMove key;RLoc index] k in
  let start := (sigma,Running current K (State M c)) in
  client_at i (at_host i sigma own h current K) start ->
  variable_link a M D m slot gen vt ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) -> fetch M key = Some kv ->
  fetch M index = Some (V_index ix) -> fits_index ix ->
  variable_budget vt r -> NativeKernelLinearValues.key_fits (w,s,u) ->
  exists vg marks earlier ns res d policy qs last extra N f r es tau saved
      final vt' physical version events clock,
    let trace := search_trace (actual i) M (List.length (cells vt)) p key vg c qs last d in
    let target := (tau,ends k K (State N f) r) in
    map_at T_variables (rows vt) vg (State M c) p /\
    marks = earlier ++ noting ns /\ search_result ks (eq (Some kv)) vt earlier res /\
    script ks (cells vt) earlier qs last /\
    taken_script (actual i) policy M (List.length (cells vt)) p key vg c qs last d /\
    wanted (notes_of marks) = extra /\
    NativeUnrTableTurns.outside c f plan policy /\ c <= f /\
    request_suffix trace extra (requests es) /\ NativeUnrTableStack.charged (actual i) r (requests es) /\
    variable_result (actual i) M a addr vt kv ix vg res d extra N f r /\
    variable_writes own h saved a addr vt kv ix /\
    picked_walk (actual i) ks vt M p key vg c called marks (lands resume stack final physical) /\
    ends_alike vt' (stamped version p) physical r /\
    through_call i start (table_reply i policy) es target /\
    client_at i (response_point (actual i) tau own (at_clock saved f) k K r 0) target /\
    NativeUnrBufferTags.tagged own N /\
    variable_link a N (memory (blocks final)) (next (blocks final)) slot gen vt' /\
    walk cursor event (table_step (actual i) (Context addr vt M p key vg))
      (InTable c sigma called) events (InTable clock tau (lands resume stack final physical)) /\
    Forall defined events /\ requests events = requests es /\
    (forall value, r = Normal value -> key_present kv vt') /\
    ((blocks final = State D m /\ vt' = vt /\ N = M /\ f = next (client final)) \/
     (exists j', next (blocks final) = S m /\ cells vt' = insert_at j' m (cells vt) /\
       rows vt' = insert_at j' (kv,V_index ix) (rows vt) /\
       f = next (client final) + NativeUnrTableTurns.digits (List.length (rows vt)))).

Proof.
  intros * At Input Builder Key Index Fit Budget Good.
  pose proof Input as (Table & _ & Vars).
  pose proof (budget_depth _ _ _ _ _ Table Budget) as Depth.
  destruct Budget as (names & Rows & FitKeys & _).
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
  destruct (NativeUnrTableStable.current_map T_variables (rows vt) (State M c) (vars a) eq_refl)
    as [[vg Map]|Gone]; [|contradiction].
  destruct (variable_search (actual i) C M c D m op part slot gen vt names w s u a addr index vg resume stack
    Table Depth Rows FitKeys Good Below Key Map)
    as (marks & stop & End & Walk & earlier & notes & res & d & Split & Result & Done & Search).
  destruct (variables_policy (actual i) M c a addr idx ix fields w s u vt vg (Auto key)
    (eq (Some kv)) earlier res d plan Builder Key Index Fit Map Result Search)
    as (policy & qs & last & extra & N & f & answer & Out & Le & Script & Taken & Quiet & Change & Paid & Run).
  assert (Apart : a <> addr).
  { intros ->. change (fetch M (at_cell addr) = Some kv) in Key. rewrite Builder in Key. discriminate. }
  destruct (recorded_search _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Input Below Key Apart Index Fit End Walk (conj Split (conj Result Done)) Change)
    as (CostNotes & final & vt' & physical & version & Steps & Equal & Next & Nonempty & More).
  pose proof (result_writes _ _ _ _ _ _ _ _ _ _ _ _ _ _ Change) as Put.
  pose proof (finish_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ Steps) as Full.
  pose proof (proj2 (proj1 (NoDup_cons_iff _ _) (proj1 (proj2 (proj2 Table))))) as Unique.
  destruct (scheduled_variables i policy vt a addr idx c M w s u ix vg called marks _ Full
    earlier notes qs last res d extra N f answer Unique Below Apart Key Index Fit Map Split CostNotes
    Result Script Taken Change Quiet sigma) as (events & ns & tau & clock & Cursor & Safe & Price & Call).
  destruct (scheduled_invocation _ _ _ _ _ _ _ _ _ _ Call k K) as [Invoke Restore].
  pose proof (course_runs _ _ _ _ _ _ _ Call) as Real.
  rewrite NativeUnrCalls.same_entered,NativeUnrCalls.same_opened,reply_table in Real.
  pose proof (NativeUnrTableStack.invoke_body _ _ _ _ _ _ _ _ _ (Run Return [])) as Body.
  pose proof (proj2 (leads_ends _ _ _ _ _ _ Body _ _ Real)) as Cost.
  destruct (entering _ _ _ _ _ _ _ _ _ _ At) as (T & Same & Tags & G & Led & Accounts).
  destruct (record_client _ _ _ _ _ _ _ _ _ _ _ _ _ T Same Tags Builder Key Put Le)
    as (saved & Written & Ready & New & Marked).
  pose proof (returning _ _ _ _ _ _ _ _ _ Ready New Marked (Restore own G Led Accounts)) as Back.
  exists vg,marks,earlier,notes,res,d,policy,qs,last,extra,N,f,answer,(Action Control :: ns),tau,saved,
    final,vt',physical,version,events,clock.
  split; [exact Map|]. split; [exact Split|]. split; [exact Result|]. split; [exact Script|].
  split; [exact Taken|]. split; [exact CostNotes|].
  split; [exact Out|]. split; [exact Le|]. split; [exact Cost|]. split; [exact (Paid _ Cost)|].
  split; [exact Change|]. split; [exact Written|]. split; [exact Full|].
  split; [exact Equal|]. split; [exact Invoke|]. split; [exact Back|].
  split; [exact Marked|]. split; [exact Next|]. split; [exact Cursor|]. split; [exact Safe|].
  split; [exact Price|]. exact (conj Nonempty More).
Qed.

Definition emplace_reply i origin plan history sigma own h k K M c
    a pending D m slot gen vt cq gq t dt A B method j addr idx ix w s u C op part resume stack :=
  let kv := enc_typed w s u in let key := at_cell addr in let index := at_cell idx in
  let ks := Auto key in let p := vars a in let current := vars_call a index key k in
  let called := emplace_start C M c D m op part slot key index resume stack in
  let start := (sigma,Running current K (State M c)) in
  exists vg marks earlier ns res d policy qs last extra N f r es tau saved g'
      final vt' physical version,
    let trace := search_trace (actual i) M (List.length (cells vt)) p key vg c qs last d in
    let target := (tau,ends (fun _ => k) K (State N f) r) in
    map_at T_variables (rows vt) vg (State M c) p /\
    marks = earlier ++ noting ns /\ search_result ks (eq (Some kv)) vt earlier res /\
    script ks (cells vt) earlier qs last /\
    NativeUnrTableTurns.outside c f plan policy /\ c <= f /\
    request_suffix trace extra (requests es) /\ NativeUnrTableStack.charged (actual i) r (requests es) /\
    variable_result (actual i) M a addr vt kv ix vg res d extra N f r /\
    variable_writes own h saved a addr vt kv ix /\
    picked_walk (actual i) ks vt M p key vg c called marks (lands resume stack final physical) /\
    ends_alike vt' (stamped version p) physical r /\
    through_call i start (table_reply i policy) es target /\
    through_call i origin (table_reply i policy) history start /\
    (exists events clock, walk cursor event (table_step (actual i) (Context addr vt M p key vg))
       (InTable c sigma called) events (InTable clock tau (lands resume stack final physical)) /\
       Forall defined events /\ requests events = requests es) /\
    read_return i origin policy (history ++ es) tau own (at_clock saved f) (fun _ => k) K N f r
      a (S pending) (memory (blocks final)) (next (blocks final)) slot gen vt' cq gq t dt g' A B method j /\
    (forall value, r = Normal value -> key_present kv vt') /\
    ((blocks final = State D m /\ vt' = vt /\ N = M /\ f = next (client final)) \/
     (exists j', next (blocks final) = S m /\ cells vt' = insert_at j' m (cells vt) /\
       rows vt' = insert_at j' (kv,V_index ix) (rows vt) /\
       f = next (client final) + NativeUnrTableTurns.digits (List.length (rows vt)))).

Lemma emplace_again : forall i origin plan history sigma own h k K M c
    a pending D m slot gen vt cq gq t dt g A B method j addr idx ix w s u C op part resume stack r fields,
  let key := at_cell addr in let index := at_cell idx in let kv := enc_typed w s u in
  let cmd := vars_call a index key k in
  carrying i origin plan history sigma own h cmd K M c
    a (S pending) D m slot gen vt cq gq t dt g A B method j ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) -> fetch M key = Some kv ->
  fetch M index = Some (V_index ix) -> fits_index ix ->
  variable_budget vt r -> NativeKernelLinearValues.key_fits (w,s,u) ->
  emplace_reply i origin plan history sigma own h k K M c
    a pending D m slot gen vt cq gq t dt A B method j addr idx ix w s u C op part resume stack.
Proof.
  intros * (Path & At & Link & Count & Input) Builder Key Index Fit Budget Good.
  destruct (variables_emplace i plan sigma own h (fun _ => k) K M c
    a D m slot gen vt addr idx ix w s u C op part resume stack r fields
    At Input Builder Key Index Fit Budget Good)
    as (vg & marks & earlier & notes & res & d & policy & qs & last & extra & N & f & answer & es & tau &
      saved & final & vt' & physical & version & events & clock & Map & Split & Result & Script & _ & _ & Out & Le &
      Cost & Paid & Change & Written & Steps & Equal & Invoke & Back & Marked & Next & Cursor & Safe & Price & Nonempty & More).
  pose proof (result_writes _ _ _ _ _ _ _ _ _ _ _ _ _ _ Change) as Put.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
  destruct (entering _ _ _ _ _ _ _ _ _ _ At) as (T & Same & _).
  pose proof (projected_view _ _ _ _ _ _ _ _ _ Back) as New.
  assert (Reached : source i (table_reply i policy) origin history (sigma,Running cmd K (State M c))).
  { eapply (proj2 (proj2 (course_interval _ _ _ _ _ (proj1 Path)
      ltac:(intros [Bad|Bad]; discriminate)))).
    intros z [_ Bound]. unfold table_reply,reply_at. cbn [NativeCxxOrderBridge.turning turn].
    rewrite Out; [reflexivity|left; exact Bound]. }
  destruct (recording_frame _ _ _ _ _ _ _ _ _ Put Below Builder Key) as (_ & _ & _ & Kept).
  assert (Count' : registered a t N (S pending)).
  { destruct Count as (xs & Read & Rest). exists xs.
    rewrite (Kept (variables_at a) eq_refl eq_refl eq_refl). exact (conj Read Rest). }
  pose proof (linked_view _ _ _ _ _ _ _ _ _ Link T Same) as Before.
  assert (Keep : fetch N (divisions_field a) = Some (map_value T_divisions (rows t))).
  { rewrite (Kept (divisions_field a) eq_refl eq_refl eq_refl).
    exact (map_fetch _ _ _ _ _ Before). }
  destruct (NativeUnrTableStable.current_map T_divisions (rows t) (State N f) (divisions_field a) eq_refl)
    as [[g' Now]|Lost]; [|contradiction].
  assert (After : linked (Site (divisions_field a) cq A B method j) (at_clock saved f) gq t dt g').
  { destruct Link as (In & Bound & Rows' & Keys & _ & Own).
    split; [exact In|]. split; [exact Bound|]. split; [exact Rows'|]. split; [exact Keys|].
    split; [|exact Own].
    exact (projected_map _ _ _ _ _ _ _ Now New (separate_map _ _ _ _ _ _ _ Marked Now Own)). }
  exists vg,marks,earlier,notes,res,d,policy,qs,last,extra,N,f,answer,es,tau,saved,g',
    final,vt',physical,version.
  split; [exact Map|]. split; [exact Split|]. split; [exact Result|]. split; [exact Script|].
  split; [exact Out|]. split; [exact Le|]. split; [exact Cost|]. split; [exact Paid|].
  split; [exact Change|]. split; [exact Written|]. split; [exact Steps|].
  split; [exact Equal|]. split; [exact Invoke|]. split.
  { apply keep_course; [exact Reached|intros [Bad|Bad]; discriminate]. }
  split; [exists events,clock; exact (conj Cursor (conj Safe Price))|].
  split; [|exact (conj Nonempty More)].
  split.
  - apply keep_course; [|destruct answer; intros [Bad|Bad]; discriminate].
    eapply course_app; [exact Reached|exact (proj1 Invoke)].
  - exact (conj Back (conj After (conj Count' Next))).
Qed.

(* Keep the exact prefix from the failed lookup through the recursive
   insertion. Its host and source events can differ but issue the same
   requests. The policy on the whole prefix is the one chosen by the
   actual emplace. *)
Definition repeated_attempt i origin a pending D m slot gen vt cq gq t w s x y C op part resume stack :=
  let u := quotient w s x y in
  exists plan history trace initial events sigma own h k K M c addr idx ix dt A B method j fields,
    let cmd := vars_call a (at_cell idx) (at_cell addr) k in
    let here := at_host i sigma own h cmd K in
    requests events = requests trace /\
    walk NativeUnrBufferEndpoint.point event non_table_step initial events here /\
    client_at i here (sigma,Running cmd K (State M c)) /\ variable_link a M D m slot gen vt /\
    fetch M (at_cell a) = Some (VObj C_Builder fields) /\ fetch M (at_cell addr) = Some (enc_typed w s u) /\
    emplace_reply i origin plan (history ++ trace) sigma own h k K M c
      a pending D m slot gen vt cq gq t dt A B method j addr idx ix w s u C op part resume stack.

Definition at_second_bound i origin a pending D m slot gen vt cq gq t w s x y r :=
  exists plan history sigma own h K M c p q n f conversion result yes no rest ix b count
      dt g A B method j fields,
    let tail := SSeq (division_selection conversion result yes no) rest in
    let cmd := after_move a p q n f tail ix (at_cell b) in
    let F := Automatic b :: Automatic ix :: K in let ty := NativeCxxValue.member p F_type in
    carrying i origin plan history sigma own h cmd F M c
      a (S pending) D m slot gen vt cq gq t dt g A B method j /\
    fetch M (at_cell a) = Some (VObj C_Builder fields) /\
    fetch M (at_cell b) = Some (enc_of_term (quotient w s x y)) /\
    fetch M (at_cell ix) = Some (V_index count) /\ fits_index count /\
    fetch M ty = Some (type_value w s) /\ root ty <> a /\ root ty <> f /\
    fetch M (at_cell q) = Some (singleton w s x y) /\ q <> a /\ q <> f /\
    fetch M (fuel_place a) = Some (enc_fuel r) /\ arranged a M /\
    kernel_function 443 = Some (variable_method (SSeq find_stmt (index_code tail))).

Definition moved i origin a pending D m slot gen vt cq gq t w s x y r C op part resume stack :=
  let u := quotient w s x y in
  exists D' m' vt',
    key_present (enc_typed w s u) vt' /\ variable_budget vt' r /\
    ((D' = D /\ m' = m /\ vt' = vt) \/
     exists at_ix count, fits_index count /\ m' = S m /\ cells vt' = insert_at at_ix m (cells vt) /\
       rows vt' = insert_at at_ix (enc_typed w s u,V_index count) (rows vt)) /\
    (exists M addr idx vg c marks final physical version value,
      let key := at_cell addr in let index := at_cell idx in
      let called := emplace_start C M c D m op part slot key index resume stack in
      blocks final = State D' m' /\
      picked_walk (actual i) (Auto key) vt M (vars a) key vg c called marks
        (lands resume stack final physical) /\
      ends_alike vt' (stamped version (vars a)) physical (Normal value)) /\
    at_second_bound i origin a pending D' m' slot gen vt' cq gq t w s x y r.

Theorem move_return : forall i origin a pending D m slot gen vt cq gq t w s x y r C op part resume stack,
  let u := quotient w s x y in
  variable_budget vt (S r) -> NativeKernelLinearValues.key_fits (w,s,u) ->
  new_entry i origin a pending D m slot gen vt cq gq t w s x y r ->
  repeated_attempt i origin a pending D m slot gen vt cq gq t w s x y C op part resume stack /\
  (client_exit i origin \/
   moved i origin a pending D m slot gen vt cq gq t w s x y r C op part resume stack).
Proof.
  intros * Budget Good
    (M & conversion & result & yes & no & rest & Layout & Site &
     plan & history & sigma & own & h & K & c & p & q & n & f &
     xs & N & events & trace & saved & dt & g & A & B & method & j & fields &
     _ & Fit & _ & HostCost & SourceCost & Prefix & Before & Builder & Key & Index & Ty & Apart & Other & Factors & Q & Q' & Fuel & Preserve).
  set (tail := SSeq (division_selection conversion result yes no) rest).
  set (ix := S c). set (z := S ix). set (d := S (S z)). set (b := S d).
  set (L := (b,Cell 0 (enc_of_term u)) :: N). set (F := Automatic b :: Automatic ix :: K).
  set (k := after_move a p q n f tail ix (at_cell b)).
  set (picks := fun z => sigma (S z)). set (count := List.length xs).
  pose proof (emplace_again i origin plan (history ++ trace) picks own saved k F L (S b)
    a pending D m slot gen vt cq gq t dt g A B method j f ix count w s u C op part resume stack (S r)
    fields Before Builder Key Index Fit Budget Good) as Attempt.
  split.
  { exists plan,history,trace,(at_host i sigma own h (missing_key a p q n f (index_code tail)) K),
      events,picks,own,saved,k,F,L,(S b),f,ix,count,dt,A,B,method,j,fields.
    split; [exact (eq_trans HostCost (eq_sym SourceCost))|]. split; [exact Prefix|].
    destruct Before as (_ & Seen & _ & _ & Link).
    exact (conj Seen (conj Link (conj Builder (conj Key Attempt)))). }
  destruct Attempt as (vg & marks & earlier & notes & res & bound & policy & qs & last & extra & P & clock & answer &
      es & tau & held & g' & final & vt' & physical & version & _ & _ & _ & _ & _ & Le & _ & _ & Change &
      _ & Steps & Equal & _ & _ & _ & Back & Size & More).
  destruct answer as [v|err].
  2: { left. eapply client_thrown; [exact (proj1 Back)|exact (proj1 (proj2 Back))]. }
  right. exists (memory (blocks final)),(next (blocks final)),vt'.
  split; [exact (Size v eq_refl)|]. split.
  - destruct More as [(_ & -> & _)|(pos & _ & _ & Rows & _)].
    + exact (advance_budget _ _ _ _ count 0 vt (S r) r Budget Good (or_introl eq_refl) (Nat.lt_succ_diag_r _)).
    + exact (advance_budget _ _ _ _ count pos vt' (S r) r Budget Good (or_intror Rows) (Nat.lt_succ_diag_r _)).
  - split.
    + destruct More as [(Same & -> & _)|(pos & Tick & Cells & Rows & _)].
      * left. rewrite Same. repeat split.
      * right. exists pos,count. exact (conj Fit (conj Tick (conj Cells Rows))).
    + split.
      { exists L,f,ix,vg,(S b),marks,final,physical,version,v.
        split; [destruct (blocks final); reflexivity|exact (conj Steps Equal)]. }
      pose proof (result_writes _ _ _ _ _ _ _ _ _ _ _ _ _ _ Change) as Put.
      pose proof (running_below _ _ _ _ _ _ _ _ (proj1 (proj2 Before))) as Below.
      destruct (recording_frame _ _ _ _ _ _ _ _ _ Put Below Builder Key) as
        (_ & (fields' & New) & Keep & Same).
      assert (Term : fetch L (at_cell b) = Some (enc_of_term u))
        by exact (NativeCxxLogic.fetch_here b 0 _ [] N).
      change (fetch L (at_cell a) = Some (VObj C_Builder fields)) in Builder.
      change (fetch L (at_cell f) = Some (enc_typed w s u)) in Key.
      change (fetch L (at_cell ix) = Some (V_index count)) in Index.
      assert (Far : b <> a) by (intro Eq; rewrite Eq, Builder in Term; discriminate).
      assert (Away : b <> f) by (intro Eq; rewrite Eq, Key in Term; discriminate).
      assert (Low : ix <> a) by (intro Eq; rewrite Eq, Builder in Index; discriminate).
      assert (Distinct : ix <> f) by (intro Eq; rewrite Eq, Key in Index; discriminate).
      set (ty := NativeCxxValue.member p F_type).
      assert (Stay : fetch P ty = fetch L ty).
      { destruct Put as [->|(U & pos & Move & Store)]; [reflexivity|].
        unfold ty,fetch. rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ _ Store Apart).
        now rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ _ Move Other). }
      exists policy,((history ++ trace) ++ es),tau,own,(at_clock held clock),K,P,clock,p,q,n,f,
        conversion,result,yes,no,rest,ix,b,count,dt,g',A,B,method,j,fields'.
      split; [exact Back|]. split; [exact New|].
      split; [exact (eq_trans (Keep b Far Away) Term)|].
      split; [exact (eq_trans (Keep ix Low Distinct) Index)|]. split; [exact Fit|].
      split; [exact (eq_trans Stay Ty)|]. split; [exact Apart|]. split; [exact Other|].
      split; [exact (eq_trans (Keep q Q Q') Factors)|].
      split; [exact Q|]. split; [exact Q'|].
      split; [exact (eq_trans (Same (fuel_place a) eq_refl eq_refl eq_refl) Fuel)|].
      split; [|exact Site].
      destruct (Preserve Layout) as (stamp & surround & cs & Old).
      destruct (recorded_view _ _ _ _ _ _ _ _ _ _ _ Below Old Key Put)
        as (_ & (stamp' & surround' & New') & _).
      exists stamp',surround',cs. exact New'.
Qed.

Definition follow_row m k := TCall false T_variables 124 [HLoc (Slot (at_cell m))] k.

Lemma physical_arrow : forall E C A D m op part node k K,
  let h := placed (NativeUnrTableTree.iterator (Some node)) (HStore C A (State D m) op part) in
  let value := HVal (VPtr (Some (NativeCxxValue.member (at_cell node) s_row))) in
  exists es, truns E kernel_special (TRunning (follow_row m k) K h) es [] (TRunning (k value) K h) /\
    Forall NativeUnrTarget.defined es.
Proof.
  intros.
  assert (Here : lookup m (memory (blocks h)) =
    Some (Cell 0 (NativeUnrTableTree.iterator (Some node)))).
  { unfold h,placed. cbn [memory next blocks lookup]. now rewrite Nat.eqb_refl. }
  assert (Move : reach E kernel_special (TRunning (follow_row m k) K h)
    (fun ns y => ns = [] /\ y = TRunning (k value) K h)).
  { unfold follow_row. eapply table_called; [reflexivity|apply enters_124|
      exact (arrow_does E false T_variables h m 0 node Here)|].
    intros ns h1 r (-> & -> & ->). apply NativeUnrTableLogic.reach_here. split; reflexivity. }
  destruct Move as (es & ns & y & Steps & Defined & -> & ->).
  exists es. exact (conj Steps Defined).
Qed.

Lemma arrow_report : forall E a M d z vg rs,
  let p := vars a in let it := VIter (stamped vg p) z in
  let s := State (holding M d z vg a) (S (S d)) in
  map_at T_variables rs vg (State M d) p -> a <> d ->
  reports E (Invoke 124 [RLoc (at_cell d)]) s (fun qs => qs = []) s
    (Normal (RLoc (row_at (stamped vg p) z))).
Proof.
  intros E a M d z vg rs p it s Map Below.
  assert (Mark : NativeUnrMarks.table_at NativeUnrRun.kernel_marks 124 =
    Some NativeUnrMarks.Follows) by (vm_compute; reflexivity).
  eapply reports_table; [exact Mark|].
  change (arrives E NativeUnrRun.kernel_enter NativeUnrRun.kernel_open
    (NativeUnrSource.arrow (arrows kernel_tables) (RLoc (at_cell d))) s [] s
      (Normal (RLoc (row_at (stamped vg p) z)))).
  assert (Now : map_at T_variables rs vg s p).
  { unfold s,holding. eapply fresh_map; [exact Below|exact Map]. }
  assert (Read : fetch (memory s) (at_cell d) = Some it).
  { exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
  unfold NativeUnrSource.arrow.
  eapply arrives_next; [exact (arrives_load E NativeUnrRun.kernel_enter NativeUnrRun.kernel_open
    s _ _ Read eq_refl)|].
  cbv beta iota. eapply arrives_next with (a := row_at (stamped vg p) z); [|apply (arrives_done E NativeUnrRun.kernel_enter NativeUnrRun.kernel_open)].
  unfold pointee. eapply arrives_next; [exact (arrives_load E NativeUnrRun.kernel_enter NativeUnrRun.kernel_open
    s _ _ Read eq_refl)|].
  eapply arrives_next; [exact (arrives_load E NativeUnrRun.kernel_enter NativeUnrRun.kernel_open
    s _ _ (map_fetch _ _ _ _ _ (map_stamped _ _ _ _ _ Now)) eq_refl)|].
  exact (part_arrives E NativeUnrRun.kernel_enter NativeUnrRun.kernel_open _ _ _ _ _ z (map_stamped _ _ _ _ _ Now)).
Qed.

Lemma variable_arrow : forall i origin history plan sigma own h k K M d z vg a pending
    D m slot gen vt cq gq t dt g A B method j node,
  let c := S (S d) in let L := holding M d z vg a in let F := Automatic d :: K in
  let row := RLoc (row_at (stamped vg (vars a)) z) in
  let cmd := found_key d k in
  map_at T_variables (rows vt) vg (State M d) (vars a) -> a <> d ->
  nth_error (cells vt) z = Some node ->
  carrying i origin plan history sigma own h cmd F L c
    a pending D m slot gen vt cq gq t dt g A B method j ->
  forall locals op part, exists events es,
    walk segment event segment_step
      (AtSite (Site (vars a) slot locals (State D m) op part) (at_host i sigma own h cmd F)) events
      (AtClient (Site (vars a) slot locals (State D (S m)) op part)
        (response_point (actual i) sigma own (at_clock h c) k F (Normal row) 0)) /\
    Forall NativeUnrTarget.defined events /\ requests events = [] /\ requests es = [] /\
    read_return i origin plan (history ++ es) sigma own (at_clock h c) k F L c (Normal row)
      a pending D m slot gen vt cq gq t dt g A B method j /\
    variable_link a L D (S m) slot gen vt.
Proof.
  intros * Map Apart Here Before locals op part.
  pose proof Before as (_ & At & _ & _ & Table & Low & Vars).
  assert (Latest : map_at T_variables (rows vt) vg (State L c) (vars a)).
  { unfold L,holding. eapply fresh_map; [exact Apart|exact Map]. }
  destruct (iterator_segment i plan sigma T_variables (rows vt) vg (vars a) L c 124 vt
    slot gen locals D m op part k F own h (at_cell d) z node (or_intror (or_introl eq_refl))
    (NativeUnrTableInsert.rows_cells vt) Latest Low Table Here
    (fun _ => NativeCxxLogic.fetch_here _ _ _ [] _) At)
    as (events & es & Walk & Safe & Physical & Source & Through & Back).
  exists events,es. split; [exact Walk|]. split; [exact Safe|].
  split; [exact Physical|]. split; [exact Source|]. split.
  - eapply (resume_read i origin history plan sigma own h 124 [RLoc (at_cell d)]
      k F L c a pending D m slot gen vt cq gq t dt g A B method j c (Normal row) plan es sigma);
      [exact Before|
       exact (fun _ _ => eq_refl)|exact Through|exact Back].
  - exact (conj Table (conj (NativeCxxLogic.below_later _ _ _ Low (Nat.le_succ_diag_r _)) Vars)).
Qed.

Definition at_variable_row i origin a pending D m slot gen vt cq gq t :=
  exists plan history sigma own h k K M d dt g A B method j z vg node,
    let p := vars a in let selected := row_at (stamped vg p) z in
    nth_error (cells vt) z = Some node /\
    handed vt (stamped vg p) (HLoc (Slot (NativeCxxValue.member (at_cell node) s_row))) (RLoc selected) /\
    (forall C H op part resume stack,
      let held := placed (NativeUnrTableTree.iterator (Some node)) (HStore C H (State D m) op part) in
      let v := HVal (VPtr (Some (NativeCxxValue.member (at_cell node) s_row))) in
      exists events, truns (actual i) kernel_special (TRunning (follow_row m resume) stack held)
        events [] (TRunning (resume v) stack held) /\ Forall NativeUnrTarget.defined events) /\
    a <> d /\ row_context a K M k /\ map_at T_variables (rows vt) vg (State M d) (vars a) /\
    carrying i origin plan history sigma own h (k (RLoc selected)) (Automatic d :: K)
      (holding M d z vg a) (S (S d)) a pending D m slot gen vt cq gq t dt g A B method j.

Lemma follow_hit : forall i origin a pending D m slot gen vt cq gq t,
  variable_hit i origin a pending D m slot gen vt cq gq t ->
  at_variable_row i origin a pending D m slot gen vt cq gq t.
Proof.
  intros * (plan & history & sigma & own & h & k & K & M & d & dt & g & A & B & method & j &
    z & vg & Lt & Context & Map & Before).
  rewrite NativeUnrTableInsert.rows_cells in Lt.
  destruct (nth_error (cells vt) z) as [node|] eqn:Here;
    [|apply nth_error_None in Here; lia].
  assert (Apart : a <> d).
  { pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Before)))))) as Vars.
    intro Eq. subst a. unfold holding,fetch,vars in Vars.
    cbn [root at_cell member lookup] in Vars. rewrite Nat.eqb_refl in Vars. discriminate. }
  set (F := Automatic d :: K). set (L := holding M d z vg a). set (c := S (S d)).
  destruct (variable_arrow i origin history plan sigma own h k K M d z vg a pending
    D m slot gen vt cq gq t dt g A B method j node Map Apart Here Before A method j)
    as (events & es & Walk & Safe & Empty & Price & Return & Live).
  exists plan,(history ++ es),sigma,own,(at_clock h c),k,K,M,d,dt,g,A,B,method,j,z,vg,node.
  split; [exact Here|]. split; [exact (HandedRow _ _ _ _ Here)|].
  split; [intros; apply physical_arrow|exact (conj Apart (conj Context (conj Map Return)))].
Qed.

Local Abbreviation frame_heap a M n := (memory (frame_at a M n true)).
Local Ltac start_command :=
  lazymatch goal with |- passage _ _ (Running ?cmd _ _) _ =>
    let c := eval hnf in cmd in change cmd with c end.
Local Ltac advance :=
  refine (pass_control _ _ _ _ _ _ _ _);
    [split; [reflexivity|intros; exact (conj I eq_refl)]|intros; reflexivity|].

Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event non_table_step).

Lemma index_passage_with : forall E a n vector L r N key_at key d z vg k K resume selected ix,
  let start := S (S n) in
  let M := (key_at,Cell 0 key) :: frame_heap a ((S n,Cell 0 vector) :: L) start in
  let F := Automatic d :: Automatic key_at :: short_stack start (singleton_stack n k K) in
  let f := S (S d) in
  a < n -> NativeKernelLinear.level_at L a r ->
  assign false L (NativeKernelLinearRanges.fuel_place a) (raised_fuel r) = Some N ->
  index_result start resume ->
  fetch (holding M d z vg a) (NativeCxxValue.member selected F_second) = Some (V_index ix) ->
  NativeCxxValue.path (NativeCxxValue.member selected F_second) <> [] ->
  passage E [] (Running (resume (RLoc selected)) F (State (holding M d z vg a) f))
    (Running (k (as_index ix)) K (State N f)).
Proof.
  intros * Low Level Put Next Read Path. destruct (Next selected) as (load & Head & Tail). rewrite Head.
  eapply pass_inside_load; [exact Read|reflexivity|exact Path|]. rewrite Tail.
  unfold F,holding,M. apply pass_leave,pass_leave. unfold short_stack.
  start_command. advance. advance. unfold close_scope.
  assert (ReadFuel : NativeKernelLinear.level_at ((S n,Cell 0 vector) :: L) a r).
  { unfold NativeKernelLinear.level_at. rewrite NativeCxxLogic.fetch_there;
      [exact Level|change (a <> S n); lia]. }
  assert (Store : assign false ((S n,Cell 0 vector) :: L)
      (NativeKernelLinearRanges.fuel_place a) (raised_fuel r) = Some ((S n,Cell 0 vector) :: N)).
  { apply NativeCxxLogic.assign_there; [change (a <> S n); lia|exact Put]. }
  refine (passage_join E [] _ _ [] _ (release_fuel E a _ start _ r f _ _ ltac:(lia) ReadFuel Store) _).
  advance. unfold frame_at. cbn [born memory next]. apply pass_leave.
  start_command. unfold singleton_stack. apply pass_leave.
  start_command. advance. apply resting.
Qed.

Lemma index_passage : forall E a n w s x y L r N key_at key d z vg k K resume selected ix,
  let start := S (S n) in
  let M := (key_at,Cell 0 key) :: frame_heap a (singleton_heap L n w s x y) start in
  let F := Automatic d :: Automatic key_at :: short_stack start (singleton_stack n k K) in
  let f := S (S d) in
  a < n -> NativeKernelLinear.level_at L a r ->
  assign false L (NativeKernelLinearRanges.fuel_place a) (raised_fuel r) = Some N ->
  index_result start resume ->
  fetch (holding M d z vg a) (NativeCxxValue.member selected F_second) = Some (V_index ix) ->
  NativeCxxValue.path (NativeCxxValue.member selected F_second) <> [] ->
  passage E [] (Running (resume (RLoc selected)) F (State (holding M d z vg a) f))
    (Running (k (as_index ix)) K (State N f)).
Proof.
  intros *.
  exact (index_passage_with E a n (singleton w s x y) L r N key_at key d z vg k K resume selected ix).
Qed.

Definition read_second (k : value -> tcommand) (p : hrv) :=
  match p with
  | HVal (VPtr (Some q)) => TLoad (Slot (NativeCxxValue.member q F_second)) k
  | _ => TStuck Access
  end.

Definition reads_index E D m node ix :=
  forall C H op part k stack,
    let h := placed (NativeUnrTableTree.iterator (Some node)) (HStore C H (State D m) op part) in
    exists events, truns E kernel_special (TRunning (follow_row m (read_second k)) stack h)
      events [] (TRunning (k (V_index ix)) stack h) /\ Forall NativeUnrTarget.defined events.

Lemma index_reads : forall E D m node ix,
  NativeCxxLogic.below m D ->
  fetch D (NativeCxxValue.member (NativeCxxValue.member (at_cell node) s_row) F_second) = Some (V_index ix) ->
  reads_index E D m node ix.
Proof.
  intros * Below Read C H op part k stack h.
  destruct (physical_arrow E C H D m op part node (read_second k) stack) as (es & Steps & Good).
  set (q := NativeCxxValue.member (NativeCxxValue.member (at_cell node) s_row) F_second).
  assert (Get : reach E kernel_special (TRunning (TLoad (Slot q) k) stack h)
    (fun ns y => ns = [] /\ y = TRunning (k (V_index ix)) stack h)).
  { eapply reach_load.
    - cbn [spot_fetch h placed memory next blocks]. rewrite NativeCxxLogic.fetch_there;
        [exact Read|exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Read Below))].
    - reflexivity.
    - apply reach_here. split; reflexivity. }
  destruct Get as (fs & ns & y & Next & Safe & -> & ->).
  exists (es ++ fs). split; [exact (truns_trans _ _ _ _ _ _ _ _ _ Steps Next)|now apply Forall_app].
Qed.

Definition named_variables vt := exists names, rows vt = map var_row names.

Lemma chosen_index : forall D vt vg M d a z node,
  nodes_in D None vt -> map_at T_variables (rows vt) vg (State M d) (vars a) ->
  nth_error (cells vt) z = Some node -> a <> d -> named_variables vt ->
  exists ix,
    fetch D (NativeCxxValue.member (NativeCxxValue.member (at_cell node) s_row) F_second) = Some (V_index ix) /\
    fetch (holding M d z vg a) (NativeCxxValue.member (row_at (stamped vg (vars a)) z) F_second) =
      Some (V_index ix).
Proof.
  intros * Nodes Map Here Apart (names & Rows).
  destruct (handed_reads T_variables D vt vg (State M d) (vars a) z node Nodes Map Here)
    as (key & value & Chosen & Physical & Source).
  rewrite Rows, nth_error_map in Chosen.
  destruct (nth_error names z) as [[[[w s] t] ix]|] eqn:At; [|discriminate].
  injection Chosen as Key Value. subst value. exists ix. split.
  - exact (NativeCxxLogic.fetch_member _ _ F_second _ (V_index ix) Physical eq_refl).
  - unfold holding. rewrite NativeCxxLogic.fetch_there by exact Apart.
    exact (NativeCxxLogic.fetch_member _ _ F_second _ (V_index ix) Source eq_refl).
Qed.

Definition index_returned i origin a pending D m slot gen vt cq gq t :=
  exists plan history sigma own h k K M d dt g A B method j z vg node ix saved fuel N
    es events final ret F,
    let selected := row_at (stamped vg (vars a)) z in
    nth_error (cells vt) z = Some node /\
    reads_index (actual i) D m node ix /\
    fetch (holding M d z vg a) (NativeCxxValue.member selected F_second) = Some (V_index ix) /\
    carrying i origin plan history sigma own h (k (RLoc selected)) (Automatic d :: K)
      (holding M d z vg a) (S (S d)) a pending D m slot gen vt cq gq t dt g A B method j /\
    assign false saved (NativeKernelLinearRanges.fuel_place a) (V_index fuel) = Some N /\
    NativeKernelLinear.level_at N a fuel /\
    requests es = [] /\ requests events = [] /\
    host_walk (at_host i sigma own h (k (RLoc selected)) (Automatic d :: K)) events
      (at_host i sigma own final (ret (as_index ix)) F) /\
    carrying i origin plan (history ++ es) sigma own final (ret (as_index ix)) F N (S (S d))
      a pending D m slot gen vt cq gq t dt g A B method j.

Lemma return_index : forall i origin a pending D m slot gen vt cq gq t,
  at_variable_row i origin a pending D m slot gen vt cq gq t -> named_variables vt ->
  index_returned i origin a pending D m slot gen vt cq gq t.
Proof.
  intros * (plan & history & sigma & own & h & k & K & M & d & dt & g & A & B & method & j &
    z & vg & node & Here & _ & _ & Apart & Context & Map & Before) Named.
  destruct Context as (n & key_at & w & s & x & y & key & ret & F & inner &
    -> & -> & Bound & (L & r & Low & Small & Level & ->) & Next).
  pose proof Before as (Run & At & Link & Count & Live).
  destruct Live as ((Slot & Nodes & Balanced) & Below & Vars).
  destruct (chosen_index _ _ _ _ _ _ _ _ Nodes Map Here Apart Named)
    as (ix & Physical & Source).
  destruct (level_raise _ _ _ Level) as [N Put].
  set (selected := row_at (stamped vg (vars a)) z).
  set (start := S (S n)).
  set (saved := singleton_heap L n w s x y).
  set (M := (key_at,Cell 0 key) :: frame_heap a saved start).
  set (K := Automatic key_at :: short_stack start (singleton_stack n ret F)).
  set (cmd := k (RLoc selected)). set (f := S (S d)).
  pose proof (index_passage (actual i) a n w s x y L r N key_at key d z vg ret F k selected ix
    Low Level Put Next Source ltac:(discriminate)) as Text.
  rewrite (fuel_restored _ Small) in Put.
  destruct (client_progress i origin history plan sigma own h cmd (Automatic d :: K)
    (holding M d z vg a) f ret F (State N f) (Normal (as_index ix)) [] Run At Text)
    as (es & events & final & Free & Quiet & Walk & Path & Seen).
  exists plan,history,sigma,own,h,k,K,M,d,dt,g,A,B,method,j,z,vg,node,ix,L,(S r),N,es,events,final,ret,F.
  split; [exact Here|]. split; [exact (index_reads _ _ _ _ _ Below Physical)|].
  split; [exact Source|]. split; [exact Before|]. split; [exact Put|].
  split; [exact (proj2 (NativeKernelLinearMembers.level_assigned _ _ _ _ Put))|].
  split; [exact Free|]. split; [exact Quiet|]. split; [exact Walk|].
  split; [exact Path|]. split; [exact Seen|].
  pose proof (projected_view i sigma (fun _ => cmd) (Automatic d :: K) own h
    (holding M d z vg a) f (Normal (RVal VUnit)) At) as View.
  assert (Tidy : NativeUnrBufferHost.tidy (actual i) own h)
    by (destruct At as ([_ Reader] & _); inversion Reader; assumption).
  pose proof (linked_view _ _ _ _ _ _ _ _ _ Link Tidy View) as Active.
  destruct (pop_builder a t g M f pending D m slot gen vt d _ Apart Active Count
    (conj (conj Slot (conj Nodes Balanced)) (conj Below Vars))) as (View1 & Count1 & Live1).
  destruct (pop_builder a t g (frame_heap a saved start) f pending D m slot gen vt key_at _
    (Nat.lt_neq _ _ Bound) View1 Count1 Live1) as (View2 & Count2 & Live2).
  unfold frame_at in View2,Count2,Live2. cbn [born memory next] in View2,Count2,Live2.
  destruct (pop_builder a t g saved f pending D m slot gen vt (S start) _
    ltac:(unfold start; lia) View2 Count2 Live2) as (View3 & Count3 & Live3).
  destruct (pop_builder a t g L f pending D m slot gen vt (S n) _
    ltac:(lia) View3 Count3 Live3) as (View4 & Count4 & Live4).
  destruct (restore_builder _ _ _ _ _ _ _ _ _ _ _ _ _ _ Low Put View4 Count4 Live4)
    as (Loaded & Now & Variables).
  split; [|exact (conj Now Variables)].
  exact (running_link _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link Seen Loaded).
Qed.

(* Both branches of the comparison at the reached recursive call. *)
Theorem registration_emplace : forall i origin pre base sigma own h M n K a idx addr frame t ty factors
    kind cur conversion result yes no rest cont ret ix w s op x y fuel
    cq A B method j gq tree dt pending C D m action part slot gen vt resume stack xs ds L G St C' op' part' resume' stack',
  let u := Syntax.Prim op w s [x;y] in
  NativeKernelLinear.builder_at M a ds L G fuel St ->
  variable_link a M D m slot gen vt ->
  fetch M (at_cell addr) = Some (enc_typed w s u) ->
  fetch M (at_cell idx) = Some (V_index ix) -> fits_index ix ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
  registration_response i origin pre base sigma own h M n K a idx addr frame t ty factors
    kind cur conversion result yes no rest cont ret ix w s op x y fuel
    cq A B method j gq tree dt pending C D m action part slot gen vt resume stack xs ->
  client_exit i origin \/ full_at i origin \/
  exists D' m' vt',
    key_present (enc_typed w s u) vt' /\
    ((D' = D /\ m' = m /\ vt' = vt) \/
     exists at_ix, m' = S m /\ cells vt' = insert_at at_ix m (cells vt) /\
       rows vt' = insert_at at_ix (enc_typed w s u,V_index ix) (rows vt)) /\
    (division_hit i origin a pending D' m' slot gen vt' cq gq tree \/
     exists t' pos,
       rows t' = insert_at pos (division_row (quotient_key w s x y)) (rows tree) /\
       ((at_variable_row i origin a pending D' m' slot gen vt' cq gq t' /\ named_variables vt') \/
        exists r, Nat.pred fuel = S r /\ moved i origin a pending D' m' slot gen vt' cq gq t' w s x y r
          C' op' part' resume' stack')).
Proof.
  intros * Builder Table Key Index Fit OK X Y Response.
  destruct (registration_move i origin pre base sigma own h M n K a idx addr frame t ty factors
    kind cur conversion result yes no rest cont ret ix w s op x y fuel
    cq A B method j gq tree dt pending C D m action part slot gen vt resume stack xs ds L G St
    Builder Table Key Index Fit OK X Y Response)
    as [Early|[Full|(D' & m' & vt' & Size & Change & [Hit|(t' & pos & Added & Choice)])]].
  { now left. }
  { right. now left. }
  { right. right. exists D',m',vt'. exact (conj Size (conj Change (or_introl Hit))). }
  destruct Choice as [Found|(r & Level & Budget & _ & Entry)].
  - right. right. exists D',m',vt'. split; [exact Size|]. split; [exact Change|].
    right. exists t',pos. split; [exact Added|]. left. split.
    { eapply follow_hit; exact Found. }
    destruct (builder_budget _ _ _ _ _ _ _ _ Builder (proj2 (proj2 Table))) as (names & Rows & _).
    destruct Change as [(_ & _ & ->)|(pos' & _ & _ & Added')].
    + exists names. exact Rows.
    + exists (insert_at pos' (w,s,u,ix) names).
      rewrite Added', NativeCxxMaps.map_insert_at, Rows. reflexivity.
  - destruct (move_return i origin a pending D' m' slot gen vt' cq gq t' w s x y r
      C' op' part' resume' stack' Budget (quotient_fits _ _ _ _ OK X Y) Entry) as [_ [Early|Next]].
    { now left. }
    right. right. exists D',m',vt'. split; [exact Size|]. split; [exact Change|].
    right. exists t',pos. split; [exact Added|]. right. exists r. exact (conj Level Next).
Qed.
