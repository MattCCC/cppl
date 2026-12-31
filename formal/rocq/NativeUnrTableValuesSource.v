From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTableCompared NativeUnrTablePickedPolicy NativeUnrTablePickedWalk NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableInsertCalls NativeUnrTableParked NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require NativeCxxLogic NativeUnrMarks NativeUnrRun NativeUnrSource NativeUnrTableDispatch
  NativeUnrTableInsert NativeUnrTableStack NativeCxxOrderBridge NativeUnrCalls.
From CppL Require Import NativeUnrTableValuesPhysical NativeUnrTableValues.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation compare_key := (NativeUnrTableDispatch.key_order C_TypedTermOrder).
Local Abbreviation turning := NativeCxxOrderBridge.turning.
Local Abbreviation entry := NativeUnrRun.kernel_enter.
Local Abbreviation opening := NativeUnrRun.kernel_open.
Local Abbreviation row_need := ([Row (i_key T_values) (i_value T_values)]).
Local Abbreviation key_by n := (Auto (at_cell n)).
Local Abbreviation at_exit M f r := (Stopped (NativeUnrTableStack.returned (State M f) r)).

Local Abbreviation charged := NativeUnrTableStack.charged.

(* An Acquire followed by more requests. Only Arrange consumes a pick. *)
Lemma acquire_more : forall i u sigma M d ds k rs z,
  carries i u sigma
    (match serve (actual i) d 0 ds with
     | None => Running k [] (State M (S d)) | Some e => Unwound e [] (State M (S d)) end) rs z ->
  carries i u sigma (Running (Acquire ds k) [] (State M d)) ((d,0,ds) :: rs) z.
Proof.
  intros * Run. exact (carries_app _ _ _ _ _ _ _ _ _ (scheduled_acquire i u sigma M d ds k [] _
    (carries_here _ _ _ _)) Run).
Qed.

Lemma copy_schedule : forall i u sigma M d p v k rs z, fetch M p = Some v ->
  NativeCxxLogic.proper v = true -> copying v = CopyOk ->
  carries i u sigma
    (match refusal (actual i) v d with
     | None => Running (k v) [] (State M (after v d))
     | Some e => Unwound e [] (State M (after v d)) end) rs z ->
  carries i u sigma (Running (obtain (RLoc p) k) [] (State M d)) (copy_request v d ++ rs) z.
Proof.
  intros * Read Valid Copy Next.
  eapply (carries_step _ _ _ _ (Action Access) (Running (NativeUnrLibrary.copy v k) [] (State M d)));
    [reflexivity| |reflexivity|].
  - cbn [obtain sequel load step NativeUnrMachine.perform memory]. rewrite Read.
    destruct v; try reflexivity; discriminate Valid.
  - unfold copy_request, refusal, after in *. unfold NativeUnrLibrary.copy. rewrite Copy.
    destruct (owns_storage v); [eapply acquire_more|]; exact Next.
Qed.

Lemma copy_denied : forall E v c e tail, refusal E v c = Some e ->
  @charged rv E (Thrown e) (tail ++ copy_request v c).
Proof.
  intros * Refused u Eq _. injection Eq as <-. unfold refusal, copy_request in *.
  destruct (owns_storage v); [|discriminate]. exists c,0,(copy_needs v).
  split; [apply in_or_app; right; now left|exact Refused].
Qed.

Lemma denied_storage : forall E v c e,
  refusal E v c = Some e -> NativeCxxLogic.only_allocation e.
Proof.
  intros * Denied. unfold refusal in Denied.
  destruct (owns_storage v);[exact (serve_kind _ _ _ _ _ Denied)|discriminate].
Qed.

Lemma answer_sent_for : forall T i u sigma s rs g p j b,
  map_at T rs g s p -> own_object p ->
  carries i u sigma
    (Running (NativeUnrLibrary.iterator p j (fun it => Return (RVal (VPair it (VBool b))))) [] s)
    [] (sigma,Stopped (NativeUnrTableStack.returned s (Normal (put_answer (stamped g p) j b)))).
Proof.
  intros * Map [Plain _]. destruct (map_current _ _ _ _ _ Map) as (cl & Look & Cur & Gen).
  eapply (carries_step _ _ _ _ (Action Access)); [reflexivity| |reflexivity|].
  - cbn [NativeUnrLibrary.iterator anchor sequel done step NativeUnrMachine.perform].
    rewrite Look,Cur,Plain,Gen. reflexivity.
  - eapply carries_step; [reflexivity|reflexivity|reflexivity|apply carries_here].
Qed.

Lemma answer_sent : forall i u sigma s rs g p j b,
  map_at T_values rs g s p -> own_object p ->
  carries i u sigma
    (Running (NativeUnrLibrary.iterator p j (fun it => Return (RVal (VPair it (VBool b))))) [] s)
    [] (sigma,Stopped (NativeUnrTableStack.returned s (Normal (put_answer (stamped g p) j b)))).
Proof. exact (answer_sent_for T_values). Qed.

Lemma same_delivery : forall i u (m : prog rv) M c rq N d r qs P f x sigma,
  arrives (turning (actual i) u) entry opening m (State M c) rq (State N d) r ->
  carries i u sigma (Running (m Return) [] (State M c)) qs (sigma,at_exit P f x) ->
  rq = qs /\ N = P /\ d = f /\ r = x.
Proof.
  intros * Run (es & Seen & Price).
  assert (End : goes (turning (actual i) u) entry opening []
    (ends Return [] (State N d) r) (at_exit N d r)).
  { destruct r; [refine (goes_step _ _ _ _ (Action Control) _ _ [] _ (goes_here _ _ _ _))|
                 refine (goes_step _ _ _ _ (Action Unwind) _ _ [] _ (goes_here _ _ _ _))]; intros; reflexivity. }
  pose proof (goes_on _ _ _ _ _ _ _ _ (Run Return []) End) as Complete. rewrite app_nil_r in Complete.
  pose proof (course_runs _ _ _ _ _ _ _ Seen) as Actual.
  rewrite NativeUnrCalls.same_entered, NativeUnrCalls.same_opened, reply_table in Actual.
  destruct (leads_ends _ _ _ _ _ _ Complete _ _ Actual) as [Eq Req].
  split; [now rewrite <- Req|]. destruct r,x; [|discriminate|discriminate|]; injection Eq; intros; subst; repeat split.
Qed.

(* This is the actual library continuation after acquiring a node.
   Copying the key can fail before the mapped expression is read.
   Copying the expression can fail before the second consultation. *)
Lemma copied_schedule : forall i u M c key expr p rs j g w s v rows x f,
  let kv := enc_typed w s v in let ex := enc_expression rows x in
  fetch M key = Some kv -> fetch M expr = Some ex ->
  map_at T_values rs g (State M c) p -> own_object p ->
  settles (turning (actual i) u) (List.length rs) (State M (after ex (after kv c))) (State M f) ->
  exists price N d result, charged (actual i) result price /\
    (forall e, result = Thrown e -> NativeCxxLogic.only_allocation e) /\
    (forall b, result = Normal b -> b = put_answer (stamped (S g) p) j true) /\
    forall sigma, carries i u sigma (Running (copy_entries key expr p rs j Return) [] (State M c))
      price (sigma,at_exit N d result).
Proof.
  intros * Read Value Mp Own Quiet. set (c1 := after kv c).
  pose proof (proj1 (whole_copies _ (whole_typed w s v))) as Ck.
  pose proof (expression_copies rows x) as Cx.
  destruct (refusal (actual i) kv c) as [e|] eqn:First.
  - exists (copy_request kv c),M,c1,(Thrown e).
    split; [exact (copy_denied _ _ _ _ [] First)|].
    split; [intros err Eq; injection Eq as <-; exact (denied_storage _ _ _ _ First)|].
    split; [intros b Bad; discriminate|].
    intros sigma. rewrite <- (app_nil_r (copy_request kv c)).
    unfold copy_entries, library_row, sequel.
    eapply copy_schedule; [exact Read|reflexivity|exact Ck|]. rewrite First.
    eapply carries_step; [reflexivity|reflexivity|reflexivity|apply carries_here].
  - assert (Co : coerce kernel_layout conversion_depth (i_key T_values) kv = Some kv) by reflexivity.
    set (price := copy_request kv c ++ copy_request ex c1).
    destruct (refusal (actual i) ex c1) as [e|] eqn:Second.
    + exists price,M,(after ex c1),(Thrown e). split; [exact (copy_denied _ _ _ _ _ Second)|].
      split; [intros err Eq; injection Eq as <-; exact (denied_storage _ _ _ _ Second)|].
      split; [intros b Bad; discriminate|]. intros sigma.
      unfold price,copy_entries,library_row,sequel.
      eapply copy_schedule; [exact Read|reflexivity|exact Ck|]. rewrite First, Co.
      fold c1. rewrite <- (app_nil_r (copy_request ex c1)).
      eapply copy_schedule; [exact Value|reflexivity|exact Cx|]. rewrite Second.
      eapply carries_step; [reflexivity|reflexivity|reflexivity|apply carries_here].
    + set (new := insert_at j (kv,ex) rs).
      destruct (map_written _ _ _ _ _ Mp Own new) as (N & Write & Final).
      exists price,N,f,(Normal (put_answer (stamped (S g) p) j true)).
      split; [intros err Bad; discriminate|]. split; [intros err Bad; discriminate|].
      split; [intros b Eq; now injection Eq|].
      intros sigma. unfold price,copy_entries,library_row,sequel.
      eapply copy_schedule; [exact Read|reflexivity|exact Ck|]. rewrite First, Co.
      fold c1. rewrite <- (app_nil_r (copy_request ex c1)).
      eapply copy_schedule; [exact Value|reflexivity|exact Cx|]. rewrite Second.
      assert (Cx' : coerce kernel_layout conversion_depth (i_value T_values) ex = Some ex) by reflexivity.
      rewrite Cx'. cbn [given done]. unfold library_rest,sequel at 1.
      replace (@nil request) with (@nil request ++ []) by reflexivity.
      eapply carries_app; [eapply scheduled_again; exact Quiet|].
      eapply (carries_step _ _ _ _ (ChangeCell true p (map_value T_values new))
        (Running (NativeUnrLibrary.iterator p j (fun it => Return (RVal (VPair it (VBool true)))))
          [] (State N f))); [reflexivity| |reflexivity|exact (answer_sent _ _ _ _ _ _ _ _ _ (Final f) Own)].
      cbn [store sequel step NativeUnrMachine.perform memory]. cbn [memory] in Write. fold new. rewrite Write. reflexivity.
Qed.

Lemma replay_copy : forall i u M c key expr p rs j g w s v rows x f rq N d r,
  let kv := enc_typed w s v in let ex := enc_expression rows x in
  fetch M key = Some kv -> fetch M expr = Some ex ->
  map_at T_values rs g (State M c) p -> own_object p ->
  settles (turning (actual i) u) (List.length rs) (State M (after ex (after kv c))) (State M f) ->
  arrives (turning (actual i) u) entry opening (copy_entries key expr p rs j)
    (State M c) rq (State N d) r ->
  charged (actual i) r rq /\
  (forall e, r = Thrown e -> NativeCxxLogic.only_allocation e) /\
  (forall b, r = Normal b -> b = put_answer (stamped (S g) p) j true) /\
  forall sigma, carries i u sigma (Running (copy_entries key expr p rs j Return) [] (State M c))
      rq (sigma,at_exit N d r).
Proof.
  intros * Read Value Mp Own Quiet Done.
  destruct (copied_schedule i u M c key expr p rs j g w s v rows x f Read Value Mp Own Quiet)
    as (qs & P & b & y & Bill & Kind & Index & Schedule).
  destruct (same_delivery _ _ _ _ _ _ _ _ _ _ _ _ _ _ Done (Schedule (fun _ => 0))) as (-> & -> & -> & ->).
  exact (conj Bill (conj Kind (conj Index Schedule))).
Qed.

(* The actual #137 invocation. Both operands are lvalues. The source
   consults the order once more only after both copies succeed. *)
Local Open Scope prog_scope.
Definition values_put p key expr rs (r : nat * bool) :=
  (if snd r then it <- NativeUnrLibrary.iterator p (fst r) ; done (RVal (VPair it (VBool false)))
   else acquire ([Row (i_key T_values) (i_value T_values)]) ;;
     x <- obtain (RLoc key) ;
     x <- given Construct (coerce kernel_layout conversion_depth (i_key T_values) x) ;
     v <- obtain (RLoc expr) ;
     v <- given Construct (coerce kernel_layout conversion_depth (i_value T_values) v) ;
     _ <- again (List.length rs) (ask_row compare_key p (RVal x))
       (Bounds (fst r) (fst r) (fst r) (fst r)) ;
     store true p (map_value T_values (insert_at (fst r) (x,v) rs)) ;;
     it <- NativeUnrLibrary.iterator p (fst r) ; done (RVal (VPair it (VBool true)))) Return.
Local Close Scope prog_scope.

Lemma values_put_is : forall p key expr rs r, values_put p key expr rs r =
  library_put T_values compare_key p (RLoc key) (obtain (RLoc expr))
    rs (fst r) (snd r) Return.
Proof. intros. rewrite library_put_is. reflexivity. Qed.

Lemma values_call : forall i u sigma p key expr w s v c M g rs price z,
  map_at T_values rs g (State M c) p -> fetch M key = Some (enc_typed w s v) ->
  carries i u sigma (Running (find_row compare_key p (RLoc key) (List.length rs)
    (values_put p key expr rs)) [] (State M c)) price z ->
  carries i u sigma (Running (entry 137 [RLoc p;RLoc key;RLoc expr]) [] (State M c)) price z.
Proof.
  intros * Mp Read Next.
  pose proof (NativeUnrTableDispatch.insert_entry "emplace" 137 (RLoc key) (RLoc expr)
    (or_introl (conj eq_refl eq_refl))) as Entry.
  rewrite (NativeUnrRun.kernel_tabled _ _ _ (NativeUnrMarks.table_entry_found _ _ _ _ Entry)).
  unfold NativeUnrSource.table_program. rewrite Entry, Pos.eqb_refl.
  change (carries i u sigma
     (Running (NativeUnrSource.map_method kernel_layout (NativeCxxSemantics.functors kernel_tables)
               "emplace" (RLoc p) [RLoc key;RLoc expr] Return) [] (State M c)) price z).
  unfold NativeUnrSource.map_method. cbn [located]. unfold NativeUnrSource.by_order,sequel at 1.
  eapply scheduled_map; [exact Mp|].
  change (carries i u sigma
    (Running (compared_emplace kernel_layout compare_key p (RLoc key) (obtain (RLoc expr)) Return)
      [] (State M c)) price z).
  unfold compared_emplace,sequel at 1. eapply scheduled_map; [exact Mp|]. cbv beta iota.
  eapply (carries_step _ _ _ _ (Action Access)); [reflexivity| |reflexivity|exact Next].
  cbn [keyed load sequel NativeUnrMachine.step NativeUnrMachine.perform memory]. rewrite Read.
  reflexivity.
Qed.

Definition tail_report i u p key expr rs M d res extra N f r :=
  match res with
  | Normal (j, b) => arrives (turning (actual i) u) entry opening
      (library_put T_values compare_key p (RLoc key) (obtain (RLoc expr)) rs j b)
      (State M d) extra (State N f) r
  | Thrown e => extra = [] /\ State N f = State M d /\ r = Thrown e
  end.

(* The very same picks are consumed by the comparator callbacks and the
   actual member. The prefix of allocator requests is identical, and
   the tail records each need of a copy individually. *)
Lemma values_events : forall i u t addr expr c M p g w s v rs x ms y
    (Walk : picked_walk (actual i) (key_by addr) t M p (at_cell addr) g c x ms y)
    pre notes qs last res d extra N f r,
  let key := at_cell addr in let kv := enc_typed w s v in
  NoDup (cells t) -> NativeCxxLogic.below c M -> fetch M key = Some kv ->
  List.length rs = List.length (cells t) -> map_at T_values rs g (State M c) p ->
  ms = pre ++ noting notes -> search_result (key_by addr) (eq (Some kv)) t pre res ->
  script (key_by addr) (cells t) pre qs last ->
  taken_script (actual i) u M (List.length (cells t)) p key g c qs last d ->
  (forall tau, carries i u tau (ends (values_put p key expr rs) [] (State M d) res)
    extra (tau,at_exit N f r)) ->
  forall sigma, exists es fs tau clock,
    walk cursor event (table_step (actual i) (Context addr t M p key g))
      (InTable c sigma x) es (InTable clock tau y) /\
    followed i Walk sigma es tau /\
    (exists first, requests es = first ++ wanted notes /\ requests fs = first ++ extra) /\
    course drawing reply event count (stepping i) (table_reply i u)
      (sigma,Running (entry 137 [RLoc p;RLoc key;RLoc expr]) [] (State M c)) fs
      (tau,at_exit N f r).
Proof.
  intros i u t addr expr c M p g w s v rs x ms y Walk pre notes qs last res d extra N f r key kv
    Unique Low Read Size Mp Split Result Script Taken Finish sigma.
  destruct (result_script _ _ _ _ _ Result) as (questions & other & bounds & S & W & Pin & Cons & End).
  destruct (one_script (key_by addr) t _ _ _ I Unique Script _ _ S) as [<- <-].
  destruct (drawn_dialogue i u _ _ _ _ _ _ _ _ _ _ _ _ Walk I Unique Low Mp pre notes qs last d
             Split Script Taken sigma) as (es & price & tau & Follow & Cost & Talk).
  pose proof (scheduled_find _ _ _ _ _ _ _ _ _ _ _ _ _ _ Talk W Pin Cons
                (values_put p key expr rs) []) as Search.
  rewrite End in Search. rewrite <- Size in Search.
  destruct (values_call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mp Read
    (carries_app _ _ _ _ _ _ _ _ _ Search (Finish tau))) as (fs & Call & Paid).
  destruct (followed_driver _ _ _ _ _ _ _ _ _ _ _ Walk _ _ _ Unique Follow) as (clock & Path).
  exists es,fs,tau,clock. split; [exact Path|]. split.
  - exact Follow.
  - exact (conj (ex_intro _ price (conj Cost Paid)) Call).
Qed.

Lemma values_scheduled : forall i u t addr expr c M p g w s v rs x ms y
    (Walk : picked_walk (actual i) (key_by addr) t M p (at_cell addr) g c x ms y)
    pre notes qs last res d extra N f r,
  let key := at_cell addr in let kv := enc_typed w s v in
  let trace := search_trace (actual i) M (List.length (cells t)) p key g c qs last d in
  NoDup (cells t) -> NativeCxxLogic.below c M -> fetch M key = Some kv ->
  List.length rs = List.length (cells t) -> map_at T_values rs g (State M c) p ->
  ms = pre ++ noting notes -> search_result (key_by addr) (eq (Some kv)) t pre res ->
  script (key_by addr) (cells t) pre qs last ->
  taken_script (actual i) u M (List.length (cells t)) p key g c qs last d ->
  reports (turning (actual i) u) (find_row compare_key p (RLoc key) (List.length (cells t)))
    (State M c) trace (State M d) res ->
  tail_report i u p key expr rs M d res extra N f r ->
  (forall j b, res = Normal (j,b) -> charged (actual i) r extra) ->
  (forall tau, carries i u tau (ends (values_put p key expr rs) [] (State M d) res)
    extra (tau,at_exit N f r)) ->
  forall sigma, exists es fs tau clock,
    walk cursor event (table_step (actual i) (Context addr t M p key g))
      (InTable c sigma x) es (InTable clock tau y) /\
    followed i Walk sigma es tau /\ Forall defined es /\ charged (actual i) r (requests fs) /\
    (exists first, requests es = first ++ wanted notes /\ requests fs = first ++ extra) /\
    course drawing reply event count (stepping i) (table_reply i u)
      (sigma,Running (entry 137 [RLoc p;RLoc key;RLoc expr]) [] (State M c)) fs
      (tau,at_exit N f r).
Proof.
  intros i u t addr expr c M p g w s v rs x ms y Walk pre notes qs last res d extra N f r key kv trace
    Unique Low Read Size Mp Split Result Script Taken Find Tail Charge Finish sigma.
  destruct (values_events i u t addr expr c M p g w s v rs x ms y Walk pre notes qs last res d extra N f r
    Unique Low Read Size Mp Split Result Script Taken Finish sigma)
    as (es & fs & tau & clock & Path & Follow & (price & Cost & Paid) & Call).
  exists es,fs,tau,clock. split;[exact Path|]. split;[exact Follow|]. split.
  - exact (emitted_safe _ _ _ _ _ _ _ _ _ _ _ Walk _ (followed_emitted _ _ _ _ _ _ _ _ _ _ _ Walk _ _ _ Follow)).
  - split; [|exact (conj (ex_intro _ price (conj Cost Paid)) Call)].
    destruct res as [[j b]|e].
    + rewrite Paid. intros err Bad Storage.
      destruct (Charge j b eq_refl err Bad Storage) as (z & q & ds & In & Fail).
      exists z,q,ds. split; [apply in_or_app; now right|exact Fail].
    + destruct (refused_last _ _ _ _ _ _ _ Result Script) as [z ->].
      assert (Given : key_given T_values kv (RLoc key) (State M c) (RLoc key) key (State M c)).
      { split; [exact (conj Read (conj eq_refl eq_refl))|repeat split; reflexivity]. }
      rewrite <- Size in Find.
      pose proof (reports_insert (turning (actual i) u) T_values C_TypedTermOrder rs g (State M c) p
        "emplace" 137 (RLoc key) (RLoc expr) kv _ _ _ trace _ (Thrown e) extra (State N f) (State N f) r
        (or_introl (conj eq_refl eq_refl)) eq_refl Mp Given eq_refl Find Tail) as Report.
      pose proof (course_runs _ _ _ _ _ _ _ Call) as Actual.
      rewrite NativeUnrCalls.same_entered, NativeUnrCalls.same_opened, reply_table in Actual.
      pose proof (NativeUnrTableStack.invoke_body _ _ _ _ _ _ _ _ _ (Report Return [])) as Body.
      destruct (proj2 (leads_ends _ _ _ _ _ _ Body _ _ Actual)) as (prefix & Bill & H).
      destruct Tail as (-> & _ & ->). rewrite app_nil_r in H.
      change (requests fs = prefix) in H. rewrite H. exact (charged_trace _ _ _ _ _ _ _ _ _ _ _ _ Bill).
Qed.
