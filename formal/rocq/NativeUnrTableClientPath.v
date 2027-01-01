(* Transfer ordinary command paths, including successful allocation and
   unwind, to the host without changing the caller's held buffers. *)
From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelSourceDispatch NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTableCompared NativeUnrTablePickedPolicy NativeUnrTablePickedWalk NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrTableBuilder NativeUnrTableBirth NativeUnrTableArguments NativeUnrTableDepth NativeUnrTableRegistration
  NativeUnrTableRegistrationInput NativeUnrTableRegistrationFlow NativeUnrTableRegistrationBound
  NativeUnrTableRegistrationClient.
From CppL Require Syntax NativeCxxLogic NativeCxxOperands NativeKernelLinear NativeKernelTrees
  NativeUnrBufferAgreement NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferClient
  NativeUnrBufferCalls NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferTags NativeUnrBufferJoin
  NativeUnrRun NativeUnrMarks NativeUnrSpecialSource NativeCxxHeapLogic NativeCxxOrderBridge NativeUnrTableStable
  NativeUnrTableTurns NativeUnrTableInsertCalls NativeUnrTableQuestions NativeUnrTableSites NativeUnrTableStack NativeUnrCalls.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation run_entry := NativeUnrRun.kernel_enter.
Local Abbreviation run_open := NativeUnrRun.kernel_open.
Local Abbreviation join := NativeUnrBufferJoin.join.
Local Abbreviation caller := NativeUnrBufferSteps.outside_calls.
Local Abbreviation client_view := (view NativeUnrBufferSource.kernel_anatomy).
Local Abbreviation tidy := NativeUnrBufferHost.tidy.
Local Abbreviation tags := NativeUnrBufferTags.tags.
Local Abbreviation turning := NativeCxxOrderBridge.turning.
Local Abbreviation suspend := NativeUnrTableStack.suspend.
Local Abbreviation returned := NativeUnrTableStack.returned.
Module H := NativeUnrBufferHost.
Module B := NativeUnrBufferClient.

(* Single-coefficient traversal in the source proof of Builder::bound.
   Keep the actual receiver and both arguments at each marked site. *)
Inductive coefficient_call : positive -> list rv -> state -> Prop :=
| coefficient_query : forall s p g x y j,
    (j = 133%positive \/ j = 134%positive) ->
    map_at T_terms [(x,y)] g s p -> coefficient_call j [RLoc p] s
| coefficient_iterator : forall s p g x y j,
    (j = 123%positive \/ j = 125%positive) ->
    map_at T_terms [(x,y)] g s p -> coefficient_call j [RVal (VIter (stamped g p) 0)] s
| coefficient_write : forall s f index ix arg z,
    lookup f (memory s) = Some (Cell 0 (enc_expression [] 0)) ->
    fetch (memory s) index = Some (V_index ix) -> fits_index ix ->
    (arg = RVal (V_wide z) \/ exists p, arg = RLoc p /\ fetch (memory s) p = Some (V_wide z)) ->
    fits_wide z -> coefficient_call 137 [RLoc (terms f);RLoc index;arg] s.

(* Gives consumes an expression header at the implicit return move. A
   recorded prefix used for a frame proof must account for that transfer
   even though the source machine labels the dispatch Action Control. *)
Definition gives_table j :=
  match NativeUnrMarks.table_at NativeUnrRun.kernel_marks j with
  | Some NativeUnrMarks.Gives => true
  | _ => false end.
Definition giving (p : NativeUnrBufferEndpoint.point) :=
  match snd (snd p) with
  | H.PRunning (Invoke j [RMove l] _) _ _ _ => if gives_table j then Some l else None
  | _ => None end.
Definition non_giving_step p :=
  match giving p with Some _ => None | None => non_table_step p end.
Definition without_gives := walk NativeUnrBufferEndpoint.point event non_giving_step.
Lemma transfers_excluded : forall p e q, non_giving_step p = Some (e,q) ->
  giving p = None /\ non_table_step p = Some (e,q).
Proof.
  intros * Step. unfold non_giving_step in Step. destruct (giving p); [discriminate|now split].
Qed.
Lemma ordinary_walk : forall p es q, without_gives p es q ->
  walk NativeUnrBufferEndpoint.point event non_table_step p es q.
Proof.
  intros * Steps. induction Steps as [|p e y es z One _ More].
  - constructor.
  - econstructor; [exact (proj2 (transfers_excluded _ _ _ One))|exact More].
Qed.

Inductive path_mode := ClientOnly | Projection | Coefficients | BeforeGive.
Definition checking mode := match mode with ClientOnly | BeforeGive => true | _ => false end.
Definition reserved_call mode j :=
  table_member j || (gives_table j && match mode with BeforeGive => true | _ => false end).
Definition permitted mode j args s : Prop :=
  if reserved_call mode j then
    match mode with
    | ClientOnly | BeforeGive => False
    | Projection => True
    | Coefficients => coefficient_call j args s
    end
  else True.
Definition local_step mode cmd K s :=
  match cmd with
  | Invoke j args _ => permitted mode j args s
  | _ => arranges (Running cmd K s) = false
  end.

Section Traces.
Context {mode : path_mode}.
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event
  (match mode with ClientOnly => non_table_step | BeforeGive => non_giving_step
   | _ => NativeUnrBufferEndpoint.stepP end)).

Definition client_command_in x :=
  match x with
  | Running c K s => local_step mode c K s /\
      forall own, NativeUnrBufferTags.tagged own (memory s) ->
        caller own (Running c K s) /\ H.strayb join own (Running c K s) = false
  | Unwound _ _ _ => True
  | Stopped _ => False
  end.

Lemma client_outside : forall c K s, local_step mode c K s ->
  arranges (Running c K s) = false /\ (calls_table c && checking mode)%bool = false.
Proof.
  intros [] K s OK; try exact (conj OK eq_refl).
  split; [reflexivity|]. cbn [calls_table]. unfold local_step,permitted in OK.
  lazymatch goal with |- (table_member ?j && _)%bool = false =>
    destruct mode; unfold reserved_call in OK; destruct (table_member j); reflexivity || contradiction end.
Qed.

Inductive client_trace_in E : config -> list event -> config -> Prop :=
| Hold x : client_trace_in E x [] x
| More x e y es z : client_command_in x ->
    (forall pick, step E run_entry run_open pick x = Some (e,y)) ->
    client_trace_in E y es z -> client_trace_in E x (e :: es) z.

(* Turns can change the order of ordinary commands. Only the result and
   the allocator requests must agree. Arrange uses the separate pick
   stream and is ruled out here by ordinary. *)
Definition nonvector v := match v with VVec (RClass _) _ => false | _ => true end.

Lemma outside_number : forall j,
  NativeUnrMarks.mark_at NativeUnrRun.kernel_marks j = None ->
  forall own args, join own j args = H.JOutside.
Proof. intros * Missing own args. unfold join. rewrite Missing. reflexivity. Qed.

(* Keep the original trace and select which effects the caller needs.
   A write through a returned reference has to reach the table's mapped
   object at that very step, even when it stores the previous value. *)
Section Effects.
Context {D : Type} (asking : nat -> nat -> list need -> list D)
  (writing : bool -> place -> value -> list D).

Definition observed (e : event) :=
  match e with
  | RequestAt a j ns => asking a j ns
  | ChangeCell b p v => writing b p v
  | _ => []
  end.

Definition following E rs x z := forall u, exists es,
  client_trace_in (turning E u) x es z /\ flat_map observed es = rs.

Lemma seen_resting : forall E x, following E [] x x.
Proof. intros E x u. exists []. exact (conj (Hold _ _) eq_refl). Qed.

Lemma seen_crossing : forall E x e y z rs, client_command_in x ->
  (forall u pick, step (turning E u) run_entry run_open pick x = Some (e,y)) ->
  following E rs y z -> following E (observed e ++ rs) x z.
Proof.
  intros * Free Step Run u. destruct (Run u) as (es & Tail & <-).
  exists (e :: es). split; [econstructor; eauto|reflexivity].
Qed.

Lemma seen_passage_join : forall E rs x y ns z,
  following E rs x y -> following E ns y z -> following E (rs ++ ns) x z.
Proof.
  intros * Left Right u.
  destruct (Left u) as (es & Start & <-), (Right u) as (fs & End & <-).
  exists (es ++ fs). split; [|apply flat_map_app].
  clear Left Right. induction Start; [exact End|econstructor; eauto].
Qed.

Lemma seen_pass_peek : forall E p v k K s rs z,
  fetch (memory s) p = Some v -> nonvector v = true ->
  following E rs (Running (k v) K s) z -> following E rs (Running (Peek p k) K s) z.
Proof.
  intros * Read Plain Tail. refine (seen_crossing _ _ (Action Access) _ _ _ _ _ Tail).
  - split; [reflexivity|intros own Mark]. split; [exact I|].
    eapply reads_value; [exact Mark|exact Read|]. intros c xs ->. discriminate.
  - intros. cbn [step NativeUnrMachine.perform]. now rewrite Read.
Qed.

Lemma seen_pass_load : forall E p v k K s rs z,
  fetch (memory s) p = Some v -> NativeCxxLogic.proper v = true -> nonvector v = true ->
  following E rs (Running (k v) K s) z -> following E rs (Running (Load p k) K s) z.
Proof.
  intros * Read Live Plain Tail. refine (seen_crossing _ _ (Action Access) _ _ _ _ _ Tail).
  - split; [reflexivity|intros own Mark]. split; [exact I|].
    eapply reads_value; [exact Mark|exact Read|]. intros c xs ->. discriminate.
  - intros. cbn [step NativeUnrMachine.perform]. rewrite Read.
    destruct v; reflexivity || discriminate Live.
Qed.

Lemma seen_pass_write : forall E b p v w M k K s rs z,
  fetch (memory s) (at_cell (root p)) = Some w -> nonvector w = true ->
  assign b (memory s) p v = Some M ->
  following E rs (Running k K (State M (next s))) z -> following E (writing b p v ++ rs) (Running (Write b p v k) K s) z.
Proof.
  intros * Read Plain Assign Tail. refine (seen_crossing _ _ (ChangeCell b p v) _ _ _ _ _ Tail).
  - split; [reflexivity|intros own Mark]. split; [exact I|].
    pose proof (reads_value _ _ _ _ Mark Read ltac:(intros c xs ->; discriminate)) as Not.
    change (own (root p) && true = false) in Not. now rewrite andb_true_r in Not.
  - intros. cbn [step NativeUnrMachine.perform]. now rewrite Assign.
Qed.

Lemma seen_pass_begin : forall E v k K s rs z,
  following E rs (Running (k (at_cell (next s))) (Automatic (next s) :: K) (born v s)) z ->
  following E rs (Running (Begin v k) K s) z.
Proof.
  intros * Tail. refine (seen_crossing _ _ (BeginCell v) _ _ _ _ _ Tail);
    [split; [reflexivity|intros; exact (conj I eq_refl)]|intros; reflexivity].
Qed.

Lemma seen_pass_leave : forall E a cl M n k K rs z,
  following E rs (Running k K (State M n)) z ->
  following E rs (Running (Leave k) (Automatic a :: K) (State ((a,cl)::M) n)) z.
Proof.
  intros * Tail. refine (seen_crossing _ _ (EndCell a) _ _ _ _ _ Tail).
  - split; [reflexivity|intros; exact (conj I eq_refl)].
  - intros. cbn [step NativeUnrMachine.perform release memory next]. now rewrite Nat.eqb_refl.
Qed.

Lemma seen_pass_order : forall E k K s rs z,
  (forall n, following E rs (Running (k n) K (tick s)) z) ->
  following E rs (Running (Choose k) K s) z.
Proof.
  intros * Tail u. destruct (Tail (u (next s)) u) as (es & Steps & Cost).
  exists (Tick :: es). split; [|exact Cost]. econstructor;
    [split; [reflexivity|intros; exact (conj I eq_refl)]|intros; reflexivity|exact Steps].
Qed.

Lemma seen_pass_control : forall E x y z rs,
  client_command_in x -> (forall u pick,
    step (turning E u) run_entry run_open pick x = Some (Action Control,y)) ->
  following E rs y z -> following E rs x z.
Proof. intros * OK Step Run. exact (seen_crossing _ _ _ _ _ _ OK Step Run). Qed.

Lemma seen_pass_invoke : forall E j args k K s rs z,
  (NativeUnrMarks.mark_at NativeUnrRun.kernel_marks j,
   reserved_call mode j) = (None,false) ->
  following E rs (Running (run_entry j args) (Caller k :: K) s) z ->
  following E rs (Running (Invoke j args k) K s) z.
Proof.
  intros * Both Tail. injection Both as Missing Outside.
  refine (seen_pass_control _ _ _ _ _ _ _ Tail).
  - split; [unfold local_step,permitted;rewrite Outside;exact I|intros own _].
    split; [apply outside_number; assumption|].
    cbn [H.strayb]. now rewrite (outside_number j Missing).
  - intros. reflexivity.
Qed.

Lemma seen_pass_part : forall E p st cl k K s rs z,
  lookup (root p) (memory s) = Some cl -> current p cl = true ->
  following E rs (Running (k (extend (generation cl) p st)) K s) z ->
  following E rs (Running (Part p st k) K s) z.
Proof.
  intros * Get Valid Tail. refine (seen_crossing _ _ (Action Access) _ _ _ _ _ Tail).
  - split; [reflexivity|intros; exact (conj I eq_refl)].
  - intros. cbn [step NativeUnrMachine.perform]. now rewrite Get,Valid.
Qed.

Lemma seen_pass_acquire : forall E ds k K s rs z,
   (match serve E (next s) 0 ds with
    | Some e => following E rs (Unwound e K (tick s)) z
    | None => following E rs (Running k K (tick s)) z
    end) ->
   following E (asking (next s) 0 ds ++ rs) (Running (Acquire ds k) K s) z.
Proof.
  intros * Run.
  destruct (serve E (next s) 0 ds) as [ex|] eqn:Serve;
    refine (seen_crossing _ _ (RequestAt (next s) 0 ds) _ _ _ _ _ Run);
    [split; [reflexivity|intros; exact (conj I eq_refl)]| |split; [reflexivity|intros; exact (conj I eq_refl)]|].
  all: intros u pick; cbn [step NativeUnrMachine.perform];
    change (serve (NativeCxxOrderBridge.turning E u) (next s) 0 ds) with (serve E (next s) 0 ds);
    now rewrite Serve.
Qed.

Lemma seen_pass_drop : forall E a cl M n e K rs z,
  following E rs (Unwound e K (State M n)) z ->
  following E rs (Unwound e (Automatic a :: K) (State ((a,cl)::M) n)) z.
Proof.
  intros * Tail. refine (seen_crossing _ _ (EndCell a) _ _ _ _ _ Tail).
  - exact I.
  - intros. cbn [step NativeUnrMachine.unwind release memory next]. now rewrite Nat.eqb_refl.
Qed.

Lemma seen_pass_inside_load : forall E p v k K s rs z,
  fetch (memory s) p = Some v -> NativeCxxLogic.proper v = true -> NativeCxxValue.path p <> [] ->
  following E rs (Running (k v) K s) z -> following E rs (Running (Load p k) K s) z.
Proof.
  intros * Read Live Inside Tail. refine (seen_crossing _ _ (Action Access) _ _ _ _ _ Tail).
  - split; [reflexivity|intros own Mark]. split; [exact I|].
    cbn [NativeUnrBufferHost.strayb]. unfold NativeUnrBufferHost.whole.
    destruct (NativeCxxValue.path p); [contradiction|apply andb_false_r].
  - intros. cbn [step NativeUnrMachine.perform]. rewrite Read.
    destruct v; reflexivity || discriminate Live.
Qed.

End Effects.

Definition passage_in E rs x z := forall u, exists es,
  client_trace_in (turning E u) x es z /\ requests es = rs.

Lemma ordinary_trace : forall E x es z, client_trace_in E x es z ->
  goes E run_entry run_open (requests es) x z.
Proof.
  intros * Run. induction Run.
  - apply goes_here.
  - eapply goes_step; eassumption.
Qed.

Lemma passage_source : forall E rs x z, passage_in E rs x z -> goes E run_entry run_open rs x z.
Proof.
  intros * Run. destruct (Run (turn E)) as (es & Steps & <-).
  replace (turning E (turn E)) with E in Steps by (destruct E; reflexivity).
  exact (ordinary_trace _ _ _ _ Steps).
Qed.

Lemma resting : forall E x, passage_in E [] x x.
Proof. exact (@seen_resting request (fun a i ns => [(a,i,ns)]) (fun _ _ _ => [])). Qed.

Lemma crossing : forall E x e y z rs, client_command_in x ->
  (forall u pick, step (turning E u) run_entry run_open pick x = Some (e,y)) ->
  passage_in E rs y z -> passage_in E (question e ++ rs) x z.
Proof. exact (@seen_crossing request (fun a i ns => [(a,i,ns)]) (fun _ _ _ => [])). Qed.

Lemma passage_join : forall E rs x y ns z,
  passage_in E rs x y -> passage_in E ns y z -> passage_in E (rs ++ ns) x z.
Proof. exact (@seen_passage_join request (fun a i ns => [(a,i,ns)]) (fun _ _ _ => [])). Qed.

Lemma passage_stack : forall E rs x z k K,
  passage_in E rs x z -> passage_in E rs (suspend k K x) (suspend k K z).
Proof.
  intros * Run u. destruct (Run u) as (es & Steps & Cost).
  exists es. split; [|exact Cost]. clear Run Cost.
  induction Steps as [|x e y es z Plain One _ IH]; [constructor|].
  econstructor; [|intros; eapply NativeUnrTableStack.suspended_step; apply One|exact IH].
  destruct x as [[] F s|ex F s|o]; exact Plain || contradiction.
Qed.


Definition concealed (own : nat -> bool) (M : list (nat * cell)) :=
  filter (fun row => own (fst row)) M.

(* A client command cannot alter the hidden store. Until the stack
   returns to the height of the caller it may remove a prefix. *)
Definition keeps_hidden own h h' :=
  autos h' = autos h /\ blocks h' = blocks h /\ operation h' = operation h /\ asked h' = asked h /\
  exists front, concealed own (memory (client h)) = front ++ concealed own (memory (client h')).

Lemma kept_here : forall own h, keeps_hidden own h h.
Proof. intros. repeat split. exists []. reflexivity. Qed.

Lemma kept_next : forall own h u v,
  keeps_hidden own h u -> keeps_hidden own u v -> keeps_hidden own h v.
Proof.
  intros * (A & B0 & P & Q & l & Before) (A' & B' & P' & Q' & m & After).
  unfold keeps_hidden. rewrite A',B',P',Q',Before,After.
  repeat split; try assumption. exists (l ++ m). apply app_assoc.
Qed.

Lemma concealed_write : forall own a cl M, own a = false ->
  concealed own (update a cl M) = concealed own M.
Proof.
  intros own a cl M Free. induction M as [|[b c] M IH]; [reflexivity|].
  cbn [update]. destruct (Nat.eqb_spec a b) as [->|Other].
  - unfold concealed. cbn [filter fst]. now rewrite Free.
  - unfold concealed in *. cbn [filter fst]. now rewrite IH.
Qed.

Lemma retired_keeps : forall own a h h', B.retired a h = Some h' -> keeps_hidden own h h'.
Proof.
  intros own a [[M n] A B0 op q] h' R.
  unfold B.retired, release in R. cbn [client memory next] in R.
  destruct M as [|[b cl] M]; [discriminate|].
  destruct (Nat.eqb a b); [|discriminate]. injection R as <-.
  repeat split. unfold concealed. cbn [client memory filter fst].
  destruct (own b); [exists [(b,cl)]|exists []]; reflexivity.
Qed.

Lemma plain_keeps : forall own h b p v h', own (root p) = false ->
  B.assigned own b h p v = Some h' -> keeps_hidden own h h'.
Proof.
  intros * Free Assign. rewrite B.assigned_plain in Assign by exact Free.
  cbn [spot_assign] in Assign. unfold assign in Assign.
  destruct (lookup _ _) as [old|]; [|discriminate].
  destruct (current p old); [|discriminate].
  destruct (path_set _ _ _) as [w|]; [|discriminate].
  injection Assign as <-. repeat split. exists []. cbn [client memory].
  now rewrite concealed_write.
Qed.

Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).
Local Abbreviation text := NativeUnrBufferSource.kernel_buffer.
Local Abbreviation member_of := NativeUnrBufferJoin.member.

Definition replay (own : nat -> bool) (h : hstore) x :=
  match x with
  | Running c K _ => H.PRunning c K own h
  | Unwound e K _ => H.PUnwound e K own h
  | Stopped o => H.PStopped o
  end.

Definition live_client x := match x with Stopped _ => False | _ => True end.

Lemma keeps_checked_step : forall E pick own h x e y own' h',
  tidy E own h -> caller own x -> H.strayb join own x = false -> live_client y ->
  H.pstep E enter open (text E) join (member_of E) pick (replay own h x) =
    Some (e,replay own' h' y) ->
  own' = own /\ keeps_hidden own h h'.
Proof.
  intros * T Out Free Live Step.
  destruct x as [c K s|err K s|o]; [| |discriminate Step].
  - destruct y as [| |]; [| |contradiction].
    all: destruct c; cbn [replay H.pstep H.pperform] in Step; cbn [caller] in Out; cbn [H.strayb] in Free.
    all: try rewrite Out in Step.
    all: repeat match type of Step with context [match ?r with _ => _ end] => destruct r eqn:? end.
    all: unfold H.pwrong in Step; try contradiction; try discriminate Step.
    all: injection Step; intros; subst; split; [reflexivity|].
    all: try apply kept_here.
    all: try (repeat split; exists []; reflexivity).
    all: try solve [eapply plain_keeps; [exact Free|eassumption]].
    all: try solve [eapply retired_keeps; eassumption].
    all: repeat split; exists []; unfold concealed; cbn [B.declared client born memory filter fst];
      let C := fresh in destruct (H.tidy_declared _ _ VUnit _ T) as [C _]; rewrite C; reflexivity.
  - destruct y as [| |]; [| |contradiction].
    all: cbn [replay H.pstep] in Step; unfold H.punwind in Step.
    all: repeat match type of Step with context [match ?r with _ => _ end] => destruct r eqn:? end.
    all: unfold H.pwrong in Step; try contradiction; try discriminate Step.
    all: injection Step; intros; subst; split; [reflexivity|].
    all: first [apply kept_here | eapply retired_keeps; eassumption].
Qed.

Lemma keeps_step : forall E pick own h x e y own' h',
  tidy E own h -> client_command_in x -> tags own x -> live_client y ->
  H.pstep E enter open (text E) join (member_of E) pick (replay own h x) =
    Some (e,replay own' h' y) ->
  own' = own /\ keeps_hidden own h h'.
Proof.
  intros * T Plain Mark Live Step. refine (keeps_checked_step _ _ _ _ _ _ _ _ _ T _ _ Live Step).
  all: destruct x as [c K s|err K s|o]; [|first [exact I|reflexivity]|contradiction].
  all: first [exact (proj1 (proj2 Plain own Mark))|exact (proj2 (proj2 Plain own Mark))].
Qed.

Lemma projected_cells : forall own B0 C D,
  map (seen_cell NativeUnrBufferSource.kernel_anatomy own B0) C =
    map (seen_cell NativeUnrBufferSource.kernel_anatomy own B0) D ->
  (exists front, concealed own C = front ++ concealed own D) -> C = D.
Proof.
  intros own B0 C D View [front Hidden].
  assert (Len : List.length (concealed own C) = List.length (concealed own D)).
  { clear Hidden. revert D View. induction C as [|[a [ga va]] C IH];
      intros [|[b [gb vb]] D] View; try discriminate; [reflexivity|].
    injection View as -> _ _ Rest. specialize (IH _ Rest).
    unfold concealed in *. cbn [filter fst]. destruct (own b); [cbn [List.length]; now rewrite IH|exact IH]. }
  rewrite Hidden, length_app in Len. destruct front; [|cbn [List.length] in Len; lia].
  cbn [app] in Hidden. clear Len. revert D View Hidden.
  induction C as [|[a [ga va]] C IH]; intros [|[b [gb vb]] D] View Hidden;
    try discriminate; [reflexivity|].
  injection View as -> -> Val Rest. unfold concealed in Hidden. cbn [filter fst] in Hidden.
  cbn [fst snd contents] in Val. destruct (own b) eqn:Own.
  - injection Hidden as -> Tail. now rewrite (IH _ Rest Tail).
  - rewrite Val. now rewrite (IH _ Rest Hidden).
Qed.

Lemma same_client : forall own h h' target,
  keeps_hidden own h h' -> keeps_hidden own h target ->
  concealed own (memory (client target)) = concealed own (memory (client h)) ->
  client_view own h' = client_view own target -> h' = target.
Proof.
  intros own h [[C c] A B0 op q] [[D d] A' B' op' q']
    (Autos & Cells & Op & Q & prefix & Tail) (Autos' & Cells' & Op' & Q' & _) Same View.
  cbn [autos client blocks operation asked memory] in *. unfold client_view in View.
  cbn [client blocks memory next] in View.
  subst A B0 op q A' B' op' q'. injection View as Eq ->.
  assert (C = D).
  { symmetry. eapply projected_cells; [symmetry; exact Eq|].
    exists prefix. now rewrite Same. }
  now subst C.
Qed.

Local Abbreviation seen E := (H.sees E enter (text E) join (member_of E)).
Local Abbreviation staged E sigma own h x :=
  ((E,(sigma,replay own h x)) : NativeUnrBufferEndpoint.point).

Lemma trace_alive : forall E x es z,
  client_trace_in E x es z -> live_client z -> live_client x.
Proof. intros * Run Alive. destruct Run; [exact Alive|]. destruct x; exact I || contradiction. Qed.

Lemma observed_command : forall own h x,
  client_command_in x -> tags own x ->
  H.outside join (replay own h x) = true /\
  H.strayb join (H.held (replay own h x)) x = false /\
  H.held (replay own h x) = own /\ H.parranges (replay own h x) = false.
Proof.
  intros own h [c K s|ex K s|o] Plain Mark; [|repeat split|contradiction].
  destruct Plain as [Free Safe]. apply client_outside in Free as [Free _].
  destruct (Safe own Mark) as [Out Clean].
  split; [exact (outside_host _ _ _ _ h Out)|].
  split; [exact Clean|]. split; [reflexivity|]. destruct c; exact Free.
Qed.

Lemma replayed : forall E x es z, client_trace_in E x es z -> live_client z ->
  forall sigma own h, seen E (replay own h x) x -> tags own x ->
  exists h', host_walk (staged E sigma own h x) es (staged E sigma own h' z) /\
    keeps_hidden own h h' /\ seen E (replay own h' z) z /\ tags own z.
Proof.
  intros * Run. induction Run as [x|x e y fs z Plain Source Run IH].
  - intros Alive sigma own h Seen Tags. exists h.
    split; [constructor|exact (conj (kept_here _ _) (conj Seen Tags))].
  - intros Alive sigma own h Seen Tags.
    pose proof (trace_alive _ _ _ _ Run Alive) as Live.
    destruct (observed_command own h x Plain Tags) as (Out & Free & Held & Fixed).
    assert (Tidy : tidy E own h).
    { destruct x; cbn [replay] in Seen; try contradiction; inversion Seen; assumption. }
    destruct (H.pstep E enter open (text E) join (member_of E) (sigma 0) (replay own h x))
      as [[a p]|] eqn:Step.
    2: { destruct (H.pstep_stops _ _ _ _ _ _ _ _ Step) as [o Bad].
         destruct x; discriminate Bad || contradiction. }
    destruct (H.client_follows E enter open (text E) join (member_of E)
      _ _ _ _ _ Seen Out Free Step) as (v & Do & Next).
    rewrite NativeUnrCalls.same_entered, NativeUnrCalls.same_opened, Source in Do.
    injection Do as <- <-.
    assert (Marker : tags own y).
    { rewrite <- Held. eapply NativeUnrBufferTags.tags_client;
        [exact Seen|exact Out|exact Free|now rewrite Held|].
      rewrite NativeUnrCalls.same_entered, NativeUnrCalls.same_opened. exact (Source (sigma 0)). }
    pose proof (proj2 (NativeUnrBufferSteps.client_cells _ _ _ _ _ _ _ _ _ _ Out Step)) as Outside.
    assert (Shape : exists own' h', p = replay own' h' y).
    { inversion Next; subst; [| |contradiction|contradiction]; do 2 eexists; reflexivity. }
    destruct Shape as (own' & h' & ->).
    destruct (keeps_step _ _ _ _ _ _ _ _ _ Tidy Plain Tags Live Step) as [-> Keeps].
    destruct (IH Alive sigma own h' Next Marker) as (last & Walk & Hidden & Final).
    exists last. split.
    + econstructor; [|exact Walk].
      assert (OutsideTable : (at_table (staged E sigma own h x) && checking mode)%bool = false).
      { destruct x;[exact (proj2 (client_outside _ _ _ (proj1 Plain)))|reflexivity|contradiction]. }
      destruct mode eqn:Mode; cbn [checking] in OutsideTable |- *.
      4: { assert (Skip : giving (staged E sigma own h x) = None).
           { destruct x as [c K s| |];try reflexivity.
             destruct Plain as [Local _]. destruct c;try reflexivity.
             unfold local_step,permitted,reserved_call in Local. rewrite Mode in Local.
             match type of Local with
             | context [gives_table ?j] =>
                 destruct (table_member j) eqn:NoTable;[exfalso;exact Local|];
                 destruct (gives_table j) eqn:Give;[exfalso;exact Local|]
             end.
             unfold giving. cbn [snd replay]. rewrite Give.
             match goal with args : list rv |- _ => destruct args as [|[| |] [|a rest]];reflexivity end. }
           unfold non_giving_step. rewrite Skip.
           rewrite Bool.andb_true_r in OutsideTable. unfold non_table_step. rewrite OutsideTable.
           unfold NativeUnrBufferEndpoint.stepP, NativeUnrBufferEndpoint.advance, H.ppace;
             cbn [fst snd]; rewrite Step, Fixed; reflexivity. }
      1: rewrite Bool.andb_true_r in OutsideTable; unfold non_table_step; rewrite OutsideTable.
      all: unfold NativeUnrBufferEndpoint.stepP, NativeUnrBufferEndpoint.advance, H.ppace;
        cbn [fst snd]; rewrite Step, Fixed; reflexivity.
    + exact (conj (kept_next _ _ _ _ Keeps Hidden) Final).
Qed.

Lemma pass_peek : forall E p v k K s rs z,
  fetch (memory s) p = Some v -> nonvector v = true ->
  passage_in E rs (Running (k v) K s) z -> passage_in E rs (Running (Peek p k) K s) z.
Proof. exact (@seen_pass_peek request (fun a i ns => [(a,i,ns)]) (fun _ _ _ => [])). Qed.

Lemma pass_load : forall E p v k K s rs z,
  fetch (memory s) p = Some v -> NativeCxxLogic.proper v = true -> nonvector v = true ->
  passage_in E rs (Running (k v) K s) z -> passage_in E rs (Running (Load p k) K s) z.
Proof. exact (@seen_pass_load request (fun a i ns => [(a,i,ns)]) (fun _ _ _ => [])). Qed.

Lemma pass_write : forall E b p v w M k K s rs z,
  fetch (memory s) (at_cell (root p)) = Some w -> nonvector w = true ->
  assign b (memory s) p v = Some M ->
  passage_in E rs (Running k K (State M (next s))) z -> passage_in E rs (Running (Write b p v k) K s) z.
Proof. exact (@seen_pass_write request (fun a i ns => [(a,i,ns)]) (fun _ _ _ => [])). Qed.

Lemma pass_begin : forall E v k K s rs z,
  passage_in E rs (Running (k (at_cell (next s))) (Automatic (next s) :: K) (born v s)) z ->
  passage_in E rs (Running (Begin v k) K s) z.
Proof. exact (@seen_pass_begin request (fun a i ns => [(a,i,ns)]) (fun _ _ _ => [])). Qed.

Lemma pass_leave : forall E a cl M n k K rs z,
  passage_in E rs (Running k K (State M n)) z ->
  passage_in E rs (Running (Leave k) (Automatic a :: K) (State ((a,cl)::M) n)) z.
Proof. exact (@seen_pass_leave request (fun a i ns => [(a,i,ns)]) (fun _ _ _ => [])). Qed.

Lemma pass_order : forall E k K s rs z,
  (forall n, passage_in E rs (Running (k n) K (tick s)) z) ->
  passage_in E rs (Running (Choose k) K s) z.
Proof. exact (@seen_pass_order request (fun a i ns => [(a,i,ns)]) (fun _ _ _ => [])). Qed.

Lemma pass_control : forall E x y z rs,
  client_command_in x -> (forall u pick,
    step (turning E u) run_entry run_open pick x = Some (Action Control,y)) ->
  passage_in E rs y z -> passage_in E rs x z.
Proof. exact (@seen_pass_control request (fun a i ns => [(a,i,ns)]) (fun _ _ _ => [])). Qed.

Lemma pass_invoke : forall E j args k K s rs z,
  (NativeUnrMarks.mark_at NativeUnrRun.kernel_marks j,
   reserved_call mode j) = (None,false) ->
  passage_in E rs (Running (run_entry j args) (Caller k :: K) s) z ->
  passage_in E rs (Running (Invoke j args k) K s) z.
Proof. exact (@seen_pass_invoke request (fun a i ns => [(a,i,ns)]) (fun _ _ _ => [])). Qed.

Lemma pass_member : forall E j args k K s rs z,
  NativeUnrMarks.mark_at NativeUnrRun.kernel_marks j = None -> permitted mode j args s ->
  passage_in E rs (Running (run_entry j args) (Caller k :: K) s) z ->
  passage_in E rs (Running (Invoke j args k) K s) z.
Proof.
  intros * Missing Allowed Tail. refine (pass_control _ _ _ _ _ _ _ Tail).
  - split; [exact Allowed|intros own _]. split; [now apply outside_number|].
    cbn [H.strayb]. now rewrite (outside_number j Missing).
  - intros. reflexivity.
Qed.

Lemma passage_call : forall E j args k K s rs t r,
  (NativeUnrMarks.mark_at NativeUnrRun.kernel_marks j,
   reserved_call mode j) = (None,false) ->
  passage_in E rs (Running (run_entry j args) [] s) (Stopped (returned t r)) ->
  passage_in E rs (Running (Invoke j args k) K s) (ends k K t r).
Proof.
  intros * Outside Run.
  pose proof (passage_stack E _ _ _ k K Run) as Called.
  rewrite NativeUnrTableStack.suspended_end in Called.
  exact (pass_invoke _ _ _ _ _ _ _ _ Outside Called).
Qed.

Lemma trace_course : forall i base x es z,
  client_trace_in (turning (actual i) base) x es z -> forall sigma,
  source i (table_reply i base) (sigma,x) es (sigma,z).
Proof.
  intros * Run. induction Run as [x|x e y fs z Plain Step Run IH]; intro sigma; [constructor|].
  econstructor; [|exact (IH sigma)].
  unfold stepping. rewrite pace_on. cbn [fst snd].
  rewrite NativeUnrCalls.same_entered, NativeUnrCalls.same_opened, reply_table, Step.
  assert (Pick : arranges x = false).
  { destruct x; [exact (proj1 (client_outside _ _ _ (proj1 Plain)))|reflexivity|contradiction]. }
  unfold rest_of. now rewrite Pick.
Qed.

Lemma trace_grants : forall i base x es z,
  client_trace_in (turning (actual i) base) x es z -> live_client z ->
  forall own G sigma, NativeUnrBufferJoin.led i G (sigma,x) ->
  NativeUnrBufferEndpoint.accounts own G -> tags own x ->
  (forall a, own a = true -> a < clock_of x) ->
  exists J, NativeUnrBufferJoin.led i J (sigma,z) /\ NativeUnrBufferEndpoint.accounts own J.
Proof.
  intros * Run. induction Run as [x|x e y fs z Plain Step Run IH].
  - intros Alive own G sigma Lead Accounts _ _. exists G. now split.
  - intros Alive own G sigma Lead Accounts Mark Below.
    assert (One : client_trace_in (turning (actual i) base) x [e] y) by (econstructor; [exact Plain|exact Step|constructor]).
    pose proof (trace_course _ _ _ _ _ One sigma) as Move.
    assert (Safe : ~ lost (sigma,y)).
    { pose proof (trace_alive _ _ _ _ Run Alive) as Clean. destruct y; [| |contradiction].
      all: intros [Bad|Bad]; discriminate. }
    pose proof (proj1 (proj2 (course_interval _ _ _ _ _ Move Safe))) as Le.
    assert (Doing : caller own x /\ H.strayb join own x = false).
    { destruct x; [exact (proj2 Plain own Mark)|exact (conj I eq_refl)|contradiction]. }
    assert (Next : NativeUnrBufferJoin.led i (NativeUnrBufferJoin.ghosted G x) (sigma,y)).
    { inversion Move as [|? ? ? ? ? Head Tail]; subst. inversion Tail; subst.
      exact (NativeUnrBufferJoin.LedNext _ _ _ _ _ _ Lead Head). }
    eapply IH; [exact Alive|exact Next| | |].
    + exact (NativeUnrBufferSteps.accounts_step _ _ _ Accounts (proj1 Doing)).
    + exact (NativeUnrBufferTags.tags_step _ _ _ _ _ _ _ _ Mark Below (proj2 Doing) (Step 0)).
    + intros a Own. exact (Nat.lt_le_trans _ _ _ (Below a Own) Le).
Qed.

Definition table_path_in E j args s rs u r := forall k K,
  passage_in E rs (Running (Invoke j args k) K s) (ends k K u r).

Lemma pass_anchor: forall E p cl k K s rs z,
  lookup (root p) (memory s) = Some cl -> current p cl = true ->
  passage_in E rs (Running (k (stamped (generation cl) p)) K s) z ->
  passage_in E rs (Running (Anchor p k) K s) z.
Proof.
  intros * Get Valid Tail. refine (crossing _ _ (Action Access) _ _ _ _ _ Tail).
  - split; [reflexivity|intros; exact (conj I eq_refl)].
  - intros. cbn [step NativeUnrMachine.perform]. rewrite Get,Valid.
    unfold current in Valid. destruct (version p) as [g|]; [|reflexivity].
    now apply Nat.eqb_eq in Valid; subst g.
Qed.

Lemma pass_part : forall E p st cl k K s rs z,
  lookup (root p) (memory s) = Some cl -> current p cl = true ->
  passage_in E rs (Running (k (extend (generation cl) p st)) K s) z ->
  passage_in E rs (Running (Part p st k) K s) z.
Proof. exact (@seen_pass_part request (fun a j ns => [(a,j,ns)]) (fun _ _ _ => [])). Qed.

Lemma pass_acquire : forall E ds k K s rs z,
   (match serve E (next s) 0 ds with
    | Some e => passage_in E rs (Unwound e K (tick s)) z
    | None => passage_in E rs (Running k K (tick s)) z
    end) ->
   passage_in E ((next s,0,ds)::rs) (Running (Acquire ds k) K s) z.
Proof. exact (@seen_pass_acquire request (fun a j ns => [(a,j,ns)]) (fun _ _ _ => [])). Qed.

Lemma pass_inside_load : forall E p v k K s rs z,
  fetch (memory s) p = Some v -> NativeCxxLogic.proper v = true -> NativeCxxValue.path p <> [] ->
  passage_in E rs (Running (k v) K s) z -> passage_in E rs (Running (Load p k) K s) z.
Proof. exact (@seen_pass_inside_load request (fun a j ns => [(a,j,ns)]) (fun _ _ _ => [])). Qed.

Lemma pass_drop : forall E a cl M n e K rs z,
  passage_in E rs (Unwound e K (State M n)) z ->
  passage_in E rs (Unwound e (Automatic a :: K) (State ((a,cl)::M) n)) z.
Proof. exact (@seen_pass_drop request (fun a j ns => [(a,j,ns)]) (fun _ _ _ => [])). Qed.

Definition completed_path_in E x := exists rs u r,
  passage_in E rs x (Stopped (NativeUnrTableStack.returned u r)).

Lemma complete_after : forall E x y rs, passage_in E rs x y -> completed_path_in E y -> completed_path_in E x.
Proof.
  intros * Run (qs & u & r & Tail). exists (rs ++ qs),u,r. eapply passage_join; eassumption.
Qed.

(* Compare complete bodies at Stopped. This is stronger than comparing
   two projected return points, which may have equal continuations. *)
Lemma reported_body : forall E u j args s P t r (Q : list request -> ending rv -> Prop),
  (NativeUnrMarks.mark_at NativeUnrRun.kernel_marks j,
   reserved_call mode j) = (None,false) ->
  (exists qs v a, passage_in E qs (Running (run_entry j args) [] s)
    (Stopped (returned v a)) /\ Q qs a) ->
  reports (turning E u) (Invoke j args) s P t r ->
  exists rs, P rs /\ Q rs r /\ table_path_in E j args s rs t r.
Proof.
  intros * Plain (rs & v & a & Text & Proofs) Report.
  destruct (Text u) as (es & Walk & Cost).
  destruct (leads_run _ _ _ _ _ _ (ordinary_trace _ _ _ _ Walk)) as (fs & Run & Charged).
  pose proof (NativeUnrTableStack.invoke_body _ _ _ _ _ _ _ _ _ (Report Return [])) as Body.
  destruct (leads_ends _ _ _ _ _ _ Body _ _ Run) as [Eq Paid].
  assert (Same : v = t /\ a = r) by (destruct a,r; cbn [returned] in Eq; split; congruence).
  destruct Same as [-> ->]. exists rs. split.
  - change (P (requests fs)) in Paid. rewrite Charged, Cost in Paid. exact Paid.
  - split; [exact Proofs|]. intros k K. apply passage_call; [exact Plain|exact Text].
Qed.

Lemma reported_path : forall E u j args s P t r,
  (NativeUnrMarks.mark_at NativeUnrRun.kernel_marks j,
   reserved_call mode j) = (None,false) ->
  completed_path_in E (Running (run_entry j args) [] s) ->
  reports (turning E u) (Invoke j args) s P t r ->
  exists rs, P rs /\ table_path_in E j args s rs t r.
Proof.
  intros * Plain (rs & v & a & Text) Report.
  destruct (reported_body E u j args s P t r (fun _ _ => True) Plain
    ltac:(exists rs,v,a; split; [exact Text|exact I]) Report) as (ns & Cost & _ & Run).
  exists ns. now split.
Qed.

(* The two event lists allow different operand orders. They preserve
   the same outstanding pick stream, request clocks and return value. *)
Definition client_return_in i sigma own entry j args k K es tau after r :=
  tau = sigma /\ keeps_hidden own entry after /\
  concealed own (memory (client after)) = concealed own (memory (client entry)) /\
  table_path_in (actual i) j args (client_view own entry) (requests es) (client_view own after) r /\
  exists physical,
    host_walk (at_host i sigma own entry (Invoke j args k) K) physical
      (response_point (actual i) tau own after k K r 0) /\
    requests physical = requests es.

Lemma walked_path : forall i base sigma own entry j args k K M n rs t r saved,
  let c := Invoke j args k in let start := (sigma,Running c K (State M n)) in
  client_at i (at_host i sigma own entry c K) start ->
  table_path_in (actual i) j args (State M n) rs t r ->
  keeps_hidden own entry saved ->
  concealed own (memory (client saved)) = concealed own (memory (client entry)) ->
  client_view own saved = t ->
  exists es, let target := (sigma,ends k K t r) in
    requests es = rs /\ through_call i start (table_reply i base) es target /\
    client_at i (response_point (actual i) sigma own saved k K r 0) target /\
    client_return_in i sigma own entry j args k K es sigma saved r.
Proof.
  intros * Client Path Keep Same View.
  pose proof Client as ((_ & Seen) & (G & Lead & Accounts & Tags) & _).
  destruct (entering _ _ _ _ _ _ _ _ _ _ Client) as (T & Initial & _).
  assert (Before : forall a, own a = true -> a < n).
  { change (forall a, own a = true -> a < next (State M n)). rewrite <- Initial. exact (proj2 T). }
  assert (Alive : live_client (ends k K t r)) by (destruct r; exact I).
  destruct (Path k K base) as (es & Source & Cost).
  destruct (trace_grants i base _ _ _ Source Alive own G sigma Lead Accounts Tags Before) as [J End].
  destruct (Path k K (turn (actual i))) as (physical & Walk & Paid).
  replace (turning (actual i) (turn (actual i))) with (actual i) in Walk by
    (generalize (actual i); intros []; reflexivity).
  destruct (replayed _ _ _ _ Walk Alive sigma own entry Seen Tags)
    as (h' & Moves & Hidden & Final & Marked).
  assert (Actual : client_view own h' = t).
  { destruct r; cbn [ends replay] in Final; inversion Final; reflexivity. }
  assert (h' = saved) by (eapply same_client; [exact Hidden|exact Keep|exact Same|now rewrite Actual]).
  subst h'. exists es. split; [exact Cost|]. split.
  - apply keep_course; [exact (trace_course _ _ _ _ _ Source sigma)|].
    intros [Bad|Bad]; destruct r; discriminate.
  - split.
    + destruct r; refine (conj (conj eq_refl Final) (conj _ I));
        exists J; exact (conj (proj1 End) (conj (proj2 End) Marked)).
    + split; [reflexivity|]. split; [exact Keep|]. split; [exact Same|].
      split; [now rewrite Initial,Cost,View|].
      exists physical. split; [destruct r; exact Moves|now rewrite Paid,Cost].
Qed.
End Traces.

Lemma before_give_client : forall E x es z, @client_trace_in BeforeGive E x es z ->
  @client_trace_in ClientOnly E x es z.
Proof.
  intros * Trace. induction Trace as [|x e y es z Guard Step Rest IH];[constructor|].
  econstructor;[|exact Step|exact IH]. destruct x as [cmd K s| |];try exact Guard.
  destruct Guard as [Local Clean]. split;[|exact Clean].
  destruct cmd;try exact Local. unfold local_step,permitted,reserved_call in Local |- *.
  match type of Local with context [table_member ?j] =>
    destruct (table_member j);[exfalso;exact Local|destruct (gives_table j);exact I] end.
Qed.


Abbreviation client_command := (@client_command_in ClientOnly).
Abbreviation client_trace := (@client_trace_in ClientOnly).
Abbreviation passage := (@passage_in ClientOnly).
Abbreviation table_path := (@table_path_in ClientOnly).
Abbreviation completed_path := (@completed_path_in ClientOnly).
Abbreviation client_return := (@client_return_in Coefficients).
