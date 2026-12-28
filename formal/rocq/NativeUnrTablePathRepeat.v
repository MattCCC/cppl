(* The quotient path repeats only after two successful fuel debits. *)
From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Sorted.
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
From CppL Require Linear Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferAgreement NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource NativeUnrTableDispatch
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeKernelSubtractDiagnostic.
From CppL Require Import NativeUnrTablePathStep NativeUnrTablePathRecurse NativeUnrTablePathFind
  NativeUnrTablePathMove NativeUnrTablePathEmplace NativeUnrTablePathWrite.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP).

(* Keep the four local bindings above frame and restore the
   actual order of the parameter names for the remaining statements.
   The command equality below checks this on the captured body. *)
Definition resume_selection a p q n f tail ix (env : links) :=
  run_statement variable_kind None (firstn 4 env ++ skipn 2 (captured_links a p q n f ix))
    tail (fun _ => done CNext).

Lemma recursive_tail : forall a p q n f tail ix place,
  kernel_function 443 = Some (variable_method (SSeq find_stmt (index_code tail))) ->
  exists cv result yes no rest,
    after_move a p q n f tail ix place =
    after_variables a (at_cell ix) (at_cell f) (at_cell (S n)) (RClass 9%positive)
      (NativeCxxValue.member p F_type) (at_cell q) variable_kind None (SSeq (division_selection cv result yes no) SSkip)
      (resume_selection a p q n f rest ix) (post_index n) place.
Proof.
  intros * Site.
  assert (At : exists cv result yes no rest,
    kernel_function 443 = Some (variable_method
      (SSeq find_stmt (index_code (SSeq (division_selection cv result yes no) rest)))) /\
    after_move a p q n f (SSeq (division_selection cv result yes no) rest) ix place =
    after_variables a (at_cell ix) (at_cell f) (at_cell (S n)) (RClass 9%positive)
      (NativeCxxValue.member p F_type) (at_cell q) variable_kind None (SSeq (division_selection cv result yes no) SSkip)
      (resume_selection a p q n f rest ix) (post_index n) place).
  { let decl := eval vm_compute in (kernel_function 443) in
    change (kernel_function 443) with decl.
    do 5 eexists. split; [reflexivity|].
    unfold after_move,after_variables,resume_selection,run_statement.
    remember NativeUnrRun.kernel_marks as marks. reflexivity. }
  destruct At as (c & r & y & b & rest & At & Code).
  rewrite At in Site. injection Site as <-.
  do 5 eexists. exact Code.
Qed.

(* The physical return of variables_.emplace owns the exact copy and
   frame consumed by after_variable_insert. Recover the divisions map
   in that same heap from the live client projection. *)
Lemma nested_level : forall i origin a pending D m slot gen vt cq gq t w s x y r,
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
  (Z.of_nat r < 4294967296)%Z ->
  at_second_bound i origin a pending D m slot gen vt cq gq t w s x y r ->
  client_exit i origin \/ division_hit i origin a pending D m slot gen vt cq gq t \/
  exists t' pos,
    rows t' = insert_at pos (division_row (quotient_key w s x y)) (rows t) /\
    exists first, arranged a first /\
      at_lookup i origin a pending D m slot gen vt cq gq t' w s x y r first.
Proof.
  intros * OK X Y Small
    (plan & history & sigma & own & h & K & M & c & p & q & n & f & conversion & result & yes & no & rest &
     ix & b & count & dt & g & A & B & method & j & fields & Carried & _ & Term & Index & Fit & Ty & Apart &
     _ & Factors & Q & _ & Fuel & (stamp & surround & cs & Old) & Site).
  set (tail := SSeq (division_selection conversion result yes no) rest).
  set (F := Automatic b :: Automatic ix :: K).
  set (ty := NativeCxxValue.member p F_type).
  destruct (recursive_tail a p q n f tail ix (at_cell b) Site)
    as (cv & out & left & right & last & Code).
  fold tail in Carried. rewrite Code in Carried.
  destruct Carried as (Run & At & Link & Count & Live).
  set (cont := resume_selection a p q n f last ix).
  set (cmd := after_variables a (at_cell ix) (at_cell f) (at_cell (S n)) (RClass 9%positive)
    ty (at_cell q) variable_kind None (SSeq (division_selection cv out left right) SSkip)
    cont (post_index n) (at_cell b)).
  pose proof (projected_view i sigma (fun _ => cmd) F own h M c (Normal (RVal VUnit)) At) as View.
  assert (Tidy : NativeUnrBufferHost.tidy (actual i) own h)
    by (destruct At as ([_ Read] & _); inversion Read; assumption).
  pose proof (linked_view _ _ _ _ _ _ _ _ _ Link Tidy View) as Map.
  pose proof (after_variable_insert i origin history plan sigma own h M c count a b surround stamp cs F
    (at_cell ix) (at_cell f) (at_cell (S n)) (RClass 9%positive) ty (at_cell q) variable_kind None
    cv out left right SSkip cont (post_index n) Syntax.OQuot w s x y r (quotient_value w s x y)
    cq A B method j gq t dt pending h g (proj1 Run) At
    (conj Count (conj Term (map_fetch _ _ _ _ _ Map))) Link Old Ty Apart Index Fit Factors Q Fuel Small
    OK X Y (or_introl eq_refl)) as Response.
  eapply level_recurse; [exact Fuel|exact Small|].
  eapply insertion_level; [exact Live|exact (running_below _ _ _ _ _ _ _ _ At _ _ Old)|exact Old|exact Response].
Qed.

(* The physical arena only grows at a fresh emplace. Keep the
   original node addresses as well as both maps' source rows. *)
Definition extends_tables m vt t m' vt' t' :=
  m <= m' /\ incl (cells vt) (cells vt') /\
  incl (rows vt) (rows vt') /\ incl (rows t) (rows t').

Lemma keep_insert : forall A j (v : A) xs,
  incl xs (insert_at j v xs).
Proof.
  intros * x InList. apply NativeCxxMaps.in_insert_at. now right.
Qed.

Lemma extend_variable : forall m vt t m' vt' row,
  ((m' = m /\ vt' = vt) \/
   exists j, m' = S m /\ cells vt' = insert_at j m (cells vt) /\
     rows vt' = insert_at j row (rows vt)) ->
  extends_tables m vt t m' vt' t.
Proof.
  intros * [[-> ->]|(j & -> & Nodes & Rows)].
  - repeat split; [apply Nat.le_refl|apply incl_refl..].
  - unfold extends_tables. rewrite Nodes,Rows. split; [lia|].
    split; [apply keep_insert|]. split; [apply keep_insert|apply incl_refl].
Qed.

Lemma extend_again : forall m vt t m' vt' t' m'' vt'' t'',
  extends_tables m vt t m' vt' t' ->
  extends_tables m' vt' t' m'' vt'' t'' ->
  extends_tables m vt t m'' vt'' t''.
Proof.
  intros * (Low & Nodes & Vars & Divs) (Low' & Nodes' & Vars' & Divs').
  exact (conj (Nat.le_trans _ _ _ Low Low') (conj (incl_tran Nodes Nodes')
    (conj (incl_tran Vars Vars') (incl_tran Divs Divs')))).
Qed.

(* fail(std::string) takes the text by value and moves it into the
   diagnostic. Only the original text request can raise here. *)
Local Ltac start_command :=
  lazymatch goal with |- passage _ _ (Running ?cmd _ _) _ =>
    let c := eval hnf in cmd in change cmd with c end.
Local Ltac advance :=
  refine (pass_control _ _ _ _ _ _ _ _);
    [split; [reflexivity|intros; exact (conj I eq_refl)]|intros; reflexivity|].

Definition malformed_reply msg := RVal (VUnexpected (NativeKernelSubtractDiagnostic.malformed msg)).

Lemma report_reply : forall E msg M n K fail,
  passage E [] (Running (Invoke 426 [RVal (VStr msg)] fail) K (State M n))
    (Running (fail (malformed_reply msg)) K (State M (S n))).
Proof.
  intros *. apply pass_invoke; [reflexivity|].
  let decl := eval vm_compute in (kernel_function 426) in
  let code := match decl with Some ?f => f end in
  assert (Decl : kernel_function 426 = Some code) by (vm_compute; reflexivity);
  pose proof (NativeUnrRunWithin.entered_function _ _ 0%N [RVal (VStr msg)] Decl) as Entry;
  cbn [NativeUnrMarks.variant] in Entry; rewrite Entry; clear Entry Decl.
  start_command. apply pass_begin. start_command.
  eapply pass_load;
    [cbn [born memory next]; exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
  start_command. eapply pass_write;
    [cbn [born memory next root at_cell]; exact (NativeCxxLogic.fetch_here _ _ _ [] _)
    |reflexivity|cbn [born memory next]; eapply NativeCxxLogic.assign_here; reflexivity|].
  start_command. cbn [born memory next]. apply pass_leave. advance. apply resting.
Qed.

Definition diagnostic msg fail :=
  Acquire [Text (String.length msg)] (Invoke 426 [RVal (VStr msg)] fail).

Definition diagnostic_result E n msg : ending rv :=
  match serve E n 0 [Text (String.length msg)] with
  | Some err => Thrown err
  | None => Normal (malformed_reply msg)
  end.

Definition diagnostic_cost (n : nat) msg := [(n,0,[Text (String.length msg)])].
Definition diagnostic_clock E n msg :=
  match serve E n 0 [Text (String.length msg)] with Some _ => S n | None => S (S n) end.

Lemma report_passage : forall E msg M n K fail,
  passage E (diagnostic_cost n msg) (Running (diagnostic msg fail) K (State M n))
    (ends fail K (State M (diagnostic_clock E n msg)) (diagnostic_result E n msg)).
Proof.
  intros. unfold diagnostic, diagnostic_cost, diagnostic_clock, diagnostic_result.
  apply pass_acquire. cbn [next]. destruct (serve E n 0 _); [apply resting|apply report_reply].
Qed.

Definition delivered i origin msg :=
  exists plan history sigma own h K M n fail es events final,
    let code := diagnostic msg fail in
    let start := at_host i sigma own h code K in
    let entry := (sigma,Running code K (State M n)) in
    let r := diagnostic_result (actual i) n msg in
    let out := response_point (actual i) sigma own final fail K r 0 in
    let N := State M (diagnostic_clock (actual i) n msg) in
    let dst := (sigma,ends fail K N r) in
    through_call i origin (table_reply i plan) history entry /\ client_at i start entry /\
    requests es = diagnostic_cost n msg /\ requests events = diagnostic_cost n msg /\
    host_walk start events out /\
    through_call i origin (table_reply i plan) (history ++ es) dst /\
    client_at i out dst.

Lemma deliver : forall i origin plan history sigma own h K M n fail msg,
  let code := diagnostic msg fail in
  let entry := (sigma,Running code K (State M n)) in
  through_call i origin (table_reply i plan) history entry ->
  client_at i (at_host i sigma own h code K) entry ->
  delivered i origin msg.
Proof.
  intros * Path At.
  destruct (client_progress i origin history plan sigma own h code K M n fail K
    (State M (diagnostic_clock (actual i) n msg)) (diagnostic_result (actual i) n msg)
    (diagnostic_cost n msg) Path At (report_passage _ _ _ _ _ _)) as (es & events & final & Back).
  exists plan,history,sigma,own,h,K,M,n,fail,es,events,final. exact (conj Path (conj At Back)).
Qed.

Definition ended_early i origin :=
  (exists plan history sigma own h K s e,
     let target := (sigma,Unwound e K s) in
     through_call i origin (table_reply i plan) history target /\
     client_at i (actual i,(sigma,NativeUnrBufferHost.PUnwound e K own h)) target) \/
  delivered i origin exhausted.

Lemma finish_exit : forall i origin, client_exit i origin -> ended_early i origin.
Proof.
  intros * [Thrown|(plan & es & sigma & K & [M n] & fail & own & h & Run & At)]; [now left|].
  right. exact (deliver i origin plan es sigma own h K M n fail exhausted Run At).
Qed.

Lemma finish_full : forall i origin, full_at i origin -> delivered i origin full_message.
Proof.
  intros * (plan & es & sigma & own & h & K & M & n & fail & Run & At).
  exact (deliver i origin plan es sigma own h K M n fail full_message Run At).
Qed.

Definition lookup_result (Q : tree -> tree -> Prop) i origin a pending m slot gen vt cq gq t :=
  ended_early i origin \/ delivered i origin full_message \/
  exists D' m' vt' t',
    extends_tables m vt t m' vt' t' /\ Q vt' t' /\
    registration_pair i origin a pending D' m' slot gen vt' /\
    (division_hit i origin a pending D' m' slot gen vt' cq gq t' \/
     (at_variable_row i origin a pending D' m' slot gen vt' cq gq t' /\ named_variables vt' /\
      index_returned i origin a pending D' m' slot gen vt' cq gq t')).

(* A recursive miss registers the very same quotient as its caller.
   Hold on to that fact until the next concrete builder read. *)
(* The variable key of a quotient or remainder identifies exactly one
   division row. No injectivity of this direction is needed. A sorted
   division table cannot use a given row twice. *)
Definition division_of (key : value) :=
  match path_set [PField F_term; PField F_node; PAlt 3; PField F_op] operation_value key with
  | Some v => (v,VBool true)
  | None => (key,VBool true)
  end.
Definition division_names_for vt := map division_of (map fst (rows vt)).
Definition covered vt t := incl (rows t) (division_names_for vt).

Lemma registered_name : forall vt w s op x y,
  key_present (enc_typed w s (Syntax.Prim op w s [x;y])) vt ->
  rows vt <> [] /\ In (division_row (quotient_key w s x y)) (division_names_for vt).
Proof.
  intros * [Size Member]. split; [exact Size|].
  apply in_map_iff. exists (enc_typed w s (Syntax.Prim op w s [x;y])).
  split; [reflexivity|exact Member].
Qed.

Lemma more_names : forall vt v, incl (rows vt) (rows v) ->
  incl (division_names_for vt) (division_names_for v).
Proof.
  intros * More row Seen. unfold division_names_for in *.
  apply in_map_iff in Seen as (name & <- & Seen). apply in_map.
  apply in_map_iff in Seen as (entry & <- & Seen). now apply in_map, More.
Qed.

Definition in_batch row previous v t :=
  (rows v <> [] /\ In row (division_names_for v)) /\ incl (rows t) (row :: previous).
Definition ends_lookup i origin a pending m slot gen vt cq gq t :=
  lookup_result (fun v t' => rows v <> [] /\ (exists row, incl (rows t') (row :: rows t)) /\
      (covered vt t -> covered v t'))
    i origin a pending m slot gen vt cq gq t.

Lemma completed_batch : forall row i origin a pending m slot gen vt cq gq t,
  lookup_result (in_batch row (rows t)) i origin a pending m slot gen vt cq gq t ->
  ends_lookup i origin a pending m slot gen vt cq gq t.
Proof.
  intros * [Early|[Full|(D & k & v & u & More & ((Size & Member) & Known) & Final)]].
  - now left.
  - right. now left.
  - right. right. exists D,k,v,u. split; [exact More|]. split; [|exact Final].
    split; [exact Size|]. split; [now exists row|]. intros Old item At.
    destruct (Known _ At) as [->|Earlier]; [exact Member|].
    destruct More as (_ & _ & Names & _).
    exact (more_names _ _ Names _ (Old item Earlier)).
Qed.

Lemma batch_insert : forall t t' pos row previous,
  incl (rows t) (row :: previous) ->
  rows t' = insert_at pos row (rows t) ->
  incl (rows t') (row :: previous).
Proof.
  intros * Prior Added x Seen. rewrite Added in Seen.
  apply NativeCxxMaps.in_insert_at in Seen as [->|Old]; [now left|exact (Prior _ Old)].
Qed.

Lemma preserve_end : forall Q i origin a pending m slot gen vt cq gq t m' vt' t',
  extends_tables m vt t m' vt' t' ->
  lookup_result Q i origin a pending m' slot gen vt' cq gq t' ->
  lookup_result Q i origin a pending m slot gen vt cq gq t.
Proof.
  intros * Ext [Early|[Full|(D & k & v & u & More & Final)]].
  - now left.
  - right. now left.
  - right. right. exists D,k,v,u. split; [eapply extend_again; eassumption|exact Final].
Qed.

(* Both normal branches are live command states. Packaging a normal
   continuation at width zero leaves that state and its trace intact. *)
Lemma running_pair : forall i origin plan history sigma own h cmd K M n
    a pending D m slot gen vt cq gq t dt g A B method j,
  carrying i origin plan history sigma own h cmd K M n
    a pending D m slot gen vt cq gq t dt g A B method j ->
  registration_pair i origin a pending D m slot gen vt.
Proof.
  intros * Active.
  exists plan,history,sigma,own,h,(fun _ => cmd),K,M,n,(Normal (RVal VUnit)),cq,A,B,method,j,gq,t,dt,g.
  exact Active.
Qed.

Lemma finish_lookup : forall (Q : tree -> tree -> Prop) i origin a pending D m slot gen vt cq gq t,
  Q vt t ->
  division_hit i origin a pending D m slot gen vt cq gq t \/
  (at_variable_row i origin a pending D m slot gen vt cq gq t /\ named_variables vt) ->
  lookup_result Q i origin a pending m slot gen vt cq gq t.
Proof.
  intros * Known End. right. right. exists D,m,vt,t. split.
  { repeat split; [apply Nat.le_refl|apply incl_refl..]. }
  split; [exact Known|]. destruct End as [Division|(Row & Names)].
  - split; [|now left].
    destruct Division as (plan & history & sigma & own & h & k & K & M & f & p & n & dt & g & A &
      B & method & j & rest & _ & L & value & fuel & N & es & events & final &
      _ & _ & _ & _ & _ & _ & Active).
    eapply running_pair; exact Active.
  - pose proof (return_index _ _ _ _ _ _ _ _ _ _ _ _ Row Names) as Returned.
    split; [|right; exact (conj Row (conj Names Returned))].
    destruct Returned as (plan & history & sigma & own & h & k & K & M & d & dt & g & A & B & method &
      j & z & vg & node & ix & saved & fuel & N & es & events & final & ret & F &
      _ & _ & _ & _ & _ & _ & _ & _ & _ & Active).
    eapply running_pair; exact Active.
Qed.

Lemma extend_division : forall m vt t t' pos row,
  rows t' = insert_at pos row (rows t) ->
  extends_tables m vt t m vt t'.
Proof.
  intros * Added. unfold extends_tables. rewrite Added. repeat split;
    [apply Nat.le_refl|apply incl_refl|apply incl_refl|apply keep_insert].
Qed.

(* A fresh division spends one level, and the next variable call
   spends another. A hit stops before either allocation can repeat.
   No uniqueness of keys or extra order hypothesis is needed. *)
Lemma moved_batch : forall i origin a pending slot gen cq gq w s x y C op part resume stack,
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
  forall r D m vt t, (Z.of_nat r < 4294967296)%Z ->
  moved i origin a pending D m slot gen vt cq gq t w s x y r C op part resume stack ->
  forall previous, incl (rows t) (division_row (quotient_key w s x y) :: previous) ->
  lookup_result (in_batch (division_row (quotient_key w s x y)) previous)
    i origin a pending m slot gen vt cq gq t.
Proof.
  intros * OK X Y r. pose proof (quotient_fits _ _ _ _ OK X Y) as Fits.
  revert C resume stack. induction r as [r IH] using lt_wf_ind.
  intros * Small (D' & m' & vt' & Size & Budget & Change & _ & At) previous Prior.
  assert (Growth : extends_tables m vt t m' vt' t).
  { destruct Change as [(_ & -> & ->)|(pos & count & _ & Tick & Cells & Rows)].
    - repeat split; [apply Nat.le_refl|apply incl_refl..].
    - eapply extend_variable. right. exists pos. exact (conj Tick (conj Cells Rows)). }
  eapply preserve_end; [exact Growth|].
  destruct (nested_level _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ OK X Y Small At)
    as [Early|[Hit|(t' & pos & Added & Lookup)]].
  { left. now apply finish_exit. }
  { apply (finish_lookup _ _ _ _ _ D' _ _ _ _ _ _ _); [exact (conj (registered_name _ _ _ _ _ _ Size) Prior)|]. now left. }
  pose proof (extend_division m' vt' _ _ _ _ Added) as Next.
  eapply preserve_end; [exact Next|].
  pose proof (batch_insert _ _ _ _ _ Prior Added) as After.
  assert (Keys : lookup_keys vt').
  { destruct Budget as (names & Rows & Good & _).
    exists (map key_of names). split; [rewrite Rows; apply NativeKernelLinearValues.var_rows_keys|exact Good]. }
  destruct (reach_test i origin a pending D' m' slot gen vt' cq gq t' w s x y r C op part
    (fun _ flag => TReturn flag) [] Keys Fits Lookup) as [Early|Test]; [left; now apply finish_exit|].
  destruct (after_test i origin a pending D' m' slot gen vt' cq gq t' w s x y r C op part
    (fun _ flag => TReturn flag) [] (proj2 Fits) Test)
    as [Early|[Full|[Found|(remaining & Debit & Entry)]]].
  { left. now apply finish_exit. }
  { right. left. now apply finish_full. }
  { apply (finish_lookup _ _ _ _ _ D' _ _ _ _ _ _ _); [exact (conj (registered_name _ _ _ _ _ _ Size) After)|]. right. split; [eapply follow_hit; exact Found|].
    destruct Budget as (names & Rows & _). now exists names. }
  assert (Credit : variable_budget vt' (S remaining)).
  { exact (advance_budget _ _ _ _ 0 0 vt' r (S remaining) Budget Fits (or_introl eq_refl) ltac:(lia)). }
  destruct (repeated_write i origin a pending D' m' slot gen vt' cq gq t' w s x y remaining
    op part Credit Fits Entry) as [[Early|Moved] _]; [left; now apply finish_exit|].
  exact (IH remaining ltac:(lia) [] TReturn [] D' m' vt' t' ltac:(lia) Moved previous After).
Qed.

Lemma moved_complete : forall i origin a pending slot gen cq gq w s x y C op part resume stack,
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
  forall r D m vt t, (Z.of_nat r < 4294967296)%Z ->
  moved i origin a pending D m slot gen vt cq gq t w s x y r C op part resume stack ->
  ends_lookup i origin a pending m slot gen vt cq gq t.
Proof.
  intros * OK X Y r D m vt t Small Moved.
  apply (completed_batch (division_row (quotient_key w s x y))).
  eapply moved_batch; [exact OK|exact X|exact Y|exact Small|exact Moved|apply incl_tl,incl_refl].
Qed.

(* Start with the same registration selected at first_pair or
   next_pair. The entire chain of fresh quotient registrations is
   consumed here, including an exhausted depth or allocation failure. *)
Theorem registration_complete : forall i origin pre base sigma own h M n K a idx addr frame t ty factors
    kind cur conversion result yes no rest cont ret ix w s op x y fuel
    cq A B method j gq tree dt pending C D m action part slot gen vt resume stack xs ds L G St,
  let u := Syntax.Prim op w s [x;y] in
  NativeKernelLinear.builder_at M a ds L G fuel St ->
  variable_link a M D m slot gen vt ->
  fetch M (at_cell addr) = Some (enc_typed w s u) ->
  fetch M (at_cell idx) = Some (V_index ix) -> fits_index ix ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
  registration_response i origin pre base sigma own h M n K a idx addr frame t ty factors
    kind cur conversion result yes no rest cont ret ix w s op x y fuel
    cq A B method j gq tree dt pending C D m action part slot gen vt resume stack xs ->
  ends_lookup i origin a pending m slot gen vt cq gq tree.
Proof.
  intros * Builder Table Key Index Fit OK X Y Response.
  apply (completed_batch (division_row (quotient_key w s x y))).
  assert (Prior : incl (rows tree) (division_row (quotient_key w s x y) :: rows tree))
    by apply incl_tl,incl_refl.
  destruct (registration_emplace i origin pre base sigma own h M n K a idx addr frame t ty factors
    kind cur conversion result yes no rest cont ret ix w s op x y fuel
    cq A B method j gq tree dt pending C D m action part slot gen vt resume stack xs ds L G St
    C action part resume stack Builder Table Key Index Fit OK X Y Response)
    as [Early|[Full|(D' & m' & vt' & Size & Change & Done)]].
  { left. now apply finish_exit. }
  { right. left. now apply finish_full. }
  assert (Growth : extends_tables m vt tree m' vt' tree).
  { apply (extend_variable m vt tree m' vt' (enc_typed w s u,V_index ix)).
    destruct Change as [(_ & Same)|Fresh]; [now left|now right]. }
  eapply preserve_end; [exact Growth|].
  destruct Done as [Hit|(t' & pos & Added & Choice)].
  { apply (finish_lookup _ _ _ _ _ D' _ _ _ _ _ _ _); [exact (conj (registered_name _ _ _ _ _ _ Size) Prior)|now left]. }
  pose proof (extend_division m' vt' _ _ _ _ Added) as Next.
  eapply preserve_end; [exact Next|].
  pose proof (batch_insert _ _ _ _ _ Prior Added) as After.
  destruct Choice as [Found|(r & Debit & Moved)].
  { apply (finish_lookup _ _ _ _ _ D' _ _ _ _ _ _ _); [exact (conj (registered_name _ _ _ _ _ _ Size) After)|now right]. }
  destruct (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Builder) as (_ & _ & Bound).
  change (fuel <= 4096) in Bound.
  eapply moved_batch; [exact OK|exact X|exact Y| |exact Moved|exact After]. lia.
Qed.

(* The caller and its suffix can choose different comparison
   policies. Each run consults only its own interval of clocks. *)
Definition combine_turns (entry : drawing) (before after : nat -> nat) :=
  fun j => if Nat.ltb j (count entry) then before j else after j.

Lemma join_same : forall i start head before entry tail after final,
  through_call i start (table_reply i before) head entry ->
  through_call i entry (table_reply i after) tail final ->
  ~ lost final ->
  through_call i start (table_reply i (combine_turns entry before after)) (head ++ tail) final.
Proof.
  intros * Prefix Suffix Safe.
  set (plan := combine_turns entry before after).
  apply keep_course; [|exact Safe].
  eapply course_app with (y := entry).
  - refine (proj1 (proj2 (proj2 Prefix) (table_reply i plan) _)).
    intros j Bounds. unfold table_reply,reply_at.
    cbn [NativeCxxOrderBridge.turning turn]. unfold plan,combine_turns.
    rewrite (proj2 (Nat.ltb_lt _ _) (proj2 Bounds)). reflexivity.
  - refine (proj1 (proj2 (proj2 Suffix) (table_reply i plan) _)).
    intros j Bounds. unfold table_reply,reply_at.
    cbn [NativeCxxOrderBridge.turning turn]. unfold plan,combine_turns.
    rewrite (proj2 (Nat.ltb_ge _ _) (proj1 Bounds)). reflexivity.
Qed.

Lemma join_choices : forall i start head before entry tail after final,
  through_call i start (table_reply i before) head entry ->
  through_call i entry (table_reply i after) tail final ->
  ~ lost final ->
  exists plan, through_call i start (table_reply i plan) (head ++ tail) final.
Proof.
  intros * Prefix Suffix Safe.
  exists (combine_turns entry before after). eapply join_same; eassumption.
Qed.

Lemma delivered_prefix : forall i start head before entry msg,
  through_call i start (table_reply i before) head entry ->
  delivered i entry msg -> delivered i start msg.
Proof.
  intros * Prefix (plan & history & sigma & own & h & K & M & n & fail & es & events & final & Run & At & _).
  destruct (join_choices _ _ _ _ _ _ _ _ Prefix Run ltac:(intros [Bad|Bad]; discriminate))
    as [next_plan Joined].
  exact (deliver i start next_plan (head ++ history) sigma own h K M n fail msg Joined At).
Qed.

Lemma lookup_prefix : forall i start head before entry a pending m slot gen vt cq gq t,
  through_call i start (table_reply i before) head entry ->
  ends_lookup i entry a pending m slot gen vt cq gq t ->
  ends_lookup i start a pending m slot gen vt cq gq t.
Proof.
  intros * Prefix [Early|[Full|(D' & m' & vt' & t' & Ext & Known & _ & Found)]].
  - left. destruct Early as [(plan & es & sigma & own & h & K & s & e & Run & Seen)|Limit].
    + destruct (join_choices _ _ _ _ _ _ _ _ Prefix Run ltac:(intros [Bad|Bad]; discriminate))
        as [next_plan Joined].
      left. exists next_plan,(head ++ es),sigma,own,h,K,s,e. exact (conj Joined Seen).
    + right. eapply delivered_prefix; eassumption.
  - right. left. eapply delivered_prefix; eassumption.
  - unfold ends_lookup. eapply preserve_end; [exact Ext|].
    apply (finish_lookup _ _ _ _ _ D' _ _ _ _ _ _ _); [exact Known|].
    destruct Found as [(plan & history & sigma & own & h & k & K & M & f & p & n & dt & g & A &
        B & method & j & rest & (Run & Current) & L & value & fuel & N & es & events & final &
        Stored & Put & Level & Free & Quiet & Walk & Path & Back)|
      ((plan & history & sigma & own & h & k & K & M & d & dt & g & A & B & method &
        j & z & vg & node & Row & Reply & Access & Apart & Context & Map & Run & Current) & Names & _)].
    + pose proof (join_same _ _ _ _ _ _ _ _ Prefix Run ltac:(intros [Bad|Bad]; discriminate)) as Joined.
      pose proof (join_same _ _ _ _ _ _ _ _ Prefix Path ltac:(intros [Bad|Bad]; discriminate)) as End.
      rewrite app_assoc in End.
      left. exists (combine_turns entry before plan),(head ++ history),sigma,own,h,k,K,M,f,p,n,dt,g,A,B,method,j,rest.
      split; [exact (conj Joined Current)|].
      exists L,value,fuel,N,es,events,final. split; [exact Stored|]. split; [exact Put|].
      split; [exact Level|]. split; [exact Free|]. split; [exact Quiet|].
      split; [exact Walk|exact (conj End Back)].
    + destruct (join_choices _ _ _ _ _ _ _ _ Prefix Run ltac:(intros [Bad|Bad]; discriminate))
        as [next_plan Joined].
      right. split; [|exact Names]. exists next_plan,(head ++ history),sigma,own,h,k,K,M,d,dt,g,A,B,method,j,z,vg,node.
      split; [exact Row|]. split; [exact Reply|]. split; [exact Access|].
      exact (conj Apart (conj Context (conj Map (conj Joined Current)))).
Qed.

(* Equal captured rows are equal model keys. Compare only fitting
   trees, exactly the domain supplied by builder_divisions. *)
Lemma row_identity : forall k l,
  NativeKernelLinearValues.key_fits k -> NativeKernelLinearValues.key_fits l ->
  division_row k = division_row l -> k = l.
Proof.
  intros [[w s] t] [[w' s'] t'] Fit Fit' Row.
  apply encoded_key_identity; [exact Fit|exact Fit'|exact (f_equal fst Row)].
Qed.

Lemma unique_rows : forall dt,
  StronglySorted ValueKeys.key_lt dt -> every ValueKeys.key_fits dt ->
  NoDup (map division_row dt).
Proof.
  intros dt Sort. induction Sort as [|u dt _ IH After]; [intros; constructor|].
  intros [Fit Fits]. constructor; [|exact (IH Fits)].
  intros Also. apply in_map_iff in Also as (v & Same & Found).
  apply Forall_forall with (x := v) in After; [|exact Found].
  apply every_forall in Fits. apply Forall_forall with (x := v) in Fits; [|exact Found].
  rewrite (row_identity _ _ Fits Fit Same) in After.
  exact (ValueKeys.key_lt_irrefl _ After).
Qed.

Lemma division_capacity : forall M a ds L G fuel St t names,
  NativeKernelLinear.builder_at M a ds L G fuel St ->
  fetch M (divisions_field a) = Some (map_value T_divisions (rows t)) ->
  incl (rows t) names -> List.length (rows t) <= List.length names.
Proof.
  intros * Builder Read Listed. apply NoDup_incl_length; [|exact Listed].
  destruct (builder_divisions _ _ _ _ _ _ _ 0 Builder) as (g & dt & [Sorted _] & Fits & Map).
  pose proof (map_fetch _ _ _ _ _ Map) as View.
  cbn [memory] in View. rewrite Read in View. injection View as Rows. rewrite Rows.
  exact (unique_rows _ (ValueKeys.division_rows_sorted _ Sorted) Fits).
Qed.

Lemma one_division : forall M a ds L G fuel St t item,
  NativeKernelLinear.builder_at M a ds L G fuel St ->
  fetch M (divisions_field a) = Some (map_value T_divisions (rows t)) ->
  incl (rows t) [item] -> List.length (rows t) <= 1.
Proof. intros * B Read Only. exact (division_capacity _ _ _ _ _ _ _ _ _ B Read Only). Qed.

Definition map_change i pi begin pre reached T rows p M :=
  fetch M p <> Some (map_value T rows) /\
  NativeUnrTableStable.damaging i pi begin pre reached T rows p.

Lemma read_or_change : forall i rho owned old cmd frames P b a pi pre sigma c K M n ds L G fuel St,
  let begin := (rho, Running cmd frames (State P b)) in
  let reached := (sigma, Running c K (State M n)) in
  owed i -> client_at i (at_host i rho owned old cmd frames) begin ->
  source i pi begin pre reached -> NativeKernelLinear.builder_at M a ds L G fuel St ->
  forall T rs p, root p = a -> version p = None ->
  fetch P p = Some (map_value T rs) ->
  fetch M p = Some (map_value T rs) \/ map_change i pi begin pre reached T rs p M.
Proof.
  intros * Ow At Steps Builder T rs p Root Plain Old.
  destruct (NativeUnrTableStable.current_map T rs (State M n) p Plain) as [[tag Here]|Changed].
  { left. exact (map_fetch _ _ _ _ _ Here). }
  right. split; [exact Changed|].
  destruct (NativeUnrTableStable.current_map T rs (State P b) p Plain) as [[g Before]|Bad];
    [|contradiction].
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Old (running_below _ _ _ _ _ _ _ _ At)) as Low.
  refine (NativeUnrTableStable.damage_course _ _ _ _ _ Steps _ _ _ _ (State P b) (State M n)
    eq_refl eq_refl Before Plain Low _ Changed).
  rewrite Root. intros End. destruct At as (_ & (H & Lead & _) & _).
  destruct (NativeUnrTableStable.retired_along _ _ _ _ _ Steps _ a Ow Lead (or_introl End)) as [_ Gone].
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as [fields Get].
  apply Gone. unfold fetch in Get. change (root (at_cell a)) with a in Get.
  destruct (lookup a M) eqn:Found; [|discriminate].
  exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Found)).
Qed.

Definition next_registration i origin begin a D m slot_id root_id vars_tree cq gq tree dt A B method j :=
    forall base pre sigma own h M n K addr idx frame t ty factors
        kind cur conversion result yes no rest cont ret ix w s op x y factor ds L G fuel St
        C action part reply_cont calls,
    let index := at_cell idx in let key := at_cell addr in
    let tail := SSeq (division_selection conversion result yes no) rest in
    let follow := variable_tail kind cur tail cont in
    let k := fun _ : rv => after_register a index key frame t ty factors kind cur follow ret in
    let c := register_code a index key frame t ty factors k in
    let reached := (sigma,Running c K (State M n)) in
    let at_site := at_host i sigma own h c K in
    let u := Syntax.Prim op w s [x;y] in
    source i (table_reply i base) begin pre reached -> client_at i at_site reached ->
    NativeKernelLinear.builder_at M a ds L G fuel St ->
    fetch M key = Some (enc_typed w s u) -> fetch M index = Some (V_index ix) -> fits_index ix ->
    fetch M ty = Some (type_value w s) -> root ty <> a -> root ty <> addr ->
    fetch M factors = Some (VVec (RClass C_Term) [factor]) -> root factors <> a -> root factors <> addr ->
    Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
    (op = Syntax.OQuot \/ op = Syntax.ORem) ->
    map_change i (table_reply i base) begin pre reached T_variables (rows vars_tree) (vars a) M \/
    map_change i (table_reply i base) begin pre reached T_divisions (rows tree) (divisions_field a) M \/
    exists xs, List.length xs = List.length (Linear.svars St) /\
      variable_link a M D m slot_id root_id vars_tree /\
      registration_response i begin pre base sigma own h M n K a idx addr frame t ty factors
        kind cur conversion result yes no rest cont ret ix w s op x y fuel
        cq A B method j gq tree dt 0 C D m action part slot_id root_id vars_tree reply_cont calls xs /\
      variable_attempt i begin pre at_site a C D m action part slot_id root_id vars_tree
        reply_cont calls addr idx w s u ix /\
      registration_end i begin a 0 C D m action part slot_id root_id vars_tree
        reply_cont calls addr idx w s u ix /\
      ends_lookup i origin a 0 m slot_id root_id vars_tree cq gq tree.

(* Start at the precise post-return command rather than choosing an
   arbitrary historical registration_pair with the same variable nodes. *)
Lemma next_with_names : forall i origin plan history rho owned old cmd frames P b a
    D m slot_id root_id vars_tree cq gq tree dt gen A B method j,
  let begin := (rho,Running cmd frames (State P b)) in
  owed i ->
  carrying i origin plan history rho owned old cmd frames P b
    a 0 D m slot_id root_id vars_tree cq gq tree dt gen A B method j ->
  (exists names, incl (rows tree) names /\ List.length names <= List.length (rows vars_tree)) ->
  next_registration i origin begin a D m slot_id root_id vars_tree cq gq tree dt A B method j.
Proof.
  intros * Ow (Through & At & Link & Count & Table & Below & Old) (names & Listed & Fits).
  unfold next_registration.
  intros * Steps Seen Builder Read Index Fit Ty Apart TKey Factors Other FKey OK X Y Ops.
  pose proof (read_or_change i rho owned old cmd frames P b a (table_reply i base) pre
    sigma _ K M n ds L G fuel St Ow At Steps Builder) as Test.
  destruct (Test T_variables _ (vars a) eq_refl eq_refl Old) as [Vars|Var]; [right|now left].
  pose proof (projected_view i rho (fun _ => cmd) frames owned old P b (Normal (RVal VUnit)) At) as View.
  assert (Tidy : NativeUnrBufferHost.tidy (actual i) owned old)
    by (destruct At as ([_ Reader] & _); inversion Reader; assumption).
  pose proof (linked_view _ _ _ _ _ _ _ _ _ Link Tidy View) as Map.
  destruct (Test T_divisions _ (divisions_field a) eq_refl eq_refl (map_fetch _ _ _ _ _ Map)) as [Same|Div];
    [right|now left].
  destruct (registration_physical i base rho owned old (fun _ => cmd) frames P b (Normal (RVal VUnit)) pre
    sigma own h M n K a idx addr frame t ty factors kind cur conversion result yes no rest cont ret
    ix w s op x y factor ds L G fuel St cq A B method j gq tree dt gen 0
    C D m action part slot_id root_id vars_tree reply_cont calls
    Ow At Link Count Steps Seen Builder Read Index Fit Ty Apart TKey Factors Other FKey
    OK X Y Ops Table Vars) as [[Changed _]|[[Short _]|(xs & Len & Run & Attempt)]].
  - contradiction.
  - destruct (builder_variables _ _ _ _ _ _ _ _ Builder Vars)
      as (ys & keys & fields & _ & _ & _ & _ & Size & Limit & _).
    pose proof (division_capacity _ _ _ _ _ _ _ _ _ Builder Same Listed) as Bound. lia.
  - exists xs. split; [exact Len|].
    assert (Input : variable_link a M D m slot_id root_id vars_tree) by exact (conj Table (conj Below Vars)).
    split; [exact Input|]. split; [exact Run|]. split; [exact Attempt|]. split.
    + eapply carry_response; [exact Input|exact (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder)|
        exact Read|exact Index|exact Fit|exact Run].
    + eapply lookup_prefix; [exact Through|].
      eapply registration_complete; [exact Builder|exact Input|exact Read|exact Index|exact Fit|
        exact OK|exact X|exact Y|exact Run].
Qed.

Lemma next_after_first : forall i origin plan history rho owned old cmd frames P b a
    D m slot_id root_id vars_tree cq gq tree dt gen A B method j,
  let begin := (rho,Running cmd frames (State P b)) in
  owed i ->
  carrying i origin plan history rho owned old cmd frames P b
    a 0 D m slot_id root_id vars_tree cq gq tree dt gen A B method j ->
  rows vars_tree <> [] -> (exists item, incl (rows tree) [item]) ->
  next_registration i origin begin a D m slot_id root_id vars_tree cq gq tree dt A B method j.
Proof.
  intros * Ow Active Nonempty (item & Only).
  eapply next_with_names; [exact Ow|exact Active|].
  exists [item]. split; [exact Only|]. destruct (rows vars_tree); [contradiction|cbn; lia].
Qed.

Definition follows i origin a m slot gen vt cq gq t :=
  ended_early i origin \/ delivered i origin full_message \/
  exists D' m' vt' t' plan history rho owned old cmd frames P b dt g A B method j,
    let start := (rho,Running cmd frames (State P b)) in
    extends_tables m vt t m' vt' t' /\ covered vt' t' /\
    carrying i origin plan history rho owned old cmd frames P b
      a 0 D' m' slot gen vt' cq gq t' dt g A B method j /\
    next_registration i origin start a D' m' slot gen vt' cq gq t' dt A B method j.

Definition follows_first i origin a m slot gen cq gq :=
  follows i origin a m slot gen Leaf cq gq Leaf.

(* A successful continuation retains coverage for the next use. The
   same argument then applies at any subsequent returned command. *)
Lemma follow_lookup : forall i origin a m slot gen vt cq gq t,
  owed i -> covered vt t -> ends_lookup i origin a 0 m slot gen vt cq gq t ->
  follows i origin a m slot gen vt cq gq t.
Proof.
  intros * Ow Before [Early|[Full|(D' & m' & vt' & t' & Ext & (_ & _ & Next) & _ & Found)]].
  - now left.
  - right. now left.
  - right. right. exists D',m',vt',t'.
    specialize (Next Before).
    assert (Ledger : exists names, incl (rows t') names /\ List.length names <= List.length (rows vt')).
    { exists (division_names_for vt'). split; [exact Next|].
      unfold division_names_for. rewrite !map_length. apply Nat.le_refl. }
    destruct Found as [(plan & history & sigma & own & h & k & K & M & f & p & n & dt & g & A &
        B & method & j & rest & _ & L & value & fuel & N & es & events & final &
        _ & _ & _ & _ & _ & _ & Active)|
      (_ & _ & plan & history & sigma & own & h & k & K & M & d & dt & g & A & B & method &
        j & z & vg & node & ix & saved & fuel & N & es & events & final & ret & F &
        _ & _ & _ & _ & _ & _ & _ & _ & _ & Active)].
    + exists plan,(history ++ es),sigma,own,final,(k (accepted VUnit)),K,N,f,dt,g,A,B,method,j.
      split; [exact Ext|]. split; [exact Next|]. split; [exact Active|].
      eapply next_with_names; [exact Ow|exact Active|exact Ledger].
    + exists plan,(history ++ es),sigma,own,final,(ret (as_index ix)),F,N,(S (S d)),dt,g,A,B,method,j.
      split; [exact Ext|]. split; [exact Next|]. split; [exact Active|].
      eapply next_with_names; [exact Ow|exact Active|exact Ledger].
Qed.

Lemma follow_first : forall i origin a m slot gen cq gq,
  owed i -> ends_lookup i origin a 0 m slot gen Leaf cq gq Leaf ->
  follows_first i origin a m slot gen cq gq.
Proof.
  intros * Ow End. eapply follow_lookup; [exact Ow| |exact End].
  exact (incl_refl []).
Qed.

Theorem first_lookup_complete : forall i rho owned old resume finish stack P b pc pl ps goal facts
    mode current q first count fc fl,
  let run := declaring_builder pc pl ps goal facts mode current resume finish in
  let start := (rho,Running run stack (State P b)) in
  let initial := at_host i rho owned old run stack in
  owed i -> client_at i initial start ->
  fetch P pc = Some (VObj C_Context fc) ->
  fetch P ps = Some (VSpan q first count) ->
  fetch P pl = Some (VObj C_CoreLimits fl) ->
  let v := empty_builder pc pl q first count in
  let a := S (S (S (S b))) in
  let after := born v (State P a) in
  let call := builder_live pc pl ps goal facts resume finish (at_cell a) in
  let frames := Automatic a :: stack in
  let begin := (rho,Running call frames after) in
  let area := first_site a in
  let nodes := blocks (placed (table_object Leaf)
    (placed (table_object Leaf) (header_storage (S a)))) in
  exists es entry,
    let final := at_host i rho owned entry call frames in
    host_walk initial es final /\
    (forall pi, through_call i start pi es begin) /\ client_at i final begin /\
    forall base pre sigma own h M n K addr idx frame t ty factors
        kind cur conversion result yes no rest cont ret ix w s op x y factor ds L G fuel St
        C action part reply_cont calls,
    let index := at_cell idx in let key := at_cell addr in
    let tail := SSeq (division_selection conversion result yes no) rest in
    let follow := variable_tail kind cur tail cont in
    let k := fun _ : rv => after_register a index key frame t ty factors kind cur follow ret in
    let c := register_code a index key frame t ty factors k in
    let reached := (sigma,Running c K (State M n)) in
    let at_site := at_host i sigma own h c K in
    let u := Syntax.Prim op w s [x;y] in
    source i (table_reply i base) begin pre reached -> client_at i at_site reached ->
    NativeKernelLinear.builder_at M a ds L G fuel St ->
    fetch M key = Some (enc_typed w s u) -> fetch M index = Some (V_index ix) -> fits_index ix ->
    fetch M ty = Some (type_value w s) -> root ty <> a -> root ty <> addr ->
    fetch M factors = Some (VVec (RClass C_Term) [factor]) -> root factors <> a -> root factors <> addr ->
    Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
    (op = Syntax.OQuot \/ op = Syntax.ORem) ->
    ((exists width sign term index, Linear.find_var (Linear.svarmap St) width sign term = Some index) /\
     NativeUnrTableStable.damaging i (table_reply i base) begin pre reached T_variables [] (vars a)) \/
    ((exists width sign term, Linear.mem_div (Linear.sdivs St) width sign term = true) /\
     NativeUnrTableStable.damaging i (table_reply i base) begin pre reached T_divisions [] (divisions_field a)) \/
    exists xs, List.length xs = List.length (Linear.svars St) /\
      variable_link a M (memory nodes) (next nodes) 1 0 Leaf /\
      registration_response i begin pre base sigma own h M n K a idx addr frame t ty factors
        kind cur conversion result yes no rest cont ret ix w s op x y fuel
        (slot area) (local_store area) (node_store area) (call_number area) (claim_number area)
        0 Leaf [] 0 C (memory nodes) (next nodes) action part 1 0 Leaf reply_cont calls xs /\
      variable_attempt i begin pre at_site a C (memory nodes) (next nodes) action part 1 0 Leaf
        reply_cont calls addr idx w s u ix /\
      registration_end i begin a 0 C (memory nodes) (next nodes) action part 1 0 Leaf
        reply_cont calls addr idx w s u ix /\ recorded_registration i begin a 0 1 0 /\
      ends_lookup i start a 0 (next nodes) 1 0 Leaf (slot area) 0 Leaf /\
      follows_first i start a (next nodes) 1 0 (slot area) 0.
Proof.
  intros * Ow Client Ctx Span Lim v a after call frames begin area nodes.
  destruct (first_pair i rho owned old resume finish stack P b pc pl ps goal facts
    mode current q first count fc fl Ow Client Ctx Span Lim)
    as (es & entry & Walk & Through & At & First).
  exists es,entry. split; [exact Walk|]. split; [exact Through|]. split; [exact At|].
  intros * Steps Seen Builder Read Index Fit Ty Apart TKey Factors Other FKey OK X Y Ops.
  destruct (First base pre sigma own h M n K addr idx frame t ty factors
    kind cur conversion result yes no rest cont ret ix w s op x y factor ds L G fuel St
    C action part reply_cont calls Steps Seen Builder Read Index Fit Ty Apart TKey Factors Other FKey
    OK X Y Ops) as [Prior|[Prior|(xs & Len & Table & Run & Attempt & End & Recorded)]].
  - now left.
  - right. now left.
  - right. right. exists xs. split; [exact Len|]. split; [exact Table|].
    split; [exact Run|]. split; [exact Attempt|]. split; [exact End|]. split; [exact Recorded|].
    assert (Reached : ends_lookup i start a 0 (next nodes) 1 0 Leaf (slot area) 0 Leaf).
    { eapply lookup_prefix; [exact (Through (table_reply i base))|].
      eapply registration_complete; [exact Builder|exact Table|exact Read|exact Index|exact Fit|
        exact OK|exact X|exact Y|exact Run]. }
    split; [exact Reached|now apply follow_first].
Qed.

Theorem next_lookup_complete : forall i origin a pending D m slot_id root_id vars_tree,
  owed i -> registration_pair i origin a pending D m slot_id root_id vars_tree ->
  exists plan history rho owned old resume frames P b previous cq A B method j gq tree dt gen,
    let begin := (rho,ends resume frames (State P b) previous) in
    through_call i origin (table_reply i plan) history begin /\
    client_at i (response_point (actual i) rho owned old resume frames previous 0) begin /\
    linked (Site (divisions_field a) cq A B method j) old gq tree dt gen /\
    registered a tree P pending /\ variable_link a P D m slot_id root_id vars_tree /\
    forall base pre sigma own h M n K addr idx frame t ty factors
        kind cur conversion result yes no rest cont ret ix w s op x y factor ds L G fuel St
        C action part reply_cont calls,
    let index := at_cell idx in let key := at_cell addr in
    let tail := SSeq (division_selection conversion result yes no) rest in
    let follow := variable_tail kind cur tail cont in
    let k := fun _ : rv => after_register a index key frame t ty factors kind cur follow ret in
    let c := register_code a index key frame t ty factors k in
    let reached := (sigma,Running c K (State M n)) in
    let at_site := at_host i sigma own h c K in
    let u := Syntax.Prim op w s [x;y] in
    source i (table_reply i base) begin pre reached -> client_at i at_site reached ->
    NativeKernelLinear.builder_at M a ds L G fuel St ->
    fetch M key = Some (enc_typed w s u) -> fetch M index = Some (V_index ix) -> fits_index ix ->
    fetch M ty = Some (type_value w s) -> root ty <> a -> root ty <> addr ->
    fetch M factors = Some (VVec (RClass C_Term) [factor]) -> root factors <> a -> root factors <> addr ->
    Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
    (op = Syntax.OQuot \/ op = Syntax.ORem) ->
    (fetch M (vars a) <> Some (map_value T_variables (rows vars_tree)) /\
     NativeUnrTableStable.damaging i (table_reply i base) begin pre reached
       T_variables (rows vars_tree) (vars a)) \/
    (fetch M (divisions_field a) <> Some (map_value T_divisions (rows tree)) /\
     NativeUnrTableStable.damaging i (table_reply i base) begin pre reached
       T_divisions (rows tree) (divisions_field a)) \/
    (List.length (rows vars_tree) <= List.length (Linear.svars St) /\
     List.length (Linear.svars St) < List.length (rows tree) + pending /\
     interrupts i (table_reply i base) begin pre reached a tree pending) \/
    exists xs, List.length xs = List.length (Linear.svars St) /\
      variable_link a M D m slot_id root_id vars_tree /\
      registration_response i begin pre base sigma own h M n K a idx addr frame t ty factors
        kind cur conversion result yes no rest cont ret ix w s op x y fuel
        cq A B method j gq tree dt pending C D m action part slot_id root_id vars_tree reply_cont calls xs /\
      variable_attempt i begin pre at_site a C D m action part slot_id root_id vars_tree
        reply_cont calls addr idx w s u ix /\
      registration_end i begin a pending C D m action part slot_id root_id vars_tree
        reply_cont calls addr idx w s u ix /\
      ends_lookup i origin a pending m slot_id root_id vars_tree cq gq tree.
Proof.
  intros * Ow Pair.
  destruct (next_pair _ _ _ _ _ _ _ _ _ Ow Pair)
    as (plan & history & rho & owned & old & resume & frames & P & b & previous &
        cq & A & B & method & j & gq & tree & dt & gen & Through & At & Link & Count & Input & Next).
  exists plan,history,rho,owned,old,resume,frames,P,b,previous,cq,A,B,method,j,gq,tree,dt,gen.
  intros begin. split; [exact Through|]. split; [exact At|]. split; [exact Link|].
  split; [exact Count|]. split; [exact Input|].
  intros * Steps Seen Builder Read Index Fit Ty Apart TKey Factors Other FKey OK X Y Ops.
  destruct (Next base pre sigma own h M n K addr idx frame t ty factors
    kind cur conversion result yes no rest cont ret ix w s op x y factor ds L G fuel St
    C action part reply_cont calls Steps Seen Builder Read Index Fit Ty Apart TKey Factors Other FKey
    OK X Y Ops) as [Var|[Div|[Short|(xs & Len & Table & Run & Attempt & End)]]].
  - now left.
  - right. now left.
  - right. right. now left.
  - right. right. right. exists xs. split; [exact Len|]. split; [exact Table|].
    split; [exact Run|]. split; [exact Attempt|]. split; [exact End|].
    eapply lookup_prefix; [exact Through|].
    eapply registration_complete; [exact Builder|exact Table|exact Read|exact Index|exact Fit|
      exact OK|exact X|exact Y|exact Run].
Qed.
