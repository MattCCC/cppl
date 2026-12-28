(* The successful operand is the live argument of the conversion.
   Its coefficient table starts empty and receives one physical row. *)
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
  NativeUnrTablePathMove NativeUnrTablePathEmplace NativeUnrTablePathWrite NativeUnrTablePathRepeat.
From CppL Require NativeKernelLinearConstraints NativeKernelLinearMembers NativeKernelLinearFactors
  NativeCxxOrderBridge NativeKernelCheckRefinement Normalize.
From CppL Require Import NativeUnrTablePathBorrow NativeUnrTablePathCoverage NativeUnrTablePathState.
From CppL Require Import NativeUnrTablePathProduct NativeUnrTableRegistrationReads NativeUnrTableRegistrationRange.
From CppL Require NativeUnrTablePathValue NativeKernelLinearVariable NativeKernelLinearLevels NativeKernelLinearSteps
  NativeKernelLinearValueModel NativeKernelLinearConversion.
From CppL Require Import NativeUnrTablePathConversion NativeUnrTablePathBound NativeUnrTableRangeSteps
  NativeUnrTablePathRank NativeUnrTablePathReturn.
From CppL Require Import NativeUnrTablePathPrepared NativeUnrTablePathGuard NativeUnrTablePathContinuation.
From CppL Require Import NativeUnrTablePathConvertScope NativeUnrTablePathOutcome.
From CppL Require Import NativeUnrTablePathConvertReturn.
From CppL Require Typing.
From CppL Require Import NativeUnrTablePathConvertText.
From CppL Require Import NativeUnrTablePathConvertValue NativeUnrTablePathSingleton.
From CppL Require Import NativeUnrTablePathConverted.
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

Definition fill_converted i entry plan head sigma own h k K a N n ix r f fw fs p rest d v
    ds limits G U (done : closing) :=
  let stack := conversion_stack n k K in
  let L := read_heap a N n ix r f fw fs in
  let F := operand_stack f d stack in
  let P := operand_store L d v in
  let opening := Begin (operand_box true v) (operand_tail a n p f (inspect_operand rest)) in
  let first := at_host i sigma own h opening (reading_stack f stack) in
  let call := converted_cmd a n p f d rest in
  let resume := converted_tail a n p f d rest in
  let site := (sigma,Running call F (converted_store L d v)) in
  exists es events saved ns held path full answer,
    let start := at_host i sigma own saved call F in
    let trace := (head ++ es) ++ ns in
    requests es = [] /\ requests events = [] /\ host_walk first events start /\
    through_call i entry (table_reply i plan) (head ++ es) site /\ client_at i start site /\
    let '(u,res) := single_result i P (S d) ix in
    let endpoint := (sigma,ends (fun _ => resume) F u res) in
    let node := response_point (actual i) sigma own held (fun _ => resume) F res 0 in
    term_delivery i plan sigma own saved P (S d) F (at_cell n) ix resume u res ns held path full answer /\
    physical_path first (events ++ path) node /\ requests (events ++ path) = requests (es ++ ns) /\
    through_call i entry (table_reply i plan) trace endpoint /\ done plan trace endpoint /\
    match res with
    | Normal _ => NativeKernelLinear.builder_at (memory u) a ds limits G r U
    | Thrown e => caused (actual i) ns e /\
        operand_exit i entry plan trace sigma own held (fun _ => resume) F (memory u) (next u) res
          k K a r [] (next u) (Thrown e)
    end.

Lemma write_converted : forall i entry plan head sigma own h k K a N n ix r f fw fs p rest d v
    ds limits G U done,
  let stack := conversion_stack (S n) k K in
  let L := read_heap a N (S n) ix r f fw fs in
  let opening := Begin (operand_box true v) (operand_tail a (S n) p f (inspect_operand rest)) in
  let before := (sigma,Running opening (reading_stack f stack) (State L d)) in
  a < S n -> S n < f -> fits_index ix -> (Z.of_nat (S r) < 4294967296)%Z ->
  through_call i entry (table_reply i plan) head before ->
  client_at i (at_host i sigma own h opening (reading_stack f stack)) before ->
  NativeKernelLinear.builder_at L a ds limits G r U -> resumes i entry n done ->
  fill_converted i entry plan head sigma own h k K a N (S n) ix r f fw fs p rest d v ds limits G U done.
Proof.
  intros * Low Fresh Fit Small Before At Builder Finish.
  set (F := operand_stack f d stack). set (P := operand_store L d v).
  set (cmd := converted_cmd a (S n) p f d rest).
  set (resume := converted_tail a (S n) p f d rest).
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
  assert (Ix : fetch L (at_cell (S n)) = Some (V_index ix)).
  { unfold L,read_heap,conversion_heap,after_types,typed_state,conversion_frame,frame_at.
    cbn [tick born memory next].
    rewrite !NativeCxxLogic.fetch_there by (cbn [root at_cell]; lia).
    exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
  assert (Old : S n < d) by exact (NativeCxxLogic.fetch_root _ _ _ _ Ix Below).
  assert (Read : fetch P (at_cell (S n)) = Some (V_index ix)).
  { unfold P,operand_store. rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Old). exact Ix. }
  destruct (client_progress i entry head plan sigma own h opening (reading_stack f stack) L d (fun _ => cmd)
    F (converted_store L d v) (Normal (RVal VUnit)) [] Before At
    (converted_call _ _ _ _ _ _ _ _ _ _)) as (es & events & saved & Quiet & Free & Walk & Call & Site).
  assert (Earlier : NativeCxxLogic.below (S d) P) by
    (apply NativeCxxLogic.below_cons; [eapply NativeCxxLogic.below_later; [exact Below|lia]|lia]).
  pose proof (singleton_member i plan sigma own saved P (S d) F (at_cell (S n)) ix resume Earlier Read Fit Site) as Answer.
  unfold fill_converted. cbv zeta.
  unfold single_result in Answer |- *.
  destruct (serve (actual i) (S (S (S d))) 0 [Row (i_key T_terms) (i_value T_terms)]) as [e|] eqn:Serve.
  all: destruct Answer as (ns & held & path & full & answer & Delivery);
    pose proof Delivery as (Cost & Step & End & Part & Safe & Same & Rest);
    pose proof (course_app _ _ _ _ _ _ _ _ _ _ _ (proj1 Call) (proj1 Step)) as Run;
    pose proof (keep_course _ _ _ _ _ Run ltac:(intros [Lost|Lost]; discriminate)) as Whole;
    exists es,events,saved,ns,held,path,full,answer;
    split; [exact Quiet|]; split; [exact Free|]; split; [exact Walk|]; split; [exact Call|];
    split; [exact Site|]; split; [exact Delivery|]; split;
    [eapply physical_join; [exact (physical_client _ _ _ Walk)|exact (physical_member _ _ _ _ _ Part)]|];
    split; [unfold requests in *; rewrite !flat_map_app,Quiet,Free; exact Same|];
    split; [exact Whole|]; split;
    [exact (Finish _ _ _ Whole (or_intror (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl)))))))|].
  - split.
    { exists (S (S (S d))),0,[Row (i_key T_terms) (i_value T_terms)].
      split; [apply asked_for; rewrite Cost; now left|exact Serve]. }
    refine (operand_ends i entry plan _ sigma own held _ F _ _ _ k K a r _ _ _ N (S n) ix f fw fs
      Low Fresh (proj1 (proj2 (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Builder)))
      Small Whole End _).
    cbn [snd ends]. apply pass_drop. apply pass_drop. apply resting.
  - apply builder_above; [apply builder_above; [exact Builder|lia]|lia].
Qed.

Definition conversion_delivery i entry plan head sigma own h ret k K a N n ix r f fw fs p rest d
    ds limits G St x es answer (done : closing) :=
  let stack := conversion_stack n k K in
  let L := read_heap a N n ix r f fw fs in
  let stop := operand_exit i entry plan head sigma own h ret (reading_stack f stack) L d answer k K a r in
  match answer with
  | Normal result =>
      (exists v U, result = RVal (operand_box true v) /\
         NativeKernelLinear.builder_at L a ds limits G r U /\
         NativeKernelLinearMembers.value_good ds limits G St x fw fs v U /\
         fill_converted i entry plan head sigma own h k K a N n ix r f fw fs p rest d v ds limits G U done) \/
      (exists err, result = RVal (operand_box false err) /\ core_error err /\
         stop (rejection_cost d err) (rejection_clock d err) (rejected_type (actual i) d err))
  | Thrown e => NativeCxxLogic.only_allocation e /\ caused (actual i) es e /\ stop [] d (Thrown e)
  end.

Lemma delivered_operand : forall i entry plan head sigma own h ret k K a N n ix r f fw fs p rest d
    ds limits G St x es answer done,
  let stack := conversion_stack (S n) k K in
  let L := read_heap a N (S n) ix r f fw fs in
  let target := (sigma,ends ret (reading_stack f stack) (State L d) answer) in
  let point := response_point (actual i) sigma own h ret (reading_stack f stack) answer 0 in
  a < S n -> S n < f -> fits_index ix -> (Z.of_nat (S r) < 4294967296)%Z ->
  operand_callback a (S n) p f (inspect_operand rest) ret ->
  through_call i entry (table_reply i plan) head target ->
  client_at i point target ->
  member_outcome i a ds limits G r (RClass C_Expression)
    (NativeKernelLinearMembers.value_good ds limits G St x fw fs) es L answer ->
  resumes i entry n done ->
  conversion_delivery i entry plan head sigma own h ret k K a N (S n) ix r f fw fs p rest d
    ds limits G St x es answer done.
Proof.
  intros * Low Fresh Fit Small Callback Run At Out Finish.
  destruct answer as [result|e].
  - destruct Out as [(v & U & -> & Model & Value)|(err & -> & Core & Level)].
    + left. exists v,U. split; [reflexivity|]. split; [exact Model|]. split; [exact Value|].
      change (client_at i (at_host i sigma own h (ret (RVal (operand_box true v))) (reading_stack f stack))
        (sigma,Running (ret (RVal (operand_box true v))) (reading_stack f stack) (State L d))) in At.
      unfold operand_box in At. unfold target in Run. cbn [ends] in Run.
      rewrite Callback in Run,At.
      exact (write_converted i entry plan head sigma own h k K a N n ix r f fw fs p rest d v ds limits G U done
        Low Fresh Fit Small Run At Model Finish).
    + right. exists err. split; [reflexivity|]. split; [exact Core|].
      refine (operand_ends i entry plan head sigma own h ret _ _ d _ k K a r _ _ _ N (S n) ix f fw fs
        Low Fresh Level Small Run At _).
      cbn [snd ends]. rewrite Callback. apply reject_operand. exact Core.
  - destruct Out as (Only & Cause & Level).
    split; [exact Only|]. split; [exact Cause|].
    refine (operand_ends i entry plan head sigma own h ret _ _ d _ k K a r _ _ _ N (S n) ix f fw fs
      Low Fresh Level Small Run At _). apply resting.
Qed.

(* Keep the original result and the caller's extended suffix on the
   very same recorded execution, with the same restriction of picks. *)
Definition operand_trace_by (resume : ltac:(let T := type of conversion_delivery in exact T))
    i entry plan head sigma own h k K a N n ix r f fw fs p ret rest
    ds limits G St x arg (done : closing) :=
  let stack := conversion_stack n k K in
  let L := read_heap a N n ix r f fw fs in
  let F := reading_stack f stack in
  let site := (sigma,Running (value_site a arg f ret) F (State L (S (S (S f))))) in
  forall policy, exists es tau M d result cell,
    let R := read_heap a M n ix r f fw fs in
    let final := (tau, ends ret F (State R d) result) in
    let held := replaced a cell d h in
    let point := response_point (actual i) tau own held ret F result 0 in
    let picks := combine_turns site plan policy in
    through_call i site (table_reply i policy) es final /\
    through_call i entry (table_reply i picks) (head ++ es) final /\
    client_at i point final /\ (exists v, R = update a v L) /\ S (S (S f)) <= d /\
    done picks (head ++ es) final /\
    resume i entry picks (head ++ es) tau own held ret k K a M n ix r f fw fs p rest d
      ds limits G St x es result done.

Definition operand_trace := operand_trace_by conversion_delivery.

Lemma operand_values : forall i entry plan head sigma own h k K a N n ix r f fw fs p ret rest
    ds limits G St x arg done,
  let stack := conversion_stack (S n) k K in
  let L := read_heap a N (S n) ix r f fw fs in
  let F := reading_stack f stack in
  let args := [RLoc arg;RLoc (at_cell (S f))] in
  a < S n -> S n < f -> fits_index ix -> (Z.of_nat (S r) < 4294967296)%Z ->
  operand_callback a (S n) p f (inspect_operand rest) ret ->
  resumes i entry n done ->
  member_result i entry head plan sigma own h L (S (S (S f))) a call_value args ret F
    ds limits G r (RClass C_Expression) (NativeKernelLinearMembers.value_good ds limits G St x fw fs) done ->
  operand_trace i entry plan head sigma own h k K a N (S n) ix r f fw fs p ret rest ds limits G St x arg done.
Proof.
  intros * Low Fresh Fit Small Callback Finish Reply policy.
  destruct (Reply policy) as (es & tau & H & d & result & cell & Local & Full & At & Store & Later & Out & End).
  destruct (operand_update a N (S n) ix r f fw fs H Low Fresh Store) as (M & ->).
  exists es,tau,M,d,result,cell.
  split; [exact Local|]. split; [exact Full|]. split; [exact At|]. split; [exact Store|].
  split; [exact Later|]. split; [exact End|].
  refine (delivered_operand i entry _ _ tau own _ ret k K a M n ix r f fw fs p rest d ds limits G St x es
    result done Low Fresh Fit Small Callback Full At Out Finish).
Qed.

(* Each policy is restricted at the two actual source calls, first at
   type_of and again at the recursive value call.  The bounds on ix
   come from the already registered entry of Builder::variable. *)
Definition conversion_trace_by (resume : ltac:(let T := type of operand_trace in exact T))
    i origin pre base sigma own h k K M n a ix p w s x fuel
    pending D m slot gen vt cq gq t dt g A B method j ds limits G St close :=
  let c := convert_entry a ix p k in let first := at_host i sigma own h c K in
  let entry := (sigma,Running c K (State M n)) in let stack := conversion_stack n k K in
  let done := convert_done i origin pre base sigma own h k K M n a ix p w s x ds limits G fuel St close in
  (fuel = 0 /\ at_limit i entry (first,[]) own done) \/
  exists r N rest call pc q addr pl operand head events saved,
    let frame := conversion_frame a N n ix (S r) in let L := memory frame in
    let cmd := Invoke type_of_call (convert_inputs pc q addr (List.length G) operand pl) call in
    let site := (sigma,Running cmd stack (State L (S (next frame)))) in
    let point := at_host i sigma own saved cmd stack in
    fuel = S r /\ kernel_function 448 =
      Some (conversion_method type_of_call (inspect_source (inspect_operand rest))) /\
    source_callback a n p (inspect_source (inspect_operand rest)) call /\
    host_walk first events point /\ requests events = requests head /\
    through_call i entry (table_reply i base) head site /\ client_at i point site /\
    forall policy, exists fs tau f answer held,
      let target := (tau,ends call stack (State L f) answer) in
      let final := response_point (actual i) tau own held call stack answer 0 in
      let picks := combine_turns site base policy in
      through_call i site (table_reply i policy) fs target /\
      through_call i entry (table_reply i picks) (head ++ fs) target /\
      client_at i final target /\ done picks (head ++ fs) target /\
      match answer with
      | Normal v =>
        let stop := type_exit i entry picks (head ++ fs) tau own held (call v) k K a N n ix r f in
        (exists err, v = RVal (source_box false err) /\ core_error err /\
          stop (rejection_cost f err) (rejection_clock f err) (rejected_type (actual i) f err)) \/
        (exists ty, v = RVal (accepted_type ty) /\ Typing.type_of (signature_of ds) G x = Some ty /\
          match ty with
          | Syntax.TInt fw sign =>
              exists cl ret es path ready,
                let arg := first_operand p cl in let body := value_site a arg f ret in
                let context := reading_stack f stack in
                let P := read_heap a N n ix r f fw sign in let trace := (head ++ fs) ++ es in
                host_walk final path (at_host i tau own ready body context) /\
                requests path = requests es /\ operand_callback a n p f (inspect_operand rest) ret /\
                carrying i entry picks trace tau own ready body context P (S (S (S f)))
                  a pending D m slot gen vt cq gq t dt g A B method j /\
                NativeKernelLinear.builder_at P a ds limits G r St /\
                fetch P arg = Some (enc_of_term x) /\ root arg <> a /\
                fetch P (at_cell (S f)) = Some (type_value fw sign) /\ S f <> a /\
                fetch P p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w s [x]) /\
                resume i entry picks trace tau own ready k K a N n ix r f fw sign p ret rest
                  ds limits G St x arg done
          | _ => stop (diagnostic_cost (S f) require_integer) (diagnostic_clock (actual i) (S f) require_integer)
              (integer_failure (actual i) f)
          end)
      | Thrown e => NativeCxxLogic.only_allocation e /\ caused (actual i) fs e /\
          conversion_unwind i origin ((pre ++ head) ++ fs) picks tau own held f e a N n ix r k K
      end.

Definition conversion_trace := conversion_trace_by operand_trace.

Theorem conversion_writes : forall i origin pre base sigma own h k K M n a ix p w s x fuel
    pending D m slot gen vt cq gq t dt g A B method j ds limits G St close,
  ix < List.length (Linear.svars St) ->
  conversion_visit i origin pre base sigma own h k K M (S n) a ix p w s x fuel
    pending D m slot gen vt cq gq t dt g A B method j ds limits G St close ->
  conversion_operand i origin pre base sigma own h k K M (S n) a ix p w s x fuel
    pending D m slot gen vt cq gq t dt g A B method j ds limits G St close ->
  conversion_trace i origin pre base sigma own h k K M (S n) a ix p w s x fuel
    pending D m slot gen vt cq gq t dt g A B method j ds limits G St close.
Proof.
  intros * Bound (U & Finish & Low & Small & _ & _ & _ & Model & _)
    [(-> & Limit)|(r & N & tail & call & pc & q & addr & pl & operand & head & events & saved &
      -> & _ & Decl & Came & Cost & Paid & Prefix & Run & At & _ & All)].
  - left. exact (conj eq_refl Limit).
  - right. destruct (converted_site _ Decl) as (rest & ->).
    assert (Fit : fits_index ix).
    { exact (NativeKernelLinearMembers.state_index_fits _ _
        (NativeKernelLinearConstraints.builder_state_fits _ _ _ _ _ _ _ Model) Bound). }
    exists r,N,rest,call,pc,q,addr,pl,operand,head,events,saved.
    split; [reflexivity|]. split; [exact Decl|]. split; [exact Came|]. split; [exact Prefix|].
    split; [now rewrite Cost,Paid|]. split; [exact Run|]. split; [exact At|].
    intro policy. destruct (All policy) as (fs & tau & f & answer & held & Local & Through & _ &
      End & Later & Last & Seen).
    exists fs,tau,f,answer,held. split; [exact Local|]. split; [exact Through|]. split; [exact End|].
    split; [exact Last|]. destruct answer as [v|e]; [|exact Seen].
    destruct Seen as [(err & -> & Core & Exit)|(ty & -> & _ & T_of & Next)].
    { left. exists err. exact (conj eq_refl (conj Core Exit)). }
    right. exists ty. split; [reflexivity|]. split; [exact T_of|].
    destruct ty as [fw sign|name projections|element size|format]; [|exact Next|exact Next|exact Next].
    destruct Next as (cl & ret & es & path & ready & Quiet & Free & Walk & Callback & Carrier & Builder &
      Term & Apart & From & New & Prim & Reply).
    exists cl,ret,es,path,ready.
    split; [exact Walk|]. split; [now rewrite Quiet,Free|]. split; [exact Callback|]. split; [exact Carrier|]. split; [exact Builder|].
    split; [exact Term|]. split; [exact Apart|]. split; [exact From|]. split; [exact New|]. split; [exact Prim|].
    assert (Fresh : S n < f) by (change (S (S (S (S (S n)))) <= f) in Later; lia).
    exact (operand_values i _ _ _ tau own ready k K a N n ix r f fw sign p ret rest
      ds limits G St x _ _ Low Fresh Fit Small Callback Finish Reply).
Qed.
