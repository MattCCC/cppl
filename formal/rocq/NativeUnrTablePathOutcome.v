(* Synchronize source calls with the state transitions in Linear.
   The policy is the one used by the physical registration path. *)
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
  NativeKernelLinearValueModel NativeKernelLinearConversion NativeKernelLinearTranslation.
From CppL Require Import NativeUnrTablePathRank NativeUnrTablePathConversion NativeUnrTablePathReturn.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP).
Local Abbreviation active n ix M :=
  (State ((n%nat,Cell 1 (enc_expression [(ix,1%Z)] 0)) :: M) (S (S (S n%nat)))).

Lemma reported_wp : forall E id args s P t r Q F,
  reports E (Invoke id args) s P t r ->
  NativeCxxLogic.wp (kernel (NativeUnrRun.choosing_as E) id args) Q F s ->
  match r with Normal v => Q t v | Thrown e => F t e end.
Proof.
  intros * Run ([u v|u e| |] & (n & Stop) & Post); try contradiction.
  all: pose proof (NativeUnrTableStack.invoke_body _ _ _ _ _ _ _ _ _ (Run Return [])) as Report;
    destruct (leads_run _ _ _ _ _ _ Report) as (es & Steps & _).
  - pose proof (NativeUnrTableStack.kernel_body_runs E id args n s u (Normal v)
      (Stop n (le_n n))) as Evaluated.
    destruct (leads_ends _ _ _ _ _ _ Evaluated _ _ Steps) as [Eq _].
    destruct r; cbn [NativeUnrTableStack.returned] in Eq; [now injection Eq as -> ->|discriminate].
  - pose proof (NativeUnrTableStack.kernel_body_runs E id args n s u (Thrown e)
      (Stop n (le_n n))) as Evaluated.
    destruct (leads_ends _ _ _ _ _ _ Evaluated _ _ Steps) as [Eq _].
    destruct r; cbn [NativeUnrTableStack.returned] in Eq; [discriminate|now injection Eq as -> ->].
Qed.

Definition bound_post a ds L G budget St ix w s M r :=
  match r with
  | Normal v => (v = accepted VUnit /\ NativeKernelLinear.builder_at M a ds L G budget
                  (Linear.bound St (Linear.evar ix) w s)) \/
                (exists err, v = rejected err /\ core_error err /\ NativeKernelLinear.level_at M a budget)
  | Thrown _ => NativeKernelLinear.level_at M a budget
  end.

Lemma bound_outcome : forall i base sigma entry M f K a k ty ix w s es tau u r ds L G fuel St,
  NativeCxxLogic.below f M -> NativeKernelLinear.builder_at M a ds L G fuel St ->
  fetch M ty = Some (type_value w s) -> root ty <> a ->
  Syntax.int_ty_ok w s = true -> fits_index ix ->
  (match w with
   | 0 => requests es = [] /\ u = active f ix M /\ r = Normal (accepted VUnit)
   | S _ => nested_terms i base sigma entry M f K a k ty ix es (tau,ends k K u r) /\
            bound_report i base M f a ty ix u r
   end) ->
  bound_post a ds L G fuel St ix w s (memory u) r.
Proof.
  intros * Low Builder Ty Apart OK Fit Done.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as [fields Obj].
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj Low) as Earlier. change (a < f) in Earlier.
  set (N := memory (active f ix M)).
  assert (Model : NativeKernelLinear.builder_at N a ds L G fuel St).
  { eapply NativeKernelLinearConstraints.builder_at_extends; [exact Builder|].
    unfold N. cbn [memory]. eapply NativeCxxLogic.extends_cons; [apply NativeCxxLogic.extends_refl|exact Low|apply le_n]. }
  destruct w as [|w].
  { destruct Done as (_ & -> & ->). left. exact (conj eq_refl Model). }
  destruct Done as [_ Run].
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Ty Low) as Before.
  assert (Expression : NativeKernelLinear.expression_at N a (RLoc (at_cell f)) (Linear.evar ix)).
  { exists [(ix,1%Z)],0%Z. split; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|].
    split; [change (f <> a); lia|]. split.
    - exact (NativeKernelLinearTranslation.same_equiv _ _ _ (NativeKernelLinearVariable.evar_same ix)).
    - split; [exact (NativeKernelLinearVariable.evar_rows_fit _ Fit)|unfold fits_wide; lia]. }
  assert (Held : fetch N ty = Some (type_value (S w) s)).
  { unfold N. cbn [memory]. rewrite NativeCxxLogic.fetch_there; [exact Ty|lia]. }
  assert (Below : NativeCxxLogic.below (S (S (S f))) N).
  { unfold N. cbn [memory]. apply NativeCxxLogic.below_cons; [eapply NativeCxxLogic.below_later; [exact Low|lia]|lia]. }
  set (E := replying (environment i) (table_reply i base)).
  pose proof (NativeKernelLinearConstraints.bound_at ds L G N (S (S (S f))) a fuel St
    (RLoc (at_cell f)) (Linear.evar ix) (RLoc ty) (S w) s (NativeUnrRun.choosing_as E)
    Below ltac:(lia) Model Expression Held Apart OK) as Method.
  pose proof (reported_wp _ _ _ _ _ _ _ _ _ Run Method) as Post.
  destruct r as [v|e].
  - destruct Post as (cell & _ & _ & [(v' & U & -> & Next & -> & ->)|Bad]).
    + left. exact (conj eq_refl Next).
    + right. exact Bad.
  - destruct Post as (cell & _ & _ & _ & Level). exact Level.
Qed.

(* The call may recurse through the other Builder methods. Keep the
   actual picks and the active caller, including a rejected result and
   an allocation failure that unwinds this stack. *)
Definition member_outcome i a ds L G budget ty (post : value -> Linear.state -> Prop) es M r :=
  match r with
  | Normal v =>
      (exists x U, v = RVal (VExp ty (RClass C_CoreError) true x) /\ NativeKernelLinear.builder_at M a ds L G budget U /\ post x U) \/
      (exists err, v = RVal (VExp ty (RClass C_CoreError) false err) /\ core_error err /\ NativeKernelLinear.level_at M a budget)
  | Thrown e => NativeCxxLogic.only_allocation e /\ caused (actual i) es e /\ NativeKernelLinear.level_at M a budget
  end.

Definition member_result i origin prefix base sigma own held M n a id args k K ds L G budget ty post (close : closing) :=
  let entry := (sigma,Running (Invoke id (RLoc (at_cell a) :: args) k) K (State M n)) in
  forall policy, exists es tau N d r cl,
    let target := (tau,ends k K (State N d) r) in
    let response := response_point (actual i) tau own (replaced a cl d held) k K r 0 in
    through_call i entry (table_reply i policy) es target /\
    through_call i origin (table_reply i (combine_turns entry base policy)) (prefix ++ es) target /\
    client_at i response target /\
    (exists cell, N = update a cell M) /\ n <= d /\
    member_outcome i a ds L G budget ty post es N r /\
    close (combine_turns entry base policy) (prefix ++ es) target.

Lemma project_member : forall i origin prefix base sigma own held M n a id args k K ds L G budget ty (post : value -> Linear.state -> Prop) St stamp close,
  let c := Invoke id (RLoc (at_cell a) :: args) k in
  let entry := (sigma,Running c K (State M n)) in
  through_call i origin (table_reply i base) prefix entry ->
  client_at i (at_host i sigma own held c K) entry ->
  NativeKernelLinear.builder_at M a ds L G budget St ->
  resumes i origin stamp close -> In (S stamp) (NativeUnrBufferStack.automatics K) ->
  (forall E, NativeKernelLinear.member_call_at ds L G (NativeUnrRun.choosing_as E)
    id args M n a budget ty post) ->
  member_result i origin prefix base sigma own held M n a id args k K ds L G budget ty post close.
Proof.
  intros * Before At Builder Finish Slot Method policy.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as [fields Obj].
  set (pi := table_reply i policy).
  set (E := replying (environment i) pi).
  destruct (Method E) as ([[N d] v|[N d] e| |] & (depth & Stop) & Result); try contradiction.
  - destruct Result as (cell & Put & Later & Good).
    pose proof (evaluated_report E id (RLoc (at_cell a) :: args) depth (State M n)
      (State N d) (Normal v) (Stop depth (le_n depth))) as Report.
    destruct (project_call i pi sigma own held id _ k K M n _ a _ _ N d _ At Obj (ex_intro _ cell Put) Later Report)
      as (es & tau & cl & _ & Run & Back).
    exists es,tau,N,d,(Normal v),cl. split; [exact Run|].
    pose proof (join_same _ _ _ _ _ _ _ _ Before Run ltac:(intros [Lost|Lost]; discriminate)) as Whole.
    split; [exact Whole|]. split; [exact Back|]. split; [now exists cell|]. split; [exact Later|].
    split; [|exact (Finish _ _ _ Whole Slot)].
    exact Good.
  - destruct Result as (cell & Put & Later & Storage & Level).
    pose proof (evaluated_report E id (RLoc (at_cell a) :: args) depth (State M n)
      (State N d) (Thrown e) (Stop depth (le_n depth))) as Report.
    destruct (project_call i pi sigma own held id _ k K M n _ a _ _ N d _ At Obj (ex_intro _ cell Put) Later Report)
      as (es & tau & cl & Charge & Run & Back).
    exists es,tau,N,d,(Thrown e),cl. split; [exact Run|].
    pose proof (join_same _ _ _ _ _ _ _ _ Before Run ltac:(intros [Lost|Lost]; discriminate)) as Whole.
    split; [exact Whole|]. split; [exact Back|]. split; [now exists cell|]. split; [exact Later|].
    split; [|exact (Finish _ _ _ Whole Slot)].
    split; [exact Storage|]. split; [|exact Level].
    destruct (Charge e eq_refl Storage) as (c' & j & ns & In & Fault).
    exists c',j,ns. exact (conj (asked_for _ _ _ _ In) Fault).
Qed.

Definition unit_outcome i a ds L G budget (post : Linear.state -> Prop) es M r :=
  match r with
  | Normal v =>
      (exists U, v = accepted VUnit /\ NativeKernelLinear.builder_at M a ds L G budget U /\ post U) \/
      (exists err, v = rejected err /\ core_error err /\ NativeKernelLinear.level_at M a budget)
  | Thrown e => NativeCxxLogic.only_allocation e /\ caused (actual i) es e /\ NativeKernelLinear.level_at M a budget
  end.

Definition unit_response i origin prefix base sigma own held M n a id args k K ds L G budget post (close : closing) :=
  let entry := (sigma,Running (Invoke id (RLoc (at_cell a) :: args) k) K (State M n)) in
  forall policy, exists es tau N d r cl,
    let target := (tau,ends k K (State N d) r) in
    let response := response_point (actual i) tau own (replaced a cl d held) k K r 0 in
    through_call i entry (table_reply i policy) es target /\
    through_call i origin (table_reply i (combine_turns entry base policy)) (prefix ++ es) target /\
    client_at i response target /\
    (exists cell, N = update a cell M) /\ n <= d /\
    unit_outcome i a ds L G budget post es N r /\
    close (combine_turns entry base policy) (prefix ++ es) target.

Lemma member_response : forall i origin prefix base sigma own held M n a id args k K ds L G budget (post : Linear.state -> Prop) St stamp close,
  let c := Invoke id (RLoc (at_cell a) :: args) k in
  let entry := (sigma,Running c K (State M n)) in
  through_call i origin (table_reply i base) prefix entry ->
  client_at i (at_host i sigma own held c K) entry ->
  NativeKernelLinear.builder_at M a ds L G budget St ->
  resumes i origin stamp close -> In (S stamp) (NativeUnrBufferStack.automatics K) ->
  (forall E, NativeKernelLinear.member_call_at ds L G (NativeUnrRun.choosing_as E)
    id args M n a budget RUnit (fun v U => v = VUnit /\ post U)) ->
  unit_response i origin prefix base sigma own held M n a id args k K ds L G budget post close.
Proof.
  intros * Before At Builder Finish Slot Method policy.
  destruct (project_member i origin prefix base sigma own held M n a id args k K ds L G budget
    RUnit (fun v U => v = VUnit /\ post U) St stamp close Before At Builder Finish Slot Method policy)
    as (es & tau & N & d & r & cl & Run & Whole & Back & Put & Later & Good & Done).
  exists es,tau,N,d,r,cl.
  split; [exact Run|]. split; [exact Whole|]. split; [exact Back|]. split; [exact Put|].
  split; [exact Later|]. split; [|exact Done]. destruct r as [v|e]; [|exact Good].
  destruct Good as [(x & U & -> & Next & -> & Progress)|Bad].
  - left. exists U. exact (conj eq_refl (conj Next Progress)).
  - right. exact Bad.
Qed.

Definition conversion_post ds limits G St ix w s x :=
  NativeKernelLinear.eventually (fun l =>
    Linear.define_conversion (signature_of ds) (body_of ds) G (S (max_term_depth limits)) l St ix w s x).
Definition division_post ds limits G St w s x y :=
  NativeKernelLinear.eventually (fun l =>
    Linear.define_division (signature_of ds) (body_of ds) G (S (max_term_depth limits)) l St w s x y).

Lemma pointed_builder : forall H d a b cl ds limits G fuel St op w s xs,
  let p := prim_at (at_cell b) (generation cl) in
  let N := (d,Cell 0 (VPtr (Some p))) :: H in
  NativeCxxLogic.below d H ->
  NativeKernelLinear.builder_at H a ds limits G fuel St ->
  fetch H (at_cell b) = Some (enc_of_term (Syntax.Prim op w s xs)) ->
  lookup b H = Some cl ->
  NativeKernelLinear.builder_at N a ds limits G fuel St /\
  root p <> a /\ fetch N p = Some (NativeKernelLinear.enc_prim op w s xs).
Proof.
  intros * Below Old Term Look. split.
  - eapply NativeKernelLinearConstraints.builder_at_extends; [exact Old|].
    unfold N. eapply NativeCxxLogic.extends_cons; [apply NativeCxxLogic.extends_refl|exact Below|apply le_n].
  - split.
    + destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Old) as [fields Obj].
      change (b <> a). intros ->. rewrite Obj in Term. discriminate Term.
    + unfold N. rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ (Below _ _ Look)).
      unfold p, prim_at. eapply NativeCxxLogic.fetch_extend with
        (v := VAlt 3 (NativeKernelLinear.enc_prim op w s xs)); [exact Look| |reflexivity].
      eapply NativeCxxLogic.fetch_member; [exact Term|rewrite NativeKernelTrees.enc_term_prim; reflexivity].
Qed.

Lemma conversion_response : forall i origin pre base sigma own saved N n K a ix p k w s x ds limits G fuel St stamp close,
  let call := convert_entry a ix p k in let site := (sigma,Running call K (State N n)) in
  through_call i origin (table_reply i base) pre site ->
  client_at i (at_host i sigma own saved call K) site ->
  NativeKernelLinear.builder_at N a ds limits G fuel St ->
  fetch N p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w s [x]) -> root p <> a ->
  fits_index ix -> ix < List.length (Linear.svars St) ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits x ->
  resumes i origin stamp close -> In (S stamp) (NativeUnrBufferStack.automatics K) ->
  unit_response i origin pre base sigma own saved N n a convert_index_call [RVal (V_index ix);RLoc p] k K
    ds limits G fuel (conversion_post ds limits G St ix w s x) close.
Proof.
  intros * Before At Model Prim Apart Fit Index OK X Finish Slot.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as [fields Obj].
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj Low) as Older.
  eapply member_response; [exact Before|exact At|exact Model|exact Finish|exact Slot|].
  intro E. exact (NativeKernelLinearLevels.conversion_at ds limits G (NativeUnrRun.choosing_as E)
    NativeKernelCheckRefinement.type_of_ok NativeKernelCheckRefinement.normalizer fuel
    N n a St (RVal (V_index ix)) ix (RLoc p) w s x Low Older Model eq_refl I Fit Index Prim Apart OK X).
Qed.

Lemma division_response : forall i origin pre base sigma own saved N n K a p k op w s x y ds limits G fuel St stamp close,
  let call := division_entry a p k in let site := (sigma,Running call K (State N n)) in
  through_call i origin (table_reply i base) pre site ->
  client_at i (at_host i sigma own saved call K) site ->
  NativeKernelLinear.builder_at N a ds limits G fuel St ->
  fetch N p = Some (NativeKernelLinear.enc_prim op w s [x;y]) -> root p <> a ->
  (op = Syntax.OQuot \/ op = Syntax.ORem) -> Syntax.int_ty_ok w s = true ->
  NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y ->
  resumes i origin stamp close -> In (S stamp) (NativeUnrBufferStack.automatics K) ->
  unit_response i origin pre base sigma own saved N n a 449 [RLoc p] k K
    ds limits G fuel (division_post ds limits G St w s x y) close.
Proof.
  intros * Before At Model Prim Apart Ops OK X Y Finish Slot.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as [fields Obj].
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj Low) as Older.
  eapply member_response; [exact Before|exact At|exact Model|exact Finish|exact Slot|].
  assert (Divide : Linear.is_division op = true) by (destruct Ops as [->| ->]; reflexivity).
  intro E. exact (NativeKernelLinearLevels.division_at ds limits G (NativeUnrRun.choosing_as E)
    NativeKernelCheckRefinement.type_of_ok NativeKernelCheckRefinement.normalizer fuel
    N n a St (RLoc p) op w s x y Low Older Model Divide Prim Apart OK X Y).
Qed.
