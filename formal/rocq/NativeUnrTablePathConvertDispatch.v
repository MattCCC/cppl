(* Continue from the actual registered conversion. The validity of the
   target comes from the registered variable and the source type from
   the value reply. Neither argument is supplied by the dispatcher. *)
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
From CppL Require Import NativeUnrTablePathConverted NativeUnrTablePathRangeInsert NativeUnrTablePathRanges
  NativeUnrTableStaticTypes.
From CppL Require Semantics.
From CppL Require Import NativeUnrTablePathConvertTarget.
From CppL Require NativeKernelLinearTranslation.
From CppL Require Import NativeUnrTablePathConvertEqual NativeUnrTablePathConvertInsert
  NativeUnrTablePathRangeWrite.
From CppL Require NativeKernelLinearWrap.
From CppL Require Import NativeUnrTablePathConvertLift NativeUnrTablePathConvertMachine.
From CppL Require Import NativeUnrTablePathWrapEntry NativeUnrTablePathWrapFinish
  NativeUnrTablePathFloorReturn NativeUnrTablePathEqualityCall.
From CppL Require LinearConsistency.
Import BodySteps.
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

Definition result_clock d := S (S (S (S d))).
Definition target_clock d w fw := match w,fw with 0,S _ => S (result_clock d) | _,_ => result_clock d end.
(* The generic conversion lemmas can also be used before the input term
   or the translated expression is known. At the registered call both
   facts follow from the visit and value reply, leaving no condition. *)
Definition wrap_inputs a p x U expr :=
  NativeKernelTrees.term_fits x /\ root p <> a /\ Linear.bounded (List.length (Linear.svars U)) expr.
Definition machine_route (post : Prop -> Prop)
    i entry plan head sigma own h k K a N n ix r f fw fs d v p next w sign x expr
    ds limits G U (done : closing) :=
  let stack := conversion_stack n k K in
  let L := read_heap a N n ix r f fw fs in let M := completed_heap L ix d v in
  let F := operand_stack f d stack in
  let first := at_host i sigma own h (converted_tail a n p f d next) F in
  exists body rest es events held,
    let cmd := machine_next a n p f d body rest w sign fw fs in
    let node := at_host i sigma own held cmd F in
    let s := machine_store (State M (result_clock d)) w sign fw fs in
    let site := (sigma,Running cmd F s) in let trace := head ++ es in
    next = inspect_machine body rest /\ requests es = [] /\ requests events = [] /\
    host_walk first events node /\ through_call i entry (table_reply i plan) trace site /\
    client_at i node site /\ done plan trace site /\
    match fw with
    | 0 => cmd = wrap_code a n p f d body rest /\
        post (completed_wrap i entry plan trace sigma own held k K a N n ix r f fs d v p body rest
          (result_clock d) w sign x expr ds limits G U done)
    | S _ => if covers_min w sign fw fs && covers_max w sign fw fs then
        ranges_to_equal i entry plan trace sigma own held k K a N n ix r f fw fs d v p (NativeCxxValue.next s)
          expr ds limits G U done true
      else cmd = converted_tail a n p f d rest /\
        post (bounded_wrap i entry plan trace sigma own held k K a N n ix r f fw fs d v p rest
          (NativeCxxValue.next s) w sign x expr ds limits G U done)
    end.

Definition target_by (post : Prop -> Prop)
    i entry plan head sigma own h k K a N n ix r f fw fs d v p rest w sign x expr
    ds limits G U (done : closing) :=
  let stack := conversion_stack n k K in
  let L := read_heap a N n ix r f fw fs in let M := completed_heap L ix d v in
  let F := operand_stack f d stack in
  let first := at_host i sigma own h (converted_tail a n p f d rest) F in
  exists next es events held,
    let cmd := conversion_next a n p f d next w fw fs in
    let node := at_host i sigma own held cmd F in
    let c := target_clock d w fw in let site := (sigma,Running cmd F (State M c)) in
    let trace := head ++ es in
    rest = inspect_target next /\ requests es = [] /\ requests events = [] /\
    host_walk first events node /\ through_call i entry (table_reply i plan) trace site /\
    client_at i node site /\ done plan trace site /\
    Syntax.int_ty_ok w sign = true /\ Syntax.int_ty_ok fw fs = true /\
    NativeKernelLinear.builder_at M a ds limits G r U /\
    fetch M p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w sign [x]) /\
    fetch M (at_cell (S f)) = Some (type_value fw fs) /\ operand_is v expr /\
    match w,fw with
    | 0,0 => equal_delivery i entry plan trace sigma own held k K a N n ix r f fw fs d v p c expr
        ds limits G U done
    | 0,S _ => ranges_to_equal i entry plan trace sigma own held k K a N n ix r f fw fs d v p c expr
        ds limits G U done false
    | S _,_ => cmd = converted_tail a n p f d next /\
        machine_route post i entry plan trace sigma own held k K a N n ix r f fw fs d v p next w sign x expr
          ds limits G U done
    end.

Theorem inspect_under : forall (post : Prop -> Prop)
    i entry plan head sigma own h k K a N n ix r f fw fs d v p rest w sign x expr
    ds limits G U done,
  let stack := conversion_stack (S n) k K in
  let L := read_heap a N (S n) ix r f fw fs in let M := completed_heap L ix d v in
  let F := operand_stack f d stack in let cmd := converted_tail a (S n) p f d rest in
  let site := (sigma,Running cmd F (State M (result_clock d))) in
  a < S n -> S n < f -> S f < d -> (Z.of_nat (S r) < 4294967296)%Z -> fits_index ix ->
  kernel_function 448 =
    Some (conversion_method type_of_call (inspect_source (inspect_operand rest))) ->
  operand_is v expr -> Syntax.int_ty_ok w sign = true -> Syntax.int_ty_ok fw fs = true ->
  fetch L p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w sign [x]) -> root p < d ->
  NativeKernelLinear.builder_at M a ds limits G r U ->
  through_call i entry (table_reply i plan) head site ->
  client_at i (at_host i sigma own h cmd F) site ->
  resumes i entry n done ->
  (forall R : Prop, (wrap_inputs a p x U expr -> R) -> post R) ->
  target_by post i entry plan head sigma own h k K a N (S n) ix r f fw fs d v p rest w sign x expr
    ds limits G U done.
Proof.
  intros * Low Fresh Old Small Fit Decl Value OK Valid Prim Older Model Before At Finish Discharge.
  destruct (target_site _ Decl) as (next & ->).
  assert (Term : fetch M p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w sign [x])).
  { unfold M,completed_heap,operand_store. rewrite !NativeCxxLogic.fetch_there by lia. exact Prim. }
  assert (Target : fetch M (target_place p) = Some (type_value w sign)).
  { eapply NativeCxxLogic.fetch_member; [exact Term|reflexivity]. }
  assert (From : fetch M (at_cell (S f)) = Some (type_value fw fs)).
  { unfold M,completed_heap,operand_store. rewrite !NativeCxxLogic.fetch_there by (cbn [root at_cell]; lia).
    exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
  pose proof (target_passage (actual i) a (S n) p f d next (State M (result_clock d)) F
    w sign fw fs Target From OK Valid) as Text.
  assert (Clock : next_store (State M (result_clock d)) w fw = State M (target_clock d w fw))
    by (destruct w,fw; reflexivity).
  rewrite Clock in Text.
  set (after := conversion_next a (S n) p f d next w fw fs).
  destruct (client_progress i entry head plan sigma own h cmd F M (result_clock d) (fun _ => after)
    F (State M (target_clock d w fw)) (Normal (RVal VUnit)) [] Before At Text)
    as (es & events & held & Free & Paid & Walk & Through & Ready).
  exists next,es,events,held. split; [reflexivity|]. split; [exact Free|]. split; [exact Paid|].
  split; [exact Walk|]. split; [exact Through|]. split; [exact Ready|].
  split; [exact (Finish _ _ _ Through
    (or_intror (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl)))))))|].
  split; [exact OK|]. split; [exact Valid|]. split; [exact Model|]. split; [exact Term|].
  split; [exact From|]. split; [exact Value|].
  destruct w as [|w].
  2: { split; [reflexivity|].
    destruct (machine_site _ Decl) as (body & rest & ->).
    pose proof (NativeKernelLinearConstraints.type_machine _ _ OK (Nat.neq_succ_0 _)) as Width.
    pose proof (machine_suffix (actual i) a (S n) p f d body rest (State M (result_clock d)) F
      (S w) sign fw fs Target From Width Valid) as Steps.
    set (last := machine_next a (S n) p f d body rest (S w) sign fw fs).
    set (u := machine_store (State M (result_clock d)) (S w) sign fw fs).
    destruct (client_progress i entry (head ++ es) plan sigma own held after F M (result_clock d)
      (fun _ => last) F u (Normal (RVal VUnit)) [] Through Ready Steps)
      as (ns & path & final & No & Quiet & Passed & Advanced & Live).
    exists body,rest,ns,path,final. split; [reflexivity|]. split; [exact No|]. split; [exact Quiet|].
    split; [exact Passed|]. split; [exact Advanced|]. split; [exact Live|].
    split; [exact (Finish _ _ _ Advanced
      (or_intror (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl)))))))|].
    destruct fw as [|fw].
    { split; [reflexivity|]. apply Discharge. intros (Good & Apart & Bounded).
      refine (finish_no_limits i entry plan ((head ++ es) ++ ns) sigma own final k K a N (S n) ix r f fs d v p
        body rest (result_clock d) (S w) sign x expr ds limits G U done Low Fresh ltac:(lia) Small Model Live _).
      exact (without_limits i entry plan ((head ++ es) ++ ns) sigma own final k K a N n ix r f fs d v p
        body rest (result_clock d) (S w) sign x expr ds limits G U done Decl ltac:(lia) Fit Value
        OK Width Good Apart Bounded Term Model Advanced Live Finish). }
    unfold last,u,machine_next,machine_store in Advanced,Live |- *.
    destruct (covers_min (S w) sign (S fw) fs && covers_max (S w) sign (S fw) fs) eqn:Inside.
    2: { split; [reflexivity|]. apply Discharge. intros (Good & Apart & Bounded).
      pose proof (NativeKernelLinearConstraints.type_machine _ _ Valid (Nat.neq_succ_0 _)) as Source.
      unfold within_clock in Advanced,Live |- *.
      destruct (covers_min (S w) sign (S fw) fs);
        exact (run_bounds i entry plan ((head ++ es) ++ ns) sigma own final k K a N n ix r f (S fw) fs d v p
          body rest _ (S w) sign x expr ds limits G U done Decl Low Fresh ltac:(lia) Small Fit Value
          OK Width Source Good Apart Bounded Term From Model Advanced Live Finish). }
    unfold within_clock in Advanced,Live |- *.
    rewrite (proj1 (proj1 (andb_true_iff _ _) Inside)) in Advanced,Live |- *.
    exact (ranges_equality i entry plan ((head ++ es) ++ ns) sigma own final k K a N n ix r f (S fw) fs d v p
      _ expr ds limits G U done true Low Fresh ltac:(lia) Small Fit Value Valid Model Advanced Live Finish). }
  destruct fw as [|fw].
  - exact (equality_return i entry plan (head ++ es) sigma own held k K a N n ix r f 0 fs d v p
      _ expr ds limits G U done Low Fresh ltac:(lia) Small Fit Value Model Through Ready Finish).
  - exact (ranges_equality i entry plan (head ++ es) sigma own held k K a N n ix r f (S fw) fs d v p
      _ expr ds limits G U done false Low Fresh ltac:(lia) Small Fit Value Valid Model Through Ready Finish).
Qed.

Definition target_route i entry plan head sigma own h k K a N n ix r f fw fs d v p rest w sign x expr
    ds limits G U done :=
  target_by (fun R => wrap_inputs a p x U expr -> R)
    i entry plan head sigma own h k K a N n ix r f fw fs d v p rest w sign x expr
    ds limits G U done.

Theorem inspect_conversion : forall i entry plan head sigma own h k K a N n ix r f fw fs d v p rest w sign x expr
    ds limits G U done,
  let stack := conversion_stack (S n) k K in
  let L := read_heap a N (S n) ix r f fw fs in let M := completed_heap L ix d v in
  let F := operand_stack f d stack in let cmd := converted_tail a (S n) p f d rest in
  let site := (sigma,Running cmd F (State M (result_clock d))) in
  a < S n -> S n < f -> S f < d -> (Z.of_nat (S r) < 4294967296)%Z -> fits_index ix ->
  kernel_function 448 =
    Some (conversion_method type_of_call (inspect_source (inspect_operand rest))) ->
  operand_is v expr -> Syntax.int_ty_ok w sign = true -> Syntax.int_ty_ok fw fs = true ->
  fetch L p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w sign [x]) -> root p < d ->
  NativeKernelLinear.builder_at M a ds limits G r U ->
  through_call i entry (table_reply i plan) head site ->
  client_at i (at_host i sigma own h cmd F) site ->
  resumes i entry n done ->
  target_route i entry plan head sigma own h k K a N (S n) ix r f fw fs d v p rest w sign x expr
    ds limits G U done.
Proof.
  intros * Low Fresh Old Small Fit Decl Value OK Valid Prim Older Model Before At Finish.
  exact (inspect_under (fun R => wrap_inputs a p x U expr -> R)
    i entry plan head sigma own h k K a N n ix r f fw fs d v p rest
    w sign x expr ds limits G U done
    Low Fresh Old Small Fit Decl Value OK Valid Prim Older Model Before At Finish (fun _ h => h)).
Qed.

Definition filled_by (post : Prop -> Prop)
    i entry plan head sigma own h k K a N n ix r f fw fs d v p rest w sign x expr
    ds limits G U (done : closing) :=
  let stack := conversion_stack n k K in
  let L := read_heap a N n ix r f fw fs in let P := operand_store L d v in
  let F := operand_stack f d stack in
  let opening := Begin (operand_box true v) (operand_tail a n p f (inspect_operand rest)) in
  let first := at_host i sigma own h opening (reading_stack f stack) in
  let resume := converted_tail a n p f d rest in
  let '(u,res) := single_result i P (S d) ix in
  exists es path held,
    let target := (sigma,ends (fun _ => resume) F u res) in
    let final := response_point (actual i) sigma own held (fun _ => resume) F res 0 in
    let trace := head ++ es in
    physical_path first path final /\ requests path = requests es /\
    through_call i entry (table_reply i plan) trace target /\ client_at i final target /\
    done plan trace target /\
    match res with
    | Normal _ =>
        (exists before after saved earlier events full answer t,
          es = before ++ after /\ path = earlier ++ events /\
          term_delivery i plan sigma own saved P (S d) F (at_cell n) ix resume u res after held events full answer /\
          converted_table full t ix) /\
        target_by post i entry plan trace sigma own held k K a N n ix r f fw fs d v p rest w sign x expr
        ds limits G U done
    | Thrown e => operand_exit i entry plan trace sigma own held (fun _ => resume) F (memory u) (next u)
        res k K a r [] (next u) (Thrown e)
    end.

Lemma filled_under : forall (post : Prop -> Prop)
    i entry plan head sigma own h k K a N n ix r f fw fs d v p rest w sign x expr
    ds limits G U done,
  let L := read_heap a N (S n) ix r f fw fs in
  a < S n -> S n < f -> S f < d -> (Z.of_nat (S r) < 4294967296)%Z -> fits_index ix ->
  kernel_function 448 =
    Some (conversion_method type_of_call (inspect_source (inspect_operand rest))) ->
  operand_is v expr -> Syntax.int_ty_ok w sign = true -> Syntax.int_ty_ok fw fs = true ->
  fetch L p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w sign [x]) -> root p < d ->
  resumes i entry n done ->
  fill_converted i entry plan head sigma own h k K a N (S n) ix r f fw fs p rest d v ds limits G U done ->
  (forall R : Prop, (wrap_inputs a p x U expr -> R) -> post R) ->
  filled_by post i entry plan head sigma own h k K a N (S n) ix r f fw fs d v p rest w sign x expr
    ds limits G U done.
Proof.
  intros * Low Fresh Old Small Fit Decl Value OK Valid Prim Older Finish
    (es & path & saved & ns & held & events & full & answer & _ & _ & _ & _ & _ & End) Discharge.
  unfold filled_by. cbv zeta.
  unfold single_result in End |- *.
  destruct (serve (actual i) (S (S (S d))) 0 [Row (i_key T_terms) (i_value T_terms)]) as [e|] eqn:Serve.
  all: pose proof (proj1 End) as Delivery;
    destruct End as ((_ & _ & Back & _) & Walk & Same & Through & Complete & Final);
    exists (es ++ ns),(path ++ events),held;
    split; [exact Walk|]; split; [exact Same|]; rewrite app_assoc;
    split; [exact Through|]; split; [exact Back|]; split; [exact Complete|].
  - exact (proj2 Final).
  - split.
    { pose proof Delivery as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Outcome).
      change (serve (actual i) (S (S (S d))) 0 [Row (RInt (KU 32)) (RInt (KI 128))] = None) in Serve.
      rewrite Serve in Outcome. destruct Outcome as (_ & _ & t & Table).
      exists es,ns,saved,path,events,full,answer,t.
      split; [reflexivity|]. split; [reflexivity|]. exact (conj Delivery Table). }
    exact (inspect_under post i entry plan ((head ++ es) ++ ns) sigma own held k K
      a N n ix r f fw fs d v p rest w sign x expr ds limits G U done Low Fresh Old Small Fit Decl
      Value OK Valid Prim Older Final Through Back Finish Discharge).
Qed.

Definition filled_route i entry plan head sigma own h k K a N n ix r f fw fs d v p rest w sign x expr
    ds limits G U done :=
  filled_by (fun R => wrap_inputs a p x U expr -> R)
    i entry plan head sigma own h k K a N n ix r f fw fs d v p rest w sign x expr
    ds limits G U done.

Lemma filled_target : forall i entry plan head sigma own h k K a N n ix r f fw fs d v p rest w sign x expr
    ds limits G U done,
  let L := read_heap a N (S n) ix r f fw fs in
  a < S n -> S n < f -> S f < d -> (Z.of_nat (S r) < 4294967296)%Z -> fits_index ix ->
  kernel_function 448 =
    Some (conversion_method type_of_call (inspect_source (inspect_operand rest))) ->
  operand_is v expr -> Syntax.int_ty_ok w sign = true -> Syntax.int_ty_ok fw fs = true ->
  fetch L p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w sign [x]) -> root p < d ->
  resumes i entry n done ->
  fill_converted i entry plan head sigma own h k K a N (S n) ix r f fw fs p rest d v ds limits G U done ->
  filled_route i entry plan head sigma own h k K a N (S n) ix r f fw fs d v p rest w sign x expr
    ds limits G U done.
Proof.
  intros * Low Fresh Old Small Fit Decl Value OK Valid Prim Older Finish Filled.
  exact (filled_under (fun R => wrap_inputs a p x U expr -> R)
    i entry plan head sigma own h k K a N n ix r f fw fs d v p rest
    w sign x expr ds limits G U done
    Low Fresh Old Small Fit Decl Value OK Valid Prim Older Finish Filled (fun _ h => h)).
Qed.

Definition returned_operand (post : Prop -> Prop)
    w sign i entry plan head sigma own h ret k K a N n ix r f fw fs p rest d
    ds limits G St x es (answer : ending rv) (done : closing) :=
  let stack := conversion_stack n k K in
  let L := read_heap a N n ix r f fw fs in
  let stop := operand_exit i entry plan head sigma own h ret (reading_stack f stack) L d answer k K a r in
  match answer with
  | Normal result =>
      (exists v U expr, result = RVal (operand_box true v) /\
         NativeKernelLinearMembers.value_good ds limits G St x fw fs v U /\ operand_is v expr /\
         filled_by post i entry plan head sigma own h k K a N n ix r f fw fs d v p rest w sign x expr
           ds limits G U done) \/
      (exists err, result = RVal (operand_box false err) /\ core_error err /\
         stop (rejection_cost d err) (rejection_clock d err) (rejected_type (actual i) d err))
  | Thrown e => NativeCxxLogic.only_allocation e /\ caused (actual i) es e /\ stop [] d (Thrown e)
  end.

Definition returned_by post w sign := operand_trace_by (returned_operand post w sign).

Lemma effect_under : forall (post : Prop -> Prop)
    i entry plan head sigma own h k K a N n ix r f fw fs p ret rest
    ds limits G St x arg done w sign,
  let L := read_heap a N (S n) ix r f fw fs in
  a < S n -> S n < f -> (Z.of_nat (S r) < 4294967296)%Z -> fits_index ix ->
  kernel_function 448 =
    Some (conversion_method type_of_call (inspect_source (inspect_operand rest))) ->
  Syntax.int_ty_ok w sign = true ->
  fetch L p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w sign [x]) -> root p <> a ->
  NativeKernelLinear.builder_at L a ds limits G r St ->
  NativeCxxLogic.below (S (S (S f))) L ->
  resumes i entry n done ->
  operand_trace i entry plan head sigma own h k K a N (S n) ix r f fw fs p ret rest ds limits G St x arg done ->
  (forall R : Prop, (NativeKernelTrees.term_fits x -> R) -> post R) ->
  returned_by post w sign i entry plan head sigma own h k K a N (S n) ix r f fw fs p ret rest
    ds limits G St x arg done.
Proof.
  intros * Low Fresh Small Fit Decl OK Prim Apart Model Below Finish Trace Discharge policy.
  destruct (Trace policy) as (es & tau & H & d & result & cell &
    Local & Through & End & Store & Later & Closed & Delivered).
  exists es,tau,H,d,result,cell.
  split; [exact Local|]. split; [exact Through|]. split; [exact End|]. split; [exact Store|].
  split; [exact Later|]. split; [exact Closed|].
  destruct result as [out|e]; [|exact Delivered].
  destruct Delivered as [(v & U & -> & _ & Value & Filled)|Rejected]; [|now right].
  pose proof Value as (Valid & rows & z & expr & Eq & Same & Rows & Constant & l & Eval).
  assert (Operand : operand_is v expr) by (exists rows,z; exact (conj Eq (conj Same (conj Rows Constant)))).
  left. exists v,U,expr. split; [reflexivity|]. split; [exact Value|]. split; [exact Operand|].
  assert (Older : root p < d)
    by exact (Nat.lt_le_trans _ _ _ (NativeCxxLogic.fetch_root _ _ _ _ Prim Below) Later).
  destruct Store as [tag Updated].
  destruct (NativeKernelLinearValues.builder_at_parts _ _ _ _ _ _ _ Model)
    as (g & pc & pl & lv & hints & vt & xt & dt & rt & Look & _).
  assert (Read : fetch (read_heap a H (S n) ix r f fw fs) p =
    Some (NativeKernelLinear.enc_prim Syntax.OConvert w sign [x])).
  { rewrite Updated. rewrite (NativeKernelLinearConstraints.fetch_update_away _ _ _ _ _ Look Apart). exact Prim. }
  refine (filled_under post i entry _ _ tau own _ k K a H n ix r f fw fs d v p rest w sign x expr
    ds limits G U done Low Fresh ltac:(lia) Small Fit Decl Operand OK Valid Read Older Finish Filled _).
  intros R Continue. apply Discharge. intro Good. apply Continue. split; [exact Good|]. split; [exact Apart|].
  pose proof (NativeKernelLinearConstraints.builder_state_fits _ _ _ _ _ _ _ Model) as SF.
  destruct (proj1 (LinearConsistency.translation_keeps (signature_of ds) (NativeKernelInterface.body_of ds) G
    (S (max_term_depth limits)) l) _ _ _ _ _ _ (Eval l (le_n l)) ltac:(apply SF)) as (_ & _ & Def & _).
  exact (proj1 Def).
Qed.

Definition returned_trace w sign i entry plan head sigma own h k K a N n ix r f fw fs p ret rest
    ds limits G St x arg done :=
  returned_by (fun R => NativeKernelTrees.term_fits x -> R)
    w sign i entry plan head sigma own h k K a N n ix r f fw fs p ret rest
    ds limits G St x arg done.

Lemma operand_effect : forall i entry plan head sigma own h k K a N n ix r f fw fs p ret rest
    ds limits G St x arg done w sign,
  let L := read_heap a N (S n) ix r f fw fs in
  a < S n -> S n < f -> (Z.of_nat (S r) < 4294967296)%Z -> fits_index ix ->
  kernel_function 448 =
    Some (conversion_method type_of_call (inspect_source (inspect_operand rest))) ->
  Syntax.int_ty_ok w sign = true ->
  fetch L p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w sign [x]) -> root p <> a ->
  NativeKernelLinear.builder_at L a ds limits G r St ->
  NativeCxxLogic.below (S (S (S f))) L ->
  resumes i entry n done ->
  operand_trace i entry plan head sigma own h k K a N (S n) ix r f fw fs p ret rest ds limits G St x arg done ->
  returned_trace w sign i entry plan head sigma own h k K a N (S n) ix r f fw fs p ret rest
    ds limits G St x arg done.
Proof.
  intros * Low Fresh Small Fit Decl OK Prim Apart Model Below Finish Trace.
  exact (effect_under (fun R => NativeKernelTrees.term_fits x -> R)
    i entry plan head sigma own h k K a N n ix r f fw fs p ret rest ds limits G St x arg done w sign
    Low Fresh Small Fit Decl OK Prim Apart Model Below Finish Trace (fun _ h => h)).
Qed.

Definition conversion_result w sign := conversion_trace_by (returned_by (fun R => R) w sign).

Theorem registered_conversion : forall i origin pre base sigma own h k K M n a ix p w sign x fuel
    pending D m slot gen vt cq gq t dt g A B method j ds limits G St term close,
  let U := NativeKernelLinearVariable.variable_registered St w sign term in
  ix < List.length (Linear.svars U) ->
  conversion_visit i origin pre base sigma own h k K M (S n) a ix p w sign x fuel
    pending D m slot gen vt cq gq t dt g A B method j ds limits G U close ->
  conversion_trace i origin pre base sigma own h k K M (S n) a ix p w sign x fuel
    pending D m slot gen vt cq gq t dt g A B method j ds limits G U close ->
  conversion_result w sign i origin pre base sigma own h k K M (S n) a ix p w sign x fuel
    pending D m slot gen vt cq gq t dt g A B method j ds limits G U close.
Proof.
  intros * Bound (L & Finish & Low & Small & Input & Apart & _ & Model & _)
    [Limit|(r & N & rest & call & pc & q & addr & pl & operand & head & events & saved &
      -> & Decl & Came & Prefix & Cost & Run & At & All)].
  - now left.
  - right. exists r,N,rest,call,pc,q,addr,pl,operand,head,events,saved.
    split; [reflexivity|]. split; [exact Decl|]. split; [exact Came|].
    split; [exact Prefix|]. split; [exact Cost|]. split; [exact Run|]. split; [exact At|].
    intro policy. destruct (All policy) as (fs & tau & f & answer & held &
      Local & Through & End & Closed & Seen).
    exists fs,tau,f,answer,held.
    split; [exact Local|]. split; [exact Through|]. split; [exact End|]. split; [exact Closed|].
    destruct answer as [v|e]; [|exact Seen].
    destruct Seen as [Rejected|(ty & Eq & Of & Next)]; [now left|].
    right. exists ty. split; [exact Eq|]. split; [exact Of|].
    destruct ty as [fw state|name projections|element size|format]; [|exact Next|exact Next|exact Next].
    destruct Next as (cl & ret & es & path & ready & Walk & Quiet & Callback & Carrier & Builder &
      Term & Distinct & From & New & Prim & Steps).
    exists cl,ret,es,path,ready.
    split; [exact Walk|]. split; [exact Quiet|]. split; [exact Callback|]. split; [exact Carrier|].
    split; [exact Builder|]. split; [exact Term|]. split; [exact Distinct|]. split; [exact From|].
    split; [exact New|]. split; [exact Prim|].
    pose proof (proj1 (proj2 (course_interval _ _ _ _ _ (proj1 Local)
      ltac:(intros [Lost|Lost]; discriminate)))) as Later.
    assert (Fresh : S n < f) by (change (S (S (S (S (S n)))) <= f) in Later; lia).
    pose proof (registered_width _ _ _ _ _ _ _ _ _ _ Model) as OK.
    pose proof (NativeKernelLinearMembers.state_index_fits _ _
      (NativeKernelLinearConstraints.builder_state_fits _ _ _ _ _ _ _ Model) Bound) as Fit.
    exact (effect_under (fun R => R) i _ _ _ tau own ready k K a N n ix r f fw state p ret rest
      ds limits G U x _ _ w sign
      Low Fresh Small Fit Decl OK Prim Apart Builder
      (running_below _ _ _ _ _ _ _ _ (proj1 (proj2 Carrier))) Finish Steps (fun _ Run => Run Input)).
Qed.
