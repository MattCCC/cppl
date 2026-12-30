(* The live type result drives the actual recursive operand. *)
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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event non_table_step).

Local Abbreviation run_entry := NativeUnrRun.kernel_enter.
Local Abbreviation run_open := NativeUnrRun.kernel_open.

Definition queried_value i entry plan head sigma own h k K M f
    a n p tail w s x fw fs ds limits G r St pending D m slot gen vt cq gq t dt g A B method j done :=
  let v := accepted_type (Syntax.TInt fw fs) in
  let st := after_types M f fw fs in let L := memory st in let F := reading_stack f K in
  exists cl ret es events held,
    let operand := first_operand p cl in
    let cmd := value_site a operand f ret in
    let args := [RLoc operand;RLoc (at_cell (S f))] in
    let post := NativeKernelLinearMembers.value_good ds limits G St x fw fs in
    requests es = [] /\ requests events = [] /\
    host_walk (at_host i sigma own h (k (RVal v)) K) events (at_host i sigma own held cmd F) /\
    operand_callback a n p f tail ret /\
    carrying i entry plan (head ++ es) sigma own held cmd F L (next st)
      a pending D m slot gen vt cq gq t dt g A B method j /\
    NativeKernelLinear.builder_at L a ds limits G r St /\
    fetch L operand = Some (enc_of_term x) /\ root operand <> a /\
    fetch L (at_cell (S f)) = Some (type_value fw fs) /\ S f <> a /\
    fetch L p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w s [x]) /\
    member_result i entry (head ++ es) plan sigma own held L (next st) a call_value args ret F
      ds limits G r (RClass C_Expression) post done.

Lemma value_links : forall i entry plan head sigma own h c K M f a fw fs
    pending D m slot gen vt cq gq t dt g A B method j es held cmd,
  let st := after_types M f fw fs in let L := memory st in let F := reading_stack f K in
  a < f ->
  carrying i entry plan head sigma own h c K M f
    a pending D m slot gen vt cq gq t dt g A B method j ->
  through_call i entry (table_reply i plan) (head ++ es) (sigma,Running cmd F st) ->
  client_at i (at_host i sigma own held cmd F) (sigma,Running cmd F st) ->
  carrying i entry plan (head ++ es) sigma own held cmd F L (next st)
    a pending D m slot gen vt cq gq t dt g A B method j.
Proof.
  intros * Earlier (_ & At & Link & Count & Table & Low & Vars) Through End.
  pose proof (projected_view i sigma (fun _ => c) K own h M f (Normal (RVal VUnit)) At) as View.
  assert (Clean : NativeUnrBufferHost.tidy (actual i) own h)
    by (destruct At as ([_ Read] & _); inversion Read; assumption).
  pose proof (linked_view _ _ _ _ _ _ _ _ _ Link Clean View) as Map.
  split; [exact Through|]. split; [exact End|].
  split.
  { refine (running_link _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link End _).
    unfold after_types,typed_state. cbn [tick born memory next].
    eapply fresh_map with (n := S f); [change (a <> S f); lia|].
    refine (fresh_map _ _ _ _ _ (divisions_field a) f _ _ (Nat.lt_neq _ _ Earlier) Map). }
  unfold L,st,after_types,typed_state. cbn [tick born memory next].
  split; [apply registered_fresh; [lia|apply registered_fresh; assumption]|].
  split; [exact Table|]. split; [exact Low|].
  rewrite !NativeCxxLogic.fetch_there; [exact Vars|change (a <> f); lia|change (a <> S f); lia].
Qed.

Lemma integer_inputs : forall E a n p tail f M K fw fs w s x ds limits G r St k,
  source_callback a n p (inspect_source tail) k ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w s [x]) ->
  NativeCxxLogic.below f M ->
  let st := after_types M f fw fs in let L := memory st in
  a < f /\ root p < f /\ NativeKernelLinear.builder_at L a ds limits G r St /\
  fetch L p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w s [x]) /\
  exists cl ret,
    let operand := first_operand p cl in
    operand_callback a n p f tail ret /\
    passage E [] (Running (k (RVal (accepted_type (Syntax.TInt fw fs)))) K (State M f))
      (Running (value_site a operand f ret) (reading_stack f K) st) /\
    fetch L operand = Some (enc_of_term x) /\ fetch L (at_cell (S f)) = Some (type_value fw fs).
Proof.
  intros * Callback Model Prim Below st L.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as (fields & Obj).
  assert (Earlier : a < f) by exact (NativeCxxLogic.fetch_root _ _ _ _ Obj Below).
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Prim Below) as Older.
  assert (Builder : NativeKernelLinear.builder_at L a ds limits G r St).
  { unfold L,st,after_types,typed_state. cbn [tick born memory next].
    apply builder_above; [apply builder_above; assumption|lia]. }
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (new & Seen).
  assert (Here : fetch L p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w s [x])).
  { unfold L,st,after_types,typed_state. cbn [tick born memory next].
    now rewrite !NativeCxxLogic.fetch_there by lia. }
  assert (Args : fetch L (NativeCxxValue.member p F_arguments) = Some (VVec (RClass C_Term) [enc_of_term x])).
  { eapply NativeCxxLogic.fetch_member; [exact Here|reflexivity]. }
  pose proof Here as PrimAt. unfold fetch in PrimAt.
  destruct (lookup (root p) L) as [cl|] eqn:Found; [|discriminate].
  destruct (current p cl) eqn:Version; [|discriminate].
  destruct (integer_source E a n p tail f M K fw fs x cl new Args Found Version Seen)
    as (ret & Next & Text).
  set (operand := first_operand p cl).
  unfold accepted_type in Text. rewrite <- (Callback true (enc_ty (Syntax.TInt fw fs))) in Text.
  assert (Input : fetch L operand = Some (enc_of_term x)).
  { unfold operand,first_operand. eapply NativeCxxLogic.fetch_extend; [exact Found|exact Args|reflexivity]. }
  assert (Ty : fetch L (at_cell (S f)) = Some (type_value fw fs)).
  { exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
  split;[exact Earlier|]. split;[exact Older|]. split;[exact Builder|]. split;[exact Here|].
  exists cl,ret. exact (conj Next (conj Text (conj Input Ty))).
Qed.

Theorem value_query : forall i entry plan head sigma own h k K M f
    a n p tail w s x fw fs ds limits G r St pending D m slot gen vt cq gq t dt g A B method j done stamp,
  let c := k (RVal (accepted_type (Syntax.TInt fw fs))) in
  source_callback a n p (inspect_source tail) k ->
  carrying i entry plan head sigma own h c K M f
    a pending D m slot gen vt cq gq t dt g A B method j ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w s [x]) -> root p <> a ->
  NativeKernelTrees.term_fits x -> fits_width fw ->
  resumes i entry stamp done -> In (S stamp) (NativeUnrBufferStack.automatics K) ->
  queried_value i entry plan head sigma own h k K M f
    a n p tail w s x fw fs ds limits G r St pending D m slot gen vt cq gq t dt g A B method j done.
Proof.
  intros * Callback StateAt Model Prim Apart Fit Width Finish Slot.
  set (st := after_types M f fw fs). set (L := memory st).
  pose proof (proj1 (proj2 StateAt)) as At.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
  destruct (integer_inputs (actual i) a n p tail f M K fw fs w s x ds limits G r St k
    Callback Model Prim Below) as (Earlier & Older & Builder & Here & cl & ret & Next & Text & Input & Ty).
  set (operand := first_operand p cl).
  set (cmd := value_site a operand f ret).
  set (F := reading_stack f K).
  destruct (client_progress i entry head plan sigma own h c K M f (fun _ => cmd) F st
    (Normal (RVal VUnit)) [] (proj1 StateAt) At Text)
    as (es & events & held & Free & Paid & Walk & Run & Ready).
  exists cl,ret,es,events,held. split; [exact Free|]. split; [exact Paid|]. split; [exact Walk|].
  split; [exact Next|]. split.
  { exact (value_links i entry plan head sigma own h c K M f a fw fs pending D m slot gen vt
      cq gq t dt g A B method j es held cmd Earlier StateAt Run Ready). }
  split; [exact Builder|]. split; [exact Input|]. split; [exact Apart|]. split; [exact Ty|].
  split; [lia|]. split; [exact Here|].
  refine (project_member i entry (head ++ es) plan sigma own held L (next st) a call_value
    [RLoc operand;RLoc (at_cell (S f))] ret F ds limits G r (RClass C_Expression) _ St stamp done
    Run Ready Builder Finish (or_intror (or_intror Slot)) _).
  intro E. refine (NativeKernelLinearLevels.value_at ds limits G (NativeUnrRun.choosing_as E)
    NativeKernelCheckRefinement.type_of_ok NativeKernelCheckRefinement.normalizer r
    L (next st) a St (RLoc operand) x (RLoc (at_cell (S f))) fw fs
    (running_below _ _ _ _ _ _ _ _ Ready) _ Builder Input Apart Fit Ty _ Width).
  - change (a < S (S (S f))). lia.
  - change (S f <> a). lia.
Qed.

Definition type_exit i entry plan head sigma own h c k K a N n ix r f costs tick result :=
  let stack := conversion_stack n k K in
  let L := memory (conversion_frame a N n ix (S r)) in
  let site := (sigma,Running c stack (State L f)) in
  exists es events held H,
    let target := (sigma,ends k K (State H tick) result) in
    let final := response_point (actual i) sigma own held k K result 0 in
    requests es = costs /\ requests events = costs /\
    host_walk (at_host i sigma own h c stack) events final /\
    through_call i site (table_reply i plan) es target /\
    through_call i entry (table_reply i plan) (head ++ es) target /\
    client_at i final target /\ NativeKernelLinear.level_at H a (S r).

Lemma leave_type : forall i entry plan head sigma own h c k K a N n ix r f costs tick result,
  let stack := conversion_stack n k K in
  let L := memory (conversion_frame a N n ix (S r)) in
  let site := (sigma,Running c stack (State L f)) in
  a < n -> (Z.of_nat (S r) < 4294967296)%Z -> NativeKernelLinear.level_at N a r ->
  through_call i entry (table_reply i plan) head site ->
  client_at i (at_host i sigma own h c stack) site ->
  passage (actual i) costs (snd site) (ends (return_from_type n) stack (State L tick) result) ->
  type_exit i entry plan head sigma own h c k K a N n ix r f costs tick result.
Proof.
  intros * Low Small Level Before At Text.
  destruct (level_raise _ _ _ Level) as (H & Put).
  assert (ToCaller : passage (actual i) costs (snd site) (ends k K (State H tick) result)).
  { rewrite <- (app_nil_r costs). eapply passage_join; [exact Text|].
    exact (conversion_return _ _ _ _ _ _ _ _ _ _ _ Low Level Put). }
  destruct (client_progress i entry head plan sigma own h c stack L f k K
    (State H tick) result costs Before At ToCaller) as (es & events & held & Cost & Paid & Walk & Full & Back).
  exists es,events,held,H. split; [exact Cost|]. split; [exact Paid|]. split; [exact Walk|]. split.
  { apply keep_course; [|destruct result; intros [Bad|Bad]; discriminate].
    exact (source_suffix _ _ _ _ _ (proj1 Before) _ _ (proj1 Full)). }
  rewrite (fuel_restored _ Small) in Put.
  exact (conj Full (conj Back (proj2 (NativeKernelLinearMembers.level_assigned _ _ _ _ Put)))).
Qed.

Definition examined i entry plan head sigma own h call k K a N n ix p tail w s x ds limits G r St f v
    pending D m slot gen vt cq gq t dt g A B method j done :=
  let L := memory (conversion_frame a N n ix (S r)) in
  let stack := conversion_stack n k K in
  let stop := type_exit i entry plan head sigma own h (call v) k K a N n ix r f in
  (exists err, v = RVal (source_box false err) /\ core_error err /\
    stop (rejection_cost f err) (rejection_clock f err) (rejected_type (actual i) f err)) \/
  (exists ty, v = RVal (accepted_type ty) /\ NativeKernelTrees.ty_fits ty /\
    Typing.type_of (signature_of ds) G x = Some ty /\
    match ty with
    | Syntax.TInt fw fs =>
        queried_value i entry plan head sigma own h call stack L f
          a n p tail w s x fw fs ds limits G r St pending D m slot gen vt cq gq t dt g A B method j done
    | _ => stop (diagnostic_cost (S f) require_integer) (diagnostic_clock (actual i) (S f) require_integer)
             (integer_failure (actual i) f)
    end).

Lemma examine_type : forall i entry plan head sigma own h call k K a N n ix p tail w s x ds limits G r St f v
    pending D m slot gen vt cq gq t dt g A B method j done,
  let L := memory (conversion_frame a N (S n) ix (S r)) in
  let stack := conversion_stack (S n) k K in
  a < S n -> (Z.of_nat (S r) < 4294967296)%Z -> NativeKernelLinear.level_at N a r ->
  NativeKernelLinear.builder_at L a ds limits G r St ->
  fetch L p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w s [x]) -> root p <> a ->
  NativeKernelTrees.term_fits x ->
  source_callback a (S n) p (inspect_source tail) call ->
  carrying i entry plan head sigma own h (call v) stack L f
    a pending D m slot gen vt cq gq t dt g A B method j ->
  type_reply ds G x v -> resumes i entry n done ->
  examined i entry plan head sigma own h call k K a N (S n) ix p tail w s x ds limits G r St f v
    pending D m slot gen vt cq gq t dt g A B method j done.
Proof.
  intros * Low Small Level Model Prim Apart Fit Callback Current [(ty & -> & Valid & TypeOf)|(err & -> & Core)] Resume.
  - right. exists ty. split; [reflexivity|]. split; [exact Valid|]. split; [exact TypeOf|].
    destruct ty as [fw fs|name projections|element size|format].
    { refine (value_query i entry plan head sigma own h call stack L f a (S n) p tail w s x fw fs ds limits G
        r St pending D m slot gen vt cq gq t dt g A B method j done n
        Callback Current Model Prim Apart Fit Valid Resume (or_intror (or_introl eq_refl))). }
    all: eapply leave_type; [exact Low|exact Small|exact Level|exact (proj1 Current)|exact (proj1 (proj2 Current))|].
    all: cbn [snd]; rewrite Callback; apply refuse_other; reflexivity.
  - left. exists err. split; [reflexivity|]. split; [exact Core|].
    eapply leave_type; [exact Low|exact Small|exact Level|exact (proj1 Current)|exact (proj1 (proj2 Current))|].
    cbn [snd]. rewrite Callback. apply reject_source. exact Core.
Qed.

(* Every normal result now has its physical continuation. The pure
   type_of report itself supplies the matching source client. The
   integer branch keeps the live picks for the recursive value call. *)
Definition conversion_operand i origin pre base sigma own h k K M n a ix p w s x fuel
    pending D m slot gen vt cq gq t dt g A B method j ds limits G St close :=
  let c := convert_entry a ix p k in let first := at_host i sigma own h c K in
  let entry := (sigma,Running c K (State M n)) in let stack := conversion_stack n k K in
  let done := convert_done i origin pre base sigma own h k K M n a ix p w s x ds limits G fuel St close in
  (fuel = 0 /\ at_limit i entry (first,[]) own done) \/
  exists r N tail call pc q addr pl operand head events saved,
    let frame := conversion_frame a N n ix (S r) in let L := memory frame in
    let cmd := Invoke type_of_call (convert_inputs pc q addr (List.length G) operand pl) call in
    let site := (sigma,Running cmd stack (State L (S (next frame)))) in
    let point := at_host i sigma own saved cmd stack in
    fuel = S r /\ took_level a M (S r) N /\
    kernel_function 448 = Some (conversion_method type_of_call (inspect_source tail)) /\
    source_callback a n p (inspect_source tail) call /\
    requests head = [] /\ requests events = [] /\
    host_walk first events point /\ through_call i entry (table_reply i base) head site /\
    client_at i point site /\ fetch L operand = Some (enc_of_term x) /\
    forall policy, exists fs tau f answer held,
      let target := (tau,ends call stack (State L f) answer) in
      let final := response_point (actual i) tau own held call stack answer 0 in
      let picks := combine_turns site base policy in
      through_call i site (table_reply i policy) fs target /\
      through_call i entry (table_reply i picks) (head ++ fs) target /\
      through_call i origin (table_reply i picks) ((pre ++ head) ++ fs) target /\
      client_at i final target /\ S (next frame) <= f /\
      done picks (head ++ fs) target /\
      match answer with
      | Normal v =>
          examined i entry picks (head ++ fs) tau own held call k K a N n ix p tail w s x ds limits G r St f v
            pending D m slot gen vt cq gq t dt g A B method j done
      | Thrown e => NativeCxxLogic.only_allocation e /\ caused (actual i) fs e /\
          conversion_unwind i origin ((pre ++ head) ++ fs) picks tau own held f e a N n ix r k K
      end.

Theorem conversion_values : forall i origin pre base sigma own h k K M n a ix p w s x fuel
    pending D m slot gen vt cq gq t dt g A B method j ds limits G St close,
  conversion_visit i origin pre base sigma own h k K M (S n) a ix p w s x fuel
    pending D m slot gen vt cq gq t dt g A B method j ds limits G St close ->
  conversion_operand i origin pre base sigma own h k K M (S n) a ix p w s x fuel
    pending D m slot gen vt cq gq t dt g A B method j ds limits G St close.
Proof.
  intros * (N & Finish & Earlier & Small & Fit & Apart & Put & Builder & Prim & _ & Case).
  set (entry := (sigma,Running (convert_entry a ix p k) K (State M (S n)))).
  set (stack := conversion_stack (S n) k K).
  set (frame := conversion_frame a N (S n) ix fuel).
  destruct fuel as [|r].
  - left. split; [reflexivity|].
    destruct Case as (fail & es & events & held & _ & Cost & Walk & Run & At & Closed).
    exists base,es,sigma,held,stack,(memory frame),(next frame),fail.
    split; [|exact (conj Run (conj At Closed))].
    exists es. split; [reflexivity|]. exists events. exact (conj (physical_client _ _ _ Walk) Cost).
  - right. destruct Case as (call & pc & q & addr & pl & operand & head & events & saved &
      Free & Paid & Prefix & Run & At & (rest & Decl & Callback) & _ & _ & Arg & _ & All).
    destruct (operand_site _ Decl) as (tail & ->).
    exists r,N,tail,call,pc,q,addr,pl,operand,head,events,saved.
    split; [reflexivity|]. split; [exact Put|]. split; [exact Decl|]. split; [exact Callback|].
    split; [exact Free|]. split; [exact Paid|]. split; [exact Prefix|]. split; [exact Run|].
    split; [exact At|]. split; [exact Arg|].
    intro policy. destruct (All policy) as (fs & tau & f & answer & held & Local & Through & Whole &
      End & Later & Done & Seen).
    exists fs,tau,f,answer,held.
    split; [exact Local|]. split; [exact Through|]. split; [exact Whole|]. split; [exact End|].
    split; [exact Later|]. split; [exact Done|].
    destruct answer as [v|e]; [|exact Seen].
    destruct Seen as (Typed & _ & Live).
    refine (examine_type i entry _ (head ++ fs) tau own held call k K a N n ix p tail w s x ds limits G
      r St f v pending D m slot gen vt cq gq t dt g A B method j _ Earlier Small
      (proj2 (NativeKernelLinearMembers.level_assigned _ _ _ _ Put)) Builder Prim Apart Fit Callback
      (conj Through Live) Typed Finish).
Qed.
