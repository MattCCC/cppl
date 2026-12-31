(* Open the marked conversion call before evaluating its source term. *)
From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Sorted Permutation.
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
From CppL Require Import NativeUnrTablePathConversion NativeUnrTableRangeSteps NativeUnrTablePathSingleton
  NativeUnrTablePathReturn NativeUnrTablePathRank NativeUnrTablePathGuard.
From CppL Require NativeCxxOrder NativeUnrOrder Typing.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).

Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.

Local Abbreviation anchored n K := (In (S n) (NativeUnrBufferStack.automatics K)).

From CppL Require Import NativeUnrTablePathConvertScope NativeUnrTablePathDuplicate
  NativeUnrTablePathConvertReturn NativeUnrTableBuildPrefixExit NativeUnrTablePathConvertText
  NativeUnrTablePathConvertValue NativeUnrTablePathBound NativeUnrTablePathOutcome.
From CppL Require Import NativeUnrTablePathSelector NativeUnrTableVariableLimit.

(* Select the source integer type with the physical type_of execution.
   On an error restore exactly the cell from before the fuel debit. *)
Definition reads_operand i origin first own M n a ix p w s x k K r
    pending D m slot gen vt cq gq t dt A B method j ds limits G St :=
  exists N tail call f fw fs plan head tau held g,
    let frame := conversion_frame a N n ix (S r) in
    let stack := conversion_stack n k K in
    let term := call (RVal (accepted_type (Syntax.TInt fw fs))) in
    let point := at_host i tau own held term stack in
    let done := fun u es z => through_call i origin (table_reply i u) es z in
    took_level a M (S r) N /\ a < n /\ next frame <= f /\
    kernel_function 448 = Some (conversion_method type_of_call (inspect_source tail)) /\
    source_callback a n p (inspect_source tail) call /\
    NativeKernelTrees.term_fits x /\ root p <> a /\ fits_width fw /\
    Typing.type_of (signature_of ds) G x = Some (Syntax.TInt fw fs) /\
    followed first head point /\
    queried_value i origin plan head tau own held call stack (memory frame) f
      a n p tail w s x fw fs ds limits G r St pending D m slot gen vt cq gq t dt g A B method j done.

Lemma conversion_type_cases : forall E a n p tail f M K ds G x call answer,
  source_callback a n p (inspect_source tail) call ->
  (match answer with Normal v => type_reply ds G x v | Thrown _ => True end) ->
  (exists costs tick result,
    passage E costs (ends call K (State M f) answer) (ends (return_from_type n) K (State M tick) result) /\
    ((exists err, result = Normal (rejected err) /\ core_error err) \/ exists e, result = Thrown e /\
      (answer = Thrown e \/ NativeCxxLogic.only_allocation e))) \/
  (exists fw sign, answer = Normal (RVal (accepted_type (Syntax.TInt fw sign))) /\ fits_width fw /\
    Typing.type_of (signature_of ds) G x = Some (Syntax.TInt fw sign)).
Proof.
  intros * Callback Typed.
  destruct answer as [v|e].
  2: { left. exists [],f,(Thrown e). split;[apply resting|right;exists e;split;[reflexivity|now left]]. }
  destruct Typed as [(ty & Eq & Valid & TypeOf)|(err & Eq & Core)].
  2: { subst v. left. exists (rejection_cost f err),(rejection_clock f err),(rejected_type E f err). split.
       - cbn [ends]. rewrite Callback. now apply reject_source.
       - unfold rejected_type. destruct (owns_storage err); [destruct (serve _ _ _ _) as [e|] eqn:Cost|].
         + right. exists e. split;[reflexivity|right;exact (serve_kind _ _ _ _ _ Cost)].
         + left. exists err. exact (conj eq_refl Core).
         + left. exists err. exact (conj eq_refl Core). }
  subst v.
  destruct (holds_integer ty) eqn:Int.
  - destruct ty as [fw sign|name projections|element count|format];try discriminate.
    right. exists fw,sign. exact (conj eq_refl (conj Valid TypeOf)).
  - left. exists (diagnostic_cost (S f) require_integer),
      (diagnostic_clock E (S f) require_integer),(integer_failure E f). split.
    + cbn [ends]. rewrite Callback. now apply refuse_other.
    + unfold integer_failure. destruct (serve _ _ _ _) as [e|] eqn:Cost.
      * right. exists e. split;[reflexivity|right;exact (serve_kind _ _ _ _ _ Cost)].
      * left. exists (NativeKernelSubtractDiagnostic.malformed require_integer).
        split;[reflexivity|]. exists 6%Z,require_integer. split;[lia|reflexivity].
Qed.

Lemma checked_conversion : forall i origin first pre base sigma own h k K M n a ix p w s x r
    pending D m slot gen vt cq gq t dt g A B method j ds limits G St mark,
  let c := convert_entry a ix p k in let node := at_host i sigma own h c K in
  owed i -> fit (environment i) -> followed first pre node ->
  carrying i origin base pre sigma own h c K M n
    a pending D m slot gen vt cq gq t dt g A B method j ->
  NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  fetch M p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w s [x]) -> root p <> a ->
  fits_index ix -> NativeKernelTrees.term_fits x -> anchored mark K ->
  definition_answer i origin first own M k K \/
  reads_operand i origin first own M n a ix p w s x k K r
    pending D m slot gen vt cq gq t dt A B method j ds limits G St.
Proof.
  intros * Ow Fit Prefix Current Model Prim Apart Size Good Slot.
  set (done := fun u es z => through_call i origin (table_reply i u) es z).
  assert (Finish : resumes i origin mark done) by (intros u es z Run _; exact Run).
  destruct (conversion_scope i origin pre base sigma own h k K M n a ix p w s x (S r)
    pending D m slot gen vt cq gq t dt g A B method j ds limits G St mark done
    Current Model Prim Apart Size Good Finish Slot)
    as (N & es & saved & code & rest & Decl & _ & _ & Take & _ & Start & _ & Built & Field &
      Index & _ & -> & call & pc & q & addr & pl & arg & ns & events & now &
      Free & Paid & Next & AtCall & _ & Callback & Ctx & Loc & Operand & Limits & _).
  destruct (operand_site _ Decl) as [tail ->].
  set (frame := conversion_frame a N n ix (S r)) in *.
  set (stack := conversion_stack n k K) in *.
  set (L := memory frame) in *.
  set (args := convert_inputs pc q addr (List.length G) arg pl).
  set (cmd := Invoke type_of_call args call).
  set (initial := (sigma,Running cmd stack (State L (S (next frame))))).
  set (before := (pre ++ es) ++ ns) in *.
  assert (Entered : followed first before (at_host i sigma own now cmd stack)).
  { refine (follow_part _ _ _ _ _ _ (follow_client _ _ _ _ _ Prefix Start)
      (physical_client _ _ _ Next) (eq_trans Paid (eq_sym Free))). }
  destruct AtCall as (PrefixCall & Site & Link & Count & Vars).
  assert (Here : anchored mark stack) by exact (or_intror (or_intror Slot)).
  destruct (type_response_client i origin before base sigma own now call stack L (S (next frame))
    a ds limits G r St (RLoc pc) (RVal (VSpan q addr (List.length G))) (RLoc arg) (RLoc pl)
    x mark done PrefixCall Site Built Ctx Loc Operand Good Limits Finish Here (turn (actual i)))
    as (fs & tau & f & answer & held & Local & Through & End & Later & _ & Moves & Typed).
  set (plan := combine_turns initial base (turn (actual i))) in *.
  set (head := before ++ fs) in *.
  pose proof (follow_client _ _ _ _ _ Entered (Moves Ow Fit eq_refl)) as Follow. fold head in Follow.
  pose proof (proj2 (NativeKernelLinearMembers.level_assigned _ _ _ _ Take)) as Level.
  pose proof (undo_level _ _ _ _ _ _ _ _ Model Take) as Raise.
  assert (Low : a < n).
  { destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as [fields Obj].
    exact (NativeCxxLogic.fetch_root _ _ _ _ Obj
      (running_below _ _ _ _ _ _ _ _ (proj1 (proj2 Current)))). }
  assert (Leave : forall costs tick result,
    passage (actual i) costs (ends call stack (State L f) answer)
      (ends (return_from_type n) stack (State L tick) result) ->
    ((exists err, result = Normal (rejected err) /\ core_error err) \/ exists e, result = Thrown e) ->
    definition_answer i origin first own M k K).
  { intros * Text Kind.
    pose proof (passage_join _ _ _ _ [] _ Text (conversion_return _ _ _ _ _ _ _ _ _ _ _ Low Level Raise))
      as Full.
    destruct (response_progress i origin head plan tau own held call stack L f answer k K
      (State M tick) result _ Through End Full)
      as (suffix & path & final & Cost & Price & Back & Return & Seen).
    exists plan,(head ++ suffix),tau,final,tick,result. split.
    - exact (follow_part _ _ _ _ _ _ Follow (physical_client _ _ _ Back) (eq_trans Price (eq_sym Cost))).
    - exact (conj Return (conj Seen (or_intror Kind))). }
  destruct (conversion_type_cases (actual i) a n p tail f L stack ds G x call answer Callback
    ltac:(destruct answer;[exact Typed|exact I]))
    as [(costs & tick & result & Text & Kind)|(fw & sign & -> & Valid & TypeOf)].
  { left. apply (Leave _ _ _ Text).
    destruct Kind as [Error|(e & Eq & _)];[now left|right;now exists e]. }
  right. exists N,tail,call,f,fw,sign,plan,head,tau,held,g.
  split; [exact Take|]. split; [exact Low|]. split; [exact (Nat.lt_le_incl _ _ Later)|]. split; [exact Decl|].
  split; [exact Callback|]. split; [exact Good|]. split; [exact Apart|].
  split; [exact Valid|]. split; [exact TypeOf|]. split; [exact Follow|].
  refine (value_query i origin plan head tau own held call stack L f a n p tail w s x fw sign
    ds limits G r St pending D m slot gen vt cq gq t dt g A B method j done mark
    Callback _ Built Field Apart Good Valid Finish Here).
  split; [exact Through|]. split; [exact End|]. split; [|exact (conj Count Vars)].
  pose proof (projected_view i sigma (fun _ => cmd) stack own now L (S (next frame))
    (Normal (RVal VUnit)) Site) as View.
  assert (Clean : NativeUnrBufferHost.tidy (actual i) own now)
    by (destruct Site as ([_ Obj] & _); inversion Obj; assumption).
  pose proof (linked_view _ _ _ _ _ _ _ _ _ Link Clean View) as Map.
  exact (running_link _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link End (map_clock _ _ _ _ _ f Map)).
Qed.

Definition conversion_pending i origin first own H d F a n f c b sf ty q finish ix w s x fuel
    ds limits G St D m slot gen vt cq gq t dt A B method j :=
  exists r cl,
    let p := prim_at (at_cell b) (generation cl) in
    let N := (S d,Cell 0 (VPtr (Some p))) :: H in
    let k := definition_resume false a ty q finish n f c b sf (S d) in
    fuel = S r /\ lookup b H = Some cl /\
    reads_operand i origin first own N (S (conversion_clock (S d))) a ix p w s x k
      (Automatic (S d) :: F) r 1 D m slot gen vt cq gq t dt A B method j ds limits G St.

Theorem variable_conversion : forall i origin first pre base sigma own h H d F a n f c b sf ty q finish ix
    w s x fuel ds limits G St D m slot gen vt cq gq t dt A B method j initial past close,
  let arg := ArgumentsAt ty q finish in
  let cont := after_selected a arg n f final_index c in
  let resume := fun env => run_statement variable_kind None env SSkip cont in
  let ret := fun v => Leave (Leave (index_exit finish n v)) in
  let cv := conversion_branch definition_test definition_error SSkip in
  let cmd := select_code a (at_cell c) (at_cell f) (at_cell (S n)) (RClass 9%positive) ty q
    (at_cell b) (at_cell sf) variable_kind None cv definition_test definition_error SSkip resume ret in
  let entry := (sigma,Running cmd F (State H (S d))) in
  let node := at_host i sigma own h cmd F in
  let factor := Syntax.Prim Syntax.OConvert w s [x] in
  owed i -> fit (environment i) -> followed first pre node -> through_call i origin (table_reply i base) pre entry ->
  client_at i node entry -> retained a t 0 b (enc_of_term factor) H ->
  fetch H (at_cell c) = Some (V_index ix) -> fits_index ix ->
  fetch H ty = Some (type_value w s) -> fetch H q = Some (factor_vector [factor]) ->
  NativeUnrBufferHost.whole own q = false ->
  NativeKernelLinear.builder_at H a ds limits G fuel St -> NativeKernelTrees.term_fits x ->
  variable_link a H D m slot gen vt ->
  selected_call i origin pre base sigma own h H (S d) F a b cmd q ix w s [factor] fuel
    cq A B method j gq t dt 0 D m slot gen vt ds limits G St initial past close ->
  index_answer i origin first own H finish n F ix \/
  conversion_pending i origin first own H d F a n f c b sf ty q finish ix w s x fuel
    ds limits G St D m slot gen vt cq gq t dt A B method j.
Proof.
  intros * Ow Fit Prior Before Seen Keep Read Size Ty Factors Proper Model Good Vars Choice.
  pose proof (proj1 (proj2 Keep)) as Term.
  destruct fuel as [|r].
  { left. exact (variable_at_limit i origin first pre base sigma own h H d F a n f c b sf ty q finish ix
      w s x ds limits G St Prior Before Seen Term Read Size Ty Factors Proper Model). }
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as (fields & Obj).
  destruct (conversion_selected i origin pre base sigma own h H (S d) F a b (at_cell c) (at_cell f)
    (at_cell (S n)) (RClass 9%positive) ty q (at_cell sf) variable_kind None
    definition_test definition_error SSkip definition_test definition_error SSkip resume ret ix w s x _
    fields (proj1 Before) Seen Term Factors Proper Ty Read Size Obj)
    as (cl & es & events & saved & Look & Quiet & Free & Walk & Full & At).
  pose proof (running_below _ _ _ _ _ _ _ _ Seen) as Low.
  destruct (pointed_builder H (S d) a b cl ds limits G (S r) St Syntax.OConvert w s [x]
    Low Model Term Look) as (New & Apart & Prim).
  set (p := prim_at (at_cell b) (generation cl)) in *.
  set (N := (S d,Cell 0 (VPtr (Some p))) :: H) in *.
  set (k := definition_resume false a ty q finish n f c b sf (S d)).
  set (call := convert_entry a ix p k).
  set (stack := Automatic (S d) :: F) in *.
  set (clock := S (conversion_clock (S d))) in *.
  assert (Selected : branch w s [factor] = Convert x).
  { unfold branch,factor. rewrite Nat.eqb_refl. destruct s; reflexivity. }
  unfold selected_call in Choice. rewrite Selected in Choice.
  destruct Choice as (old & nextk & _ & _ & entryh & g & _ & _ & _ & _ & (_ & _ & Linked & _) & _).
  pose proof (retained_fresh _ _ _ _ _ _ _ (Cell 0 (VPtr (Some p))) Low Keep) as Still.
  destruct (retained_link i (Site (divisions_field a) cq A B method j) entryh gq t dt g sigma own saved
    call stack N clock a 0 b _ eq_refl Linked Still At) as (g' & Link).
  assert (Current : carrying i origin base (pre ++ es) sigma own saved call stack N clock
      a 1 D m slot gen vt cq gq t dt g' A B method j).
  { split; [exact Full|]. split; [exact At|]. split; [exact Link|]. split; [exact (proj1 Still)|].
    destruct Vars as (Table & Bound & Get). split; [exact Table|]. split; [exact Bound|].
    unfold N. rewrite NativeCxxLogic.fetch_there; [exact Get|].
    exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Get Low)). }
  destruct (checked_conversion i origin first (pre ++ es) base sigma own saved k stack N clock a ix p
    w s x r 1 D m slot gen vt cq gq t dt g' A B method j ds limits G St d Ow Fit
    (follow_part _ _ _ _ _ _ Prior (physical_client _ _ _ Walk) (eq_trans Free (eq_sym Quiet)))
    Current New Prim Apart Size Good (or_introl eq_refl)) as [Exit|ReadOperand].
  - left. exact (definition_returns i origin first own false a ty q finish n f c b sf (S d)
      (Cell 0 (VPtr (Some p))) H F ix Read Exit).
  - right. exists r,cl. exact (conj eq_refl (conj Look ReadOperand)).
Qed.
