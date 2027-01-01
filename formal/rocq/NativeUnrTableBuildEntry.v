From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTableCompared NativeUnrTablePickedPolicy NativeUnrTablePickedWalk NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Syntax Linear NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues NativeKernelLinearMembers
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeUnrTableRank NativeUnrTableValues NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeCxxOrderBridge NativeUnrCalls NativeUnrBufferTags.
From CppL Require Import NativeUnrTableDispatch NativeUnrTableSource
  NativeUnrTableBirth NativeUnrTableArguments NativeUnrTablePathStep NativeUnrTableRegistrationHost NativeUnrTableSubtractCalls
  NativeUnrTableSubtractBridge NativeUnrTableSubtractReference NativeUnrTableSubtractDispatch NativeUnrTableClientPath NativeUnrTableRegistrationConstrain.
From CppL Require Import NativeUnrTableSubtractLoop NativeUnrTableSubtractResult NativeUnrTableRangeSteps.
From CppL Require NativeUnrTablePathRepeat NativeKernelSubtractDiagnostic.
From CppL Require Import NativeUnrTableSubtractText NativeUnrTableSubtractRange.
From CppL Require Import NativeUnrTableNaturalInsert NativeUnrTableScaleMultiply NativeUnrTableScaleProduct NativeUnrTableScaleTurn.
From CppL Require Import NativeUnrTableScaleText NativeUnrTableSubtractCopy NativeUnrTableSubtractInvocation.
From CppL Require NativeUnrTableRegistrationRange.
From CppL Require Import NativeUnrTableFinishText.
From CppL Require Import NativeUnrTableBuildText NativeUnrTableBuildOwner NativeUnrTableBuildInvocation
  NativeUnrTableBuildNegated NativeUnrTableQueries NativeUnrTableScaleInvocation NativeUnrTableFinishInvocation
  NativeUnrTableRegistrationOwnership NativeUnrTableSubtractRelease.
From CppL Require NativeKernelOrderedTableRemovePure NativeUnrTableRegistrationReads.
From CppL Require Import NativeUnrTableBuildEmpty.
From CppL Require Import NativeUnrTableBuildOperands NativeUnrTableBuildResult.
From CppL Require Import NativeUnrTableBuildContinue.
From CppL Require NativeUnrTableBuildPrefixExit.
Import BodySteps NativeUnrRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation charged := NativeUnrTableStack.charged.
Local Abbreviation diagnostic_cost := NativeUnrTablePathRepeat.diagnostic_cost.
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry NativeUnrMarks.given_here.

Definition lhs_tail := Eval vm_compute in
  match kernel_function 444 with
  | Some f => match fn_body f with Some (SBlock (SSeq _ body)) => body | _ => SSkip end
  | None => SSkip end.
Definition from_lhs this prim result :=
  let env := ub_params this prim in
  let ty := declared_type kernel_names kernel_global kernel_tables division_scope
       (NativeUnrSource.declared env) RAny lhs_init in
  NativeUnrLibrary.into kernel_layout RAny result (fun v =>
    NativeUnrSource.with_object kernel_tables kernel_marks None RAny v
      (fun a => run_statement ub_kind None (("lhs",LObj ty a)::env) lhs_tail (fun _ => done CNext))
      (fun c => then_ (done c) (done CNext)
         (fun u => NativeUnrSource.returned ub_kind u Return))).
Definition value_argument prim cl index :=
  extend (generation cl) (NativeCxxValue.member prim F_arguments) (PIdx index).
Definition value_call this prim cl index k := Invoke 440
    [RLoc this; RLoc (value_argument prim cl index); RLoc (NativeCxxValue.member prim F_type)] k.

Ltac value_reads prim Args At Live Builder :=
  apply pass_order; let digit := fresh "digit" in intro digit;
  cbv beta; binary_arguments; expose_source;
  let Plain := fresh "Plain" in
  assert (Plain : NativeUnrMarks.table_here kernel_marks division_scope
     (EMember (EId "primitive" []) "arguments") = false) by (vm_compute; reflexivity);
  change (NativeUnrMarks.table_here kernel_marks _ _)
    with (NativeUnrMarks.table_here kernel_marks division_scope (EMember (EId "primitive" []) "arguments"));
  rewrite Plain; expose_source;
  do 2 (eapply pass_inside_load; [exact Args|reflexivity|
    cbn [NativeCxxValue.member NativeCxxValue.path]; destruct (NativeCxxValue.path prim); discriminate|expose_source]);
  eapply pass_part; [exact At|exact Live|expose_source];
  eapply pass_peek; [exact Builder|reflexivity|expose_source]; apply resting.

Lemma unbounded_first : forall E M n this prim o w s x y ret K fields cl,
  fetch M this = Some (VObj C_Builder fields) ->
  fetch M prim = Some (NativeKernelLinear.enc_prim o w s [x;y]) ->
  lookup (root prim) M = Some cl -> current prim cl = true ->
  passage E [] (Running (Invoke 444 [RLoc this;RLoc prim] ret) K (State M n))
    (Running (value_call this prim cl 0 (from_lhs this prim)) (Caller ret::K) (State M (S n))).
Proof.
  intros * Builder Get At Live.
  pose proof (primitive_parts _ _ _ _ _ _ _ Get) as [_ Args].
  nested_call. expose_source.
  eapply pass_peek;[exact Get|reflexivity|expose_source]. value_reads prim Args At Live Builder.
Qed.

Lemma unbounded_second : forall E M n this prim o w s x y ret K fields cl lhs a,
  fetch M this = Some (VObj C_Builder fields) ->
  fetch M prim = Some (NativeKernelLinear.enc_prim o w s [x;y]) ->
  lookup (root prim) M = Some cl -> current prim cl = true -> NativeCxxLogic.below n M ->
  passage E [] (Running (from_lhs this prim (successful lhs a)) (Caller ret :: K) (State M n))
    (Running (value_call this prim cl 1 (from_rhs this prim n)) (result_stack n ret K)
      (State (held_sub n lhs a M) (S (S n)))).
Proof.
  intros * Builder Get At Live Low.
  pose proof (primitive_parts _ _ _ _ _ _ _ Get) as [_ Args].
  set (N := held_sub n lhs a M).
  assert (Args' : fetch N (NativeCxxValue.member prim F_arguments) = Some (arguments_value x y)).
  { unfold N,held_sub. rewrite NativeCxxLogic.fetch_there; [exact Args|].
    exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Args Low)). }
  assert (At' : lookup (root prim) N = Some cl).
  { unfold N,held_sub. rewrite NativeCxxHeapLogic.lookup_cons_ne; [exact At|].
    exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Get Low)). }
  assert (Builder' : fetch N this = Some (VObj C_Builder fields)).
  { unfold N,held_sub. rewrite NativeCxxLogic.fetch_there; [exact Builder|].
    exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Builder Low)). }
  expose_source. apply pass_begin. expose_source.
  eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  value_reads prim Args' At' Live Builder'.
Qed.

(* Specialize once on entry, then again at the clock and store
   returned by value. These are allowed to differ. *)
Lemma operand_entries : forall i u sigma own M n this prim o w s x y ret K fields,
  fetch M this = Some (VObj C_Builder fields) ->
  fetch M prim = Some (NativeKernelLinear.enc_prim o w s [x;y]) ->
  exists cl,
    lookup (root prim) M = Some cl /\
    fetch M (NativeCxxValue.member prim F_type) = Some (type_value w s) /\
    fetch M (value_argument prim cl 0) = Some (enc_of_term x) /\
    fetch M (value_argument prim cl 1) = Some (enc_of_term y) /\
    reads_to i u sigma own (Invoke 444 [RLoc this; RLoc prim] ret) K (State M n)
      (value_call this prim cl 0 (from_lhs this prim)) (Caller ret :: K) (State M (S n)) /\
    forall lhs a, reads_to i u sigma own (from_lhs this prim (successful lhs a)) (Caller ret :: K) (State M n)
      (value_call this prim cl 1 (from_rhs this prim n)) (result_stack n ret K)
      (State (held_sub n lhs a M) (S (S n))).
Proof.
  intros * Builder Get.
  pose proof (primitive_parts _ _ _ _ _ _ _ Get) as [TypeOf Args].
  pose proof Get as Read. unfold fetch in Read.
  destruct (lookup (root prim) M) as [cl|] eqn:At; [|discriminate Read].
  destruct (current prim cl) eqn:Live; [|discriminate Read].
  exists cl. split; [reflexivity|]. split; [exact TypeOf|].
  split; [eapply NativeCxxLogic.fetch_extend; [exact At|exact Args|reflexivity]|].
  split; [eapply NativeCxxLogic.fetch_extend; [exact At|exact Args|reflexivity]|].
  split.
  - apply reads_client.
    exact (unbounded_first (actual i) M n this prim o w s x y ret K fields cl Builder Get At Live).
  - intros lhs a h Seen. pose proof (running_below _ _ _ _ _ _ _ _ Seen) as Low.
    refine (reads_client i u sigma own _ _ _ _ _ _ _ h Seen).
    exact (unbounded_second (actual i) M n this prim o w s x y ret K fields cl lhs a Builder Get At Live Low).
Qed.

Inductive value_position : Type :=
| LeftValue
| RightValue (l : nat) (lhs : list (nat * Z)) (x : Z).
Definition at_value pos this prim :=
  match pos with LeftValue => from_lhs this prim | RightValue l _ _ => from_rhs this prim l end.
Definition value_locals pos M :=
  match pos with LeftValue => M | RightValue l lhs x => held_sub l lhs x M end.
Definition value_frames pos ret K :=
  match pos with LeftValue => Caller ret :: K | RightValue l _ _ => result_stack l ret K end.
Definition value_error v := Normal (RVal (VExp (RClass C_Expression) (RClass C_CoreError) false v)).
Definition forwarded E n v :=
  match refusal E v (S n) with
  | Some err => Thrown err
  | None => Normal (RVal (VExp (ROpt (RClass C_Expression)) (RClass C_CoreError) false v))
  end.
Ltac value_error_member name := NativeUnrTableBuildPrefixExit.error_member name.
Ltac drop_values :=
  repeat apply pass_drop;
  refine (crossing _ _ (Action Unwind) _ _ [] _ _ (resting _ _)); [exact I|intros; reflexivity].
Lemma value_unwinds : forall E M n this prim pos e ret K,
  passage E [] (ends (at_value pos this prim) (value_frames pos ret K)
      (State (value_locals pos M) n) (Thrown e)) (ends ret K (State M n) (Thrown e)).
Proof. intros. destruct pos; cbn [ends value_frames value_locals]; drop_values. Qed.

Lemma value_rejected : forall E M n this prim pos v ret K,
  core_error v ->
  passage E (copy_request v (S n)) (ends (at_value pos this prim) (value_frames pos ret K)
      (State (value_locals pos M) n) (value_error v))
    (ends ret K (State M (after v (S n))) (forwarded E n v)).
Proof.
  intros * (k & s & B & ->).
  set (err := VObj C_CoreError [(F_kind,VEnum E_CoreErrorKind k);(F_detail,VStr s)]).
  destruct pos; cbn [ends value_error at_value]; expose_source; apply pass_begin; expose_source.
  all: eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  all: first [value_error_member "lhs"|value_error_member "rhs"].
  all: eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  all: eapply pass_part; [exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)|reflexivity|expose_source].
  all: eapply pass_load with (v:=err);
    [unfold fetch; cbn [tick born memory next root extend at_cell];
      rewrite NativeCxxHeapLogic.lookup_cons_eq; reflexivity|reflexivity|reflexivity|].
  all: unfold copy_request, after, forwarded, refusal; destruct s; expose_source;
    cbn [err owns_storage orb].
  all: try solve [repeat (apply pass_leave; expose_source); step_control; apply resting].
  all: apply pass_acquire; cbn [born memory next].
  all: lazymatch goal with |- (match serve ?platform ?stamp 0 ?needs with _ => _ end) =>
    destruct (serve platform stamp 0 needs)
  end.
  all: first [drop_values | expose_source; repeat (apply pass_leave; expose_source); step_control; apply resting].
Qed.

Definition failure_exit E n prior c result :=
  (exists v, prior = value_error v /\ core_error v /\
     c = after v (S n) /\ result = forwarded E n v) \/
  (exists e, prior = Thrown e /\ c = n /\ result = Thrown e).

Theorem failed_operand : forall i u sigma own ret K M this prim pos n prior h origin pre,
  let k := at_value pos this prim in let F := value_frames pos ret K in
  let N := value_locals pos M in let here := (sigma,ends k F (State N n) prior) in
  let initial := response_point (actual i) sigma own h k F prior 0 in
  ((exists v, prior = value_error v /\ core_error v) \/ (exists e, prior = Thrown e)) ->
  through_call i origin (table_reply i u) pre here -> client_at i initial here ->
  charged (actual i) prior (requests pre) ->
  exists es events final c result,
    let target := (sigma,ends ret K (State M c) result) in
    let finish := response_point (actual i) sigma own final ret K result 0 in
    physical_path initial events finish /\ requests events = requests es /\
    through_call i origin (table_reply i u) (pre ++ es) target /\ client_at i finish target /\
    charged (actual i) result (requests (pre ++ es)) /\ failure_exit (actual i) n prior c result.
Proof.
  intros * Cases Through At Paid.
  assert (Exit : exists c result cost,
    passage (actual i) cost (snd here) (ends ret K (State M c) result) /\
    charged (actual i) result (requests pre ++ cost) /\ failure_exit (actual i) n prior c result).
  { destruct Cases as [(v & -> & Err)|(e & ->)].
    - exists (after v (S n)),(forwarded (actual i) n v),(copy_request v (S n)).
      split; [exact (value_rejected _ _ _ this prim pos _ _ _ Err)|].
      split; [|left; exists v; auto].
      unfold forwarded,refusal,copy_request. destruct (owns_storage v); [|intros ? Bad; discriminate].
      destruct (serve (actual i) (S n) 0 (copy_needs v)) eqn:Serve;
        intros ex Bad _; inversion Bad; subst.
      exists (S n),0,(copy_needs v). split; [apply in_or_app; right; now left|assumption].
    - exists n,(Thrown e),[]. split; [exact (value_unwinds _ _ _ this prim pos _ _ _)|].
      rewrite app_nil_r. split; [exact Paid|right; exists e; auto]. }
  destruct Exit as (c & result & cost & Text & Charge & Out).
  destruct (response_progress i origin pre u sigma own h k F N n prior ret K (State M c) result cost
    Through At Text) as (es & events & final & No & Free & Walk & Done & Seen).
  exists es,events,final,c,result.
  split; [now apply physical_client|]. split; [now rewrite No|]. split; [exact Done|].
  split; [exact Seen|]. split; [|exact Out]. unfold requests in *. now rewrite flat_map_app,No.
Qed.
