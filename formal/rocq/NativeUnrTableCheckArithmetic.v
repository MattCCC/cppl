From Stdlib Require Import Sorting.Sorted List String Bool ZArith Arith Lia Sorting.Permutation.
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
From CppL Require Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues NativeKernelLinearMembers
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeUnrTableRank NativeUnrTableValues NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeCxxOrderBridge NativeUnrCalls NativeUnrBufferTags.
From CppL Require Import NativeUnrTableDispatch NativeUnrTableSource
  NativeUnrTableBirth NativeUnrTableArguments NativeUnrTablePathStep NativeUnrTableRegistrationHost NativeUnrTableSubtractCalls
  NativeUnrTableSubtractBridge NativeUnrTableClientPath NativeUnrTableRegistrationConstrain.
From CppL Require Import NativeUnrTableSubtractReference NativeUnrTableSubtractDispatch NativeUnrTableRangeSteps NativeUnrTableSubtractResult
  NativeUnrTableSubtractLoop NativeUnrTableCoefficients NativeUnrTableCombination NativeUnrTableAccumulate NativeUnrTableConstant NativeUnrTableSumExit
  NativeUnrTableCombineRows NativeUnrTableIndexGuard NativeUnrTableIteration NativeUnrTableScaleText NativeUnrTableZeroScan NativeUnrTableSumLoop.
From CppL Require NativeKernelContradiction NativeUnrTableRegistrationRange.
From CppL Require Import NativeKernelCertificate NativeArithmeticCertificate Certificate.
Import BodySteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.

From CppL Require Import NativeUnrTableContradiction NativeUnrTablePathGuard NativeUnrTableBuildOperand
  NativeUnrTableExecution NativeUnrTableBuildSystemCall.
From CppL Require Import NativeKernelContradiction NativeUnrTableCheckSum.
From CppL Require NativeKernelRefutes.
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class
  NativeUnrMarks.table_entry NativeUnrMarks.given_here NativeCxxInteger.convert.
From CppL Require Import NativeUnrTableCheckDescend NativeUnrTableCheckRoot NativeUnrTableBuildSystem.
From CppL Require NativeUnrBufferFactSource.
Local Abbreviation scope := NativeUnrBufferFactSource.under_scope.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation check_kind := (ByValue (RExp RUnit (RClass C_Rejection))).
Local Abbreviation under := (NativeUnrSource.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks scope check_kind None).
Local Abbreviation text := (NativeUnrSource.eval kernel_names kernel_global kernel_layout kernel_tables marks scope).
From CppL Require Import NativeUnrTableBuildBoundsReturn NativeUnrTablePathConvertScope.
From CppL Require Import NativeUnrTableRouting NativeUnrTablePicks NativeUnrTableOrigin NativeUnrTableAlive
  NativeUnrTableReceivers NativeUnrTableOwnership
  NativeUnrTableRevisit NativeUnrTableBuilderFrame NativeUnrTableRowAccess NativeUnrTableSumRequest
  NativeUnrTableSumCalls NativeUnrTableBufferFrame NativeUnrTableSecured NativeUnrTableStorage.
From CppL Require NativeUnrTablePathSingleton.
Local Abbreviation runs := (walk point event stepP).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Local Abbreviation on_client y p := (exists site, snd (A.active (fst (snd y))) = AtClient site p).
From CppL Require NativeKernelFactObjects NativeKernelCheckLin NativeKernelChecker NativeKernelEvidence Linear LinearCanonical.
From CppL Require Import NativeUnrScope NativeUnrTableSorted NativeUnrTableSystemResume NativeUnrTableRequests.

Fixpoint system_blocks (s : stmt) : list stmt :=
  match s with
  | SSeq (SDecl _ "system" _) _ => [s]
  | SSeq a b | SIf _ _ _ a b => system_blocks a ++ system_blocks b
  | SBlock a | STry a _ => system_blocks a
  | _ => []
  end.
Definition linear_tail := Eval vm_compute in
  match kernel_function 321 with
  | Some f => match fn_body f with
    | Some s => match system_blocks s with [SSeq _ tail] => tail | _ => SSkip end
    | _ => SSkip end
  | _ => SSkip end.
Definition translate_block := SSeq (SDecl (TyConst TyAuto) "system" (IEq translate_facts)) linear_tail.

Lemma translation_in_under :
  match kernel_function 321 with
  | Some f => match fn_body f with
    | Some s => (scope_of f,kind_of kernel_names (scope_of f) (fn_return f),system_blocks s)
    | _ => (scope,None,[]) end
  | _ => (scope,None,[]) end = (scope,Some check_kind,[translate_block]).
Proof. vm_compute. reflexivity. Qed.

Definition with_system env p :=
  let ty := NativeCxxSemantics.declared_type kernel_names kernel_global kernel_tables scope
    (NativeUnrSource.declared env) RAny (IEq translate_facts) in
  ("system",LObj ty p)::env.
Definition after_translation env k ret r :=
  NativeUnrLibrary.into kernel_layout RAny r (fun v =>
    NativeUnrSource.with_object kernel_tables marks None RAny v
      (fun p => under (with_system env p) linear_tail k) ret).
Lemma translated : forall env k ret,
  under env translate_block k ret = text env translate_facts (after_translation env k ret).
Proof. reflexivity. Qed.
Definition system_value v := VExp (RClass C_ArithmeticSystem) (RClass C_CoreError) true v.
Definition system_store M a v : NativeCxxLogic.heap := (a,Cell 0 (system_value v))::M.

Definition accepted_lin := RVal (VExp RUnit (RClass C_Rejection) true VUnit).
Definition accept_after E after ret :=
  forall M n v f w K, passage E []
    (Running (after (RVal (VExp RUnit RStr true w))) (Automatic n :: K) (State (system_store M n v) f))
    (Running (ret (CReturn accepted_lin)) K (State M (S f))).


From CppL Require Import NativeUnrTableBuildAdmission NativeUnrTablePathSingleton.
From CppL Require NativeKernelDescriptions NativeKernelContext NativeUnrBufferReview NativeUnrBufferAccessScopes
  NativeUnrBufferAccessUnderPrefix NativeUnrBufferAccessPayloadScope.

(* Diagnostic concatenation may allocate before or after a nested call.
   Keep the actual order and the request responsible for any exception. *)
Local Abbreviation pending i sigma own h x :=
  ((actual i,(sigma,replay own h x)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_path := (walk NativeUnrBufferEndpoint.point event non_table_step).
Definition rejection kind msg := VObj C_Rejection [(F_kind,VEnum E_RejectionKind kind);(F_detail,VStr msg)].
Definition reject_call kind msg := Invoke 319 [RVal (VEnum E_RejectionKind kind);RVal (VStr msg)].
Definition declined i M K ret kind own first :=
  exists events rho out clock answer,
    let k := fun v => ret (CReturn v) in
    let final := response_point (actual i) rho own out k K answer 0 in
    client_path first events final /\
    client_at i final (rho,ends k K (State M clock) answer) /\
    NativeUnrTableStack.charged (actual i) answer (requests events) /\
    match answer with
    | Normal v => exists msg, v = RVal (VExp RUnit (RClass C_Rejection) false (rejection kind msg))
    | Thrown _ => True
    end.
Definition declines i M K ret kind x :=
  forall tau own h, client_at i (pending i tau own h x) (tau,x) ->
  declined i M K ret kind own (pending i tau own h x).

Lemma rejecting_call : forall E kind msg n M k K,
  passage E [] (Running (reject_call kind msg k) K (State M n))
    (Running (k (RVal (VUnexpected (rejection kind msg)))) K (State M (S (S n)))).
Proof.
  intros. unfold reject_call. nested_call. expose_source.
  do 2 (apply pass_begin;expose_source).
  eapply pass_load;[unfold fetch;cbn [born memory next root at_cell];rewrite NativeCxxHeapLogic.lookup_cons_ne by lia;rewrite NativeCxxHeapLogic.lookup_cons_eq;reflexivity|reflexivity|reflexivity|expose_source].
  eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  eapply pass_write;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|apply NativeCxxHeapLogic.assign_cell_here|expose_source].
  do 2 (apply pass_leave;expose_source).
  step_control. apply resting.
Qed.

Local Abbreviation pending_join := NativeUnrTableArguments.walks_together.
Lemma before_decline : forall i M K ret kind x y,
  NativeUnrTableClientPath.live_client y -> (exists es, client_trace (actual i) x es y) ->
  declines i M K ret kind y -> declines i M K ret kind x.
Proof.
  intros * Live (es & Steps) Next tau own h At.
  destruct (trace_client i tau own h _ _ _ Steps Live At) as (held & Prefix & _ & Here).
  destruct (Next tau own held Here) as (fs & rho & out & d & r & Walk & End & Paid & Result).
  exists (es ++ fs),rho,out,d,r.
  exact (conj (pending_join _ _ _ Prefix _ _ Walk) (conj End (conj (paid_tail _ _ _ es fs Paid) Result))).
Qed.

Lemma decline_segment : forall i M K ret kind x y,
  passage (actual i) [] x y -> NativeUnrTableClientPath.live_client y ->
  declines i M K ret kind y -> declines i M K ret kind x.
Proof.
  intros * Path Live. apply before_decline;[exact Live|].
  destruct (Path (turn (actual i))) as (es & Steps & _). exists es.
  replace (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) with (actual i) in Steps
    by (generalize (actual i);intros [];reflexivity). exact Steps.
Qed.

Lemma decline_order : forall i M K ret kind n N J k,
  declines i M K ret kind (Running (k (turn (actual i) n)) J (State N (S n))) ->
  declines i M K ret kind (Running (Choose k) J (State N n)).
Proof.
  intros * Next. eapply before_decline;[| |exact Next];[exact I|].
  exists [Tick]. econstructor;[split;[reflexivity|intros;exact (conj I eq_refl)]|intros;reflexivity|constructor].
Qed.

Definition unwind_to E M K N J := forall e f,
  passage E [] (Unwound e J (State N f)) (Unwound e K (State M f)).

Lemma decline_unwind : forall i M K ret kind n N J tau own h e es first,
  unwind_to (actual i) M K N J ->
  client_path first es (pending i tau own h (Unwound e J (State N n))) ->
  client_at i (pending i tau own h (Unwound e J (State N n))) (tau,Unwound e J (State N n)) ->
  NativeUnrTableStack.charged (actual i) (@Thrown rv e) (requests es) ->
  declined i M K ret kind own first.
Proof.
  intros * Unwind Walk At Paid.
  destruct (Unwind e n (turn (actual i))) as (fs & Steps & Clear).
  replace (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) with (actual i) in Steps
    by (generalize (actual i);intros [];reflexivity).
  destruct (trace_client i tau own h _ _ _ Steps I At) as (out & Trail & _ & End).
  exists (es ++ fs),tau,out,n,(Thrown e).
  split;[exact (pending_join _ _ _ Walk _ _ Trail)|]. split;[exact End|]. split;[|exact I].
  unfold requests in *. rewrite flat_map_app,Clear,app_nil_r. exact Paid.
Qed.

Lemma decline_pay : forall i M K ret kind n N J ds k,
  unwind_to (actual i) M K N J ->
  (serve (actual i) n 0 ds = None ->
    declines i M K ret kind (Running k J (State N (S n)))) ->
  declines i M K ret kind (Running (Acquire ds k) J (State N n)).
Proof.
  intros * Drop Next.
  destruct (serve (actual i) n 0 ds) as [e|] eqn:Serve.
  - intros tau own h At.
    assert (Steps : client_trace (actual i) (Running (Acquire ds k) J (State N n)) [RequestAt n 0 ds]
        (Unwound e J (State N (S n)))).
    { econstructor;[split;[reflexivity|intros;exact (conj I eq_refl)]| |constructor].
      intros. cbn [step NativeUnrMachine.perform next]. rewrite Serve. reflexivity. }
    destruct (trace_client i tau own h _ _ _ Steps I At) as (out & Trail & _ & End).
    refine (decline_unwind i M K ret kind (S n) N J tau own out e _ _ Drop Trail End _).
    intros err Eq _. injection Eq as <-. exists n,0,ds. exact (conj (or_introl eq_refl) Serve).
  - eapply before_decline;[| |exact (Next eq_refl)];[exact I|].
    exists [RequestAt n 0 ds]. econstructor;[split;[reflexivity|intros;exact (conj I eq_refl)]| |constructor].
    intros. cbn [step NativeUnrMachine.perform next]. rewrite Serve. reflexivity.
Qed.

Lemma decline_text : forall i M K ret kind n N J j a k,
  owed i -> fit (environment i) -> unwind_to (actual i) M K N J ->
  NativeUnrBufferReview.client_number j = true ->
  (NativeCxxLogic.below n N ->
   NativeCxxLogic.pure (kernel (NativeUnrRun.choosing_as (replying (environment i)
       (table_reply i (turn (actual i))))) j [a]) N n some_text NativeCxxLogic.only_allocation) ->
  (forall d msg, n <= d -> declines i M K ret kind (Running (k (RVal (VStr msg))) J (State N d))) ->
  declines i M K ret kind (Running (Invoke j [a] k) J (State N n)).
Proof.
  intros * Ow Fit Drop Number Text Next tau own h At.
  destruct (pure_client i tau own h k J N n j [a] some_text NativeCxxLogic.only_allocation Ow Fit At Number
    (Text (running_below _ _ _ _ _ _ _ _ At)))
    as (es & rho & held & d & [v|e] & Body & _ & Seen & Paid & Later & Good).
  - destruct Good as [msg ->].
    destruct (Next d msg Later rho own held Seen) as (fs & sig & saved & f & r & Walk & End & Cost & Result).
    exists (es ++ fs),sig,saved,f,r.
    exact (conj (pending_join _ _ _ Body _ _ Walk) (conj End (conj (paid_tail _ _ _ es fs Cost) Result))).
  - exact (decline_unwind i M K ret kind d N J rho own held e _ _ Drop Body Seen Paid).
Qed.

Lemma decline_done : forall i M K ret kind f msg,
  declines i M K ret kind
    (Running (ret (CReturn (RVal (VExp RUnit (RClass C_Rejection) false (rejection kind msg))))) K (State M f)).
Proof.
  intros * tau own h At.
  exists [],tau,h,f,(Normal (RVal (VExp RUnit (RClass C_Rejection) false (rejection kind msg)))).
  split;[constructor|]. split;[exact At|]. split;[intros ? Eq;discriminate|now exists msg].
Qed.

Lemma no_handoff : forall j sc env es, NativeUnrMarks.spans_of marks j = [] ->
  NativeUnrMarks.variant (NativeUnrMarks.mk_limit marks) j (NativeUnrSource.handed marks sc env j es) = j.
Proof.
  intros * Plain. unfold NativeUnrSource.handed. rewrite Plain. destruct (filter _ _);reflexivity.
Qed.

Definition decline_after after env ret :=
  forall i B d obj f msg frames V goal P, owed i -> fit (environment i) ->
  assoc "proposition" env = Some (LRef V goal) ->
  assoc "RejectionKind::ProofShapeMismatch" env = None ->
  NativeCxxLogic.below d B -> d < f -> fetch B goal = Some (enc_of_prop P) ->
  NativeKernelTrees.prop_fits P ->
  declines i B frames ret 2%Z (Running (after (RVal (VExp RUnit RStr false (VStr msg))))
    (Automatic d :: frames) (State (system_store B d obj) f)).

Local Ltac expose_decline :=
  lazymatch goal with |- declines ?i ?M ?K ?ret ?kind (Running ?cmd ?J ?s) =>
    let hd := eval hnf in cmd in change (declines i M K ret kind (Running hd J s))
  end.

Local Ltac reject_order :=
  apply decline_order; cbv beta;
  lazymatch goal with |- declines _ _ _ _ _ (Running (in_any_order ?n ?us ?fn ?k) _ _) =>
    let head := eval hnf in us in
    let args := lazymatch head with ?x :: ?tail =>
       let rest := eval hnf in tail in
       lazymatch rest with ?y :: ?endargs => constr:([x;y]) end end in
    change us with args;
    let Order := fresh "Order" in
    assert (Order : n mod 2 = 0 \/ n mod 2 = 1)
      by (pose proof (Nat.mod_upper_bound n 2 ltac:(discriminate)); lia);
    unfold in_any_order at 1;
    cbn [map List.length NativeCxxOperands.indexed NativeCxxOperands.ordered];
    destruct Order as [-> | ->]; cbn [NativeCxxOperands.taken_out];expose_decline
  end.

Local Ltac decline_read :=
  eapply decline_segment;
  [lazymatch goal with
    | |- ?path (Running (Inspect _ _) _ _) _ => apply pass_remember
    | |- ?path (Running (Unchanged _ _) _ _) _ => apply pass_unchanged;[reflexivity|]
    | |- ?path (Running (Load _ _) _ _) _ =>
        eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|]
   end;apply resting|exact I|expose_decline].

Local Ltac decline_allocate :=
  lazymatch goal with |- declines _ _ _ _ _ (Running (Acquire _ _) _ _) => idtac end;
  apply decline_pay;
    [intros ? ?;repeat apply pass_drop;apply resting|intros _;expose_decline].

Local Ltac error_object :=
  change (NativeUnrSource.object_class marks _ _ _) with (@None string);expose_decline;
  change (NativeUnrMarks.table_here marks _ _) with false;expose_decline;
  eapply decline_segment;
  [eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source];
   eapply pass_part;[cbn [born memory next root at_cell];apply NativeCxxHeapLogic.lookup_cons_eq|reflexivity|expose_source];
   apply resting|exact I|].

Local Ltac decline_error := error_object;decline_read.

(* The enum and message, then the choice between the prefix and error
   detail. The selector holds a reference until both operands are ready. *)
Local Ltac start_rejection Names :=
  eapply decline_segment;
  [expose_source;apply pass_begin;expose_source;
   eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source];
   cbn [with_system NativeUnrSource.drops_self assoc filter];Names;expose_source;
   unfold NativeUnrSource.roles_in;
   cbn [NativeUnrSource.drops_self NativeUnrSource.rests NativeUnrSource.resting
     NativeUnrSource.operand_of existsb spends];Names;expose_source;
   do 2 (cbn [with_system NativeUnrSource.drops_self assoc filter];Names;expose_source);
   apply resting|exact I|];
  reject_order;cbn [with_system assoc];Names;expose_decline;
  reject_order;decline_read;
  lazymatch goal with
  | |- declines _ _ _ _ _ (Running (Choose _) _ _) => idtac
  | _ => decline_error;decline_read
  end.

Local Ltac text_operands :=
  reject_order;decline_read;try (decline_allocate;decline_read;decline_read).

Local Ltac remaining_text :=
  repeat lazymatch goal with
  | |- declines _ _ _ _ _ (Running (Acquire _ _) _ _) => decline_allocate
  | |- declines _ _ _ _ _ (Running (Inspect _ _) _ _) => decline_read
  | |- declines _ _ _ _ _ (Running (Unchanged _ _) _ _) => decline_read
  end;
  lazymatch goal with
  | |- declines _ _ _ _ _ (Running (Load _ _) _ _) => idtac
  | _ => decline_error
  end.

Local Ltac finish_rejection Kind Clear :=
  repeat decline_allocate;
  cbn [with_system assoc];rewrite ?Kind;expose_decline;
  rewrite (no_handoff 319 _ _ _ Clear);
  eapply decline_segment;
  [refine (passage_join _ [] _ _ [] _ _ _);
   [apply rejecting_call|expose_source;repeat (apply pass_leave;expose_source);apply resting]
  |exact I|apply decline_done].

Lemma start_refutation : forall E M n env ty a p w pl v k ret K,
  NativeCxxLogic.below n M ->
  assoc "arithmetic" env = Some (LObj ty a) -> assoc "limits" env = Some (LRef w pl) ->
  fetch M a = Some (VPtr (Some p)) ->
  exists after, passage E []
    (Running (after_translation env k ret (RVal (system_value v))) K (State M n))
    (Running (refutes_call (extend 0 (at_cell n) PSome) (NativeCxxValue.member p F_certificate) pl after)
      (Automatic n :: K) (State (system_store M n v) (S (S n)))) /\ accept_after E after ret /\ decline_after after env ret.
Proof.
  intros * Below Arith Lim Ptr. eexists. split.
  { unfold after_translation. expose_source.
    apply pass_begin. expose_source.
    assert (System : fetch (system_store M n v) (at_cell n) = Some (system_value v)).
    { unfold fetch,system_store. cbn [root at_cell]. rewrite NativeCxxHeapLogic.lookup_cons_eq. reflexivity. }
    eapply pass_load;[exact System|reflexivity|reflexivity|expose_source].
    cbn [with_system NativeUnrSource.drops_self assoc filter].
    rewrite ?Arith,?Lim. expose_source.
    unfold NativeUnrSource.roles_in. cbn [NativeUnrSource.drops_self NativeUnrSource.rests NativeUnrSource.resting
      NativeUnrSource.operand_of existsb spends]. rewrite ?Arith,?Lim. expose_source.
    assert (LimitsName : assoc "limits" (with_system env (at_cell n)) = Some (LRef w pl)) by exact Lim.
    assert (ArithName : assoc "arithmetic" (with_system env (at_cell n)) = Some (LObj ty a)) by exact Arith.
    cbn [next]. rewrite LimitsName. expose_source.
    apply pass_order. intro digit. cbv beta.
    bounds_arguments E digit [RLoc (extend 0 (at_cell n) PSome); RLoc (NativeCxxValue.member p F_certificate);RLoc pl].
    - constructor;[intro cb|constructor;[intro cb|constructor;[intro cb|constructor]]].
      + expose_source.
        eapply pass_load;[exact System|reflexivity|reflexivity|expose_source].
        eapply pass_load;[exact System|reflexivity|reflexivity|expose_source].
        eapply pass_part;[cbn [tick born memory root at_cell];apply NativeCxxHeapLogic.lookup_cons_eq|reflexivity|apply resting].
      + assert (Ptr' : fetch (system_store M n v) a = Some (VPtr (Some p))).
        { unfold system_store. rewrite NativeCxxLogic.fetch_there by
            exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Ptr Below)). exact Ptr. }
        expose_source. rewrite ArithName. expose_source.
        eapply pass_load;[exact Ptr'|reflexivity|reflexivity|expose_source].
        eapply pass_load;[exact Ptr'|reflexivity|reflexivity|expose_source].
        apply resting.
      + expose_source. rewrite LimitsName. apply resting.
    - expose_source. apply resting. }
  split.
  { intros B d obj f out frames. expose_source. apply pass_begin. expose_source.
  eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  apply pass_leave. expose_source. apply pass_leave. expose_source. apply resting.
  }
  intros i B d obj f msg frames V goal P Ow Fit PropAt Kind Low Later Input Valid.
  assert (Reviewed : NativeUnrBufferReview.client_number 476 = true) by (vm_compute;reflexivity).
  assert (Plain : NativeUnrMarks.spans_of marks 476 = []) by (vm_compute;reflexivity).
  assert (Clear : NativeUnrMarks.spans_of marks 319 = []) by (vm_compute;reflexivity).
  set (N := (f,Cell 0 (VExp RUnit RStr false (VStr msg)))::system_store B d obj).
  assert (Given : NativeCxxLogic.gives N (RLoc goal) (enc_of_prop P)).
  { unfold N,system_store. cbn [NativeCxxLogic.gives].
    pose proof (NativeCxxLogic.fetch_root _ _ _ _ Input Low).
    rewrite !NativeCxxLogic.fetch_there by lia. exact Input. }
  start_rejection ltac:(rewrite ?PropAt,?Kind).
  all: text_operands.
  all: text_operands.
  all: cbn [with_system assoc];rewrite ?PropAt,?Kind;expose_decline.
  all: cbn [with_system NativeUnrSource.drops_self assoc filter];rewrite ?PropAt;expose_decline.
  all: unfold NativeUnrSource.roles_in; cbn [NativeUnrSource.drops_self NativeUnrSource.rests NativeUnrSource.resting
    NativeUnrSource.operand_of existsb spends with_system assoc filter];rewrite ?PropAt;expose_decline.
  all: cbn [with_system NativeUnrSource.drops_self assoc filter];rewrite ?PropAt;expose_decline.
  (* Describe the proposition on the same heap, under both local objects. *)
  all: rewrite (no_handoff _ _ _ _ Plain);
    apply decline_text;[exact Ow|exact Fit|intros ? ?;apply pass_drop;apply pass_drop;apply resting|exact Reviewed|
      intro Bound; exact (NativeKernelDescriptions.describe_statement_spec _ _ _ _ _ Bound Given Valid)|].
  all: intros clock statement After;expose_decline;decline_read.
  all: remaining_text.
  all: eapply decline_segment;[eapply pass_load;[exact (NativeCxxLogic.fetch_here_at _ _ _ [PError] _)|reflexivity|reflexivity|apply resting]|exact I|expose_decline].
  all: finish_rejection Kind Clear.
Qed.

Definition arithmetic_payload facts proof :=
  match enc_evid_node (NELin facts proof) with VAlt _ v => v | _ => VUnit end.

Lemma refutation_at_request : forall i tau own h env k ret K M n v ty a p w pl facts proof L
    x post z r b site u rho cmd J held mem,
  let response := after_translation env k ret in
  let first := response_point (actual i) tau own h response K (system_ok v) 0 in
  let dest := at_host i rho held mem cmd J in
  let ps := extend 0 (at_cell n) PSome in
  let q := NativeCxxValue.member p F_certificate in
  let N := system_store M n v in
  on_client x first -> client_at i first (tau,ends response K (State M n) (system_ok v)) ->
  runs x post z -> z = (r,(A.Point (b,AtClient site dest) dest [] u,0)) -> at_table dest = true ->
  assoc "arithmetic" env = Some (LObj ty a) -> assoc "limits" env = Some (LRef w pl) ->
  fetch M a = Some (VPtr (Some p)) -> fetch M p = Some (arithmetic_payload facts proof) ->
  limits_at M (RLoc pl) L ->
  exists events mid suffix live after,
    let start := at_host i tau own live (refutes_call ps q pl after) (Automatic n :: K) in
    post = events ++ suffix /\ runs x events mid /\ runs mid suffix z /\ on_client mid start /\
    src own live = State N (S (S n)) /\
    fetch N ps = Some v /\ fetch N q = Some (enc_certificate proof) /\ fetch N pl = Some (enc_limits L) /\
    passage (actual i) []
      (Running (response (RVal (system_value v))) K (State M n))
      (Running (refutes_call ps q pl after) (Automatic n :: K) (State N (S (S n)))) /\ accept_after (actual i) after ret /\ decline_after after env ret.
Proof.
  intros * At Here Tail End Table Arith Lim Ptr Value Limits.
  pose proof (response_below i tau own h response K M n (system_ok v) Here) as Low.
  destruct (start_refutation (actual i) M n env ty a p w pl v k ret K Low Arith Lim Ptr) as (after & Reach & Back).
  destruct (Reach (turn (actual i))) as (fs & Work & _).
  replace (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) with (actual i) in Work
    by (generalize (actual i);intros [];reflexivity).
  destruct (NativeUnrTablePathSingleton.trace_client i tau own h _ _ _ Work I Here)
    as (live & Walk & Hidden & Done).
  assert (Call : calling (snd z) = Some dest).
  { rewrite End. change ((if at_table dest then Some dest else None) = Some dest). now rewrite Table. }
  destruct (to_next_call _ _ _ Walk _ _ _ _ Tail At Call)
    as (mid & suffix & Cut & Head & Rest & There).
  exists fs,mid,suffix,live,after. split;[exact Cut|]. split;[exact Head|]. split;[exact Rest|].
  split;[exact There|]. split;[exact (running_view _ _ _ _ _ _ _ Done)|].
  split.
  { unfold fetch,ps,N,system_store. cbn [root at_cell extend]. rewrite NativeCxxHeapLogic.lookup_cons_eq.
    reflexivity. }
  split.
  { assert (Cert : fetch M q = Some (enc_certificate proof)).
    { exact (NativeCxxLogic.fetch_member _ _ F_certificate _ _ Value eq_refl). }
    unfold N,system_store. rewrite NativeCxxLogic.fetch_there by
      exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Cert Low)). exact Cert. }
  split;[|exact (conj Reach Back)].
  assert (Bound : fetch M pl = Some (enc_limits L)) by exact (proj2 Limits).
  unfold N,system_store. rewrite NativeCxxLogic.fetch_there by
    exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Bound Low)). exact Bound.
Qed.

(* A check either failed to copy the active constraints or retired
   the automatic Checker. Both outcomes retain the actual response. *)
Definition checker_progress i tau own x post z M n k K sys cert :=
  let act := constraints sys in
  let a := match act with [] => S n | _ => S (S n) end in
  (exists fs mid suffix out f answer,
     let final := response_point (actual i) tau own out k K answer 0 in
     post = fs ++ suffix /\ runs x fs mid /\ runs mid suffix z /\ on_client mid final /\
     client_at i final (tau,ends k K (State M f) answer) /\ n < f /\
     refutes_answer sys cert answer /\
     ((exists e, answer = Thrown e /\ act <> [] /\ serve (actual i) (S n) 0 (root_copy act) = Some e) \/
       (a < f /\ NativeCxxLogic.below a M /\ exists flag st, snd mid = (A.outside flag st final,0)))).

Theorem checker_at_request : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall pre post x tau own h ps q pl k K sys v cert L r b s u rho cmd J held mem,
  let c := refutes_call ps q pl k in let first := at_host i tau own h c K in
  let n := next (src own h) in let M := memory (src own h) in
  let dest := at_host i rho held mem cmd J in
  let act := constraints sys in
  let a := match act with [] => S n | _ => S (S n) end in
  es = pre ++ post -> runs (initial i init) pre x -> on_client x first -> runs x post z ->
  z = (r,(A.Point (b,AtClient s dest) dest [] u,0)) -> at_table dest = true ->
  fetch M ps = Some v -> system_object sys v ->
  fetch M q = Some (enc_certificate cert) -> fetch M pl = Some (enc_limits L) ->
  system_fits sys -> fits_certificate cert -> limits_fit L ->
  checker_progress i tau own x post z M n k K sys cert \/
  row_origin i init (List.length es) (fst r) cmd (src held mem).
Proof.
  intros * Ready Ow Fit Earlier Prior.
  exact (refutes_until_return i init es z Ready Ow Fit Earlier Prior).
Qed.

Lemma accepted_evidence : forall ds limits G assumptions facts proof P Fs s,
  Forall (NativeKernelCheckLin.fact_ok ds limits G assumptions) facts ->
  map native_of_prop Fs = map fst facts ->
  NativeKernelLinear.eventually (fun j => Linear.arithmetic_system_at
    (signature_of ds) (body_of ds) G (S (max_term_depth limits)) j Fs P) s ->
  check_certificate (LinearCanonical.canonical_system s) proof = true ->
  exists e, NativeKernelEvidence.evid_of_native (NELin facts proof) = Some e /\
    NativeKernelChecker.checks ds limits G assumptions P e.
Proof.
  intros * Checked Same (bound & Translate) Cert.
  apply (NativeKernelCheckLin.lin_checks ds limits G assumptions P facts proof Fs Checked Same).
  - pose proof (Translate bound (le_n _)) as Built.
    cbv beta in Built. unfold Linear.arithmetic_system_at in Built.
    destruct (Linear.facts _ _ _ _ _ _ _) as [start|];[|discriminate].
    destruct P;try reflexivity;discriminate.
  - exists bound. intros j Later. unfold NativeKernelChecker.linear_at,Linear.lin_ok_at_normal.
    rewrite (Translate j Later). exact (LinearCanonical.check_certificate_canonical _ _ Cert).
Qed.

(* The lexical scope at the declaration of system extends check_under's
   parameters with the selected arithmetic pointer and the facts buffer. *)
Definition fact_names i env :=
  exists z path a u v, NativeUnrBufferAccessScopes.scoped_names z path i a
    NativeUnrBufferReview.check_scope
    (("facts",u)::("arithmetic",v)::NativeUnrBufferAccessUnderPrefix.under_names) env.

Lemma rejection_names : forall i env, fact_names i env ->
  assoc "RejectionKind::ProofShapeMismatch" env = None /\
  assoc "RejectionKind::CoreFailure" env = None.
Proof.
  intros * (z & path & a & u & v & Names). split;
    (eapply NativeUnrBufferAccessPayloadScope.locally_free;[exact Names|reflexivity]).
Qed.

Definition rejected_before i M K ret kind own x post z :=
  exists es mid rest rho out clock answer,
    let k := fun v => ret (CReturn v) in
    let final := response_point (actual i) rho own out k K answer 0 in
    post = es ++ rest /\ runs x es mid /\ runs mid rest z /\ on_client mid final /\
    client_at i final (rho,ends k K (State M clock) answer) /\
    NativeUnrTableStack.charged (actual i) answer (requests es) /\
    match answer with
    | Normal v => exists msg, v = RVal (VExp RUnit (RClass C_Rejection) false (rejection kind msg))
    | Thrown _ => True
    end.

Lemma decline_at_request : forall i M K ret kind own x post z dest first,
  runs x post z -> on_client x first -> calling (snd z) = Some dest ->
  declined i M K ret kind own first ->
  rejected_before i M K ret kind own x post z.
Proof.
  intros * Tail At Call (es & rho & out & d & answer & Walk & Done).
  destruct (to_next_call _ _ _ Walk _ _ _ _ Tail At Call) as (mid & rest & Cut & Trace & After & On).
  exists es,mid,rest,rho,out,d,answer. exact (conj Cut (conj Trace (conj After (conj On Done)))).
Qed.

Lemma system_failure : forall i M d env k ret K err,
  owed i -> fit (environment i) -> fact_names i env -> core_error err ->
  declines i M K ret 4%Z
    (Running (after_translation env k ret
      (RVal (VExp (RClass C_ArithmeticSystem) (RClass C_CoreError) false err))) K (State M d)).
Proof.
  intros * Ow Fit Names (code & detail & Bounds & ->).
  pose proof (proj2 (rejection_names _ _ Names)) as Kind.
  assert (Reviewed : NativeUnrBufferReview.client_number 330 = true) by (vm_compute;reflexivity).
  assert (Plain : NativeUnrMarks.spans_of marks 330 = []) by (vm_compute;reflexivity).
  assert (Clear : NativeUnrMarks.spans_of marks 319 = []) by (vm_compute;reflexivity).
  start_rejection ltac:(rewrite ?Kind).
  all: text_operands.
  all: error_object; rewrite (no_handoff _ _ _ _ Plain).
  all: apply decline_text;[exact Ow|exact Fit|intros ? ?;apply pass_drop;apply resting|exact Reviewed|
    intro Bound;apply (NativeKernelContext.describe_kind_spec _ _ code _ _ Bound);
    unfold NativeCxxLogic.gives,fetch;cbn [root NativeCxxValue.member extend at_cell memory born next];
    rewrite NativeCxxHeapLogic.lookup_cons_eq;reflexivity|].
  all: intros clock statement After;expose_decline;decline_read.
  all: remaining_text.
  all: eapply decline_segment;[eapply pass_load with (v:=VStr detail);
    [unfold fetch;cbn [root NativeCxxValue.member extend at_cell memory born next];
     rewrite NativeCxxHeapLogic.lookup_cons_eq;reflexivity|reflexivity|reflexivity|apply resting]|exact I|expose_decline].
  all: finish_rejection Kind Clear.
Qed.

Theorem arithmetic_at_request : forall i init es z,
  ready i -> owed i -> fit (NativeUnrTarget.environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix post previous armed entry replies sigma own h k ret K env pc a goal pl l R U V W X
      ds limits G assumptions facts proof P t ty A ar p r b site u rho cmd J held mem,
  let M := memory (src own h) in
  let n := next (src own h) in
  let f := after_translation env k ret in
  let c := under env translate_block k ret in
  let first := at_host i sigma own h c K in
  let x := (previous,(A.Point (armed,AtClient entry first) first [] replies,0)) in
  let dest := at_host i rho held mem cmd J in
  es = prefix ++ post -> runs (initial i init) prefix x -> runs x post z ->
  z = (r,(A.Point (b,AtClient site dest) dest [] u,0)) -> at_table dest = true ->
  assoc "context" env = Some (LRef R pc) ->
  assoc "facts" env = Some (LObj U (at_cell a)) ->
  assoc "proposition" env = Some (LRef V goal) ->
  assoc "limits" env = Some (LRef W pl) ->
  assoc "locals" env = Some (LRef X (at_cell l)) ->
  assoc "arithmetic" env = Some (LObj A ar) -> fetch M ar = Some (VPtr (Some p)) ->
  fetch M p = Some (arithmetic_payload facts proof) ->
  fetch M (at_cell a) = Some (VVec t (NativeKernelFactObjects.statements facts)) ->
  fetch M (at_cell l) = Some (VVec ty (map enc_ty (rev G))) ->
  NativeKernelInterface.context_at M (RLoc pc) ds -> limits_at M (RLoc pl) limits ->
  fetch M goal = Some (enc_of_prop P) ->
  NativeKernelTrees.prop_fits P -> fits_size (List.length G) -> every NativeKernelTrees.ty_fits G ->
  fits_evid (NELin facts proof) -> Forall (NativeKernelCheckLin.fact_ok ds limits G assumptions) facts ->
  row_origin i init (List.length es) (fst r) cmd (src held mem) \/
  (builder_at_request i init es z held mem cmd /\ pending_builder i init es z held mem) \/
  exists fs mid suffix tau out d answer Fs,
    let final := response_point (actual i) tau own out f K answer 0 in
    post = fs ++ suffix /\ runs x fs mid /\ runs mid suffix z /\ on_client mid final /\
    client_at i final (tau,ends f K (State M d) answer) /\ n < d /\
    map native_of_prop Fs = map fst facts /\ system_result ds limits G Fs P answer /\
    (((forall v, answer <> system_ok v) /\
       ((exists ex, answer = Thrown ex) \/
        exists err, answer = Normal (RVal (VExp (RClass C_ArithmeticSystem) (RClass C_CoreError) false err)) /\
          core_error err /\ (fact_names i env -> rejected_before i M K ret 4%Z own mid suffix z))) \/
     exists v sys events y rest live after,
       let ps := extend 0 (at_cell d) PSome in
       let q := NativeCxxValue.member p F_certificate in
       let N := system_store M d v in
       let F := Automatic d :: K in
       let call := refutes_call ps q pl after in
       answer = system_ok v /\ system_object sys v /\ system_fits sys /\
       suffix = events ++ rest /\ runs mid events y /\ runs y rest z /\
       on_client y (at_host i tau own live call F) /\ src own live = State N (S (S d)) /\
       passage (actual i) [] (Running (f (RVal (system_value v))) K (State M d))
         (Running call F (State N (S (S d)))) /\
       exists trail back last store clock result,
         let finish := response_point (actual i) tau own store after F result 0 in
         let count := S (S d) in let act := constraints sys in
         let addr := match act with [] => S count | _ => S (S count) end in
         rest = trail ++ last /\ runs y trail back /\ runs back last z /\ on_client back finish /\
         client_at i finish (tau,ends after F (State N clock) result) /\ count < clock /\
         refutes_answer sys proof result /\
         ((exists e, result = Thrown e /\ act <> [] /\
             serve (actual i) (S count) 0 (root_copy act) = Some e) \/
           (addr < clock /\ NativeCxxLogic.below addr N /\ exists flag st, snd back = (A.outside flag st finish,0))) /\
         (forall err, result = Thrown err ->
           exists cleanup done_at tail saved,
           let raised := response_point (actual i) tau own saved after K (Thrown err) 0 in
           last = cleanup ++ tail /\ runs back cleanup done_at /\ runs done_at tail z /\
           on_client done_at raised /\ client_at i raised (tau,Unwound err K (State M clock))) /\
         (forall msg, result = Normal (RVal (VExp RUnit RStr false (VStr msg))) ->
           fact_names i env -> rejected_before i M K ret 2%Z own back last z) /\
         (forall w, result = Normal (RVal (VExp RUnit RStr true w)) ->
           exists e cleanup done_at tail saved,
           let returned := at_host i tau own saved (ret (CReturn accepted_lin)) K in
           NativeKernelEvidence.evid_of_native (NELin facts proof) = Some e /\
           NativeKernelChecker.checks ds limits G assumptions P e /\
           last = cleanup ++ tail /\ runs back cleanup done_at /\ runs done_at tail z /\
           on_client done_at returned /\
           client_at i returned (tau,Running (ret (CReturn accepted_lin)) K (State M (S clock))))).
Proof.
  intros * Ready Ow Fit Earlier Prior.
  intros prefix post previous armed entry replies sigma own h k ret K env pc a goal pl l R U V W X
    ds limits G assumptions facts proof P t ty A0 ar p r b site u rho cmd J held mem
    M n f c first x dest Split Start Tail End Table C A Q L S0 Arith Ptr Value
    Values Binders Context Limits Goal Valid Size Types Fits Checked.
  assert (Reading :
  (exists fs mid suffix tau out d answer Fs,
     let final := response_point (actual i) tau own out f K answer 0 in
     post = fs ++ suffix /\ runs x fs mid /\ runs mid suffix z /\
     (exists st, snd (A.active (fst (snd mid))) = AtClient st final) /\
     B.client_at i final (tau,NativeUnrTableSearch.ends f K (State M d) answer) /\
     n < d /\ map native_of_prop Fs = map fst facts /\ system_result ds limits G Fs P answer) \/
    row_origin i init (List.length es) (fst r) cmd (src held mem) \/
    (builder_at_request i init es z held mem cmd /\ pending_builder i init es z held mem)).
  { destruct (facts_read_at_request i init es z Ready Ow Fit Earlier
    prefix post previous armed entry replies sigma own h f K env pc a goal pl l R U V W X
    ds limits G assumptions facts proof P t ty r b site u rho cmd J held mem
    Split Start Tail End Table C A Q L S0 Values Binders Context Limits Goal Valid Size Types Fits Checked)
      as [Done|[Build Step]];[now left|].
    destruct (Step Prior) as [Done|[Origin|Pending]];[now left|right;now left|].
    right. right. exact (conj Build Pending). }
  destruct Reading as [(fs & mid & suffix & tau & out & d & answer & Fs & Cut & Trace & After & At & Here &
         Later & Same & Result)|[Origin|Builder]];[|now left|right;now left].
  assert (Call : calling (snd z) = Some dest).
  { rewrite End. change ((if at_table dest then Some dest else None) = Some dest). now rewrite Table. }
  assert (Kinds : (forall v, answer <> system_ok v) \/
      exists v s, let sys := LinearCanonical.canonical_system s in
        answer = system_ok v /\ system_object sys v /\ system_fits sys /\
        NativeKernelLinear.eventually (fun j => Linear.arithmetic_system_at
          (signature_of ds) (body_of ds) G (S (max_term_depth limits)) j Fs P) s).
  { destruct answer as [v|e];[|left;intros;discriminate].
    destruct Result as [(s & w & Eq & Obj & Fits' & Translate)|(err & -> & _)].
    - right. exists w,s. exact (conj Eq (conj Obj (conj Fits' Translate))).
    - left;intros;discriminate. }
  destruct Kinds as [Failed|(v & s & -> & Obj & Fits' & Translate)].
  { right;right. exists fs,mid,suffix,tau,out,d,answer,Fs.
    split;[exact Cut|]. split;[exact Trace|]. split;[exact After|]. split;[exact At|].
    split;[exact Here|]. split;[exact Later|]. split;[exact Same|]. split;[exact Result|].
    left. split;[exact Failed|]. destruct answer as [v|ex];[|left;now exists ex].
    destruct Result as [(s & w & Eq & _)|(err & -> & Error)].
    - exact (False_rect _ (Failed w Eq)).
    - right. exists err. split;[reflexivity|]. split;[exact Error|].
      intro Names. refine (decline_at_request i M K ret 4%Z own mid suffix z dest _ After At Call _).
      exact (system_failure i M d env k ret K err Ow Fit Names Error tau own out Here). }
  set (sys := LinearCanonical.canonical_system s).
  destruct (refutation_at_request i tau own out env k ret K M d v A0 ar p W pl facts proof limits
    mid suffix z r b site u rho cmd J held mem At Here After End Table Arith L Ptr Value Limits)
    as (events & y & rest & live & after & Parts & Next & Rest & There & State' &
        System & Cert & Limit & Reach & Back & Decline).
  set (ps := extend 0 (at_cell d) PSome).
  set (q := NativeCxxValue.member p F_certificate).
  set (F := Automatic d :: K).
  set (N := system_store M d v).
  pose proof (routed_join _ _ _ _ _ (routed_join _ _ _ _ _ Start Trace) Next) as Prefix.
  assert (Whole : es = ((prefix ++ fs) ++ events) ++ rest) by now rewrite Split,Cut,Parts,!app_assoc.
  assert (Presented : let H := memory (src own live) in
      fetch H ps = Some v /\ fetch H q = Some (enc_certificate proof) /\ fetch H pl = Some (enc_limits limits)).
  { rewrite State'. exact (conj System (conj Cert Limit)). }
  destruct Presented as [Sys [Proof Lim]].
  destruct (checker_at_request _ _ _ _ Ready Ow Fit Earlier Prior _ rest y tau own live
    ps q pl after F sys v proof limits r b site u rho cmd J held mem Whole Prefix There Rest End Table
    Sys Obj Proof Lim Fits' (proj2 (proj2 Fits)) (proj1 Limits)) as [Progress|Known];[|now left].
  rewrite State' in Progress.
  right;right. exists fs,mid,suffix,tau,out,d,(system_ok v),Fs.
  split;[exact Cut|]. split;[exact Trace|]. split;[exact After|]. split;[exact At|].
  split;[exact Here|]. split;[exact Later|]. split;[exact Same|]. split;[exact Result|].
  right. exists v,sys,events,y,rest,live,after.
  split;[reflexivity|]. split;[exact Obj|]. split;[exact Fits'|]. split;[exact Parts|].
  split;[exact Next|]. split;[exact Rest|]. split;[exact There|]. split;[exact State'|].
  split;[exact Reach|].
  destruct Progress as (trail & back & last & store & clock & result & Exit & Body & Later' & On &
    Seen & Clock & Answer & Ended).
  exists trail,back,last,store,clock,result.
  split;[exact Exit|]. split;[exact Body|]. split;[exact Later'|]. split;[exact On|].
  split;[exact Seen|]. split;[exact Clock|]. split;[exact Answer|]. split;[exact Ended|].
  split.
  { intros err ->.
    assert (Step : passage (actual i) [] (Unwound err F (State N clock)) (Unwound err K (State M clock)))
      by (apply pass_drop;apply resting).
    destruct (Step (turn (actual i))) as (ev & Steps & _).
    replace (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) with (actual i) in Steps
      by (generalize (actual i);intros [];reflexivity).
    destruct (NativeUnrTablePathSingleton.trace_client i tau own store _ _ _ Steps I Seen)
      as (saved & Walk & Hidden & Done).
    destruct (to_next_call _ _ _ Walk _ _ _ _ Later' On Call)
      as (done_at & tail & Cut' & Run & Remain & Outside).
    exists ev,done_at,tail,saved. exact (conj Cut' (conj Run (conj Remain (conj Outside Done)))). }
  split.
  { intros msg -> Names. change (S (S d) < clock) in Clock.
    pose proof (response_below i tau own out f K M d (system_ok v) Here) as Low.
    refine (decline_at_request i M K ret 2%Z own back last z dest _ Later' On Call _).
    exact (Decline i M d v clock msg K V goal P Ow Fit Q (proj1 (rejection_names i env Names)) Low
      ltac:(lia) Goal Valid tau own store Seen). }
  intros w Ok. destruct (Answer _ Ok) as [(value & _ & Refutes)|(msg & Absurd)];[|discriminate].
  destruct (accepted_evidence ds limits G assumptions facts proof P Fs s Checked Same Translate Refutes)
    as (e & Decoded & Checks).
  destruct Ended as [(err & Denied & _)|(_ & _ & flag & st & Point)];[congruence|].
  subst result.
  destruct (before_request i tau own store after F N clock (Normal (RVal (VExp RUnit RStr true w)))
    back flag st last z dest [] (fun _ => ret (CReturn accepted_lin)) K M (S clock) (Normal (RVal VUnit))
    Point Later' Call Seen (Back M d v clock w K))
    as (cleanup & done_at & tail & saved & Cut' & Run & Remain & (arm & name & Final) & Here').
  exists e,cleanup,done_at,tail,saved. split;[exact Decoded|]. split;[exact Checks|].
  split;[exact Cut'|]. split;[exact Run|]. split;[exact Remain|].
  split;[rewrite Final;exists name;reflexivity|exact Here'].
Qed.

(* Collapse both diagnostic exits and the certificate continuation to
   the same check_under contract used by the source-level caller. *)
Theorem arithmetic_until_return : forall i init es z,
  ready i -> owed i -> fit (NativeUnrTarget.environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix post previous armed entry replies sigma own h k ret K env pc a goal pl l R U V W X
      ds limits G assumptions facts proof P t ty A ar p r b site u rho cmd J held mem,
  let M := memory (src own h) in
  let n := next (src own h) in
  let f := after_translation env k ret in
  let c := under env translate_block k ret in
  let first := at_host i sigma own h c K in
  let x := (previous,(A.Point (armed,AtClient entry first) first [] replies,0)) in
  let dest := at_host i rho held mem cmd J in
  es = prefix ++ post -> runs (initial i init) prefix x -> runs x post z ->
  z = (r,(A.Point (b,AtClient site dest) dest [] u,0)) -> at_table dest = true ->
  fact_names i env -> assoc "context" env = Some (LRef R pc) ->
  assoc "facts" env = Some (LObj U (at_cell a)) ->
  assoc "proposition" env = Some (LRef V goal) ->
  assoc "limits" env = Some (LRef W pl) ->
  assoc "locals" env = Some (LRef X (at_cell l)) ->
  assoc "arithmetic" env = Some (LObj A ar) -> fetch M ar = Some (VPtr (Some p)) ->
  fetch M p = Some (arithmetic_payload facts proof) ->
  fetch M (at_cell a) = Some (VVec t (NativeKernelFactObjects.statements facts)) ->
  fetch M (at_cell l) = Some (VVec ty (map enc_ty (rev G))) ->
  NativeKernelInterface.context_at M (RLoc pc) ds -> limits_at M (RLoc pl) limits ->
  fetch M goal = Some (enc_of_prop P) ->
  NativeKernelTrees.prop_fits P -> fits_size (List.length G) -> every NativeKernelTrees.ty_fits G ->
  fits_evid (NELin facts proof) -> Forall (NativeKernelCheckLin.fact_ok ds limits G assumptions) facts ->
  row_origin i init (List.length es) (fst r) cmd (src held mem) \/
  (builder_at_request i init es z held mem cmd /\ pending_builder i init es z held mem) \/
  exists trace back tail picks saved clock result,
    let send := fun v => ret (CReturn v) in
    let final := response_point (actual i) picks own saved send K result 0 in
    post = trace ++ tail /\ runs x trace back /\ runs back tail z /\ on_client back final /\
    client_at i final (picks,ends send K (State M clock) result) /\
    forall v, result = Normal v ->
      NativeKernelChecker.checked_under ds limits G assumptions P (NELin facts proof) v.
Proof.
  intros * Ready Ow Fit Earlier Prior.
  intros prefix post previous armed entry replies sigma own h k ret K env pc a goal pl l R U V W X
    ds limits G assumptions facts proof P t ty A0 ar p r b site u rho cmd J held mem
    M n f c first x dest Split Start Tail End Table Names C A Q L S0 Arith Ptr Value
    Values Binders Context Limits Goal Valid Size Types Fits Checked.
  destruct (arithmetic_at_request i init es z Ready Ow Fit Earlier Prior
    prefix post previous armed entry replies sigma own h k ret K env pc a goal pl l R U V W X
    ds limits G assumptions facts proof P t ty A0 ar p r b site u rho cmd J held mem
    Split Start Tail End Table C A Q L S0 Arith Ptr Value Values Binders Context Limits Goal Valid Size Types Fits Checked)
    as [Origin|[Build|(fs & mid & suffix & tau & out & d & answer & Fs & Cut & Trace & After & At & Here &
      _ & _ & _ & Branch)]];[now left|right;now left|].
  right;right.
  destruct Branch as [(_ & [(err & ->)|(error & _ & _ & Reject)])|
    (v & sys & events & y & rest & live & after & _ & _ & _ & Parts & Next & _ & _ & _ & _ &
      trail & back & last & store & clock & result & Exit & Body & Later & On & Seen & _ & Answer &
      _ & Raise & Decline & Accept)].
  - exists fs,mid,suffix,tau,out,d,(Thrown err). split;[exact Cut|].
    split;[exact Trace|]. split;[exact After|]. split;[exact At|]. split;[exact Here|]. intros;discriminate.
  - destruct (Reject Names) as (es' & final & tail & picks & saved & clock & result & Sep & Steps &
      Remain & On & Done & _ & Rejects).
    exists (fs ++ es'),final,tail,picks,saved,clock,result. split;[now rewrite Cut,Sep,app_assoc|].
    split;[exact (routed_join _ _ _ _ _ Trace Steps)|]. split;[exact Remain|].
    split;[exact On|]. split;[exact Done|]. intros w ->. destruct Rejects as [msg ->].
    right. exists (rejection 4 msg). split;[reflexivity|]. exists 4%Z,msg. split;[lia|reflexivity].
  - pose proof (routed_join _ _ _ _ _ Trace (routed_join _ _ _ _ _ Next Body)) as Prefix.
    destruct result as [w|err].
    + destruct (Answer _ eq_refl) as [(value & Ok & _)|(msg & Fail)].
      * destruct (Accept value (f_equal Normal Ok)) as (ev & cleanup & final & tail & saved &
          Decode & Proof & Sep & Steps & Remain & Outside & Done).
        exists ((fs ++ events ++ trail) ++ cleanup),final,tail,tau,saved,(S clock),(Normal accepted_lin).
        split;[now rewrite Cut,Parts,Exit,Sep,!app_assoc|]. split;[exact (routed_join _ _ _ _ _ Prefix Steps)|].
        split;[exact Remain|]. split;[exact Outside|]. split;[exact Done|]. intros rv' Eq. injection Eq as <-.
        left. split;[exists VUnit;reflexivity|]. exists ev. exact (conj Decode Proof).
      * destruct (Decline msg (f_equal Normal Fail) Names) as
          (qs & final & tail & picks & saved & f' & result & Sep & Steps & Remain & Outside & Done & _ & Rejects).
        exists ((fs ++ events ++ trail) ++ qs),final,tail,picks,saved,f',result.
        split;[now rewrite Cut,Parts,Exit,Sep,!app_assoc|]. split;[exact (routed_join _ _ _ _ _ Prefix Steps)|].
        split;[exact Remain|]. split;[exact Outside|]. split;[exact Done|]. intros rv' ->.
        destruct Rejects as [description ->]. right. exists (rejection 2 description).
        split;[reflexivity|]. exists 2%Z,description. split;[lia|reflexivity].
    + destruct (Raise err eq_refl) as (cleanup & final & tail & saved & Sep & Steps & Remain & Outside & Done).
      exists ((fs ++ events ++ trail) ++ cleanup),final,tail,tau,saved,clock,(Thrown err).
      split;[now rewrite Cut,Parts,Exit,Sep,!app_assoc|]. split;[exact (routed_join _ _ _ _ _ Prefix Steps)|].
      split;[exact Remain|]. split;[exact Outside|]. split;[exact Done|]. intros;discriminate.
Qed.
