From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxParser NativeKernelReferenceEvaluation NativeKernelReferenceInstall NativeKernelInterleavedReferences NativeCxxEquations NativeCxxSimpleCalls NativeKernelImmediateCall NativeKernelImmediateExpression NativeKernelNamedOperands NativeKernelCallSites NativeKernelNamedSites NativeKernelMemberOperands.
From CppL Require Import NativeKernelParameterTasks NativeKernelSerialTasks NativeKernelTaskEvaluation NativeKernelMemberSites.
From CppL Require Import NativeKernelReferenceTasks.
From CppL Require Import NativeKernelTaskSlots NativeKernelTaskSchedule NativeKernelTaskRoutes NativeKernelTaskCardinality NativeKernelStagedCall.
From CppL Require Import NativeKernelFieldScheduleCounts NativeKernelTaskDispatch NativeKernelTaskReplay NativeKernelTaskRealization NativeKernelOrderBallots NativeKernelScriptedOrder.
From CppL Require Import NativeKernelTaskVector.
From CppL Require Import NativeKernelReferenceVector NativeKernelDirectDepths.
From CppL Require Import NativeKernelVectorActivation.
From CppL Require Import NativeKernelVectorPlaces NativeKernelReferenceActivation NativeKernelTaskPreflight NativeKernelFieldTaskTrace NativeKernelDelayedSchedules.
From CppL Require Import NativeKernelTaskLivePlan NativeKernelReferenceGather NativeKernelReferenceAdmission NativeKernelReferenceEntry NativeKernelExpressionAdmission NativeKernelFixedAdmission NativeKernelFieldPreflight.
From CppL Require Import NativeKernelTaskAdmission NativeKernelTaskGuard.
From CppL Require Import NativeKernelPairedSchedules NativeKernelStagedFieldSites.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.
From CppL Require Import NativeKernelFieldScheduleAudit.
From CppL Require Import NativeKernelFieldOrigins.

(* In Builder::normal the references context_ and limits_ are implicit
   fields. A path may also encounter a missing or expired object. *)
Definition place_root sc e :=
  match e with
  | EId x _ => negb (String.eqb x "std::is_same_v") &&
    match enumerator kernel_names sc x, scoped_lookup kernel_global sc x with
    | None,None => true
    | _,_ => false
    end
  | _ => false
  end.

Theorem root_inventory : forallb (fun row =>
  forallb (path_name (place_root (fst row))) (snd (snd row))) origins = true.
Proof. vm_compute. reflexivity. Qed.

Local Opaque kernel_names kernel_layout kernel_global kernel_tables kernel kernel_function origins field_sites.

Lemma reference_path : forall E sc env e,
  path_name (place_root sc) e = true ->
  forall d s, gives_place (eval kernel_names kernel_global kernel_layout E kernel_tables
    (kernel E) sc env e) d s.
Proof.
  intros E sc env e. induction e;intros Test d st;try discriminate.
  - cbn [path_name place_root] in Test. apply andb_true_iff in Test as [Plain Other].
    apply negb_true_iff in Plain. cbn [eval]. rewrite Plain. unfold variable_named.
    destruct (assoc s env) as [[]|];try (left;eexists;reflexivity);try (right;reflexivity).
    destruct (existsb _ _).
    + destruct (this_place env), (intern kernel_names s);try (right;reflexivity).
      apply member_place.
    + destruct (enumerator kernel_names sc s), (scoped_lookup kernel_global sc s);
        try discriminate;right;reflexivity.
  - rewrite eval_member. unfold gives_place. unfold chain at 1 2.
    destruct (IHe Test d st) as [[p Hit]|Bad].
    + rewrite Hit. match goal with |- context [intern kernel_names ?x] =>
        destruct (intern kernel_names x) end;[apply member_place|right;reflexivity].
    + right. now rewrite Bad.
Qed.

Lemma reference_operands : forall E sc env es,
  forallb (path_name (place_root sc)) es = true ->
  changing (actual_operands E sc env es) = false /\
  forall d s, Forall (direct_at d s) (actual_operands E sc env es).
Proof.
  intros E sc env es. induction es as [|e es IH];intro Paths.
  - split;[reflexivity|intros;constructor].
  - apply andb_true_iff in Paths as [Head Tail]. specialize (IH Tail).
    unfold actual_operands,call_roles. cbn [roles_in]. destruct (drops_self env e);[exact IH|].
    destruct IH as [Same Reads]. split.
    + assert (Tag : names_object e = true /\ moved_names e = []).
      { induction e;try discriminate;[now split|]. exact (IHe Head). }
      destruct Tag as [Tag Spent]. cbn [changing argument_role operand_of kind spent].
      rewrite Spent. destruct e;try discriminate;cbn [role_of];try exact Same;rewrite Tag;exact Same.
    + intros d st. constructor;[|apply Reads]. apply place_direct.
      exact (reference_path E sc env e Head d st).
Qed.

Lemma applicable_origin : forall sc i es env E,
  In (sc,(i,es)) origins ->
  length (actual_operands E sc env es) = length es ->
  exists f body ty, forall d s, applicable E sc env i f body ty es d s.
Proof.
  intros * Member Size.
  pose proof (proj1 (forallb_forall _ _) root_inventory _ Member) as Paths.
  assert (Site : In (i,es) field_sites).
  { rewrite <- original_sites. exact (in_map (@snd scope site) origins (sc,(i,es)) Member). }
  pose proof (site_test _ _ Site) as Test.
  unfold field_site in Test. cbn [fst snd] in Test.
  destruct (kernel_function i) as [f|] eqn:Def;[|discriminate].
  unfold named_signature in Test. rewrite !andb_true_iff in Test.
  destruct Test as [[Body [[[Free Params] Defaults] Refs]] _].
  apply Nat.eqb_eq in Params,Defaults. unfold has_body in Body.
  destruct (fn_body f) as [stmt|] eqn:Stmt,
    (kind_of kernel_names (scope_of f) (fn_return f)) as [ty|] eqn:Ty;try discriminate.
  destruct (reference_operands E sc env es Paths) as [Same Reads].
  exists f,stmt,ty. intros d st. constructor;try assumption.
  - congruence.
  - unfold interfere. rewrite Same. now destruct (concerned (actual_operands E sc env es)) as [|[|]].
  - apply paired_direct;auto.
Qed.

Local Opaque ordinary_expression staged_local field_attempts admitted_plan.

Theorem scoped_stages : forall sc i es env E,
  In (sc,(i,es)) origins ->
  length (actual_operands E sc env es) = length es ->
  forall pick d s, staged_local E sc env pick i es d s = ordinary_expression E sc env i es d s.
Proof.
  intros * Member Size pick d s.
  destruct (applicable_origin _ _ _ _ _ Member Size) as (f & body & ty & Ready).
  exact (staged_local_applicable _ _ _ pick _ _ _ _ _ _ _ (Ready d s)).
Qed.

(* Derive the plan at the actual depth and store. A later exception
   in the body does not truncate the already completed bindings. *)
Theorem scoped_routes : forall sc i es env E j s,
  In (sc,(i,es)) origins ->
  length (actual_operands E sc env es) = length es ->
  ordinary_expression E sc env i es (S j) s <> Some Undefined ->
  exists f plan, kernel_function i = Some f /\
    actual_plan E sc env f es (S j) s = Some plan /\ live_plan s plan /\
    forall route, In route (ref_plans (length es)) <->
      field_attempts E sc env f es (replay_tasks route) (S j) s = route.
Proof.
  intros * Member Size Safe.
  destruct (applicable_origin _ _ _ _ _ Member Size) as (f & body & ty & All).
  pose proof (All (S j) s) as Ready.
  rewrite (enter_expression _ _ _ _ _ _ _ _ _ _ Ready) in Safe.
  destruct (actual_plan E sc env f es (S j) s) as [plan|] eqn:Hit;[|contradiction].
  exists f,plan. split;[exact (active_definition _ _ _ _ _ _ _ _ _ _ Ready)|].
  split;[exact Hit|]. unfold actual_plan in Hit.
  pose proof (proj1 (admission_exact _ _ _ _ _ _) Hit) as (rs & _ & _ & Live).
  split;[exact Live|].
  pose proof (full_arguments _ _ _ _ _ _ _ _ _ _ Ready) as Len.
  pose proof (admission_task_routes kernel_names kernel_layout E (scope_of f) (S j) s _
    (direct_reads _ _ _ _ _ _ _ _ _ _ Ready) plan Hit) as Routes.
  rewrite length_combine,Len,Nat.min_id,Size in Routes.
  assert (Slots : slots (field_tasks E sc env f es) = ref_shape (length es)).
  { unfold field_tasks. now rewrite (field_slots _ _ _ _ _ _ _ _ _ _ Ready),Len,Size. }
  intros route. split.
  - intros Legal. assert (Task : In route (schedules (slots (field_tasks E sc env f es)))).
    { rewrite Slots. exact Legal. }
    destruct (issued_plan _ _ Task (S j) s) as (rest & Eq).
    change (route = field_attempts E sc env f es (replay_tasks route) (S j) s ++ rest) in Eq.
    pose proof (f_equal (@length nat) Eq) as Count.
    assert (Issued : In (field_attempts E sc env f es (replay_tasks route) (S j) s)
      (ref_plans (length es))).
    { apply (proj2 (Routes _)). exists (replay_tasks route). reflexivity. }
    rewrite length_app,(ref_plan_length _ _ Legal) in Count.
    rewrite (ref_plan_length _ _ Issued) in Count.
    assert (Empty : length rest = 0) by lia. apply length_zero_iff_nil in Empty.
    now rewrite Empty,app_nil_r in Eq.
  - intro Done. apply (proj2 (Routes route)). exists (replay_tasks route). exact Done.
Qed.
