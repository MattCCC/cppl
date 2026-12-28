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

(* A missing local must not silently resolve to a class member, an
   enumerator or a global. Inspect each site in its enclosing scope. *)
Definition local_only sc e :=
  match e with
  | EId x _ =>
      negb (String.eqb x "std::is_same_v") &&
      negb (existsb (fun f => String.eqb (fld_name f) x)
        (fields_of_class kernel_names (sc_class sc))) &&
      match enumerator kernel_names sc x, scoped_lookup kernel_global sc x with
      | None,None => true
      | _,_ => false
      end
  | _ => false
  end.

Definition mandatory_operands (p : site) :=
  match kernel_function (fst p) with
  | None => false
  | Some f => forallb (fun d => match d with None => true | Some _ => false end) (fn_defaults f)
  end.

Definition origins := flat_map (fun entry =>
  map (fun p => (scope_of (snd entry),p)) (filter field_site (body_sites (snd entry))))
  kernel_functions.

Definition explicit_root (row : scope * site) :=
  forallb (path_name (local_only (fst row))) (snd (snd row)).

Definition strict_origin (row : scope * site) :=
  mandatory_operands (snd row) && explicit_root row.

Theorem origin_counts :
  (length origins,length (filter explicit_root origins),length (filter strict_origin origins)) =
  (23,22,20).
Proof. vm_compute. reflexivity. Qed.

Local Opaque kernel_function kernel_global kernel_names kernel_tables kernel_layout kernel.

Lemma missing_local : forall sc env e,
  path_name (local_only sc) e = true -> path_name (object_name env) e = false ->
  forall E d s, eval kernel_names kernel_global kernel_layout E kernel_tables
    (kernel E) sc env e d s = Some Undefined.
Proof.
  intros sc env e. induction e;intros Test Bad E d st;try discriminate.
  - cbn [path_name local_only] in Test. rewrite !andb_true_iff, !negb_true_iff in Test.
    destruct Test as [[Plain Fields] Other].
    cbn [path_name object_name] in Bad. rewrite Plain in Bad.
    cbn [eval]. rewrite Plain. unfold variable_named.
    match goal with |- context [assoc ?x env] =>
      destruct (assoc x env) as [[]|] eqn:Found;try rewrite Found in Bad;try discriminate;try reflexivity
    end.
    rewrite Fields. destruct (enumerator kernel_names sc _) eqn:Enum;try rewrite Enum in Other;
      try discriminate.
    destruct (scoped_lookup kernel_global sc _) eqn:Global;try rewrite Global in Other;
      try discriminate;reflexivity.
  - rewrite eval_member. unfold chain at 1. now rewrite (IHe Test Bad E d st).
Qed.

Lemma no_changes : forall E sc env es,
  forallb (path_name (local_only sc)) es = true ->
  interfere (actual_operands E sc env es) = false.
Proof.
  intros * Paths. assert (Same : changing (actual_operands E sc env es) = false).
  { induction es as [|e es IH];[reflexivity|]. apply andb_true_iff in Paths as [Head Tail].
    specialize (IH Tail).
    assert (Tag : names_object e = true /\ moved_names e = []).
    { clear IH. induction e;try discriminate;[now split|].
      cbn [names_object moved_names]. exact (IHe Head). }
    destruct Tag as [Tag Spent].
    unfold actual_operands,call_roles in *. cbn [roles_in]. destruct (drops_self env e);[exact IH|].
    cbn [changing argument_role operand_of kind spent]. rewrite Spent.
    destruct e;try discriminate;cbn [role_of];try exact IH;rewrite Tag;exact IH. }
  unfold interfere. rewrite Same. now destruct (concerned (actual_operands E sc env es)) as [|[|]].
Qed.

Lemma required_arity : forall E call sc f args,
  forallb (fun d => match d with None => true | Some _ => false end) (fn_defaults f) = true ->
  length args < length (fn_defaults f) ->
  forall k : list rv -> exec rv,
    complete kernel_names kernel_global kernel_layout E kernel_tables call sc f args k = undefined.
Proof.
  intros E call sc f. unfold complete. generalize (fn_defaults f).
  intros defaults. induction defaults as [|[a|] ds IH];intros [|r rs] Test Len k;try discriminate;try reflexivity;
    cbn [length] in Len;try lia.
  apply IH;[exact Test|lia].
Qed.

(* A BFun name can be omitted from call_roles. Keep track of the
   resulting arity instead of assuming that every argument was kept. *)
Lemma reached_arguments : forall E sc env es d s (k : list rv -> exec rv),
  forallb (path_name (local_only sc)) es = true ->
  in_turn false (actual_operands E sc env es) k d s <> Some Undefined ->
  exists rs, length rs = length (actual_operands E sc env es) /\
    length rs <= length es /\ k rs d s <> Some Undefined /\
    (length rs = length es -> forallb (path_name (object_name env)) es = true).
Proof.
  intros E sc env es d s. induction es as [|e es IH];intros k Paths Run.
  - exists []. split;[reflexivity|]. split;[reflexivity|]. split;[exact Run|reflexivity].
  - apply andb_true_iff in Paths as [Head Tail].
    unfold actual_operands,call_roles in Run |- *. cbn [roles_in] in Run |- *.
    destruct (drops_self env e).
    + destruct (IH k Tail Run) as (rs & Size & Len & Hit & _).
      exists rs. split;[exact Size|]. split;[cbn;lia|]. split;[exact Hit|cbn [length];lia].
    + change ((r <- eval kernel_names kernel_global kernel_layout E kernel_tables
        (kernel E) sc env e ; in_turn false (actual_operands E sc env es)
          (fun rs => k (r::rs))) d s <> Some Undefined) in Run.
      unfold chain at 1 in Run.
      destruct (path_name (object_name env) e) eqn:Named.
      * destruct (local_member E sc env e Named d s) as [[p Hit]|Bad].
        2: { rewrite Bad in Run. contradiction. }
        rewrite Hit in Run.
        destruct (IH (fun rs => k (RLoc p::rs)) Tail Run) as (rs & Size & Len & Done & Names).
        exists (RLoc p::rs). split;[exact (f_equal S Size)|].
        split;[cbn;lia|]. split;[exact Done|].
        cbn [length forallb]. intro Exact. rewrite Named,Names by lia. reflexivity.
      * rewrite (missing_local _ _ _ Head Named E d s) in Run. contradiction.
Qed.

Local Transparent kernel.

Lemma short_call : forall i es E j s args,
  field_site (i,es) = true -> mandatory_operands (i,es) = true ->
  length args < length es -> kernel E i args (S j) s = Some Undefined.
Proof.
  intros * Site All Short. unfold field_site in Site. unfold mandatory_operands in All.
  cbn [fst snd] in Site,All. unfold kernel. cbn [kernel_at]. unfold kernel_body.
  destruct (kernel_function i) as [f|] eqn:Def;[|discriminate].
  unfold named_signature in Site. rewrite !andb_true_iff in Site.
  destruct Site as [[Body [[[Free Params] Defaults] _]] _].
  apply Nat.eqb_eq in Params,Defaults.
  unfold has_body in Body. unfold run_function.
  destruct (fn_body f), (kind_of kernel_names (scope_of f) (fn_return f));try discriminate.
  rewrite Free,(required_arity _ _ _ _ args All ltac:(lia)).
  destruct (fn_noexcept f);reflexivity.
Qed.

Local Opaque kernel.

Lemma field_modes : forall i es env, field_site (i,es) = true ->
  modes_for (param_kinds kernel_tables) i (filter (fun e => negb (drops_self env e)) es) = None.
Proof.
  intros * Site. unfold field_site in Site. cbn [fst snd] in Site.
  destruct (kernel_function i) as [f|] eqn:Def;[|discriminate].
  unfold named_signature in Site. rewrite !andb_true_iff in Site.
  destruct Site as [[_ [_ Refs]] Paths].
  assert (Kept : forallb (path_name bare_name) (filter (fun e => negb (drops_self env e)) es) = true).
  { induction es as [|e es IH]; [reflexivity|]. apply andb_true_iff in Paths as [Head Tail].
    cbn [filter]. destruct (negb _); [cbn [forallb];rewrite Head|]; now apply IH. }
  assert (No : forall ps xs, forallb (fun p => is_reference (par_type p)) ps = true ->
    forallb (path_name bare_name) xs = true ->
    existsb needs_unit (combine
      (map (fun p => (is_reference (par_type p), resolved kernel_names (scope_of f) (par_type p))) ps) xs)
      = false).
  { induction ps as [|p ps IH];intros [|e xs] R P;try reflexivity.
    apply andb_true_iff in R as [Ref R]. apply andb_true_iff in P as [Valid P].
    cbn [map combine existsb]. rewrite Ref, (IH xs R P). destruct (resolved kernel_names (scope_of f) (par_type p));
      destruct e;try discriminate;reflexivity. }
  unfold modes_for. destruct (filter _ _) as [|e [|a xs]]; try reflexivity.
  rewrite (active_parameters _ _ Def). unfold parameter_kinds. now rewrite (No _ _ Refs Kept).
Qed.

Theorem names_from_execution : forall i es sc env E j s,
  field_site (i,es) = true -> explicit_root (sc,(i,es)) = true ->
  (mandatory_operands (i,es) = true \/ length (actual_operands E sc env es) = length es) ->
  ordinary_expression E sc env i es (S j) s <> Some Undefined ->
  forallb (path_name (object_name env)) es = true.
Proof.
  intros * Site Paths Arity Safe.
  change (forallb (path_name (local_only sc)) es = true) in Paths.
  unfold ordinary_expression in Safe. rewrite direct_with_modes, (field_modes i es env Site) in Safe.
  rewrite (expression_operands _ _ _ _ _ (no_changes E sc env es Paths)) in Safe.
  destruct (reached_arguments E sc env es (S j) s (kernel E i) Paths Safe)
    as (rs & Size & Len & Hit & Names).
  destruct Arity as [Must|Full];[|apply Names;now rewrite Size].
  apply Names. destruct (Nat.eq_dec (length rs) (length es));[assumption|].
  exfalso. apply Hit. exact (short_call i es E j s rs Site Must ltac:(lia)).
Qed.

Theorem original_sites : map (@snd scope site) origins = field_sites.
Proof. vm_compute. reflexivity. Qed.

Lemma site_test : forall i es, In (i,es) field_sites -> field_site (i,es) = true.
Proof.
  intros i es. unfold field_sites. generalize direct_calls. intros sites Inside.
  apply filter_In in Inside. exact (proj2 Inside).
Qed.

Local Opaque field_sites origins preflight ordinary_expression staged_local field_attempts.

Definition complete_plans i es env s :=
  exists f plan, kernel_function i = Some f /\
    preflight env i es s = Some plan /\ live_plan s plan /\
    (forall E sc pick d u,
      staged_local E sc env pick i es d u = ordinary_expression E sc env i es d u) /\
    forall E sc d route, In route (ref_plans (length es)) <->
      field_attempts E sc env f es (replay_tasks route) d s = route.

Theorem explicit_execution : forall sc i es env E j s,
  In (sc,(i,es)) (filter explicit_root origins) ->
  (mandatory_operands (i,es) = true \/ length (actual_operands E sc env es) = length es) ->
  ordinary_expression E sc env i es (S j) s <> Some Undefined ->
  complete_plans i es env s.
Proof.
  intros * Member Arity Safe. destruct (proj1 (filter_In _ _ _) Member) as [Inside Roots].
  assert (Site : In (i,es) field_sites).
  { rewrite <- original_sites. exact (in_map (@snd scope site) origins (sc,(i,es)) Inside). }
  pose proof (site_test _ _ Site) as Test.
  pose proof (names_from_execution _ _ _ _ _ _ _ Test Roots Arity Safe) as Named.
  destruct (field_enters _ _ _ Site Named E sc j s Safe) as (plan & Hit & Live).
  destruct (task_target _ _ _ Site Named) as (f & body & ty & Def & _).
  exists f,plan. split;[exact Def|]. split;[exact Hit|]. split;[exact Live|].
  split;[exact (field_stages _ _ Site _ Named)|]. intros F tc d route.
  assert (Good : preflight env i es s <> None) by congruence.
  rewrite <- (attainable_iff i es env f s Site Named Def Good F tc d route).
  exact (field_replay_exact i es env f s Site Named Def Good F tc d route).
Qed.

Theorem strict_execution : forall sc i es env E j s,
  In (sc,(i,es)) (filter strict_origin origins) ->
  ordinary_expression E sc env i es (S j) s <> Some Undefined ->
  complete_plans i es env s.
Proof.
  intros * Member Safe. destruct (proj1 (filter_In _ _ _) Member) as [Inside Test].
  apply andb_true_iff in Test as [Must Paths].
  eapply (explicit_execution sc i es env E j s);[exact (proj2 (filter_In _ _ _) (conj Inside Paths))|now left|exact Safe].
Qed.
