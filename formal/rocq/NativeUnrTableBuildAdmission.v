From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableLogic NativeUnrTableSearch
  NativeUnrTablePicks NativeUnrTablePickedHost NativeUnrTableRangeSteps NativeUnrTableBuilder NativeUnrTableBirth
  NativeUnrTableArguments NativeUnrTableClientPath NativeUnrTableRegistrationConstrain
  NativeUnrTablePathStep NativeUnrTableBuildPrefix.
From CppL Require NativeUnrSource NativeUnrRun NativeUnrMarks NativeUnrBufferEndpoint NativeUnrBufferHost
  NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees Linear.
Import BodySteps ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class
  NativeUnrMarks.table_entry NativeUnrMarks.given_here.
From CppL Require Import NativeUnrTableBuildProposition NativeUnrTableBuildEqualityInputs
  NativeUnrTableBuildValue NativeUnrTableBuildLinks NativeUnrTableBuildOperand NativeUnrTableBuildRunFinish
  NativeUnrTableBuildEmpty NativeUnrTableBuildText NativeUnrTableSubtractText NativeUnrTableValueLookup
  NativeUnrTableRegistrationNext NativeUnrTablePathRanges NativeUnrTablePathCoverage NativeUnrTablePathRepeat
  NativeUnrTableBuildPrefixFlow NativeUnrTableRegistrationInput.
From CppL Require NativeUnrTableStack NativeKernelLinearMembers Syntax.
Local Abbreviation charged := NativeUnrTableStack.charged.
From CppL Require Import NativeUnrTableBuildFactOperands NativeUnrTableBuildFactReturn
  NativeUnrTableBuildEntry NativeUnrTableBuildRemainder NativeUnrTablePathConvertText NativeUnrTableRegistrationBound.
From CppL Require Import NativeUnrTableBuildNormalPair NativeUnrTablePathGuard NativeUnrTablePathReturn.
From CppL Require NativeUnrBufferStack.
Local Abbreviation actual_plan i := (turn (actual i)).
From CppL Require Import NativeUnrTableBuildUnknown.
From CppL Require Import NativeUnrTableBuildFacts NativeUnrTableBuildSystem NativeUnrTableClientCalls
  NativeUnrTableClientRoute NativeUnrTableRegistrationHost NativeUnrTableCompared NativeUnrTableExecution
  NativeUnrTablePathOutcome.
From CppL Require NativeUnrBufferReview NativeUnrCalls NativeKernelLinearSystem NativeKernelLinearSystemMain
  NativeKernelCheckRefinement.
Local Abbreviation admitted := NativeKernelLinearSystem.admitted.

Definition test_fact pc ps p pl := Invoke 464 [RLoc pc;RVal ps;RLoc p;RLoc pl].

(* Project the complete invocation of a reviewed, heap-preserving helper.
   Its source proof supplies the answer or exception and the client traversal
   rules out nested table dispatch, including on diagnostic paths. *)
Definition helper_trace i pi sigma tau j args k K s t result es :=
  before_return i (sigma,Running (Invoke j args k) K s) (List.length es) /\
  exists fs, es = Action Control :: fs /\
    course drawing reply event count (stepping i) pi (sigma,Running (NativeUnrRun.kernel_enter j args) [] s) fs
      (tau,Stopped (NativeUnrTableStack.returned t result)).

Lemma pure_client_by : forall (track : bool) i sigma own h k K M n j args P X,
  let c := Invoke j args k in let site := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in let pi := table_reply i (actual_plan i) in
  owed i -> fit (environment i) -> client_at i first site ->
  NativeUnrBufferReview.client_number j = true ->
  NativeCxxLogic.pure (kernel (NativeUnrRun.choosing_as (replying (environment i) pi)) j args) M n P X ->
  exists es tau held d result,
    let target := (tau,ends k K (State M d) result) in
    let final := response_point (actual i) tau own held k K result 0 in
    (let move := walk NativeUnrBufferEndpoint.point event non_table_step first es final in
     if track then move /\ helper_trace i pi sigma tau j args k K (State M n) (State M d) result es
     else move) /\ through_call i site pi es target /\ client_at i final target /\
    charged (actual i) result (requests es) /\ n <= d /\
    match result with Normal v => P v | Thrown e => X e end.
Proof.
  intros * Ow Fit At Number Method.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  set (E := replying (environment i) pi).
  destruct Method as ([[N d] v|[N d] e| |] & (depth & Stop) & Post);try contradiction.
  all: destruct Post as (Eq & Later & Good);change (N = M) in Eq;subst N.
  all: first [set (result := @Normal rv v) | set (result := @Thrown rv e)].
  all: pose proof (evaluated_report E j args depth (State M n) (State M d) result
       (Stop depth (le_n depth))) as Report.
  all: destruct (invocation_body i pi j args _ _ _ _ Report sigma k K)
    as (fs & tau & _ & Paid & Path & Body & _).
  all: destruct (helper_entry j args [] Number) as (Unmarked & Code).
  all: assert (Safe : before_return i site (S (List.length fs))).
  1,3: refine (local_step i site (Action Control)
      (under_caller k K (sigma,Running (NativeUnrRun.kernel_enter j args) [] (State M n)))
      _ _ Unmarked _);
    [unfold stepping;rewrite pace_on,NativeUnrCalls.same_entered,NativeUnrCalls.same_opened;reflexivity|
     eapply body_without_members;[exact Body|];rewrite NativeUnrCalls.same_entered in Code;
     apply helper_start;[exact Low|exact Code]].
  all: destruct (client_route _ _ _ _ (proj1 Path) Ow Fit Safe I own h At)
    as (held & Steps & _ & Seen).
  all: exists (Action Control::fs),tau,held,d,result.
  all: split;[destruct track;[exact (conj Steps (conj Safe (ex_intro _ _ (conj eq_refl Body))))|exact Steps]|].
  all: exact (conj Path (conj Seen (conj Paid (conj Later Good)))).
Qed.

Definition pure_client := pure_client_by false.

Lemma admission_client_by : forall (track : bool) i sigma own h k K M n pc ps p pl ds limits G P,
  let c := test_fact pc ps p pl k in let site := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in let pi := table_reply i (actual_plan i) in
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelInterface.context_at M (RLoc pc) ds -> NativeKernelLinearSystem.span_argument M (RVal ps) G ->
  fetch M p = Some (enc_of_prop P) -> NativeKernelTrees.prop_fits P ->
  limits_at M (RLoc pl) limits ->
  exists es tau held d result,
    let target := (tau,ends k K (State M d) result) in
    let final := response_point (actual i) tau own held k K result 0 in
    (let move := walk NativeUnrBufferEndpoint.point event non_table_step first es final in
     if track then move /\ helper_trace i pi sigma tau 464 [RLoc pc;RVal ps;RLoc p;RLoc pl] k K (State M n) (State M d) result es
     else move) /\ through_call i site pi es target /\ client_at i final target /\
    charged (actual i) result (requests es) /\ n <= d /\
    match result with
    | Normal v => (v = accepted VUnit /\ admitted P) \/ (exists err, v = rejected err /\ core_error err)
    | Thrown e => NativeCxxLogic.only_allocation e
    end.
Proof.
  intros * Ow Fit At Context Locals Input Size Limits.
  apply (pure_client_by track i sigma own h k K M n 464 [RLoc pc;RVal ps;RLoc p;RLoc pl]
    (fun v => (v = accepted VUnit /\ admitted P) \/ (exists err, v = rejected err /\ core_error err))
    NativeCxxLogic.only_allocation Ow Fit At ltac:(vm_compute;reflexivity)).
  exact (NativeKernelLinearSystem.admit_at_given (NativeUnrRun.choosing_as (replying (environment i) pi))
    NativeKernelCheckRefinement.type_of_ok pc (RVal ps) p pl ds G P limits M n
    (running_below _ _ _ _ _ _ _ _ At) Context Locals Input Size Limits).
Qed.

Definition admission_client := admission_client_by false.

Lemma admission_invoked : forall i sigma own h k K M n pc ps p pl ds limits G P,
  let c := test_fact pc ps p pl k in let site := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in let pi := table_reply i (actual_plan i) in
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelInterface.context_at M (RLoc pc) ds -> NativeKernelLinearSystem.span_argument M (RVal ps) G ->
  fetch M p = Some (enc_of_prop P) -> NativeKernelTrees.prop_fits P ->
  limits_at M (RLoc pl) limits ->
  exists es tau held d result,
    let target := (tau,ends k K (State M d) result) in
    let final := response_point (actual i) tau own held k K result 0 in
    followed first es final /\ through_call i site pi es target /\ client_at i final target /\
    charged (actual i) result (requests es) /\ n <= d /\
    match result with
    | Normal v => (v = accepted VUnit /\ admitted P) \/ (exists err, v = rejected err /\ core_error err)
    | Thrown e => NativeCxxLogic.only_allocation e
    end.
Proof.
  intros * Ow Fit At Context Locals Input Size Limits.
  destruct (admission_client i sigma own h k K M n pc ps p pl ds limits G P
    Ow Fit At Context Locals Input Size Limits) as (es & tau & held & d & result & Steps & Good).
  exists es,tau,held,d,result. split;[|exact Good].
  exists es. exact (conj (physical_client _ _ _ Steps) eq_refl).
Qed.

Definition gate_loop := Eval vm_compute in match kernel_function 465 with
  | Some f => match fn_body f with
    | Some (STry (SBlock (SSeq _ (SSeq _ block))) _) => block | _ => SSkip end
  | _ => SSkip end.
Definition test_block := Eval vm_compute in match gate_loop with
  | SSeq (SForRange _ _ _ a) _ => a | _ => SSkip end.
Definition goal_test := Eval vm_compute in match gate_loop with
  | SSeq _ a => a | _ => SSkip end.
Local Abbreviation scope := NativeUnrTableBuilder.builder_scope.
Local Abbreviation body env :=
  (NativeUnrSource.exec_stmt kernel_names kernel_global kernel_layout kernel_tables
    NativeUnrRun.kernel_marks scope arithmetic_kind None env).
Definition test_one env p :=
  NativeUnrSource.declare kernel_names kernel_layout NativeUnrRun.kernel_marks scope
    (TyRef (TyConst (TyName "Proposition" []))) "fact" (RLoc p) env
    (fun env' => body env' test_block (fun _ => done CNext)).
Definition testing env places :=
  then_ (for_each places (test_one env)) (body env goal_test (fun _ => done CNext)).

Local Ltac admission_units :=
  lazymatch goal with |- passage _ _ (Running (NativeUnrSource.parameter_units _ _ ?code ?modes _ _ _) _ _) _ =>
    let Modes := fresh "Modes" in let Code := fresh "Code" in
    assert (Modes : modes = Some [NativeCxxUnits.ByReference; NativeCxxUnits.ByValue RSpan;
          NativeCxxUnits.ByReference; NativeCxxUnits.ByReference]) by (vm_compute;reflexivity);
    assert (Code : code = Some 0%N) by (vm_compute;reflexivity);
    rewrite Modes,Code
  end.
Local Ltac admission_call Locals :=
  unfold NativeUnrSource.parameter_units;expose_source;
  eapply pass_load;[exact Locals|reflexivity|reflexivity|expose_source];
  lazymatch goal with |- passage _ _ (Running (Invoke ?id _ _) _ _) _ =>
    let Gate := fresh "Gate" in
    assert (Gate : id = 464%positive) by (vm_compute;reflexivity);
    rewrite Gate;apply resting
  end.
Definition rejection_entry (k : rv -> command) :=
  forall E F L n err, core_error err -> owns_storage err = true ->
    exists q f K s ds resume,
      passage E [] (Running (k (rejected err)) F (State L n)) (Running (Load q f) K s) /\
      fetch (memory s) q = Some err /\ f err = Acquire ds resume.

Local Ltac rejection_site :=
  let j := fresh "j" in let s := fresh "s" in let Paid := fresh "Paid" in
  intros ? ? ? ? ? (j & s & _ & ->) Paid;
  do 6 eexists;split;
    [to_error_read "admitted";apply resting
    |split;[unfold fetch;cbn [born memory next root extend at_cell];
      rewrite NativeCxxHeapLogic.lookup_cons_eq;reflexivity
    |destruct s;[discriminate Paid|reflexivity]]].

Definition admission_answer next ret (k : rv -> command) :=
  (forall R F L c, passage R [] (Running (k (accepted VUnit)) F (State L c))
      (Running next F (State L (S c)))) /\
  rejection_entry k /\
  forall R F L c err,
    core_error err ->
    passage R (copy_request err (S c)) (Running (k (rejected err)) F (State L c))
      (ends (fun v => ret (CReturn v)) F (State L (after err (S c))) (translation_failure R c err)).

Lemma fact_test : forall E pc pl ps goal facts p rest ret K M n fs q first count,
  let env := builder_env pc pl ps goal facts in
  fetch M ps = Some (VSpan q first count) ->
  fetch M p = Some (VObj C_Proposition fs) ->
  exists k,
    passage E [] (Running (testing env (p::rest) ret) K (State M n))
      (Running (test_fact pc (VSpan q first count) p pl k) K (State M n)) /\
    admission_answer (testing env rest ret) ret k.
Proof.
  intros * Locals Get. eexists;split.
  - Local Opaque NativeUnrSource.parameter_units.
    expose_source. eapply pass_peek;[exact Get|reflexivity|expose_source].
    admission_units.
    Local Transparent NativeUnrSource.parameter_units.
    admission_call Locals.
  - split.
    + intros. bounds_declare. apply pass_leave. apply resting.
    + split;[rejection_site|translation_rejected "admitted"].
Qed.

Definition launch_builder pc pl ps goal facts ret :=
  declaring_builder pc pl ps goal facts arithmetic_kind None (after_builder arithmetic_kind) ret.
Lemma test_goal : forall E pc pl ps goal facts P ret K M n q first count,
  let run := testing (builder_env pc pl ps goal facts) [] ret in
  let next := launch_builder pc pl ps goal facts ret in
  fetch M ps = Some (VSpan q first count) ->
  fetch M goal = Some (enc_of_prop P) ->
  (NativeKernelLinearSystem.admitted P /\
    passage E [] (Running run K (State M n)) (Running next K (State M n))) \/
  exists k,
    passage E [] (Running run K (State M n))
      (Running (test_fact pc (VSpan q first count) goal pl k) K (State M n)) /\
    admission_answer next ret k.
Proof.
  intros * Locals Get.
  assert (Node : exists v, fetch M (NativeCxxValue.member goal F_node) = Some v /\
      (v = VAlt 5 (VObj C_Falsity []) /\ P = Syntax.PFalse \/
       exists j tag fs, v = VAlt j (VObj tag fs) /\ has_type (RClass C_Falsity) (VObj tag fs) = false)).
  { eexists. split;[eapply NativeCxxLogic.fetch_member;[exact Get|reflexivity]|].
    destruct P;first [right;do 3 eexists;split;reflexivity|left;now split]. }
  destruct Node as (v & Read & [(-> & ->)|(j & tag & fs & -> & Test)]).
  - left. split;[exact I|]. expose_source.
    eapply pass_load;[exact Read|reflexivity|reflexivity|apply resting].
  - right. eexists. split.
    + Local Opaque NativeUnrSource.parameter_units.
      expose_source.
      eapply pass_load;[exact Read|reflexivity|reflexivity|expose_source].
      rewrite Test. expose_source. admission_units.
      Local Transparent NativeUnrSource.parameter_units.
      admission_call Locals.
    + split.
      * intros. bounds_declare. apply pass_leave. apply resting.
      * split;[rejection_site|translation_rejected "admitted"].
Qed.

Definition at_test i origin first own K M c next :=
  exists pre sigma h n,
    let site := (sigma,Running next K (State M n)) in let here := at_host i sigma own h next K in
    c < n /\ copy_walk (actual i) first pre here /\
    through_call i origin (table_reply i (actual_plan i)) pre site /\ client_at i here site.

(* The admission checks use only ordinary client steps. Retain the
   client interval so the routed host can find the real declaration. *)
Local Abbreviation client_path := (walk NativeUnrBufferEndpoint.point event non_table_step).
(* A charge before the successful declaration belongs to one of the
   actual admission calls. Keep the point and both traces, so a client
   read can be compared directly to that particular invocation. *)
Definition test_site_type := place -> value -> place -> place -> Prop.
Definition trial_for pc pl locals goal sp : test_site_type :=
  fun ctx span p limit =>
    ctx = pc /\ span = locals /\ limit = pl /\
    (p = goal \/ exists g j, p = extend g sp (PIdx j)).
Definition checked_proposition M : test_site_type :=
  fun _ _ p _ => exists Q, fetch M p = Some (enc_of_prop Q).

Definition test_charge_at (site : test_site_type) i M anchor pre d ds :=
  exists before inside after sigma own h k K n pc span p pl tau held clock result,
    let cmd := test_fact pc span p pl k in
    let here := at_host i sigma own h cmd K in
    let start := (sigma,Running cmd K (State M n)) in
    let last := response_point (actual i) tau own held k K result 0 in
    let final := (tau,ends k K (State M clock) result) in
    let path := inside ++ RequestAt d 0 ds :: after in
    pre = before ++ inside /\ client_path anchor before here /\ client_at i here start /\
    client_path here path last /\ through_call i start (table_reply i (actual_plan i)) path final /\
    client_at i last final /\ site pc span p pl /\
    helper_trace i (table_reply i (actual_plan i)) sigma tau 464
      [RLoc pc;RVal span;RLoc p;RLoc pl] k K (State M n) (State M clock) result path.

Definition admission_charges site i M anchor es :=
  forall pre d ds rest, es = pre ++ RequestAt d 0 ds :: rest -> test_charge_at site i M anchor pre d ds.

Lemma charge_split : forall (left right pre : list event) e post,
  left ++ right = pre ++ e :: post ->
  (exists rest, left = pre ++ e :: rest) \/
  (exists front, pre = left ++ front /\ right = front ++ e :: post).
Proof.
  induction left as [|x left IH];intros right [|y pre] e post Eq.
  - right. exists []. now split.
  - right. exists (y::pre). now split.
  - injection Eq as <- _. left. exists left. reflexivity.
  - injection Eq as <- Tail. destruct (IH _ _ _ _ Tail) as [[rest ->]|(front & -> & End)].
    + left. now exists rest.
    + right. exists front. now split.
Qed.

Lemma no_test_charge : forall site i M anchor es,
  requests es = [] -> admission_charges site i M anchor es.
Proof.
  intros * Quiet pre d ds rest Eq. unfold requests in Quiet.
  rewrite Eq,flat_map_app in Quiet. apply app_eq_nil in Quiet as [_ Bad]. discriminate.
Qed.

Lemma quiet_after_test : forall site i M anchor es tail,
  admission_charges site i M anchor es -> requests tail = [] ->
  admission_charges site i M anchor (es ++ tail).
Proof.
  intros * Prior Quiet pre d ds rest Eq.
  destruct (charge_split _ _ _ _ _ Eq) as [[out Part]|(front & _ & Tail)].
  - exact (Prior _ _ _ _ Part).
  - unfold requests in Quiet. rewrite Tail,flat_map_app in Quiet.
    apply app_eq_nil in Quiet as [_ Bad]. discriminate.
Qed.

Lemma tested_charges : forall site i M anchor es sigma own h k K n pc span p pl tau held clock result path,
  let cmd := test_fact pc span p pl k in
  let here := at_host i sigma own h cmd K in
  let start := (sigma,Running cmd K (State M n)) in
  let last := response_point (actual i) tau own held k K result 0 in
  let final := (tau,ends k K (State M clock) result) in
  admission_charges site i M anchor es -> client_path anchor es here -> client_at i here start ->
  client_path here path last -> through_call i start (table_reply i (actual_plan i)) path final ->
  client_at i last final -> site pc span p pl ->
  helper_trace i (table_reply i (actual_plan i)) sigma tau 464 [RLoc pc;RVal span;RLoc p;RLoc pl]
    k K (State M n) (State M clock) result path ->
  admission_charges site i M anchor (es ++ path).
Proof.
  intros * Prior Run At Walk Via Seen Valid Trace pre d ds rest Eq.
  destruct (charge_split _ _ _ _ _ Eq) as [[tail Part]|(front & Prefix & Tail)].
  - exact (Prior _ _ _ _ Part).
  - exists es,front,rest,sigma,own,h,k,K,n,pc,span,p,pl,tau,held,clock,result.
    subst path. exact (conj Prefix (conj Run (conj At (conj Walk (conj Via (conj Seen (conj Valid Trace))))))).
Qed.

Definition test_from_by trace anchor i origin first own K M c next :=
  exists pre sigma h n,
    let site := (sigma,Running next K (State M n)) in let here := at_host i sigma own h next K in
    c < n /\ copy_walk (actual i) first pre here /\
    through_call i origin (table_reply i (actual_plan i)) pre site /\ client_at i here site /\
    exists es, client_path anchor es here /\ admission_charges trace i M anchor es.

Definition test_from anchor i origin first own K M :=
  test_from_by (checked_proposition M) anchor i origin first own K M.

(* If a guard fails, it can also charge for a copy of the CoreError
   while forwarding the rejected result to arithmetic_system. *)
Definition error_charge_at i M anchor pre d ds :=
  exists before inside after sigma own h k K n err next ret out,
    let start := at_host i sigma own h (k (rejected err)) K in
    let final := response_point (actual i) sigma own out (fun x => ret (CReturn x)) K
      (translation_failure (actual i) n err) 0 in
    pre = before ++ inside /\ client_path anchor before start /\
    client_at i start (sigma,Running (k (rejected err)) K (State M n)) /\
    client_path start (inside ++ RequestAt d 0 ds :: after) final /\
    core_error err /\ admission_answer next ret k /\ owns_storage err = true /\
    d = S n /\ ds = copy_needs err /\ requests inside = [].

From CppL Require NativeUnrTablePathSingleton.

Lemma first_fee : forall x es y, client_path x es y ->
  requests es = [] ->
  forall inside d ds after z, client_path x (inside ++ RequestAt d 0 ds :: after) z ->
  requests inside = [] ->
  exists rest, inside = es ++ rest /\ requests rest = [] /\
    client_path y (rest ++ RequestAt d 0 ds :: after) z.
Proof.
  intros * Run. induction Run as [x|x e y es u Step _ IH];intros None inside d ds after z Walk Quiet.
  - exists inside. now split.
  - unfold requests in None. cbn [flat_map] in None. apply app_eq_nil in None as [Free Tail].
    destruct inside as [|ev fs].
    + inversion Walk as [|? ? ? ? ? First _];subst. rewrite Step in First.
      injection First as -> _. discriminate Free.
    + inversion Walk as [|? ? ? ? ? First Next];subst. rewrite Step in First.
      injection First as <- <-.
      unfold requests in Quiet. cbn [flat_map] in Quiet. apply app_eq_nil in Quiet as [_ More].
      destruct (IH Tail fs d ds after z Next More) as (rest & -> & End). exists rest. now split.
Qed.

Lemma rejection_position : forall i M anchor pre d ds,
  error_charge_at i M anchor (pre ++ [Action Access]) d ds ->
  exists front before start sigma own h q f K s err,
    let here := at_host i sigma own h (Load q f) K in
    pre = before ++ front /\ client_path anchor before start /\ client_path start front here /\
    client_at i here (sigma,Running (Load q f) K s) /\ fetch (memory s) q = Some err /\ core_error err.
Proof.
  intros * (before & inside & after & sigma & own & h & k & J & n & err & next & ret & out &
    Parts & Start & At & Walk & Error & (_ & Site & _) & Paid & _ & _ & Quiet).
  destruct (Site (actual i) J M n err Error Paid) as (q & f & K & s & needs & resume & Prefix & Read & Ask).
  destruct (Prefix (turn (actual i))) as (front & Path & Free).
  replace (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) with (actual i) in Path
    by (destruct (actual i);reflexivity).
  destruct (NativeUnrTablePathSingleton.trace_client i sigma own h _ front _ Path I At)
    as (held & Move & _ & Here).
  assert (Accessed : client_trace (actual i) (Running (Load q f) K s) [Action Access]
    (Running (Acquire needs resume) K s)).
  { destruct Error as (j & t & _ & ->).
    econstructor.
    - split;[reflexivity|intros owner Mark]. split;[exact I|].
      eapply reads_value;[exact Mark|exact Read|]. intros c xs Bad. discriminate Bad.
    - intros. cbn [step NativeUnrMachine.perform]. now rewrite Read,Ask.
    - constructor. }
  destruct (NativeUnrTablePathSingleton.trace_client i sigma own held _ _ _ Accessed I Here)
    as (after_read & One & _ & _).
  inversion One as [|? ? mid ? ? Step Rest];subst. inversion Rest;subst.
  destruct (first_fee _ _ _ Move Free inside d ds after _ Walk Quiet) as (rest & -> & Free' & Tail).
  destruct rest as [|e fs].
  { inversion Tail as [|? ? ? ? ? Other _];subst. rewrite Step in Other. discriminate. }
  inversion Tail as [|? ? ? ? ? Other More];subst. rewrite Step in Other. injection Other as <- <-.
  destruct fs as [|ev rem].
  - rewrite app_assoc in Parts. apply app_inj_tail in Parts as [-> _].
    exists front,before. eexists. exists sigma,own,held,q,f,K,s,err.
    exact (conj eq_refl (conj Start (conj Move (conj Here (conj Read Error))))).
  - inversion More as [|? ? ? ? ? Take _];subst.
    destruct (non_table_step_exact _ _ _ Take) as [_ Pay].
    unfold NativeUnrBufferEndpoint.stepP, NativeUnrBufferEndpoint.advance,
      NativeUnrBufferHost.ppace, NativeUnrBufferHost.pstep in Pay.
    cbn [fst snd NativeUnrBufferHost.pperform] in Pay.
    injection Pay as <- _. discriminate Free'.
Qed.

Definition failed_charges site i M anchor es :=
  forall pre d ds rest, es = pre ++ RequestAt d 0 ds :: rest ->
    test_charge_at site i M anchor pre d ds \/ error_charge_at i M anchor pre d ds.

Lemma failed_test : forall site i M anchor es,
  admission_charges site i M anchor es -> failed_charges site i M anchor es.
Proof. intros * Charges pre d ds rest Eq. left. exact (Charges _ _ _ _ Eq). Qed.

Lemma rejected_charge : forall site i M anchor pre sigma own h k K n err next ret out es,
  let start := at_host i sigma own h (k (rejected err)) K in
  let final := response_point (actual i) sigma own out (fun x => ret (CReturn x)) K
    (translation_failure (actual i) n err) 0 in
  client_path anchor pre start -> client_at i start (sigma,Running (k (rejected err)) K (State M n)) ->
  client_path start es final -> core_error err -> admission_answer next ret k ->
  admission_charges site i M anchor pre -> requests es = copy_request err (S n) ->
  failed_charges site i M anchor (pre ++ es).
Proof.
  intros * Prefix At Walk Error Answer Charges Paid before d ds rest Eq.
  destruct (charge_split _ _ _ _ _ Eq) as [[remain Part]|(front & Split & Tail)].
  - left. exact (Charges _ _ _ _ Part).
  - right. exists pre,front,rest,sigma,own,h,k,K,n,err,next,ret,out. subst es.
    refine (conj Split (conj Prefix (conj At (conj Walk (conj Error (conj Answer _)))))).
    unfold requests,copy_request in Paid. rewrite flat_map_app in Paid. cbn [flat_map question app] in Paid.
    destruct (owns_storage err);destruct (flat_map question front) as [|u us] eqn:Cost;try discriminate.
    + injection Paid as -> -> _. repeat split. exact Cost.
    + injection Paid as _ Bad. apply app_eq_nil in Bad as [_ Bad]. discriminate.
Qed.

Definition before_builder_by (path : NativeUnrBufferEndpoint.point -> list event ->
    NativeUnrBufferEndpoint.point -> Prop) obj anchor i origin first own ret K M a ds limits G Fs P :=
  exists plan full picks held d answer,
    let k := fun v => ret (CReturn v) in
    let final := response_point (actual i) picks own held k K answer 0 in
    let target := (picks,ends k K (State M d) answer) in
    copy_walk (actual i) first full final /\ through_call i origin (table_reply i plan) full target /\
    client_at i final target /\ charged (actual i) answer (requests full) /\ a < d /\
    result_for obj ds limits G Fs P answer /\ exists es, path anchor es final.

Definition before_builder_for := before_builder_by client_path.
Definition exit_before_builder := before_builder_for system_object.
Definition emitted_before := before_builder_for NativeKernelLinearSystemMain.emitted_system.

Definition tested_before site anchor i origin first own ret K M :=
  before_builder_by (fun start es last => client_path start es last /\ failed_charges site i M start es)
    NativeKernelLinearSystemMain.emitted_system anchor i origin first own ret K M.

Lemma tested_before_exit : forall site anchor i origin first own ret K M c ds limits G Fs P,
  tested_before site anchor i origin first own ret K M c ds limits G Fs P ->
  emitted_before anchor i origin first own ret K M c ds limits G Fs P.
Proof.
  intros * (plan & full & picks & held & d & answer & Copy & Run & At & Paid & Later & Good & es & Walk & _).
  exists plan,full,picks,held,d,answer.
  exact (conj Copy (conj Run (conj At (conj Paid (conj Later (conj Good (ex_intro _ _ Walk))))))).
Qed.

Lemma tested_exit_for : forall obj x i origin first own ret K M a ds limits G Fs P,
  before_builder_for obj x i origin first own ret K M a ds limits G Fs P ->
  builder_exit_for obj i origin first own ret K M a ds limits G Fs P.
Proof.
  intros * (plan & full & picks & held & d & answer & Copy & Run & At & Paid & Later & Good & _).
  exists plan,full,picks,held,d,answer. exact (conj Copy (conj Run (conj At (conj Paid (conj Later Good))))).
Qed.

Lemma tested_exit : forall x i origin first own ret K M a ds limits G Fs P,
  exit_before_builder x i origin first own ret K M a ds limits G Fs P ->
  builder_exit i origin first own ret K M a ds limits G Fs P.
Proof. exact (tested_exit_for system_object). Qed.

Lemma test_here : forall i origin first own K M c next,
  at_test i origin first own K M c next -> exists anchor, test_from anchor i origin first own K M c next.
Proof.
  intros * (pre & sigma & h & n & Early & Copy & Run & At).
  exists (at_host i sigma own h next K),pre,sigma,h,n.
  exact (conj Early (conj Copy (conj Run (conj At (ex_intro _ []
    (conj (Stay _ _ _ _) (no_test_charge _ _ _ _ [] eq_refl))))))).
Qed.

Lemma test_site_by : forall site anchor i origin first own K M c next,
  test_from_by site anchor i origin first own K M c next -> at_test i origin first own K M c next.
Proof.
  intros * (pre & sigma & h & n & Early & Copy & Run & At & _).
  exists pre,sigma,h,n. exact (conj Early (conj Copy (conj Run At))).
Qed.

Lemma test_site : forall anchor i origin first own K M c next,
  test_from anchor i origin first own K M c next -> at_test i origin first own K M c next.
Proof. intros. eapply test_site_by. exact H. Qed.

Lemma step_before_builder_by : forall (site : test_site_type) anchor i origin first own ret K M c cmd next pc ps pl ds limits G Fs P p Q span,
  owed i -> fit (environment i) ->
  NativeKernelInterface.context_at M (RLoc pc) ds -> NativeKernelLinearSystem.locals_span M ps G ->
  fetch M ps = Some span -> limits_at M (RLoc pl) limits ->
  fetch M p = Some (enc_of_prop Q) -> NativeKernelTrees.prop_fits Q ->
  site pc span p pl ->
  test_from_by site anchor i origin first own K M c cmd ->
  (forall n, (admitted Q /\ passage (actual i) [] (Running cmd K (State M n)) (Running next K (State M n))) \/
    exists k, passage (actual i) [] (Running cmd K (State M n))
      (Running (test_fact pc span p pl k) K (State M n)) /\ admission_answer next ret k) ->
  tested_before site anchor i origin first own ret K M c ds limits G Fs P \/
  (admitted Q /\ test_from_by site anchor i origin first own K M c next).
Proof.
  intros * Ow Fit Context Locals Span Limits Read Size ValidSite (pre & sigma & h & n & Early & Copy & Begin & Here & initial & Before & Costs)
    Source.
  set (base := actual_plan i).
  destruct (Source n) as [(Valid & Skip)|(k & Text & Yes & Site & No)].
  { right. split;[exact Valid|].
    destruct (client_progress i origin pre base sigma own h cmd K M n (fun _ => next) K (State M n)
      (Normal (RVal VUnit)) [] Begin Here Skip) as (es & out & live & Cost & Price & Move & Done & Ready).
    exists (pre ++ es),sigma,live,n. split;[exact Early|].
    split;[|exact (conj Done (conj Ready (ex_intro _ _
      (conj (NativeUnrTableArguments.walks_together _ _ _ Before _ _ Move)
        (quiet_after_test _ _ _ _ _ _ Costs Price)))))].
    eapply copy_join;[exact Copy|]. apply followed_copy. exists out.
    exact (conj (physical_client _ _ _ Move) (eq_trans Price (eq_sym Cost))). }
  set (ask := test_fact pc span p pl k).
  destruct (client_progress i origin pre base sigma own h cmd K M n (fun _ => ask) K (State M n)
    (Normal (RVal VUnit)) [] Begin Here Text)
    as (es & out & live & Cost & Price & Move & Done & Ready).
  assert (Argument : NativeKernelLinearSystem.span_argument M (RVal span) G).
  { destruct Locals as (q & b & t & before & tail & Get & Rest).
    rewrite Span in Get. injection Get as ->. exists q,b,t,before,tail. now split. }
  destruct (admission_client_by true i sigma own live k K M n pc span p pl ds limits G Q
    Ow Fit Ready Context Argument Read Size Limits)
    as (qs & tau & held & d & result & [Walk Trace] & Path & Seen & Paid & Later & Good).
  pose proof (NativeUnrTableArguments.walks_together _ _ _
    (NativeUnrTableArguments.walks_together _ _ _ Before _ _ Move) _ _ Walk) as Walked.
  pose proof (tested_charges site i M anchor (initial ++ out) sigma own live k K n pc span p pl
    tau held d result qs (quiet_after_test _ _ _ _ _ _ Costs Price)
    (NativeUnrTableArguments.walks_together _ _ _ Before _ _ Move) Ready Walk Path Seen ValidSite Trace) as Charges.
  set (history := (pre ++ es) ++ qs).
  assert (All : copy_walk (actual i) first history (response_point (actual i) tau own held k K result 0)).
  { eapply copy_join;[|apply followed_copy;exists qs;exact (conj (physical_client _ _ _ Walk) eq_refl)]. eapply copy_join;[exact Copy|].
    apply followed_copy. exists out. exact (conj (physical_client _ _ _ Move) (eq_trans Price (eq_sym Cost))). }
  assert (Full : through_call i origin (table_reply i base) history (tau,ends k K (State M d) result)).
  { apply keep_course;[eapply course_app;[exact (proj1 Done)|exact (proj1 Path)]|].
    destruct result;intros [Lost|Lost];discriminate Lost. }
  set (exit := fun w => ret (CReturn w)).
  destruct result as [v|e].
  2: { left. exists base,history,tau,held,d,(Thrown e).
    split;[exact All|]. split;[exact Full|]. split;[exact Seen|].
    split;[|split;[lia|exact (conj Good (ex_intro _ _ (conj Walked (failed_test _ _ _ _ _ Charges))))]]. intros err Eq Failure.
    destruct (Paid err Eq Failure) as (op & j & ns & Present & Serve).
    exists op,j,ns. split;[|exact Serve].
    unfold history,requests. rewrite flat_map_app. apply in_or_app. now right. }
  destruct Good as [(-> & Ok)|(err & -> & Error)].
  - right. split;[exact Ok|].
    destruct (response_progress i origin history base tau own held k K M d (Normal (accepted VUnit))
      (fun _ => next) K (State M (S d)) (Normal (RVal VUnit)) [] Full Seen (Yes _ _ _ _))
      as (tail & events & entry & Free & Charge & Steps & End & Now).
    exists (history ++ tail),tau,entry,(S d). split;[lia|].
    split;[|exact (conj End (conj Now (ex_intro _ _
      (conj (NativeUnrTableArguments.walks_together _ _ _ Walked _ _ Steps)
        (quiet_after_test _ _ _ _ _ _ Charges Charge)))))].
    eapply copy_join;[exact All|]. apply followed_copy.
    exists events. exact (conj (physical_client _ _ _ Steps) (eq_trans Charge (eq_sym Free))).
  - left. set (f := after err (S d)). set (answer := translation_failure (actual i) d err).
    destruct (response_progress i origin history base tau own held k K M d (Normal (rejected err))
      exit K (State M f) answer (copy_request err (S d)) Full Seen (No _ _ _ _ _ Error))
      as (tail & events & entry & Free & Charge & Steps & End & Now).
    pose proof (rejected_charge site i M anchor _ tau own held k K d err next ret entry events
      Walked Seen Steps Error (conj Yes (conj Site No)) Charges Charge) as PaidTail.
    exists base,(history ++ tail),tau,entry,f,answer.
    split.
    + eapply copy_join;[exact All|]. apply followed_copy. exists events.
      exact (conj (physical_client _ _ _ Steps) (eq_trans Charge (eq_sym Free))).
    + split;[exact End|]. split;[exact Now|].
      assert (Time : c < f) by (unfold f,after;destruct (owns_storage err);lia).
      unfold answer,translation_failure in Steps |- *.
      destruct (refusal (actual i) err (S d)) eqn:Serve.
      * destruct (copied_error_charge _ history _ _ _ _ Serve Free) as (Charge' & Only).
        exact (conj Charge' (conj Time (conj Only (ex_intro _ _ (conj (NativeUnrTableArguments.walks_together _ _ _ Walked _ _ Steps) PaidTail))))).
      * split;[intros e Bad;discriminate Bad|]. split;[exact Time|].
        split;[right;exists err;now split|].
        exact (ex_intro _ _ (conj (NativeUnrTableArguments.walks_together _ _ _ Walked _ _ Steps) PaidTail)).
Qed.

Lemma step_before_builder : forall anchor i origin first own ret K M c cmd next pc ps pl ds limits G Fs P p Q span,
  owed i -> fit (environment i) ->
  NativeKernelInterface.context_at M (RLoc pc) ds -> NativeKernelLinearSystem.locals_span M ps G ->
  fetch M ps = Some span -> limits_at M (RLoc pl) limits ->
  fetch M p = Some (enc_of_prop Q) -> NativeKernelTrees.prop_fits Q ->
  test_from anchor i origin first own K M c cmd ->
  (forall n, (admitted Q /\ passage (actual i) [] (Running cmd K (State M n)) (Running next K (State M n))) \/
    exists k, passage (actual i) [] (Running cmd K (State M n))
      (Running (test_fact pc span p pl k) K (State M n)) /\ admission_answer next ret k) ->
  emitted_before anchor i origin first own ret K M c ds limits G Fs P \/
  (admitted Q /\ test_from anchor i origin first own K M c next).
Proof.
  intros * Ow Fit Context Locals Span Limit Read Valid At Source.
  destruct (step_before_builder_by (checked_proposition M) anchor i origin first own ret K M c cmd next pc ps pl
    ds limits G Fs P p Q span Ow Fit Context Locals Span Limit Read Valid (ex_intro _ Q Read) At Source)
    as [Bad|Ok];[left;exact (tested_before_exit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Bad)|now right].
Qed.

Lemma admission_step : forall i origin first own ret K M c cmd next pc ps pl ds limits G Fs P p Q span,
  owed i -> fit (environment i) ->
  NativeKernelInterface.context_at M (RLoc pc) ds -> NativeKernelLinearSystem.locals_span M ps G ->
  fetch M ps = Some span -> limits_at M (RLoc pl) limits ->
  fetch M p = Some (enc_of_prop Q) -> NativeKernelTrees.prop_fits Q ->
  at_test i origin first own K M c cmd ->
  (forall n, (admitted Q /\ passage (actual i) [] (Running cmd K (State M n)) (Running next K (State M n))) \/
    exists k, passage (actual i) [] (Running cmd K (State M n))
      (Running (test_fact pc span p pl k) K (State M n)) /\ admission_answer next ret k) ->
  emitted_exit i origin first own ret K M c ds limits G Fs P \/
  (admitted Q /\ at_test i origin first own K M c next).
Proof.
  intros * Ow Fit Context Locals Span Limits Read Size At Source.
  destruct (test_here _ _ _ _ _ _ _ _ At) as (anchor & Start).
  destruct (step_before_builder anchor i origin first own ret K M c cmd next pc ps pl ds limits G Fs P p Q span
    Ow Fit Context Locals Span Limits Read Size Start Source) as [Bad|[Ok Next]].
  - left. exact (tested_exit_for NativeKernelLinearSystemMain.emitted_system _ _ _ _ _ _ _ _ _ _ _ _ _ _ Bad).
  - right. exact (conj Ok (test_site _ _ _ _ _ _ _ _ _ Next)).
Qed.

Definition enter_tests pc pl ps goal facts :=
  NativeUnrSource.exec_stmt kernel_names kernel_global kernel_layout kernel_tables
    NativeUnrRun.kernel_marks NativeUnrTableBuilder.builder_scope arithmetic_kind None
    (builder_env pc pl ps goal facts) gate_loop (fun _ => done CNext).

Lemma tests_before_builder_by : forall (site : test_site_type) anchor i origin first own ret K M c pc ps pl facts goal ds limits G Fs P
    sp before rest v t q offset,
  owed i -> fit (environment i) ->
  NativeKernelInterface.context_at M (RLoc pc) ds -> NativeKernelLinearSystem.locals_span M ps G ->
  fetch M ps = Some (VSpan q offset (List.length G)) -> limits_at M (RLoc pl) limits ->
  fetch M facts = Some (VSpan sp (List.length before) (List.length Fs)) ->
  NativeKernelLinearSystemMain.fact_origin M sp v ->
  NativeKernelLinearSystemMain.fact_window True sp v t before (map enc_of_prop Fs) rest ->
  fetch M goal = Some (enc_of_prop P) ->
  NativeKernelTrees.prop_fits P -> every NativeKernelTrees.prop_fits Fs ->
  (forall p Q, fetch M p = Some (enc_of_prop Q) ->
     (p = goal \/ exists g j, p = extend g sp (PIdx j)) ->
     site pc (VSpan q offset (List.length G)) p pl) ->
  test_from_by site anchor i origin first own K M c (enter_tests pc pl ps goal facts ret) ->
  tested_before site anchor i origin first own ret K M c ds limits G Fs P \/
  (every admitted Fs /\ admitted P /\ test_from_by site anchor i origin first own K M c (launch_builder pc pl ps goal facts ret)).
Proof.
  intros * Ow Fit Context Locals Span Limits Read Origin Window Goal Size Sizes Sites
    (pre & sigma & h & n & Early & Copy & Begin & Here & initial & Before & Costs).
  set (env := builder_env pc pl ps goal facts).
  set (base := actual_plan i).
  destruct (fact_locations (actual i) K M n sp before (map enc_of_prop Fs) rest v t
    (fun places => testing env places ret) Origin Window) as (places & Len & Get & Steps).
  assert (ToList : passage (actual i) [] (Running (enter_tests pc pl ps goal facts ret) K (State M n))
    (Running (testing env places ret) K (State M n))).
  { assert (Mark : NativeUnrMarks.table_here NativeUnrRun.kernel_marks NativeUnrTableBuilder.builder_scope
        (EId "facts" []) = false) by (vm_compute;reflexivity).
    rewrite <- (length_map enc_of_prop Fs) in Read.
    pose proof Read as Access. unfold fetch in Access.
    destruct (lookup (root facts) M) as [cl|] eqn:Found;[|discriminate Access].
    destruct (current facts cl) eqn:Live;[|discriminate Access].
    expose_source. rewrite Mark. expose_source.
    eapply pass_load;[exact Read|reflexivity|reflexivity|expose_source].
    eapply pass_part;[exact Found|exact Live|exact Steps]. }
  destruct (client_progress i origin pre base sigma own h _ K M n (fun _ => testing env places ret)
    K (State M n) (Normal (RVal VUnit)) [] Begin Here ToList)
    as (es & out & live & Cost & Price & Move & Done & Ready).
  assert (Start : test_from_by site anchor i origin first own K M c (testing env places ret)).
  { exists (pre ++ es),sigma,live,n. split;[exact Early|].
    split;[|exact (conj Done (conj Ready (ex_intro _ _
      (conj (NativeUnrTableArguments.walks_together _ _ _ Before _ _ Move)
        (quiet_after_test _ _ _ _ _ _ Costs Price)))))].
    eapply copy_join;[exact Copy|]. apply followed_copy. exists out.
    exact (conj (physical_client _ _ _ Move) (eq_trans Price (eq_sym Cost))). }
  assert (Loop : forall items rows,
    List.length rows = List.length items ->
    (forall j p Q, nth_error rows j = Some p -> nth_error items j = Some Q ->
      (exists g idx, p = extend g sp (PIdx idx)) /\ fetch M p = Some (enc_of_prop Q)) ->
    every NativeKernelTrees.prop_fits items ->
    test_from_by site anchor i origin first own K M c (testing env rows ret) ->
    tested_before site anchor i origin first own ret K M c ds limits G Fs P \/
      (every admitted items /\ test_from_by site anchor i origin first own K M c (testing env [] ret))).
  { induction items as [|Q items IH];intros [|p rows] Count Points All At;try discriminate Count.
    - right. exact (conj I At).
    - destruct All as (Ok & All).
      destruct (Points 0 p Q eq_refl eq_refl) as [Part Access].
      destruct (step_before_builder_by site anchor i origin first own ret K M c (testing env (p::rows) ret)
        (testing env rows ret) pc ps pl ds limits G Fs P p Q _ Ow Fit Context Locals Span Limits Access Ok
        (Sites p Q Access (or_intror Part)) At
        (fun d => or_intror (fact_test (actual i) pc pl ps goal facts p rows ret K M d
          _ q offset (List.length G) Span Access))) as [Bad|(Allowed & Now)];[now left|].
      destruct (IH rows (Nat.succ_inj _ _ Count)
        (fun j => Points (S j)) All Now) as [Bad|(Rest & End)];[now left|].
      right. exact (conj (conj Allowed Rest) End). }
  rewrite length_map in Len.
  destruct (Loop Fs places Len
    (fun j p Q Nth At => Get j p _ Nth ltac:(now rewrite nth_error_map,At)) Sizes Start)
    as [Bad|(All & Finish)];[now left|].
  destruct (step_before_builder_by site anchor i origin first own ret K M c (testing env [] ret)
    (launch_builder pc pl ps goal facts ret) pc ps pl ds limits G Fs P goal P _
    Ow Fit Context Locals Span Limits Goal Size (Sites goal P Goal (or_introl eq_refl)) Finish
    (fun d => test_goal (actual i) pc pl ps goal facts P ret K M d q offset (List.length G) Span Goal))
    as [Bad|Next];[now left|right;now split].
Qed.

Lemma tests_before_builder : forall anchor i origin first own ret K M c pc ps pl facts goal ds limits G Fs P
    sp before rest v t q offset,
  owed i -> fit (environment i) ->
  NativeKernelInterface.context_at M (RLoc pc) ds -> NativeKernelLinearSystem.locals_span M ps G ->
  fetch M ps = Some (VSpan q offset (List.length G)) -> limits_at M (RLoc pl) limits ->
  fetch M facts = Some (VSpan sp (List.length before) (List.length Fs)) ->
  NativeKernelLinearSystemMain.fact_origin M sp v ->
  NativeKernelLinearSystemMain.fact_window True sp v t before (map enc_of_prop Fs) rest ->
  fetch M goal = Some (enc_of_prop P) ->
  NativeKernelTrees.prop_fits P -> every NativeKernelTrees.prop_fits Fs ->
  test_from anchor i origin first own K M c (enter_tests pc pl ps goal facts ret) ->
  emitted_before anchor i origin first own ret K M c ds limits G Fs P \/
  (every admitted Fs /\ admitted P /\ test_from anchor i origin first own K M c (launch_builder pc pl ps goal facts ret)).
Proof.
  intros * Ow Fit Context Locals Span Limits Read Origin Window Goal Size Sizes At.
  destruct (tests_before_builder_by (checked_proposition M) anchor i origin first own ret K M c pc ps pl
    facts goal ds limits G Fs P sp before rest v t q offset Ow Fit Context Locals Span Limits Read Origin Window
    Goal Size Sizes (fun p Q Fetch _ => ex_intro _ Q Fetch) At)
    as [Bad|Ok];[left;exact (tested_before_exit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Bad)|now right].
Qed.

Lemma admission_loop : forall i origin first own ret K M c pc ps pl facts goal ds limits G Fs P
    sp before rest v t q offset,
  owed i -> fit (environment i) ->
  NativeKernelInterface.context_at M (RLoc pc) ds -> NativeKernelLinearSystem.locals_span M ps G ->
  fetch M ps = Some (VSpan q offset (List.length G)) -> limits_at M (RLoc pl) limits ->
  fetch M facts = Some (VSpan sp (List.length before) (List.length Fs)) ->
  NativeKernelLinearSystemMain.fact_origin M sp v ->
  NativeKernelLinearSystemMain.fact_window True sp v t before (map enc_of_prop Fs) rest ->
  fetch M goal = Some (enc_of_prop P) ->
  NativeKernelTrees.prop_fits P -> every NativeKernelTrees.prop_fits Fs ->
  at_test i origin first own K M c (enter_tests pc pl ps goal facts ret) ->
  emitted_exit i origin first own ret K M c ds limits G Fs P \/
  (every admitted Fs /\ admitted P /\ at_test i origin first own K M c (launch_builder pc pl ps goal facts ret)).
Proof.
  intros * Ow Fit Context Locals Span Limits Read Origin Window Goal Size Sizes At.
  destruct (test_here _ _ _ _ _ _ _ _ At) as (anchor & Start).
  destruct (tests_before_builder anchor i origin first own ret K M c pc ps pl facts goal ds limits G Fs P
    sp before rest v t q offset Ow Fit Context Locals Span Limits Read Origin Window Goal Size Sizes Start)
    as [Bad|(All & Ok & Next)].
  - left. exact (tested_exit_for NativeKernelLinearSystemMain.emitted_system _ _ _ _ _ _ _ _ _ _ _ _ _ _ Bad).
  - right. exact (conj All (conj Ok (test_site _ _ _ _ _ _ _ _ _ Next))).
Qed.

Local Abbreviation reached i := (reaches drawing reply event count (stepping i)).
Lemma accepted_builder : forall i init old origin first own ret K M c pc ps pl facts goal ds limits G Fs P
    sp before rest v t,
  ready i -> owed i -> fit (environment i) -> reached i old (begun i init) origin ->
  NativeKernelInterface.context_at M (RLoc pc) ds -> NativeKernelLinearSystem.locals_span M ps G ->
  limits_at M (RLoc pl) limits ->
  fetch M facts = Some (VSpan sp (List.length before) (List.length Fs)) ->
  NativeKernelLinearSystemMain.fact_origin M sp v ->
  NativeKernelLinearSystemMain.fact_window True sp v t before (map enc_of_prop Fs) rest ->
  fetch M goal = Some (enc_of_prop P) ->
  NativeKernelTrees.prop_fits P -> fits_size (List.length Fs) -> every NativeKernelTrees.prop_fits Fs ->
  every admitted Fs -> admitted P ->
  at_test i origin first own K M c (launch_builder pc pl ps goal facts ret) ->
  emitted_exit i origin first own ret K M c ds limits G Fs P.
Proof.
  intros * Ready Ow Fit Past Context Locals Limits Read Origin Window Goal Size Limit Sizes All Ok
    (pre & sigma & h & n & Early & Copy & Begin & Here).
  pose proof Locals as (q & offset & ty & head & tail & Span & _).
  set (base := actual_plan i).
  set (cmd := launch_builder pc pl ps goal facts ret).
  set (site := (sigma,Running cmd K (State M n))).
  destruct (resume_copy i init old origin first base pre sigma own h (fun _ => cmd) K M n
    (Normal (RVal VUnit)) Ready Ow Fit Past Copy Begin Here ltac:(intros e Bad;discriminate Bad))
    as (_ & pi & _ & _ & _ & _ & _ & _ & _ & _ & Reached & _).
  destruct (builder_invoked i init pi sigma own h ret K M n pc pl ps goal facts q offset
    (List.length G) ds limits G sp before Fs rest v t P Ready Ow Fit Reached Here Context Limits
    (NativeKernelLinearSystem.locals_span_at _ _ _ Locals) Span Read Origin Window Goal Size Ok Limit Sizes All)
    as (policy & es & tau & held & d & result & Later & Good & Paid &
       (events & _ & Steps & _ & _ & Cost & Cause & _) & Run & Seen).
  exists (combine_turns site base policy),(pre ++ es),tau,held,d,result.
  split.
  - eapply copy_join;[exact Copy|]. exists events. exact (conj Steps (conj Cost Cause)).
  - split;[eapply join_same;[exact Begin|exact Run|destruct result;intros [Lost|Lost];discriminate Lost]|].
    split;[exact Seen|]. split;[|split;[lia|exact Good]].
    intros e Bad Fail. subst result.
    destruct (Paid e eq_refl Fail) as (op & j & ns & Present & Serve).
    exists op,j,ns. split;[|exact Serve].
    unfold requests. rewrite flat_map_app. apply in_or_app. now right.
Qed.

Theorem checked_builder : forall i init old origin first own ret K M c pc ps pl facts goal ds limits G Fs P
    sp before rest v t,
  ready i -> owed i -> fit (environment i) -> reached i old (begun i init) origin ->
  NativeKernelInterface.context_at M (RLoc pc) ds -> NativeKernelLinearSystem.locals_span M ps G ->
  limits_at M (RLoc pl) limits ->
  fetch M facts = Some (VSpan sp (List.length before) (List.length Fs)) ->
  NativeKernelLinearSystemMain.fact_origin M sp v ->
  NativeKernelLinearSystemMain.fact_window True sp v t before (map enc_of_prop Fs) rest ->
  fetch M goal = Some (enc_of_prop P) ->
  NativeKernelTrees.prop_fits P -> fits_size (List.length Fs) -> every NativeKernelTrees.prop_fits Fs ->
  at_test i origin first own K M c (enter_tests pc pl ps goal facts ret) ->
  emitted_exit i origin first own ret K M c ds limits G Fs P.
Proof.
  intros * Ready Ow Fit Past Context Locals Limits Read Origin Window Goal Size Limit Sizes At.
  pose proof Locals as (q & offset & ty & head & tail & Span & _).
  destruct (admission_loop i origin first own ret K M c pc ps pl facts goal ds limits G Fs P
    sp before rest v t q offset Ow Fit Context Locals Span Limits Read Origin Window Goal Size Sizes At)
    as [Bad|(All & Ok & ReadyAt)];[exact Bad|].
  exact (accepted_builder i init old origin first own ret K M c pc ps pl facts goal ds limits G Fs P
    sp before rest v t Ready Ow Fit Past Context Locals Limits Read Origin Window Goal Size Limit Sizes All Ok ReadyAt).
Qed.
