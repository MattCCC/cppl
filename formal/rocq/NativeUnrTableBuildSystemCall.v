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
From CppL Require Import NativeUnrTableBuildOperand NativeUnrTableBuildAdmission NativeUnrTableBuildFacts NativeUnrTableBuildSystem
  NativeUnrTablePathRepeat NativeUnrTableBuildBoundsReturn NativeUnrTableIndexGuard NativeUnrTableExecution
  NativeUnrTableRegistrationHost NativeUnrTablePathOutcome NativeUnrTableBuildEntry NativeUnrTableCompared.
From CppL Require Import NativeUnrTablePathGuard NativeUnrTableSubtractResult.
From CppL Require NativeUnrTablePathSingleton NativeKernelSubtractDiagnostic NativeUnrTableStack NativeKernelLinearSystem NativeKernelLinearSystemMain.
Local Abbreviation actual_plan i := (turn (actual i)).
Local Abbreviation charged := NativeUnrTableStack.charged.
Local Opaque NativeCxxInteger.convert.

Definition system_code := Eval vm_compute in match kernel_function 465 with
  | Some f => match fn_body f with Some (STry (SBlock b) _) => b | _ => SSkip end
  | _ => SSkip end.
Definition system_main pc goal pl n :=
  NativeUnrSource.exec_stmt kernel_names kernel_global kernel_layout kernel_tables
    NativeUnrRun.kernel_marks NativeUnrTableBuilder.builder_scope arithmetic_kind None
    (builder_env pc pl (at_cell (S n)) goal (at_cell n)) system_code (fun _ => done CNext).
Definition system_reply (ret : control -> command) :=
  forall v, ret (CReturn v) = Leave (Leave (Leave (Return v))).
Definition system_stack handler n k K := Handler handler::Automatic (S n)::Automatic n::Caller k::K.
Definition system_variant := Eval vm_compute in
  NativeUnrMarks.variant (NativeUnrMarks.mk_limit NativeUnrRun.kernel_marks) 465 18%N.
Definition system_call pc rows goal pl locals :=
  Invoke system_variant [RLoc pc; RVal rows; RLoc goal; RLoc pl; RVal locals].
Definition system_cells M n rows locals := (S n,Cell 0 locals)::(n,Cell 0 rows)::M.
Lemma start_system : forall E pc goal pl q f count sp offset len ds rev P limits k K M n,
  let rows := VSpan sp offset len in let locals := VSpan q f count in
  let c := system_call pc rows goal pl locals k in
  NativeCxxLogic.below n M ->
  fetch M pc = Some (enc_context ds rev) ->
  fetch M goal = Some (enc_of_prop P) ->
  fetch M pl = Some (enc_limits limits) ->
  exists h ret, system_reply ret /\ (forall e, NativeCxxLogic.only_allocation e -> h e = None) /\
    passage E [] (Running c K (State M n))
    (Running (system_main pc goal pl n ret) (system_stack h n k K)
      (State (system_cells M n rows locals) (S (S n)))).
Proof.
  intros * Low Context Goal Limits.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Goal Low) as GoalAt.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Limits Low) as LimitAt.
  eexists. eexists. split;[|split].
  3: { unfold c,system_call. apply pass_invoke;[vm_compute;reflexivity|].
  let dec := eval vm_compute in (kernel_function 465) in
  let code := match dec with Some ?f => f end in
  assert (Decl : kernel_function 465 = Some code) by (vm_compute;reflexivity);
  pose proof (NativeUnrRunWithin.entered_function 465 code 18%N
    [RLoc pc;RVal rows;RLoc goal;RLoc pl;RVal locals] Decl) as Entry.
  assert (Num : NativeUnrMarks.variant (NativeUnrMarks.mk_limit NativeUnrRun.kernel_marks) 465 18%N = system_variant)
    by (vm_compute;reflexivity).
  Local Opaque NativeUnrSource.declare_handed.
  rewrite Num in Entry. unfold rows,locals in Entry |- *. rewrite Entry. clear Entry Decl. expose_source.
  cbn [NativeUnrSource.bind_entry].
  repeat lazymatch goal with |- context [NativeUnrMarks.spanning NativeUnrRun.kernel_marks ?code ?n] =>
    let S := constr:(NativeUnrMarks.spanning NativeUnrRun.kernel_marks code n) in
    let V := eval vm_compute in S in let Sp := fresh "Sp" in
    assert (Sp : S = V) by (vm_compute;reflexivity);rewrite Sp;clear Sp
  end.
  Local Transparent NativeUnrSource.declare_handed. expose_source.
  eapply pass_peek;[exact Context|reflexivity|expose_source]. apply pass_begin. expose_source.
  eapply pass_peek;[cbn [born memory next];rewrite NativeCxxLogic.fetch_there by lia;exact Goal|reflexivity|expose_source].
  eapply pass_peek;[cbn [born memory next];rewrite NativeCxxLogic.fetch_there by lia;exact Limits|reflexivity|expose_source].
  apply pass_begin. expose_source. step_control. apply resting. }
  - intros v. reflexivity.
  - intros [] Alloc;reflexivity || discriminate Alloc.
Qed.


Definition depth_code := Eval vm_compute in match system_code with SSeq _ tail => tail | _ => SSkip end.
Definition depth_main pc goal pl n :=
  NativeUnrSource.exec_stmt kernel_names kernel_global kernel_layout kernel_tables
    NativeUnrRun.kernel_marks NativeUnrTableBuilder.builder_scope arithmetic_kind None
    (builder_env pc pl (at_cell (S n)) goal (at_cell n)) depth_code (fun _ => done CNext).
Definition guard_next pc goal pl n :=
  enter_tests pc pl (at_cell (S n)) goal (at_cell n).

(* Both operands can allocate while the rejection text is built. Keep
   the actual choices in the trace, including a refusal before fail. *)
Definition guard_read x :=
  live_client x /\
  forall q f K s v, x = Running (Load q f) K s ->
    fetch (memory s) q = Some v -> exists n, v = V_index n.

Definition indexed_payments E x es :=
  forall pre d ds rest, es = pre ++ Action Access :: RequestAt d 0 ds :: rest ->
    exists y, client_trace E x pre y /\ guard_read y.

Lemma paid_step : forall E x e y es,
  client_command x -> (forall pick, step E NativeUnrRun.kernel_enter NativeUnrRun.kernel_open pick x = Some (e,y)) ->
  guard_read x -> indexed_payments E y es -> indexed_payments E x (e :: es).
Proof.
  intros * Local Step Safe Paid [|a pre] d ds rest Eq.
  - exists x. split;[constructor|exact Safe].
  - injection Eq as <- Tail. destruct (Paid _ _ _ _ Tail) as (mid & Run & OK).
    exists mid. split;[econstructor;eassumption|exact OK].
Qed.

Definition no_immediate_payment es := forall d ds rest, es <> RequestAt d 0 ds :: rest.

Lemma paid_prefix : forall E x es y fs, client_trace E x es y -> requests es = [] ->
  no_immediate_payment fs -> indexed_payments E y fs -> indexed_payments E x (es ++ fs).
Proof.
  intros * First Free Inside Tail pre d ds rest Eq.
  assert (Cut : es ++ fs = (pre ++ [Action Access]) ++ RequestAt d 0 ds :: rest)
    by (rewrite <- app_assoc;exact Eq).
  destruct (charge_split _ _ _ _ _ Cut) as [[more Split]|(front & Split & Part)].
  - unfold requests in Free. rewrite Split,flat_map_app in Free.
    apply app_eq_nil in Free as [_ Bad]. discriminate.
  - destruct front as [|ev front] using rev_ind;[exact (False_rect _ (Inside _ _ _ Part))|].
    rewrite app_assoc in Split. apply app_inj_tail in Split as [-> <-].
    rewrite <- app_assoc in Part. destruct (Tail front d ds rest Part) as (mid & Run & Safe).
    exists mid. split;[|exact Safe]. clear - First Run. induction First;[exact Run|econstructor;eauto].
Qed.

Definition diagnosis_by (track : bool) (P : rv -> Prop) E M K ret cmd n :=
  exists es d result,
    client_trace E (Running cmd K (State M n)) es
      (ends (fun v => ret (CReturn v)) K (State M d) result) /\
    (if track then charged E result (requests es) /\ indexed_payments E (Running cmd K (State M n)) es
     else charged E result (requests es)) /\ n <= d /\
    match result with
    | Normal v => P v
    | Thrown e => NativeCxxLogic.only_allocation e
    end.

Definition diagnosis := diagnosis_by false.

Lemma guard_before {P : rv -> Prop} : forall E M K ret cmd n after d req,
  passage E req (Running cmd K (State M n)) (Running after K (State M d)) ->
  n <= d -> diagnosis P E M K ret after d -> diagnosis P E M K ret cmd n.
Proof.
  intros * Run Early (fs & f & result & Later & Charge & Last & Good).
  destruct (Run (turn E)) as (es & Steps & _).
  replace (NativeCxxOrderBridge.turning E (turn E)) with E in Steps by (destruct E; reflexivity).
  exists (es ++ fs),f,result. split.
  - clear Run. induction Steps; [exact Later|econstructor; eauto].
  - split;[|split;[lia|exact Good]]. intros e Bad Fail.
    destruct (Charge e Bad Fail) as (op & j & ns & Present & Serve).
    exists op,j,ns. split;[|exact Serve].
    unfold requests. rewrite flat_map_app. apply in_or_app. now right.
Qed.

Lemma diagnostic_step {track P} : forall E M K ret cmd n e next d,
  let x := Running cmd K (State M n) in
  client_command x -> (forall pick, step E NativeUnrRun.kernel_enter NativeUnrRun.kernel_open pick x = Some (e,Running next K (State M d))) ->
  guard_read x -> n <= d -> diagnosis_by track P E M K ret next d ->
  diagnosis_by track P E M K ret cmd n.
Proof.
  intros * Local Step Safe Early (es & f & r & Go & Cost & Last & Good).
  exists (e :: es),f,r. split;[econstructor;eassumption|]. split;[|split;[lia|exact Good]].
  destruct track.
  - destruct Cost as [Charge Bills]. split.
    + exact (paid_tail rv E r [e] es Charge).
    + exact (paid_step _ _ _ _ _ Local Step Safe Bills).
  - exact (paid_tail rv E r [e] es Cost).
Qed.

Lemma guard_order_by {track P} : forall E M K ret c n,
  (forall j, diagnosis_by track P E M K ret (c j) (S n)) ->
  diagnosis_by track P E M K ret (Choose c) n.
Proof.
  intros * Order. refine (diagnostic_step _ _ _ _ _ _ Tick _ _ _ _ _ _ (Order (turn E n))).
  - split;[reflexivity|intros;exact (conj I eq_refl)].
  - intros. reflexivity.
  - split;[exact I|intros * Eq;discriminate].
  - lia.
Qed.

Lemma guard_order {P : rv -> Prop} : forall E M K ret c n,
  (forall j, diagnosis P E M K ret (c j) (S n)) ->
  diagnosis P E M K ret (Choose c) n.
Proof. exact (@guard_order_by false P). Qed.

Lemma guard_acquire_by {track P} : forall E M K ret next n ns,
  diagnosis_by track P E M K ret next (S n) ->
  diagnosis_by track P E M K ret (Acquire ns next) n.
Proof.
  intros * Tail.
  destruct (serve E n 0 ns) as [ex|] eqn:Serve.
  - exists [RequestAt n 0 ns],(S n),(Thrown ex). split.
    + econstructor; [split;[reflexivity|intros;exact (conj I eq_refl)]|
        intros;cbn [step NativeUnrMachine.perform NativeCxxValue.next];rewrite Serve;reflexivity|constructor].
    + split;[|split;[lia|exact (serve_kind _ _ _ _ _ Serve)]].
      assert (Paid : charged E (Thrown ex : ending rv) (requests [RequestAt n 0 ns])).
      { intros e Bad _. injection Bad as ->. do 3 eexists. split;[left;reflexivity|exact Serve]. }
      destruct track;[split;[exact Paid|intros [|a [|b pre]] d ds rest Eq;discriminate]|exact Paid].
  - refine (diagnostic_step _ _ _ _ _ _ (RequestAt n 0 ns) _ _ _ _ _ _ Tail).
    + split;[reflexivity|intros;exact (conj I eq_refl)].
    + intros. cbn [step NativeUnrMachine.perform NativeCxxValue.next]. now rewrite Serve.
    + split;[exact I|intros * Eq;discriminate].
    + lia.
Qed.

Lemma guard_acquire {P : rv -> Prop} : forall E M K ret next n ns,
  diagnosis P E M K ret next (S n) ->
  diagnosis P E M K ret (Acquire ns next) n.
Proof. exact (@guard_acquire_by false P). Qed.

Lemma diagnostic_remember {P} : forall E M K ret k n,
  diagnosis_by true P E M K ret (k M) n ->
  diagnosis_by true P E M K ret (Remember k) n.
Proof.
  intros * Tail. refine (diagnostic_step _ _ _ _ _ _ (Action Access) _ _ _ _ _ (le_n _) Tail).
  - split;[reflexivity|intros;exact (conj I eq_refl)].
  - intros. reflexivity.
  - split;[exact I|intros * Eq;discriminate].
Qed.

Lemma diagnostic_unchanged {P} : forall E M K ret k n,
  diagnosis_by true P E M K ret k n ->
  diagnosis_by true P E M K ret (Unchanged M k) n.
Proof.
  intros * Tail. refine (diagnostic_step _ _ _ _ _ _ (Action Access) _ _ _ _ _ (le_n _) Tail).
  - split;[reflexivity|intros;exact (conj I eq_refl)].
  - intros. cbn [step NativeUnrMachine.perform memory].
    rewrite (proj2 (NativeCxxOperands.heap_same_iff _ _) eq_refl). reflexivity.
  - split;[exact I|intros * Eq;discriminate].
Qed.

Lemma diagnostic_index {P} : forall E M K ret p k value n,
  fetch M p = Some (V_index value) ->
  diagnosis_by true P E M K ret (k (V_index value)) n ->
  diagnosis_by true P E M K ret (Load p k) n.
Proof.
  intros * Field Tail. refine (diagnostic_step _ _ _ _ _ _ (Action Access) _ _ _ _ _ (le_n _) Tail).
  - split;[reflexivity|intros own Mark]. split;[exact I|].
    eapply reads_value;[exact Mark|exact Field|]. intros c xs Bad. discriminate.
  - intros. cbn [step NativeUnrMachine.perform memory]. now rewrite Field.
  - split;[exact I|]. intros * Eq Get. inversion Eq. subst.
    cbn [memory] in Get. rewrite Field in Get. injection Get as <-. now exists value.
Qed.

Lemma diagnostic_before_index {P} : forall E M K ret cmd n p k value d,
  passage E [] (Running cmd K (State M n)) (Running (Load p k) K (State M d)) ->
  n <= d -> fetch M p = Some (V_index value) ->
  diagnosis_by true P E M K ret (k (V_index value)) d ->
  diagnosis_by true P E M K ret cmd n.
Proof.
  intros * Run Early Field Tail.
  destruct (diagnostic_index _ _ _ _ _ _ _ _ Field Tail) as (fs & f & r & Go & [Cost Bills] & End & Good).
  destruct (Run (turn E)) as (es & Steps & Free).
  replace (NativeCxxOrderBridge.turning E (turn E)) with E in Steps by (destruct E; reflexivity).
  exists (es ++ fs),f,r. split.
  - clear - Steps Go. induction Steps; [exact Go|econstructor; eauto].
  - split;[|split;[lia|exact Good]]. split;[exact (paid_tail rv E r es fs Cost)|].
    refine (paid_prefix _ _ _ _ _ Steps Free _ Bills).
    intros t ds rest Eq. subst fs. inversion Go as [|? ? ? ? ? _ Step _];subst.
    specialize (Step 0). cbn [step NativeUnrMachine.perform memory] in Step.
    rewrite Field in Step. discriminate.
Qed.

Ltac guard_open :=
  lazymatch goal with |- ?R ?P ?E ?M ?K ?ret ?cmd ?n =>
    let hd := eval hnf in cmd in change (R P E M K ret hd n)
  end.
Ltac guard_pair :=
  guard_open;
  lazymatch goal with
  | |- diagnosis_by true _ _ _ _ _ _ _ => apply guard_order_by
  | _ => apply guard_order
  end;
  let digit := fresh "digit" in intro digit;cbv beta;
  lazymatch goal with |- ?R ?P _ _ _ _ (in_any_order ?j ?us ?fn ?k) _ =>
    let head := eval hnf in us in
    let args := lazymatch head with ?x :: ?tail =>
       let rest := eval hnf in tail in
       lazymatch rest with ?y :: ?endargs => constr:([x;y]) end end in
    change us with args;
    let Order := fresh "Order" in
    assert (Order : j mod 2 = 0 \/ j mod 2 = 1)
      by (pose proof (Nat.mod_upper_bound j 2 ltac:(discriminate)); lia);
    unfold in_any_order;
    cbn [map List.length NativeCxxOperands.indexed NativeCxxOperands.ordered];
    destruct Order as [-> | ->]; cbn [NativeCxxOperands.taken_out];
    guard_open
  end.
Ltac guard_step tac :=
  lazymatch goal with |- diagnosis ?P _ _ _ _ _ ?n =>
    refine (guard_before _ _ _ _ _ _ _ n [] _ (le_n _) _);[tac; apply resting|guard_open]
  end.
Ltac guard_remember :=
  lazymatch goal with
  | |- diagnosis_by true _ _ _ _ _ _ _ => apply diagnostic_remember;guard_open
  | _ => guard_step ltac:(apply pass_remember)
  end.
Ltac guard_unchanged :=
  lazymatch goal with
  | |- diagnosis_by true _ _ _ _ _ _ _ => apply diagnostic_unchanged;guard_open
  | _ => guard_step ltac:(apply pass_unchanged;[reflexivity|])
  end.
Ltac guard_acquisition :=
  lazymatch goal with
  | |- diagnosis_by true _ _ _ _ _ _ _ => apply guard_acquire_by
  | _ => apply guard_acquire
  end; guard_open.

Definition system_error_reply (v : rv) :=
  exists err, v = RVal (VExp (RClass C_ArithmeticSystem) (RClass C_CoreError) false err) /\ core_error err.
Definition guard_failure := diagnosis system_error_reply.
Definition indexed_failure := diagnosis_by true system_error_reply.

Lemma guard_report : forall E M K ret fail n msg,
  let err := NativeKernelSubtractDiagnostic.malformed msg in
  let v := RVal (VExp (RClass C_ArithmeticSystem) (RClass C_CoreError) false err) in
  fail (malformed_reply msg) = ret (CReturn v) ->
  indexed_failure E M K ret (Invoke 426 [RVal (VStr msg)] fail) n.
Proof.
  intros * Reply.
  destruct (report_reply E msg M n K fail (turn E)) as (es & Steps & Free).
  replace (NativeCxxOrderBridge.turning E (turn E)) with E in Steps by (destruct E; reflexivity).
  rewrite Reply in Steps. exists es,(S n),(Normal v).
  split;[exact Steps|]. split.
  - split;[intros e Bad;discriminate Bad|]. intros pre d ds rest Eq.
    unfold requests in Free. rewrite Eq,flat_map_app in Free.
    apply app_eq_nil in Free as [_ Bad]. discriminate.
  - split;[lia|]. exists err. split;[reflexivity|]. exists 6%Z,msg. split;[lia|reflexivity].
Qed.

Local Ltac guard_send :=
  lazymatch goal with |- diagnosis_by true system_error_reply _ _ _ _ (Invoke ?id _ _) _ =>
    change id with 426%positive; apply guard_report;reflexivity
  end.

Lemma size_branches : forall E pc goal pl M n d limits k K sp offset len,
  fetch M (at_cell n) = Some (VSpan sp offset len) ->
  fetch M pl = Some (enc_limits limits) ->
  fits_size len -> limits_fit limits ->
  (len <= max_arithmetic_facts limits ->
   passage E [] (Running (system_main pc goal pl n k) K (State M d))
     (Running (depth_main pc goal pl n k) K (State M (S d)))) /\
  (max_arithmetic_facts limits < len -> indexed_failure E M K k (system_main pc goal pl n k) d).
Proof.
  intros * Span Limits Size Fits.
  set (limit := NativeCxxValue.member pl F_max_arithmetic_facts).
  assert (Field : fetch M limit = Some (V_index (max_arithmetic_facts limits))).
  { eapply NativeCxxLogic.fetch_member;[exact Limits|reflexivity]. }
  cut (exists c, passage E [] (Running (system_main pc goal pl n k) K (State M d))
    (Running (Load limit c) K (State M (S d))) /\
    (len <= max_arithmetic_facts limits -> c (V_index (max_arithmetic_facts limits)) = depth_main pc goal pl n k) /\
    (max_arithmetic_facts limits < len -> indexed_failure E M K k (c (V_index (max_arithmetic_facts limits))) (S d))).
  { intros (c & Go & Yes & No). split.
    - intro Small. rewrite <- (Yes Small). refine (passage_join E [] _ _ [] _ Go _).
      eapply pass_load;[exact Field|reflexivity|reflexivity|apply resting].
    - intro Large. exact (diagnostic_before_index _ _ _ _ _ _ _ _ _ _ Go (Nat.le_succ_diag_r _) Field (No Large)). }
  eexists. split.
  {
    expose_source. apply pass_order. intro digit. cbv beta.
    bounds_arguments E digit [RVal (VInt (KU 64) (Z.of_nat len));RLoc limit].
    - constructor;[intro cb|constructor;[intro cb|constructor]].
      + expose_source.
        apply pass_remember. expose_source.
        assert (Mark : NativeUnrMarks.table_here NativeUnrRun.kernel_marks NativeUnrTableBuilder.builder_scope
            (EId "facts" []) = false) by (vm_compute;reflexivity).
        rewrite Mark. expose_source.
        eapply pass_load;[exact Span|reflexivity|reflexivity|expose_source].
        apply pass_unchanged;[reflexivity|apply resting].
      + expose_source. apply resting.
    - expose_source. apply resting. }
  lazymatch goal with |- (_ -> ?cmd = _) /\ _ =>
    let hd := eval hnf in cmd in change cmd with hd end.
  destruct Fits as (_ & _ & _ & _ & Fit & _).
  assert (L : fits_size (max_arithmetic_facts limits)) by (unfold fits_size;unfold fits_index in Fit;lia).
  change (Z.max 64 32) with 64%Z.
  rewrite (size_converted _ Size),(size_converted _ L).
  split.
  - intro Small. rewrite (proj2 (Z.ltb_ge _ _) (proj1 (Nat2Z.inj_le _ _) Small)). reflexivity.
  - intro Large. rewrite (proj2 (Z.ltb_lt _ _) (proj1 (Nat2Z.inj_lt _ _) Large)).
    unfold indexed_failure. guard_pair.
    all: guard_remember.
    2: guard_acquisition;guard_unchanged;guard_remember.
    all: guard_pair;guard_remember.
    Local Ltac load_limit Arg := eapply diagnostic_index;[exact Arg|guard_open].
    all: try load_limit Field.
    all: guard_acquisition;guard_unchanged;guard_remember.
    all: try load_limit Field.
    all: guard_acquisition;guard_unchanged.
    all: guard_acquisition;guard_unchanged.
    1,2: guard_remember;guard_acquisition;guard_unchanged.
    all: guard_acquisition.
    all: guard_send.
Qed.

Lemma depth_branches : forall E pc goal pl M n d limits k K,
  fetch M pl = Some (enc_limits limits) ->
  limits_fit limits ->
  ((Z.of_nat (max_term_depth limits) <> 4294967295)%Z ->
   passage E [] (Running (depth_main pc goal pl n k) K (State M d))
     (Running (guard_next pc goal pl n k) K (State M (S d)))) /\
  ((Z.of_nat (max_term_depth limits) = 4294967295)%Z ->
   indexed_failure E M K k (depth_main pc goal pl n k) d).
Proof.
  intros * Limits Fits.
  set (limit := NativeCxxValue.member pl F_max_term_depth).
  assert (Field : fetch M limit = Some (V_index (max_term_depth limits))).
  { eapply NativeCxxLogic.fetch_member;[exact Limits|reflexivity]. }
  cut (exists c, passage E [] (Running (depth_main pc goal pl n k) K (State M d))
    (Running (Load limit c) K (State M (S d))) /\
    ((Z.of_nat (max_term_depth limits) <> 4294967295)%Z -> c (V_index (max_term_depth limits)) = guard_next pc goal pl n k) /\
    ((Z.of_nat (max_term_depth limits) = 4294967295)%Z -> indexed_failure E M K k (c (V_index (max_term_depth limits))) (S d))).
  { intros (c & Go & Yes & No). split.
    - intro OK. rewrite <- (Yes OK). refine (passage_join E [] _ _ [] _ Go _).
      eapply pass_load;[exact Field|reflexivity|reflexivity|apply resting].
    - intro Max. exact (diagnostic_before_index _ _ _ _ _ _ _ _ _ _ Go (Nat.le_succ_diag_r _) Field (No Max)). }
  eexists. split.
  {
    expose_source. apply pass_order. intro digit. cbv beta.
    bounds_arguments E digit [RLoc limit;RVal (VInt (KU 32) 4294967295)].
    - constructor;[intro cb|constructor;[intro cb|constructor]].
      + expose_source. apply resting.
      + expose_source. apply pass_remember. expose_source. apply pass_unchanged;[reflexivity|apply resting].
    - expose_source. apply resting. }
  lazymatch goal with |- (_ -> ?cmd = _) /\ _ =>
    let hd := eval hnf in cmd in change cmd with hd end.
  destruct Fits as (_ & Fit & _).
  change (Z.max 32 32) with 32%Z.
  rewrite (NativeCxxInteger.convert_in_kind (KU 32) 4294967295 eq_refl).
  assert (Good : NativeCxxInteger.in_kind (KU 32) (Z.of_nat (max_term_depth limits)) = true).
  { unfold NativeCxxInteger.in_kind. unfold fits_index in Fit.
    apply andb_true_iff. split; [apply Z.leb_le|apply Z.ltb_lt]; lia. }
  rewrite (NativeCxxInteger.convert_in_kind _ _ Good).
  split.
  - intro OK. rewrite (proj2 (Z.eqb_neq _ _) OK). reflexivity.
  - intro Max. rewrite (proj2 (Z.eqb_eq _ _) Max). unfold indexed_failure. guard_open. guard_acquisition. guard_send.
Qed.

Lemma diagnostic_return_by : forall (track : bool) i sigma own h c K M n N F ret P cmd d,
  let start := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in
  client_at i first start ->
  passage (actual i) [] (snd start) (Running cmd F (State N d)) ->
  diagnosis_by track P (actual i) N F ret cmd d ->
  (track = true -> exists k, cmd = Choose k) ->
  exists full held f result,
    let target := (sigma,ends (fun v => ret (CReturn v)) F (State N f) result) in
    let final := response_point (actual i) sigma own held (fun v => ret (CReturn v)) F result 0 in
    (let move := walk NativeUnrBufferEndpoint.point event non_table_step first full final in
     if track then move /\ indexed_payments (actual i) (snd start) full else move) /\
    through_call i start (table_reply i (actual_plan i)) full target /\ client_at i final target /\
    charged (actual i) result (requests full) /\ d <= f /\
    match result with Normal v => P v | Thrown e => NativeCxxLogic.only_allocation e end.
Proof.
  intros * Client Run (fs & f & result & Later & Cost & Last & Good) Entry.
  assert (Charge : charged (actual i) result (requests fs)) by (destruct track;[exact (proj1 Cost)|exact Cost]).
  destruct (Run (actual_plan i)) as (es & Steps & Free).
  assert (Same : NativeCxxOrderBridge.turning (actual i) (actual_plan i) = actual i)
    by (generalize (actual i);intros [];reflexivity).
  rewrite Same in Steps.
  set (k := fun v => ret (CReturn v)).
  set (z := ends k F (State N f) result).
  assert (Trace : client_trace (actual i) (snd start) (es ++ fs) z).
  { clear - Steps Later. induction Steps; [exact Later|econstructor; eauto]. }
  assert (Alive : live_client z) by (unfold z;destruct result;exact I).
  destruct (NativeUnrTablePathSingleton.trace_client i sigma own h _ _ _ Trace Alive Client)
    as (held & Walk & Hidden & Visible).
  rewrite <- Same in Trace.
  exists (es ++ fs),held,f,result. split.
  - assert (Path : walk NativeUnrBufferEndpoint.point event non_table_step first (es ++ fs)
      (response_point (actual i) sigma own held (fun v => ret (CReturn v)) F result 0))
      by (unfold z in Walk;destruct result;exact Walk).
    destruct track;[split;[exact Path|]|exact Path].
    refine (paid_prefix _ _ _ _ _ Steps Free _ (proj2 Cost)).
    destruct (Entry eq_refl) as (branch & ->). intros a ds rest Eq. subst fs.
    inversion Later as [|? ? ? ? ? _ Step _];subst. specialize (Step 0). discriminate.
  - split.
    + apply keep_course;[exact (trace_course _ _ _ _ _ Trace sigma)|].
      destruct result;intros [Lost|Lost];discriminate Lost.
    + split;[unfold z in Visible;destruct result;exact Visible|].
      split;[apply paid_tail;exact Charge|exact (conj Last Good)].
Qed.

Lemma diagnostic_return : forall i sigma own h c K M n N F ret P cmd d,
  let start := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in
  client_at i first start ->
  passage (actual i) [] (snd start) (Running cmd F (State N d)) ->
  diagnosis P (actual i) N F ret cmd d ->
  exists full held f result,
    let target := (sigma,ends (fun v => ret (CReturn v)) F (State N f) result) in
    let final := response_point (actual i) sigma own held (fun v => ret (CReturn v)) F result 0 in
    walk NativeUnrBufferEndpoint.point event non_table_step first full final /\
    through_call i start (table_reply i (actual_plan i)) full target /\ client_at i final target /\
    charged (actual i) result (requests full) /\ d <= f /\
    match result with Normal v => P v | Thrown e => NativeCxxLogic.only_allocation e end.
Proof.
  intros * Client Run Body.
  exact (diagnostic_return_by false i sigma own h c K M n N F ret P cmd d Client Run Body
    ltac:(discriminate)).
Qed.

Lemma guard_client_exit_by : forall (track : bool) i sigma own h c K M n N F ret ds limits G Fs P cmd d,
  let start := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in
  client_at i first start ->
  passage (actual i) [] (snd start) (Running cmd F (State N d)) ->
  n < d -> diagnosis_by track system_error_reply (actual i) N F ret cmd d ->
  (track = true -> exists k, cmd = Choose k) ->
  before_builder_by (fun x es y =>
    let path := walk NativeUnrBufferEndpoint.point event non_table_step x es y in
    if track then path /\ indexed_payments (actual i) (snd start) es else path)
    NativeKernelLinearSystemMain.emitted_system first i start first own ret F N n ds limits G Fs P.
Proof.
  intros * Client Run Early Failed Entry.
  destruct (diagnostic_return_by track i sigma own h c K M n N F ret system_error_reply cmd d Client Run Failed Entry)
    as (full & held & f & result & Path & Text & At & Charge & Last & Good).
  exists (actual_plan i),full,sigma,held,f,result.
  split.
  { apply followed_copy. exists full. split;[apply physical_client;destruct track;[exact (proj1 Path)|exact Path]|reflexivity]. }
  split;[exact Text|]. split;[exact At|].
  split;[exact Charge|]. split;[lia|]. split;[destruct result;[right|];exact Good|now exists full].
Qed.

Lemma guard_client_exit : forall i sigma own h c K M n N F ret ds limits G Fs P cmd d,
  let start := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in
  client_at i first start ->
  passage (actual i) [] (snd start) (Running cmd F (State N d)) ->
  n < d -> guard_failure (actual i) N F ret cmd d ->
  emitted_before first i start first own ret F N n ds limits G Fs P.
Proof.
  intros * Client Run Early Failed.
  exact (guard_client_exit_by false i sigma own h c K M n N F ret ds limits G Fs P cmd d
    Client Run Early Failed ltac:(discriminate)).
Qed.

Lemma guard_exit : forall i sigma own h c K M n N F ret ds limits G Fs P cmd d,
  let start := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in
  client_at i first start ->
  passage (actual i) [] (snd start) (Running cmd F (State N d)) ->
  n < d -> guard_failure (actual i) N F ret cmd d ->
  emitted_exit i start first own ret F N n ds limits G Fs P.
Proof.
  intros * Client Run Early Failed.
  exact (tested_exit_for NativeKernelLinearSystemMain.emitted_system _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (guard_client_exit i sigma own h c K M n N F ret ds limits G Fs P cmd d Client Run Early Failed)).
Qed.

Lemma system_return : forall E h n k K ret M rows locals d result,
  system_reply ret -> (forall e, NativeCxxLogic.only_allocation e -> h e = None) ->
  (forall e, result = Thrown e -> NativeCxxLogic.only_allocation e) ->
  passage E [] (ends (fun v => ret (CReturn v)) (system_stack h n k K)
    (State (system_cells M n rows locals) d) result) (ends k K (State M d) result).
Proof.
  intros * Reply Handler Only. unfold system_stack,system_cells. destruct result as [v|e];cbn [ends].
  - rewrite Reply. step_control. do 2 apply pass_leave. step_control. apply resting.
  - refine (crossing E _ (Action Unwind) _ _ [] _ _ _).
    + exact I.
    + intros. cbn [step NativeUnrMachine.unwind]. rewrite (Handler e (Only e eq_refl)). reflexivity.
    + do 2 apply pass_drop.
      refine (crossing E _ (Action Unwind) _ _ [] _ _ _); [exact I|intros;reflexivity|apply resting].
Qed.

Local Abbreviation reached i := (reaches drawing reply event count (stepping i)).
(* The successful branch reaches the declaration in the caller's own
   buffer host. All earlier rejections and exceptions stay in the client. *)
Definition system_declaration_by (track : option test_site_type) i first owner caller frames base clock rows locals :=
  exists es tau own h K pc pl ps goal facts ret q f count fc fl M n,
    let cmd := launch_builder pc pl ps goal facts ret in
    let here := at_host i tau own h cmd K in
    (let path := walk NativeUnrBufferEndpoint.point event non_table_step first es here in
     match track with Some site => path /\ admission_charges site i M first es | None => path end) /\
    client_at i here (tau,Running cmd K (State M n)) /\
    fetch M pc = Some (VObj C_Context fc) /\ fetch M ps = Some (VSpan q f count) /\
    fetch M pl = Some (VObj C_CoreLimits fl) /\
    own = owner /\ M = system_cells base clock rows locals /\ clock < n /\ system_reply ret /\
    (exists handler, K = system_stack handler clock caller frames /\
      forall e, NativeCxxLogic.only_allocation e -> handler e = None) /\
    exists ds limits G Fs P sp before rest v t,
      NativeKernelInterface.context_at M (RLoc pc) ds /\ limits_at M (RLoc pl) limits /\
      locals_at M (RLoc ps) G /\
      fetch M facts = Some (VSpan sp (List.length before) (List.length Fs)) /\
      NativeKernelLinearSystemMain.fact_origin M sp v /\
      NativeKernelLinearSystemMain.fact_window True sp v t before (map enc_of_prop Fs) rest /\
      fetch M goal = Some (enc_of_prop P) /\
      NativeKernelTrees.prop_fits P /\ NativeKernelLinearSystem.admitted P /\
      fits_size (List.length Fs) /\ every NativeKernelTrees.prop_fits Fs /\
      every NativeKernelLinearSystem.admitted Fs.

Definition system_declaration := system_declaration_by None.

Definition diagnostic_path (track : bool) site i N source first es last :=
  let path := walk NativeUnrBufferEndpoint.point event non_table_step first es last in
  if track then path /\
    (indexed_payments (actual i) source es \/ failed_charges site i N first es)
  else path.

Lemma retain_diagnostic : forall (start finish : NativeUnrBufferEndpoint.point -> list event ->
    NativeUnrBufferEndpoint.point -> Prop) obj first i origin own ret K M n ds limits G Fs P,
  (forall es last, start first es last -> finish first es last) ->
  before_builder_by start obj first i origin first own ret K M n ds limits G Fs P ->
  before_builder_by finish obj first i origin first own ret K M n ds limits G Fs P.
Proof.
  intros * Preserve (plan & full & picks & held & d & answer & Copy & Run & At & Paid & Later & Good & es & Walk).
  exists plan,full,picks,held,d,answer.
  refine (conj Copy (conj Run (conj At (conj Paid (conj Later (conj Good _)))))).
  exists es. exact (Preserve _ _ Walk).
Qed.

Lemma checked_system_body_by : forall (track : bool) i init old sigma own h k K M n pc pl goal ds limits G Fs P
    q f sp before rest v t,
  let rows := VSpan sp (List.length before) (List.length Fs) in
  let locals := VSpan q f (List.length G) in
  let c := system_call pc rows goal pl locals k in
  let start := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in
  ready i -> owed i -> fit (environment i) -> reached i old (begun i init) start ->
  client_at i first start ->
  NativeKernelInterface.context_at M (RLoc pc) ds -> limits_at M (RLoc pl) limits ->
  NativeKernelLinearSystem.span_argument M (RVal locals) G ->
  NativeKernelLinearSystemMain.fact_origin M sp v ->
  NativeKernelLinearSystemMain.fact_window True sp v t before (map enc_of_prop Fs) rest ->
  fetch M goal = Some (enc_of_prop P) ->
  NativeKernelTrees.prop_fits P -> fits_size (List.length Fs) -> every NativeKernelTrees.prop_fits Fs ->
  exists handler ret policy es tau held d result,
    let F := system_stack handler n k K in
    let N := system_cells M n rows locals in
    system_reply ret /\ (forall e, NativeCxxLogic.only_allocation e -> handler e = None) /\
    let final := response_point (actual i) tau own held (fun v => ret (CReturn v)) F result 0 in
    let target := (tau,ends (fun v => ret (CReturn v)) F (State N d) result) in
    copy_walk (actual i) first es final /\ through_call i start (table_reply i policy) es target /\
    client_at i final target /\ charged (actual i) result (requests es) /\ n < d /\
    emitted_result ds limits G Fs P result /\
    ((exists fs, diagnostic_path track (trial_for pc pl locals goal sp) i N (snd start)
      first fs final) \/
      system_declaration_by (if track then Some (trial_for pc pl locals goal sp) else None)
        i first own k K M n rows locals).
Proof.
  intros * Ready Ow Fit Past Client (Contexts & rev & Context) (Fits & Limits)
    (q' & f' & ty & head & tail & Arg & Len & Back & Size & Types) Origin Window Goal Valid Bound Facts.
  pose proof (running_below _ _ _ _ _ _ _ _ Client) as Low.
  change (fetch M pc = Some (enc_context ds rev)) in Context.
  change (fetch M pl = Some (enc_limits limits)) in Limits.
  change (locals = VSpan q' f' (List.length G)) in Arg. unfold locals in Arg. injection Arg as <- <-.
  destruct (start_system (actual i) pc goal pl q f (List.length G) sp (List.length before) (List.length Fs)
    ds rev P limits k K M n Low Context Goal Limits) as (handler & ret & Reply & Catch & Entry).
  set (F := system_stack handler n k K).
  set (N := system_cells M n rows locals).
  assert (Kept : forall p x, fetch M p = Some x -> fetch N p = Some x).
  { intros p x Here. pose proof (NativeCxxLogic.fetch_root _ _ _ _ Here Low).
    unfold N,system_cells. rewrite !NativeCxxLogic.fetch_there by lia. exact Here. }
  assert (Rows : fetch N (at_cell n) = Some rows).
  { unfold N,system_cells. rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell];lia).
    exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
  assert (Loc : NativeKernelLinearSystem.locals_span N (at_cell (S n)) G).
  { exists q,f,ty,head,tail. split;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|].
    exact (conj Len (conj (Kept _ _ Back) (conj Size Types))). }
  assert (Orig : NativeKernelLinearSystemMain.fact_origin N sp v).
  { destruct Origin as [Read|Empty];[left;exact (Kept _ _ Read)|right;exact Empty]. }
  set (report := diagnostic_path track (trial_for pc pl locals goal sp) i N (snd start)).
  assert (ExitBody : before_builder_by report NativeKernelLinearSystemMain.emitted_system
    first i start first own ret F N n ds limits G Fs P \/
    (emitted_exit i start first own ret F N n ds limits G Fs P /\ system_declaration_by (if track then Some (trial_for pc pl locals goal sp) else None)
        i first own k K M n rows locals)).
  { destruct (size_branches (actual i) pc goal pl N n (S (S n)) limits ret F
      sp (List.length before) (List.length Fs) Rows (Kept _ _ Limits) Bound Fits) as [Yes No].
    destruct (le_lt_dec (List.length Fs) (max_arithmetic_facts limits)) as [Small|Large].
    2: { left. refine (retain_diagnostic _ report NativeKernelLinearSystemMain.emitted_system
        first i start own ret F N n ds limits G Fs P _
           (guard_client_exit_by true i sigma own h c K M n N F ret _ _ _ _ _ _ _ Client Entry ltac:(lia) (No Large) ltac:(intros; eexists;reflexivity))).
         intros path last [Walk Cost]. unfold report,diagnostic_path. destruct track;
           [exact (conj Walk (or_introl Cost))|exact Walk]. }
    pose proof (passage_join _ [] _ _ [] _ Entry (Yes Small)) as Sized.
    destruct (depth_branches (actual i) pc goal pl N n (S (S (S n))) limits ret F
      (Kept _ _ Limits) Fits) as [Succ Fail].
    destruct (Z.eq_dec (Z.of_nat (max_term_depth limits)) 4294967295) as [Max|Depth].
    { left. refine (retain_diagnostic _ report NativeKernelLinearSystemMain.emitted_system
        first i start own ret F N n ds limits G Fs P _
        (guard_client_exit_by true i sigma own h c K M n N F ret _ _ _ _ _ _ _ Client Sized ltac:(lia) (Fail Max) ltac:(intros;eexists;reflexivity))).
      intros path last [Walk Cost]. unfold report,diagnostic_path. destruct track;
        [exact (conj Walk (or_introl Cost))|exact Walk]. }
    set (cmd := guard_next pc goal pl n ret).
    set (d0 := S (S (S (S n)))).
    assert (Go : passage (actual i) [] (snd start) (Running cmd F (State N d0))).
    { exact (passage_join _ [] _ _ [] _ Sized (Succ Depth)). }
    destruct (client_progress i start [] (actual_plan i) sigma own h c K M n (fun _ => cmd)
      F (State N d0) (Normal (RVal VUnit)) []
      ltac:(apply keep_course;[constructor|intros [Lost|Lost];discriminate Lost]) Client Go)
      as (pre & out & live & Cost & Price & Move & Done & Seen).
    set (site := trial_for pc pl locals goal sp).
    assert (At : test_from_by site first i start first own F N n cmd).
    { exists pre,sigma,live,d0. split;[unfold d0;lia|].
      split;[|exact (conj Done (conj Seen (ex_intro _ _ (conj Move (no_test_charge _ _ _ _ _ Price)))))].
      apply followed_copy. exists out. exact (conj (physical_client _ _ _ Move) (eq_trans Price (eq_sym Cost))). }
    assert (Span : fetch N (at_cell (S n)) = Some locals) by exact (NativeCxxLogic.fetch_here _ _ _ [] _).
    pose proof (conj Contexts (ex_intro _ rev (Kept _ _ Context)) :
      NativeKernelInterface.context_at N (RLoc pc) ds) as AtContext.
    pose proof (conj Fits (Kept _ _ Limits) : limits_at N (RLoc pl) limits) as AtLimits.
    destruct (tests_before_builder_by site first i start first own ret F N n pc (at_cell (S n)) pl (at_cell n) goal
      ds limits G Fs P sp before rest v t q f Ow Fit AtContext Loc Span AtLimits Rows Orig Window
      (Kept _ _ Goal) Valid Facts (fun _ _ _ Which => conj eq_refl (conj eq_refl (conj eq_refl Which))) At) as [Bad|(All & Ok & Tests)].
    { left. refine (retain_diagnostic _ report NativeKernelLinearSystemMain.emitted_system
        first i start own ret F N n ds limits G Fs P _ Bad).
      intros path last [Walk Failed]. unfold report,diagnostic_path. destruct track;
        [exact (conj Walk (or_intror Failed))|exact Walk]. }
    right. split.
    - exact (accepted_builder i init old start first own ret F N n pc (at_cell (S n)) pl (at_cell n) goal
        ds limits G Fs P sp before rest v t Ready Ow Fit Past AtContext Loc AtLimits Rows Orig Window
        (Kept _ _ Goal) Valid Bound Facts All Ok (test_site_by _ _ _ _ _ _ _ _ _ _ Tests)).
    - destruct Tests as (evs & tau & held & d & Later & _ & _ & Here & route & Walk & Charges).
      exists route,tau,own,held,F,pc,pl,(at_cell (S n)),goal,(at_cell n),ret,q,f,(List.length G).
      eexists _,_,N,d. split;[destruct track;[exact (conj Walk Charges)|exact Walk]|]. split;[exact Here|].
      split;[exact (Kept _ _ Context)|]. split;[exact Span|]. split;[exact (Kept _ _ Limits)|].
      split;[reflexivity|]. split;[reflexivity|]. split;[exact Later|]. split;[exact Reply|].
      split;[exists handler;exact (conj eq_refl Catch)|].
      exists ds,limits,G,Fs,P,sp,before,rest,v,t.
      split;[exact AtContext|]. split;[exact AtLimits|].
      split;[exact (NativeKernelLinearSystem.locals_span_at _ _ _ Loc)|].
      split;[exact Rows|]. split;[exact Orig|]. split;[exact Window|].
      split;[exact (Kept _ _ Goal)|]. exact (conj Valid (conj Ok (conj Bound (conj Facts All)))). }
  destruct ExitBody as [(plan & es & tau & held & d & result & Copy & Run & Here & Paid & Later & Good & Path)
      |[(plan & es & tau & held & d & result & Copy & Run & Here & Paid & Later & Good) Decl]];
    exists handler,ret,plan,es,tau,held,d,result;
    refine (conj Reply (conj Catch _));
    refine (conj Copy (conj Run (conj Here (conj Paid (conj Later (conj Good _))))));auto.
Qed.

Definition checked_system_body := checked_system_body_by false.

Theorem checked_system_path : forall i init old sigma own h k K M n pc pl goal ds limits G Fs P
    q f sp before rest v t,
  let rows := VSpan sp (List.length before) (List.length Fs) in
  let locals := VSpan q f (List.length G) in
  let c := system_call pc rows goal pl locals k in
  let start := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in
  ready i -> owed i -> fit (environment i) -> reached i old (begun i init) start ->
  client_at i first start ->
  NativeKernelInterface.context_at M (RLoc pc) ds -> limits_at M (RLoc pl) limits ->
  NativeKernelLinearSystem.span_argument M (RVal locals) G ->
  NativeKernelLinearSystemMain.fact_origin M sp v ->
  NativeKernelLinearSystemMain.fact_window True sp v t before (map enc_of_prop Fs) rest ->
  fetch M goal = Some (enc_of_prop P) ->
  NativeKernelTrees.prop_fits P -> fits_size (List.length Fs) -> every NativeKernelTrees.prop_fits Fs ->
  exists policy full tau held d result,
    let target := (tau,ends k K (State M d) result) in
    let final := response_point (actual i) tau own held k K result 0 in
    n < d /\ emitted_result ds limits G Fs P result /\ charged (actual i) result (requests full) /\
    resumed_execution i init old start first policy full tau own held k K M d result /\
    through_call i start (table_reply i policy) full target /\ client_at i final target /\
    ((exists fs, walk NativeUnrBufferEndpoint.point event non_table_step first fs final) \/
     system_declaration i first own k K M n rows locals).
Proof.
  intros * Ready Ow Fit Past Client Context Limits Locals Origin Window Goal Valid Bound Facts.
  destruct (checked_system_body i init old sigma own h k K M n pc pl goal ds limits G Fs P
    q f sp before rest v t Ready Ow Fit Past Client Context Limits Locals Origin Window Goal Valid Bound Facts)
    as (handler & ret & policy & es & tau & held & d & result & Reply & Catch & Copy & Run & Here & Paid & Later & Good & Branch).
  set (F := system_stack handler n k K).
  set (N := system_cells M n rows locals).
  pose proof (system_return (actual i) handler n k K ret M rows locals d result Reply Catch
    ltac:(intros e Thrown;subst result;exact Good)) as Exit.
  destruct (response_progress i start es policy tau own held (fun v => ret (CReturn v)) F N d result
    k K (State M d) result [] Run Here Exit) as (post & events & last & Free & Fee & Walk & Ended & AtEnd).
  assert (All : copy_walk (actual i) first (es ++ post) (response_point (actual i) tau own last k K result 0)).
  { eapply copy_join;[exact Copy|]. apply followed_copy. exists events.
    exact (conj (physical_client _ _ _ Walk) (eq_trans Fee (eq_sym Free))). }
  assert (Charge : charged (actual i) result (requests (es ++ post))).
  { intros e Bad Fail. destruct (Paid e Bad Fail) as (op & j & ns & Present & Serve).
    exists op,j,ns. split;[|exact Serve].
    unfold requests. rewrite flat_map_app. apply in_or_app. now left. }
  exists policy,(es ++ post),tau,last,d,result.
  split;[exact Later|]. split;[exact Good|]. split;[exact Charge|].
  split;[eapply resume_copy;eassumption|]. split;[exact Ended|]. split;[exact AtEnd|].
  destruct Branch as [(fs & Prior)|Decl];[left|now right].
  exists (fs ++ events). exact (NativeUnrTableArguments.walks_together _ _ _ Prior _ _ Walk).
Qed.

Theorem checked_system_invoked : forall i init old sigma own h k K M n pc pl goal ds limits G Fs P
    q f sp before rest v t,
  let rows := VSpan sp (List.length before) (List.length Fs) in
  let locals := VSpan q f (List.length G) in
  let c := system_call pc rows goal pl locals k in
  let start := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in
  ready i -> owed i -> fit (environment i) -> reached i old (begun i init) start ->
  client_at i first start ->
  NativeKernelInterface.context_at M (RLoc pc) ds -> limits_at M (RLoc pl) limits ->
  NativeKernelLinearSystem.span_argument M (RVal locals) G ->
  NativeKernelLinearSystemMain.fact_origin M sp v ->
  NativeKernelLinearSystemMain.fact_window True sp v t before (map enc_of_prop Fs) rest ->
  fetch M goal = Some (enc_of_prop P) ->
  NativeKernelTrees.prop_fits P -> fits_size (List.length Fs) -> every NativeKernelTrees.prop_fits Fs ->
  exists policy full tau held d result,
    let target := (tau,ends k K (State M d) result) in
    let final := response_point (actual i) tau own held k K result 0 in
    n < d /\ system_result ds limits G Fs P result /\ charged (actual i) result (requests full) /\
    resumed_execution i init old start first policy full tau own held k K M d result /\
    through_call i start (table_reply i policy) full target /\ client_at i final target.
Proof.
  intros * Ready Ow Fit Past Client Context Limits Span Origin Window Goal Valid Bound Facts.
  destruct (checked_system_path i init old sigma own h k K M n pc pl goal ds limits G Fs P
    q f sp before rest v t Ready Ow Fit Past Client Context Limits Span Origin Window Goal Valid Bound Facts)
    as (policy & full & tau & held & d & result & Later & Good & Paid & End & Run & Here & _).
  exists policy,full,tau,held,d,result. exact (conj Later (conj (output_result _ _ _ _ _ _ Good) (conj Paid (conj End (conj Run Here))))).
Qed.
