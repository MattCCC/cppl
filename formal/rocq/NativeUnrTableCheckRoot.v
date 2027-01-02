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
From CppL Require NativeUnrTableSumRequest Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues NativeKernelLinearMembers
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

Definition refutes_call ps q pl := Invoke 318 [RLoc ps;RLoc q;RLoc pl].
Definition checker_store M a ps pl act : NativeCxxLogic.heap :=
  (a,Cell 0 (checker_object ps pl act 0)) :: M.
Definition root_source ps q pl k K M n := Running (refutes_call ps q pl k) K (State M n).
Definition root_copy act := copy_needs (VVec (RClass C_LinearConstraint) (map enc_constraint act)).

Definition empty_message := "empty recursive certificate value".
Definition empty_failure := RVal (VExp RUnit RStr false (VStr empty_message)).
Definition root_handler (err : exception_kind) : option command :=
  match err with
  | InvalidBoxFailure => Some (Acquire [Text (String.length empty_message)] (Return empty_failure))
  | _ => None
  end.

Lemma refutes_entry : forall E M n ps q pl k K sys v cert L,
  let start := root_source ps q pl k K M n in
  let act := constraints sys in
  let charge := (S n,0,root_copy act) in
  let requests := match act with [] => [] | _ => [charge] end in
  let addr := match act with [] => S n | _ => S (S n) end in
  let refusal := match act with [] => None | _ => serve E (S n) 0 (root_copy act) end in
  NativeCxxLogic.below n M -> fetch M ps = Some v -> system_object sys v ->
  fetch M q = Some (enc_certificate cert) -> fetch M pl = Some (enc_limits L) ->
  match refusal with
  | Some err => passage E requests start (Unwound err K (State M addr))
  | None =>
    exists ret handler,
      let cmd := depth_call addr q (KI 32) 0 ret in
      let F := Automatic addr :: Handler handler :: Caller k :: K in
      passage E requests start (Running cmd F (State (checker_store M addr ps pl act) (S addr))) /\
      (forall e, handler e = root_handler e) /\
      (forall ok z, ret (RVal (VExp RUnit RStr ok z)) = Leave (Leave (Return (RVal (VExp RUnit RStr ok z)))))
  end.
Proof.
  intros * Low System Shape Cert Limits.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ System Low) as Sys.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Limits Low) as Lp.
  destruct Shape as (vs & Len & ->).
  pose proof (NativeCxxLogic.fetch_member _ _ F_constraints _
    (VVec (RClass C_LinearConstraint) (map enc_constraint (constraints sys))) System eq_refl) as Active.
  unfold refusal,requests,addr,charge,act.
  destruct (constraints sys) as [|c rows] eqn:Rows.
  2: destruct (serve E (S n) 0 (root_copy (c :: rows))) as [err|] eqn:Served.
  1,3: do 2 eexists; split.
  2,4: shelve.
  all: unfold start,root_source,refutes_call; nested_call; expose_source.
  all: eapply pass_peek;[exact System|reflexivity|expose_source].
  all: eapply pass_peek;[exact Cert|reflexivity|expose_source].
  all: eapply pass_peek;[exact Limits|reflexivity|expose_source].
  all: step_control;expose_source.
  all: call_number 314%positive;expose_source.
  all: apply pass_begin;expose_source.
  all: eapply pass_peek;[cbn [born memory];rewrite NativeCxxLogic.fetch_there by (exact (Nat.lt_neq _ _ Sys));exact System|reflexivity|expose_source].
  all: eapply pass_peek;[cbn [born memory];rewrite NativeCxxLogic.fetch_there by (exact (Nat.lt_neq _ _ Lp));exact Limits|reflexivity|expose_source].
  all: do 2 (
  eapply pass_write;
    [unfold fetch;cbn [born memory next root NativeCxxValue.member at_cell];
      rewrite NativeCxxHeapLogic.lookup_cons_eq;reflexivity
    |reflexivity
    |unfold assign;cbn [born memory next root NativeCxxValue.member at_cell];
      rewrite NativeCxxHeapLogic.lookup_cons_eq;reflexivity|];
  rewrite NativeUnrTableTree.update_cons_eq; expose_source).

  all: eapply pass_inside_load;[cbn [memory];rewrite NativeCxxLogic.fetch_there by (exact (Nat.lt_neq _ _ Sys));exact Active
    |reflexivity|cbn [NativeCxxValue.member NativeCxxValue.path];destruct (NativeCxxValue.path ps);discriminate|expose_source].
  2,3: rewrite NativeKernelRefutes.constraints_copy; expose_source.
  2,3: apply pass_acquire; cbn [born next]; rewrite Served.
  3: { apply pass_drop. refine (crossing _ _ (Action Unwind) _ _ _ _ _ _);[exact I|intros;reflexivity|]. pose proof (serve_kind _ _ _ _ _ Served) as Kind.
       destruct err;try discriminate;
       do 2 (refine (crossing _ _ (Action Unwind) _ _ _ _ _ _);[exact I|intros;reflexivity|]);apply resting. }
  all: expose_source.
  all: do 2 (
  eapply pass_write;
    [unfold fetch;cbn [tick born memory next root NativeCxxValue.member at_cell];
      rewrite NativeCxxHeapLogic.lookup_cons_eq;reflexivity
    |reflexivity
    |unfold assign;cbn [tick born memory next root NativeCxxValue.member at_cell];
      rewrite NativeCxxHeapLogic.lookup_cons_eq;reflexivity|];
  rewrite NativeUnrTableTree.update_cons_eq; expose_source).
  all: eapply pass_peek;[unfold fetch;cbn [tick born memory next root at_cell];rewrite NativeCxxHeapLogic.lookup_cons_eq;reflexivity
    |reflexivity|expose_source].
  all: apply pass_leave;expose_source.
  all: step_control;expose_source.
  all: apply pass_begin;expose_source.
  all: eapply pass_peek;[unfold fetch;cbn [tick born memory next root at_cell];rewrite NativeCxxHeapLogic.lookup_cons_eq;reflexivity
    |reflexivity|expose_source].
  all: apply resting.
  Unshelve. all: split;[intros [];reflexivity|intros [] z;reflexivity].
Qed.

Definition refutes_answer_with_result (concrete : bool) sys cert (answer : ending rv) :=
  forall v, answer = Normal v -> NativeUnrTableSumRequest.checker_response concrete sys (constraints sys) cert v.
Definition refutes_answer := refutes_answer_with_result false.

Lemma refutes_leave_with_result (concrete : bool) : forall E M n a cell ret handler k K sys cert answer,
  let F := Automatic a :: Handler handler :: Caller k :: K in
  let src := ends ret F (State ((a,cell)::M) n) answer in
  (forall e, handler e = root_handler e) ->
  (forall ok z, ret (RVal (VExp RUnit RStr ok z)) = Leave (Leave (Return (RVal (VExp RUnit RStr ok z))))) ->
  refutes_answer_with_result concrete sys cert answer ->
  exists events f r, n <= f /\ passage E events src (ends k K (State M f) r) /\ refutes_answer_with_result concrete sys cert r.
Proof.
  intros * Catch Back Answer.
  destruct answer as [v|err].
  - exists [],n,(Normal v). split;[lia|]. split;[|exact Answer].
    unfold src,F. cbn [ends].
    assert (Reply : ret v = Leave (Leave (Return v))).
    { destruct (Answer _ eq_refl) as [(w & -> & _)|(text & ->)]; apply Back. }
    rewrite Reply. apply pass_leave. step_control. step_control. apply resting.
  - destruct err; try solve [
      exists [],n; eexists; split;[lia|];split;[|exact Answer];
      unfold src,F;cbn [ends];apply pass_drop;
      refine (crossing _ _ (Action Unwind) _ _ _ _ _ _);[exact I|intros;cbn [step NativeUnrMachine.unwind];rewrite Catch;reflexivity|];
      refine (crossing _ _ (Action Unwind) _ _ _ _ _ _);[exact I|intros;reflexivity|apply resting]].
    set (ds := [Text (String.length empty_message)]).
    exists [(n,0,ds)],(S n).
    destruct (serve E n 0 ds) as [e|] eqn:Cost.
    + exists (Thrown e). split;[lia|]. split;[|intros v H;discriminate].
      unfold src,F. cbn [ends]. apply pass_drop.
      refine (crossing _ _ (Action Control) _ _ _ _ _ _);[exact I|intros;cbn [step NativeUnrMachine.unwind];rewrite Catch;reflexivity|].
      apply pass_acquire. cbn [next]. rewrite Cost.
      refine (crossing _ _ (Action Unwind) _ _ _ _ _ _);[exact I|intros;reflexivity|apply resting].
    + exists (Normal empty_failure). split;[lia|]. split.
      * unfold src,F. cbn [ends]. apply pass_drop.
        refine (crossing _ _ (Action Control) _ _ _ _ _ _);[exact I|intros;cbn [step NativeUnrMachine.unwind];rewrite Catch;reflexivity|].
        apply pass_acquire. cbn [next]. rewrite Cost. step_control. apply resting.
      * intros v H. injection H as <-. right;exists empty_message;reflexivity.
Qed.

Lemma refutes_leave : forall E M n a cell ret handler k K sys cert answer,
  let F := Automatic a :: Handler handler :: Caller k :: K in
  let src := ends ret F (State ((a,cell)::M) n) answer in
  (forall e, handler e = root_handler e) ->
  (forall ok z, ret (RVal (VExp RUnit RStr ok z)) = Leave (Leave (Return (RVal (VExp RUnit RStr ok z))))) ->
  refutes_answer sys cert answer ->
  exists events f r, n <= f /\ passage E events src (ends k K (State M f) r) /\ refutes_answer sys cert r.
Proof. exact (refutes_leave_with_result false). Qed.

From CppL Require Import NativeUnrTableRouting NativeUnrTablePicks NativeUnrTableOrigin NativeUnrTableAlive
  NativeUnrTableReceivers NativeUnrTableOwnership
  NativeUnrTableRevisit NativeUnrTableBuilderFrame NativeUnrTableRowAccess NativeUnrTableSumRequest
  NativeUnrTableSumCalls NativeUnrTableBufferFrame NativeUnrTableSecured NativeUnrTableStorage.
From CppL Require NativeUnrTablePathSingleton.
From CppL Require Import NativeUnrTableCheckDescend.
Local Abbreviation runs := (walk point event stepP).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Local Abbreviation on_client y p := (exists site, snd (A.active (fst (snd y))) = AtClient site p).

Theorem refutes_at_request : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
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
  (exists fs mid suffix out e,
    let final := response_point (actual i) tau own out k K (Thrown e) 0 in
    post = fs ++ suffix /\ runs x fs mid /\ runs mid suffix z /\ on_client mid final /\
    client_at i final (tau,Unwound e K (State M a)) /\
    act <> [] /\ serve (actual i) (S n) 0 (root_copy act) = Some e) \/
  (exists fs mid suffix live ret handler,
    let check := depth_call a q (KI 32) 0 ret in
    let F := Automatic a :: Handler handler :: Caller k :: K in
    let p := at_host i tau own live check F in
    post = fs ++ suffix /\ runs x fs mid /\ runs mid suffix z /\ on_client mid p /\
    src own live = State (checker_store M a ps pl act) (S a) /\
    NativeCxxLogic.below a M /\
    (forall e, handler e = root_handler e) /\
    (forall ok z, ret (RVal (VExp RUnit RStr ok z)) = Leave (Leave (Return (RVal (VExp RUnit RStr ok z)))))).
Proof.
  intros * Ready Ow Fit Earlier. intros * Split Start At Tail End Table System Shape Cert Limits.
  assert (Bound : List.length pre <= List.length es) by (rewrite Split,length_app;lia).
  destruct (checking_client i init pre x Ready Ow Fit (prior_dispatch _ _ _ _ Earlier Bound)
    tau own h 318 [RLoc ps;RLoc q;RLoc pl] k K Start At) as [_ Here].
  assert (Call : calling (snd z) = Some dest).
  { rewrite End. change ((if at_table dest then Some dest else None) = Some dest). now rewrite Table. }
  pose proof (running_below i tau own h c K M n Here) as Low.
  pose proof (refutes_entry (actual i) M n ps q pl k K sys v cert L Low System Shape Cert Limits) as Entry.
  fold act a in Entry.
  destruct (match act with [] => None | _ => serve (actual i) (S n) 0 (root_copy act) end) as [e|] eqn:Denied.
  - left. destruct (Entry (turn (actual i))) as (fs & Work & _).
    replace (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) with (actual i) in Work
      by (generalize (actual i);intros [];reflexivity).
    destruct (NativeUnrTablePathSingleton.trace_client i tau own h _ _ _ Work I Here)
      as (out & Walk & Hidden & Done).
    destruct (to_next_call _ _ _ Walk _ _ _ _ Tail At Call)
      as (mid & suffix & Cut & Head & Rest & There).
    exists fs,mid,suffix,out,e. split;[exact Cut|]. split;[exact Head|]. split;[exact Rest|].
    split;[exact There|]. split;[exact Done|]. destruct act;[discriminate|split;[discriminate|exact Denied]].
  - right. destruct Entry as (ret & handler & Begin & Catch & Back).
    destruct (Begin (turn (actual i))) as (fs & Work & _).
    replace (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) with (actual i) in Work
      by (generalize (actual i);intros [];reflexivity).
    destruct (NativeUnrTablePathSingleton.trace_client i tau own h _ _ _ Work I Here)
      as (live & Walk & Hidden & Done).
    destruct (to_next_call _ _ _ Walk _ _ _ _ Tail At Call)
      as (mid & suffix & Cut & Head & Rest & There).
    exists fs,mid,suffix,live,ret,handler. split;[exact Cut|]. split;[exact Head|]. split;[exact Rest|].
    split;[exact There|]. split;[exact (running_view _ _ _ _ _ _ _ Done)|].
    split;[apply (NativeCxxLogic.below_later _ a _ Low);unfold a;destruct act;lia|exact (conj Catch Back)].
Qed.

Theorem refutes_from_checks_with_result (concrete : bool) : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall cert, check_invocations_with_result concrete i init es z cert ->
  forall pre post x tau own h ps q pl k K sys v L r b s u rho cmd J held mem,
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
  (exists fs mid suffix out f answer,
     let final := response_point (actual i) tau own out k K answer 0 in
     post = fs ++ suffix /\ runs x fs mid /\ runs mid suffix z /\ on_client mid final /\
     client_at i final (tau,ends k K (State M f) answer) /\ n < f /\
     refutes_answer_with_result concrete sys cert answer /\
     ((exists e, answer = Thrown e /\ act <> [] /\ serve (actual i) (S n) 0 (root_copy act) = Some e) \/
       (a < f /\ NativeCxxLogic.below a M /\ exists flag st, snd mid = (A.outside flag st final,0)))) \/
  NativeUnrTableSumCalls.checker_request concrete i init (List.length es) (fst r) cmd (src held mem).
Proof.
  intros * Ready Ow Fit Earlier cert Checked.
  intros pre post x tau own h ps q pl k K sys v L r b s u rho cmd J held mem c first n M dest act a
    Split Start At Tail End Table System Shape Cert Limits Fits Size Good.
  assert (Lt : n < a) by (unfold a;destruct act;lia).
  destruct (refutes_at_request _ _ _ _ Ready Ow Fit Earlier pre post x tau own h ps q pl k K sys v
    cert L r b s u rho cmd J held mem Split Start At Tail End Table System Shape Cert Limits)
    as [(fs & mid & rest & out & e & Cut & Head & Rest & There & Done & Denied)|
        (fs & mid & rest & live & ret & handler & Cut & Head & Rest & There & Vis & Low & Catch & Back)].
  { left. exists fs,mid,rest,out,a,(Thrown e).
    split;[exact Cut|]. split;[exact Head|]. split;[exact Rest|]. split;[exact There|].
    split;[exact Done|]. split;[exact Lt|]. split;[intros w Eq;discriminate|left;exists e;exact (conj eq_refl Denied)]. }
  set (F := Automatic a :: Handler handler :: Caller k :: K).
  set (N := checker_store M a ps pl act).
  change (src own live = State N (S a)) in Vis.
  assert (Store : memory (src own live) = N) by now rewrite Vis.
  assert (Clock : next (src own live) = S a) by now rewrite Vis.
  assert (Ext : NativeCxxLogic.extends M (memory (src own live))).
  { rewrite Store. exact (NativeCxxLogic.extends_cons _ _ _ _ _ (NativeCxxLogic.extends_refl M) Low (le_n _)). }
  assert (Obj : lookup a (memory (src own live)) = Some (Cell 0 (checker_object ps pl act 0))).
  { rewrite Store. apply NativeCxxHeapLogic.lookup_cons_eq. }
  pose proof Fits as (_ & Len & Valid & _).
  destruct (Checked (pre ++ fs) rest mid tau own live ret F
    M a q 0 ps pl act 0 L (KI 32) 0 sys v r b s u rho cmd J held mem
    ltac:(now rewrite Split,Cut,app_assoc) (routed_join _ _ _ _ _ Start Head)
    There Rest End Table Ext Low Obj System Shape Fits Limits Good Cert Size Valid Len (Nat.le_0_l _) ltac:(lia))
    as [(events & w & tail & out & f & answer & cl & Cut' & Run & Later &
        (flag & st & Last) & Done & Grew & Right)|Read].
  2: { now right. }
  left. rewrite Clock in Grew. rewrite Store in Done.
  unfold N,checker_store in Done. rewrite NativeUnrTableTree.update_cons_eq in Done.
  destruct (refutes_leave_with_result concrete (actual i) M f a cl ret handler k K sys cert answer Catch Back (fun v Eq => proj2 (Right v Eq)))
    as (rs & d & reply & After & Exit & Result).
  assert (Call : calling (snd z) = Some dest).
  { rewrite End. change ((if at_table dest then Some dest else None) = Some dest). now rewrite Table. }
  destruct (before_request i tau own out ret F ((a,cl)::M) f answer w flag st tail z dest
    rs k K M d reply Last Later Call Done Exit)
    as (back & final & suffix & last & Cut'' & Leave & Suffix & (flag' & name & Final) & Seen).
  exists ((fs ++ events) ++ back),final,suffix,last,d,reply.
  split;[now rewrite Cut,Cut',Cut'',!app_assoc|].
  split;[exact (routed_join _ _ _ _ _ (routed_join _ _ _ _ _ Head Run) Leave)|].
  split;[exact Suffix|]. split;[rewrite Final;now exists name|].
  split;[exact Seen|]. split;[lia|]. split;[exact Result|].
  right. split;[lia|]. split;[exact Low|]. now exists flag',name.
Qed.

Theorem refutes_from_checks : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall cert, check_invocations i init es z cert ->
  forall pre post x tau own h ps q pl k K sys v L r b s u rho cmd J held mem,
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
  (exists fs mid suffix out f answer,
     let final := response_point (actual i) tau own out k K answer 0 in
     post = fs ++ suffix /\ runs x fs mid /\ runs mid suffix z /\ on_client mid final /\
     client_at i final (tau,ends k K (State M f) answer) /\ n < f /\
     refutes_answer sys cert answer /\
     ((exists e, answer = Thrown e /\ act <> [] /\ serve (actual i) (S n) 0 (root_copy act) = Some e) \/
       (a < f /\ NativeCxxLogic.below a M /\ exists flag st, snd mid = (A.outside flag st final,0)))) \/
  row_origin i init (List.length es) (fst r) cmd (src held mem).
Proof. exact (refutes_from_checks_with_result false). Qed.

From CppL Require Import NativeUnrTableCheckOpposite.

Theorem refutes_until_return_with_result (concrete : bool) : forall i init es z,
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
  (exists fs mid suffix out f answer,
     let final := response_point (actual i) tau own out k K answer 0 in
     post = fs ++ suffix /\ runs x fs mid /\ runs mid suffix z /\ on_client mid final /\
     client_at i final (tau,ends k K (State M f) answer) /\ n < f /\
     refutes_answer_with_result concrete sys cert answer /\
     ((exists e, answer = Thrown e /\ act <> [] /\ serve (actual i) (S n) 0 (root_copy act) = Some e) \/
       (a < f /\ NativeCxxLogic.below a M /\ exists flag st, snd mid = (A.outside flag st final,0)))) \/
  NativeUnrTableSumCalls.checker_request concrete i init (List.length es) (fst r) cmd (src held mem).
Proof.
  intros * Ready Ow Fit Earlier Prior.
  intros pre post x tau own h ps q pl k K sys v cert L r b s u rho cmd J held mem.
  exact (refutes_from_checks_with_result concrete _ _ _ _ Ready Ow Fit Earlier _
    (checking_cases_with_result concrete i init es z Ready Ow Fit Earlier Prior cert)
    pre post x tau own h ps q pl k K sys v L r b s u rho cmd J held mem).
Qed.

Theorem refutes_until_return : forall i init es z,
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
  (exists fs mid suffix out f answer,
     let final := response_point (actual i) tau own out k K answer 0 in
     post = fs ++ suffix /\ runs x fs mid /\ runs mid suffix z /\ on_client mid final /\
     client_at i final (tau,ends k K (State M f) answer) /\ n < f /\
     refutes_answer sys cert answer /\
     ((exists e, answer = Thrown e /\ act <> [] /\ serve (actual i) (S n) 0 (root_copy act) = Some e) \/
       (a < f /\ NativeCxxLogic.below a M /\ exists flag st, snd mid = (A.outside flag st final,0)))) \/
  row_origin i init (List.length es) (fst r) cmd (src held mem).
Proof. exact (refutes_until_return_with_result false). Qed.

(* This is the live Checker constructed by refutes. The empty vector
   bypasses acquisition altogether. A declined copy returns at the
   prefix handled by refutes_at_request. *)
Definition live_checker i init es z R cmd current :=
  exists pre post x tau own h ps q pl k K sys v cert L r b s u rho J held mem,
  let c := refutes_call ps q pl k in let first := at_host i tau own h c K in
  let n := next (src own h) in let M := memory (src own h) in
  let dest := at_host i rho held mem cmd J in
  let act := constraints sys in
  let a := match act with [] => S n | _ => S (S n) end in
  es = pre ++ post /\ runs (initial i init) pre x /\ on_client x first /\ runs x post z /\
  z = (r,(A.Point (b,AtClient s dest) dest [] u,0)) /\ at_table dest = true /\
  fetch M ps = Some v /\ system_object sys v /\ fetch M q = Some (enc_certificate cert) /\
  fetch M pl = Some (enc_limits L) /\ system_fits sys /\ fits_certificate cert /\ limits_fit L /\
  (act <> [] -> serve (actual i) (S n) 0 (root_copy act) = None) /\
  R = fst r /\ current = src held mem /\ In a (map fst (memory current)).

Lemma live_checker_origin : forall i init es z R cmd current,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  live_checker i init es z R cmd current ->
  row_origin i init (List.length es) R cmd current.
Proof.
  intros * Ready Ow Fit Earlier Prior
    (pre & post & x & tau & own & h & ps & q & pl & k & K & sys & v & cert & L & r & b & s & u &
      rho & J & held & mem & Split & Start & Here & Tail & End & Table & System & Shape & Cert &
      Limits & Fits & Size & Good & Paid & -> & -> & Live).
  destruct (refutes_until_return _ _ _ _ Ready Ow Fit Earlier Prior pre post x tau own h ps q pl k K sys v
    cert L r b s u rho cmd J held mem Split Start Here Tail End Table System Shape Cert Limits Fits Size Good)
    as [(fs & mid & suffix & out & f & answer & Cut & Head & Rest & _ & Done & _ & _ &
       [(e & _ & More & Denied)|(Grew & Bound & (flag & st & Final))])|Known].
  - rewrite (Paid More) in Denied. discriminate.
  - pose (n := next (src own h)).
    pose (a := match constraints sys with [] => S n | _ => S (S n) end).
    pose proof (routed_join _ _ _ _ _ Start Head) as Before.
    destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Before [] (reply_at (actual i))
      (begun i init) (Stay _ _ _ _) ltac:(rewrite Split,Cut,!length_app;cbn [List.length];lia)
      (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit)) as (theta & here & Then & Seen & _).
    assert (Retired : a < count here /\ NativeUnrTableStable.retired a (snd here)).
    { rewrite Final in Seen.
      exact (retired_response _ _ _ _ _ _ _ _ _ here a Done (proj1 Seen) Bound Grew). }
    destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Rest _ _ _ Before
      ltac:(rewrite Split,Cut,!length_app;lia) Then Seen) as (pi & final & _ & View & Kept).
    destruct Retired as [Old Gone].
    exfalso. enough (Active : ~ NativeUnrTableStable.retired a (snd final)) by exact (proj1 (Kept a Old Active) Gone).
    rewrite End in View. rewrite (running_source i rho held mem cmd J final (proj1 View)).
    intros [_ Lost]. exact (Lost Live).
  - exact Known.
Qed.

From CppL Require Import NativeUnrScope NativeUnrTableSorted NativeUnrTableRequests.
Local Abbreviation past_to i init pi d :=
  (reaches drawing reply event count (stepping i) pi (begun i init) d).

Theorem checker_induction :
  (forall i init, ready i ->
   forall pi es r b site u tau cmd K own h,
   let p := at_host i tau own h cmd K in let s := src own h in
   let d := (tau,Running cmd K s) in let z := (r,(A.Point (b,AtClient site p) p [] u,0)) in
   let n := List.length es in
   runs (initial i init) es z -> past_to i init pi d -> B.observes i p d ->
   earlier i init n -> owned_heap (fst r) ->
   (forall l, observed_receiver s cmd = Some l -> ~ known_read i init n (fst r) s l) ->
   requests_rows i init n (fst r) cmd s -> receivers_before i init n ->
   (at_table p = true -> needs_caller i init es z cmd s) ->
   row_origin i init n (fst r) cmd s \/ sum_caller i init n (fst r) cmd s \/
   after_payment i init n (fst r) cmd s \/ after_subscript i init n (fst r) cmd s \/
   active_sum i init es z (fst r) cmd s \/ live_checker i init es z (fst r) cmd s) ->
  m7 sorted_table.
Proof.
  intro Other. apply first_or_unpaid_induction.
  intros i init Ready pi es r b site u tau cmd K own h p s d z n Run Past View Earlier Owned First Request Prior More.
  destruct (Other i init Ready pi es r b site u tau cmd K own h Run Past View Earlier Owned First Request Prior More)
    as [Read|[FirstSum|[Paid|[Due|[Active|Checker]]]]].
  - now left.
  - right;now left.
  - right;right;now left.
  - right;right;now right.
  - left. exact (active_sum_origin _ _ _ _ Ready (proj1 (proj2 View)) (proj1 (proj2 (proj2 View)))
      Earlier Prior _ _ _ Active).
  - left. exact (live_checker_origin _ _ _ _ _ _ _ Ready (proj1 (proj2 View)) (proj1 (proj2 (proj2 View)))
      Earlier Prior Checker).
Qed.

Theorem table_with_checkers :
  (forall i init, ready i ->
   forall pi es r b site u tau cmd K own h,
   let p := at_host i tau own h cmd K in let s := src own h in
   let d := (tau,Running cmd K s) in let z := (r,(A.Point (b,AtClient site p) p [] u,0)) in
   let n := List.length es in
   runs (initial i init) es z -> past_to i init pi d -> B.observes i p d ->
   earlier i init n -> owned_heap (fst r) ->
   (forall l, observed_receiver s cmd = Some l -> ~ known_read i init n (fst r) s l) ->
   requests_rows i init n (fst r) cmd s -> (at_table p = true -> needs_caller i init es z cmd s) ->
   row_origin i init n (fst r) cmd s \/ sum_caller i init n (fst r) cmd s \/
   after_payment i init n (fst r) cmd s \/ after_subscript i init n (fst r) cmd s \/
   active_sum i init es z (fst r) cmd s \/ live_checker i init es z (fst r) cmd s) ->
  m7 sorted_table.
Proof.
  intro Other. apply checker_induction.
  intros i init Ready pi es r b site u tau cmd K own h p s d z n Run Past View Earlier Owned First Request _.
  exact (Other i init Ready pi es r b site u tau cmd K own h Run Past View Earlier Owned First Request).
Qed.
