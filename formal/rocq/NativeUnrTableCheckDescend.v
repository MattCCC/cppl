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
From CppL Require Import NativeUnrTableRouting NativeUnrTablePicks NativeUnrTableOrigin NativeUnrTableAlive
  NativeUnrTableReceivers NativeUnrTableOwnership
  NativeUnrTableRevisit NativeUnrTableBuilderFrame NativeUnrTableRowAccess NativeUnrTableSumRequest
  NativeUnrTableSumCalls NativeUnrTableBufferFrame NativeUnrTableSecured NativeUnrTableStorage.
From CppL Require NativeUnrTablePathSingleton.
Local Abbreviation runs := (walk point event stepP).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Local Abbreviation on_client y p := (exists site, snd (A.active (fst (snd y))) = AtClient site p).
Local Abbreviation F_active_ := ltac:(kernel_symbol "active_") (only parsing).
From CppL Require Import NativeUnrTableBuildBoundsReturn NativeUnrTablePathConvertScope.
From CppL Require NativeCxxFrames NativeKernelLogic.

Definition descending_heap M n m d : NativeCxxLogic.heap :=
  (S n,Cell 0 (V_index d))::(n,Cell 0 (moved_from (enc_constraint m)))::M.
Definition descending_frame n k K := Automatic (S n)::Automatic n::Caller k::K.
Definition descent_depth_error := "the certificate depth cannot be incremented".
Definition added_need act :=
  [Append (RClass C_LinearConstraint) (S (List.length (map enc_constraint act)))].
Definition descend_call a m q d :=
  Invoke 316 [RLoc (at_cell a);RVal (enc_constraint m);RLoc q;RVal (V_index d)].
Definition recursive_store M n m d a g ps pl act nodes :=
  descending_heap (update a (Cell g (checker_object ps pl (act ++ [m]) nodes)) M) n m d.
Definition popped_store M a g ps pl act nodes :=
  update a (Cell (S g) (checker_object ps pl act nodes)) M.
Definition descend_exit E M n m d a ps pl act k K ret :=
  forall f g nodes ok value,
    n < f ->
    let r := RVal (VExp RUnit RStr ok value) in
    let N := recursive_store M n m d a g ps pl act nodes in
    passage E [] (Running (ret r) (descending_frame n k K) (State N f))
      (Running (k r) K (State (popped_store M a g ps pl act nodes) (S f))).
Definition descend_request act d :=
  if (Z.of_nat d =? 4294967295)%Z then [Text (String.length descent_depth_error)]
  else added_need act.
Definition depth_refusal := RVal (VExp RUnit RStr false (VStr descent_depth_error)).

Lemma unwind_descend : forall E n c1 c2 M f e k K,
  passage E [] (Unwound e (descending_frame n k K) (State ((S n,c1)::(n,c2)::M) f))
    (Unwound e K (State M f)).
Proof.
  intros. apply pass_drop. apply pass_drop.
  refine (crossing _ _ (Action Unwind) _ _ _ _ _ _);[exact I|intros;reflexivity|apply resting].
Qed.

Lemma descend_entry : forall E M n a g ps pl act nodes m q cert d k K,
  let start := Running (descend_call a m q d k) K (State M n) in
  let needs := descend_request act d in
  let j := S (S (S n)) in let charge := [(j,0,needs)] in
  NativeCxxLogic.below n M ->
  lookup a M = Some (Cell g (checker_object ps pl act nodes)) ->
  fetch M q = Some (enc_certificate cert) ->
  (Z.of_nat d < 4294967296)%Z ->
  match serve E j 0 needs with
  | Some err => passage E charge start (Unwound err K (State M (S j)))
  | None =>
    if (Z.of_nat d =? 4294967295)%Z then
      passage E charge start (Running (k depth_refusal) K (State M (S j)))
    else exists ret,
      passage E charge start (Running (check_node a q (S d) ret) (descending_frame n k K)
        (State (recursive_store M n m d a (S g) ps pl act nodes) (S (S j)))) /\
      descend_exit E M n m d a ps pl act k K ret
  end.
Proof.
  intros * Low Obj Cert Fits. unfold charge,needs,descend_request,j.
  destruct (Z.of_nat d =? 4294967295)%Z eqn:G.
  1: destruct (serve E (S (S (S n))) 0 [Text (String.length descent_depth_error)]) as [err|] eqn:Paid.
  3: destruct (serve E (S (S (S n))) 0 (added_need act)) as [err|] eqn:Paid.
  4: eexists;split;[|shelve].
  all: unfold start,descend_call; nested_call;expose_source.
  all: pose proof (NativeCxxLogic.fetch_root _ _ _ _ Cert Low) as Q.
  all: apply pass_begin;expose_source.
  all: eapply pass_peek;[cbn [born memory];rewrite NativeCxxLogic.fetch_there by (exact (Nat.lt_neq _ _ Q));exact Cert|reflexivity|expose_source].
  all: rewrite NativeCxxInteger.convert_in_kind by
    (change ((0 <=? Z.of_nat d) && (Z.of_nat d <? 4294967296) = true)%Z;
     apply Bool.andb_true_iff;split;[apply Z.leb_le;lia|exact (proj2 (Z.ltb_lt _ _) Fits)]).
  all: apply pass_begin;expose_source.
  all: apply pass_order;intro ticket;binary_arguments.
  all: expose_source;apply pass_remember;expose_source;apply pass_unchanged;[reflexivity|expose_source].
  all: eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  all: change (Z.max 32 32) with 32%Z; change (2^32-1)%Z with 4294967295%Z.
  all: rewrite (NativeCxxInteger.convert_in_kind (KU 32) (Z.of_nat d)) by
    (apply andb_true_iff;split;[apply Z.leb_le;lia|apply Z.ltb_lt;exact Fits]).
  all: rewrite (NativeCxxInteger.convert_in_kind (KU 32) 4294967295 eq_refl),G;expose_source.
  1,2: apply pass_acquire;cbn [tick born next];rewrite Paid.
  { apply unwind_descend. }
  { expose_source. do 2 (apply pass_leave;expose_source). step_control. apply resting. }
  all: change (NativeUnrMarks.table_here NativeUnrRun.kernel_marks _ (EId "active_" [])) with false;expose_source.
  all: pose proof (Low _ _ Obj) as An.
  all: assert (Member : lookup a ((S n,Cell 0 (V_index d))::(n,Cell 0 (enc_constraint m))::M) =
      Some (Cell g (checker_object ps pl act nodes))) by
    (do 2 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia;exact Obj).
  all: pose proof (NativeCxxHeapLogic.fetch_cell _ _ _ _ Member) as Pc.
  all: pose proof (NativeCxxLogic.fetch_member _ _ F_active_ _
    (VVec (RClass C_LinearConstraint) (map enc_constraint act)) Pc eq_refl) as Active.
  all: eapply pass_inside_load;[exact Active|reflexivity|discriminate|expose_source].
  all: apply pass_acquire;cbn [tick born next];rewrite Paid.
  { apply unwind_descend. }
  expose_source.
  eapply pass_load;[cbn [tick born memory next];rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell];lia);
     exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  eapply pass_write;[cbn [born memory next tick root at_cell];rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell];lia);
     exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity| |].
  { cbn [tick born next memory]. eapply NativeCxxLogic.assign_there;[cbn [root at_cell];lia|].
    eapply NativeCxxLogic.assign_here. reflexivity. }
  expose_source.
  replace (map enc_constraint act ++ [enc_constraint m]) with (map enc_constraint (act ++ [m]))
    by now rewrite map_app.
  eapply pass_write.
  { cbn [memory root NativeCxxValue.member at_cell].
    do 2 rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell];lia).
    exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Obj). }
  { reflexivity. }
  { cbn [memory]. do 2 (eapply NativeCxxLogic.assign_there;[cbn [root at_cell NativeCxxValue.member];lia|]).
    unfold assign. cbn [root NativeCxxValue.member at_cell]. rewrite Obj. reflexivity. }
  expose_source.
  apply pass_order. intro ticket'. cbv beta.
  bounds_arguments E ticket' [RLoc q;RVal (V_index (S d))].
  - constructor;[intro cb|constructor;[intro cb|constructor]].
    + expose_source. apply resting.
    + expose_source. eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
      change (Z.leb 32 32) with true. cbn beta iota.
      assert (D : NativeCxxInteger.in_kind (KU 32) (Z.of_nat d) = true).
      { apply andb_true_iff;split;[apply Z.leb_le;lia|apply Z.ltb_lt;exact Fits]. }
      rewrite (NativeCxxInteger.convert_in_kind _ _ D),(NativeCxxInteger.convert_in_kind (KU 32) 1 eq_refl).
      replace (Z.of_nat d + 1)%Z with (Z.of_nat (S d)) by lia.
      assert (Up : NativeCxxInteger.in_kind (KU 32) (Z.of_nat (S d)) = true).
      { apply Z.eqb_neq in G. apply andb_true_iff;split;[apply Z.leb_le;lia|apply Z.ltb_lt;lia]. }
      rewrite Up. rewrite (NativeCxxInteger.convert_in_kind _ _ Up). apply resting.
  - expose_source.
    eapply pass_peek with (v:=checker_object ps pl (act ++ [m]) nodes).
    { change (fetch (descending_heap (update a (Cell (S g) (checker_object ps pl (act ++ [m]) nodes)) M) n m d)
        (at_cell a) = Some (checker_object ps pl (act ++ [m]) nodes)).
      unfold descending_heap. do 2 rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell];lia).
      eapply NativeCxxHeapLogic.fetch_cell.
      eapply NativeCxxHeapLogic.lookup_update_same. exact Obj. }
    { reflexivity. }
    expose_source. apply resting.
  Unshelve.
  intros f g' count ok v Later r N. unfold r. expose_source.
  apply pass_begin. expose_source.
  change (NativeUnrMarks.table_here NativeUnrRun.kernel_marks _ (EId "active_" [])) with false. expose_source.
  pose proof (Low _ _ Obj) as An.
  pose (cl := Cell g' (checker_object ps pl (act ++ [m]) count)).
  pose (D := (f,Cell 0 (VExp RUnit RStr ok v))::N).
  assert (There : lookup a D = Some cl).
  { unfold D,N,recursive_store,descending_heap. do 3 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
    exact (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Obj). }
  pose proof (NativeCxxHeapLogic.fetch_cell _ _ _ _ There) as Pc.
  pose proof (NativeCxxLogic.fetch_member _ _ F_active_ _
    (VVec (RClass C_LinearConstraint) (map enc_constraint (act ++ [m]))) Pc eq_refl) as Active.
  eapply pass_inside_load;[exact Active|reflexivity|discriminate|expose_source].
  rewrite map_app. cbn [map]. destruct (map enc_constraint act ++ [enc_constraint m]) as [|x xs] eqn:Rows.
  { destruct (map enc_constraint act);discriminate. }
  cbn beta iota. rewrite <- Rows,removelast_last. expose_source.
  eapply pass_write;[exact Pc|reflexivity| |].
  { cbn [born memory next]. unfold N,recursive_store,descending_heap.
    do 3 (eapply NativeCxxLogic.assign_there;[cbn [root at_cell NativeCxxValue.member];lia|]).
    unfold assign. cbn [root NativeCxxValue.member at_cell]. rewrite (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Obj).
    reflexivity. }
  rewrite NativeCxxHeapLogic.update_update. expose_source.
  change (NativeUnrMarks.given_here NativeUnrRun.kernel_marks _ _) with false. expose_source.
  eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  destruct ok;expose_source.
  all: do 3 (apply pass_leave;expose_source).
  all: step_control;apply resting.
Qed.

(* Checker::check and Checker::descend answer for the same branch.
   Only descend removes its added row before the caller resumes. *)
Definition checked_cell_with_result (concrete : bool) ps pl act L sys evaluated cert cl (answer : ending rv) :=
  forall v, answer = Normal v ->
    (exists g nodes, cl = Cell g (checker_object ps pl act nodes) /\ nodes <= max_certificate_nodes L) /\
    checker_response concrete sys evaluated cert v.
Definition checked_cell := checked_cell_with_result false.

Definition checker_return_with_result (concrete : bool) i tau own x post z k K M n a ps pl act L sys evaluated cert :=
  exists fs mid suffix out f answer cl,
    let final := response_point (actual i) tau own out k K answer 0 in
    post = fs ++ suffix /\ runs x fs mid /\ runs mid suffix z /\
    (exists flag st, snd mid = (A.outside flag st final,0)) /\
    client_at i final (tau,ends k K (State (update a cl M) f) answer) /\ n < f /\
    checked_cell_with_result concrete ps pl act L sys evaluated cert cl answer.
Definition checker_return := checker_return_with_result false.

Definition check_invocations_with_result (concrete : bool) i init es z cert :=
  forall pre post x tau own h k K M0 a q g ps pl act nodes L kind d sys v r' b s u rho cmd J held mem,
  let c := depth_call a q kind d k in
  let first := at_host i tau own h c K in
  let n := next (src own h) in let M := memory (src own h) in
  let dest := at_host i rho held mem cmd J in
  es = pre ++ post -> runs (initial i init) pre x -> on_client x first -> runs x post z ->
  z = (r',(A.Point (b,AtClient s dest) dest [] u,0)) -> at_table dest = true ->
  NativeCxxLogic.extends M0 M -> NativeCxxLogic.below a M0 ->
  lookup a M = Some (Cell g (checker_object ps pl act nodes)) ->
  fetch M0 ps = Some v -> system_object sys v -> system_fits sys ->
  fetch M0 pl = Some (enc_limits L) -> limits_fit L ->
  fetch M0 q = Some (enc_certificate cert) -> fits_certificate cert ->
  every constraint_fits act -> fits_size (List.length act) ->
  nodes <= max_certificate_nodes L -> (Z.of_nat d < 4294967296)%Z ->
  checker_return_with_result concrete i tau own x post z k K M n a ps pl act L sys act cert \/
  NativeUnrTableSumCalls.checker_request concrete i init (List.length es) (fst r') cmd (src held mem).
Definition check_invocations := check_invocations_with_result false.

Definition descents_with_result (concrete : bool) i init es z cert :=
  forall pre post x tau own h k K M0 a q g ps pl act nodes L m d sys v r' b s u rho cmd J held mem,
  let c := descend_call a m q d k in
  let first := at_host i tau own h c K in
  let n := next (src own h) in let M := memory (src own h) in
  let dest := at_host i rho held mem cmd J in
  es = pre ++ post -> runs (initial i init) pre x -> on_client x first -> runs x post z ->
  z = (r',(A.Point (b,AtClient s dest) dest [] u,0)) -> at_table dest = true ->
  NativeCxxLogic.extends M0 M -> NativeCxxLogic.below a M0 ->
  lookup a M = Some (Cell g (checker_object ps pl act nodes)) ->
  fetch M0 ps = Some v -> system_object sys v -> system_fits sys ->
  fetch M0 pl = Some (enc_limits L) -> limits_fit L ->
  fetch M0 q = Some (enc_certificate cert) -> fits_certificate cert ->
  every constraint_fits act -> constraint_fits m ->
  nodes <= max_certificate_nodes L -> (Z.of_nat d < 4294967296)%Z ->
  checker_return_with_result concrete i tau own x post z k K M n a ps pl act L sys (act ++ [m]) cert \/
  NativeUnrTableSumCalls.checker_request concrete i init (List.length es) (fst r') cmd (src held mem).
Definition descents := descents_with_result false.

Theorem sum_invocations_with_result (concrete : bool) : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall ms, check_invocations_with_result concrete i init es z (FarkasSum ms).
Proof.
  intros * Ready Ow Fit Earlier Prior ms.
  intros pre post x tau own h k K M0 a q g ps pl act nodes L kind d sys v r' b s u rho cmd J held mem
    c first n M dest Split Start Here Tail End Table Ext Below Obj Sys Shape System Limits Fits Cert
    Size Valid Len Count Safe.
  destruct (farkas_until_return_with_result concrete _ _ _ _ Ready Ow Fit Earlier Prior pre post x tau own h k K M0
    a q g ps pl act nodes L kind d ms r' b s u rho cmd J held mem Split Start Here Tail End Table
    Ext Below Obj Limits Fits Cert Size Valid Len Count Safe)
    as [(fs & mid & suffix & out & f & answer & Cut & Run & Rest & Last & Done & Grew & Right)|Read].
  2: { now right. }
  left. set (m := if nodes <? max_certificate_nodes L then S nodes else nodes).
  exists fs,mid,suffix,out,f,answer,(Cell g (checker_object ps pl act m)).
  split;[exact Cut|]. split;[exact Run|]. split;[exact Rest|]. split;[exact Last|].
  assert (Match : update a (Cell g (checker_object ps pl act m)) M =
      if nodes <? max_certificate_nodes L then counted_store M a g ps pl act nodes else M).
  { unfold m. destruct (nodes <? max_certificate_nodes L);[reflexivity|now apply NativeCxxFrames.update_self]. }
  split;[now rewrite Match|]. split;[exact Grew|].
  intros w Eq. split;[|exact (Right sys w Eq)]. exists g,m. split;[reflexivity|].
  unfold m. destruct (nodes <? max_certificate_nodes L) eqn:B;[now apply Nat.ltb_lt in B|exact Count].
Qed.

Theorem sum_invocations : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall ms, check_invocations i init es z (FarkasSum ms).
Proof. exact (sum_invocations_with_result false). Qed.

Lemma before_request : forall i tau own h ret F N f prior x arm site post z dest rs k K M n answer,
  let p := response_point (actual i) tau own h ret F prior 0 in
  let c := ends ret F (State N f) prior in
  snd x = (A.outside arm site p,0) -> runs x post z -> calling (snd z) = Some dest ->
  client_at i p (tau,c) ->
  passage (actual i) rs c (ends k K (State M n) answer) ->
  exists events y rest out,
    let final := response_point (actual i) tau own out k K answer 0 in
    post = events ++ rest /\ runs x events y /\ runs y rest z /\
    (exists b s, snd y = (A.outside b s final,0)) /\
    client_at i final (tau,ends k K (State M n) answer).
Proof.
  intros * Last Tail Call Here Exit.
  assert (Nil : through_call i (tau,c) (table_reply i (turn (actual i))) [] (tau,c)).
  { apply keep_course;[constructor|]. unfold c. destruct prior;intros [Lost|Lost];discriminate. }
  destruct (response_progress i (tau,c) [] (turn (actual i)) tau own h ret F N f prior
    k K (State M n) answer rs Nil Here Exit)
    as (steps & back & out & _ & _ & Walk & _ & Seen).
  assert (At : on_client x p) by (rewrite Last;exists site;reflexivity).
  destruct (to_next_call _ _ _ Walk _ _ _ _ Tail At Call)
    as (y & rest & Cut & Leave & Rest & Arrived).
  exists back,y,rest,out. split;[exact Cut|]. split;[exact Leave|]. split;[exact Rest|].
  exact (conj (proj2 (client_gap _ _ _ Walk _ _ _ _ Last Leave)) Seen).
Qed.

Lemma checking_client : forall i init pre x,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length pre) ->
  forall tau own h code args k K,
  let c := Invoke code args k in let first := at_host i tau own h c K in
  runs (initial i init) pre x -> on_client x first ->
  (exists b site, snd x = (A.outside b site first,0)) /\
  client_at i first (tau,Running c K (src own h)).
Proof.
  intros * Ready Ow Fit Earlier. intros * Run Here.
  destruct (client_state _ _ _ _ Run _ Here) as (arm & site & count' & Shape).
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Run [] (reply_at (actual i))
    (begun i init) (Stay _ _ _ _) (le_n _) (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit))
    as (pi & source & Past & View & _).
  rewrite Shape in View. destruct count' as [|m].
  2: { destruct View as [_ (E & z & held & mem & op & frames & bits & Eq & _)]. discriminate. }
  split;[now exists arm,site|].
  assert (See : B.observes i first source) by exact (proj1 View).
  pose proof (running_source i tau own h c K source See) as Same. subst source.
  destruct See as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)).
Qed.

Theorem descend_until_return_with_result (concrete : bool) : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall cert, check_invocations_with_result concrete i init es z cert ->
  descents_with_result concrete i init es z cert.
Proof.
  intros * Ready Ow Fit Earlier cert Child.
  intros pre post x tau own h k K M0 a q g ps pl act nodes L m d sys v r' b s u rho cmd J held mem
    c first n M dest Split Start Here Tail End Table Ext Below Obj Sys Shape System Limits Fits Cert
    Size Valid Added Count Safe.
  assert (Call : calling (snd z) = Some dest).
  { rewrite End. change ((if at_table dest then Some dest else None) = Some dest). now rewrite Table. }
  assert (BoundPre : List.length pre <= List.length es) by (rewrite Split,length_app;lia).
  destruct (checking_client i init pre x Ready Ow Fit
    (prior_dispatch _ _ _ _ Earlier BoundPre) tau own h
    316 [RLoc (at_cell a);RVal (enc_constraint m);RLoc q;RVal (V_index d)] k K Start Here)
    as [(flag & site & Frame) Seen].
  pose proof (running_below i tau own h c K M n Seen) as Low.
  pose proof (Low _ _ Obj) as An.
  pose proof (descend_entry (actual i) M n a g ps pl act nodes m q cert d k K Low Obj
    (NativeCxxLogic.fetch_extends _ _ _ _ Cert Ext) Safe) as Entry.
  set (j := S (S (S n))) in *.
  set (cost := [(j,0,descend_request act d)]) in *.
  assert (Early : forall answer,
    passage (actual i) cost (Running c K (State M n)) (ends k K (State M (S j)) answer) ->
    (forall y, answer = Normal y -> y = depth_refusal) ->
    checker_return_with_result concrete i tau own x post z k K M n a ps pl act L sys (act ++ [m]) cert).
  { intros answer Work Bad.
    destruct (before_request i tau own h (fun _ => c) K M n (Normal (RVal VUnit)) x flag site
      post z dest cost k K M (S j) answer Frame Tail Call Seen Work)
      as (events & w & rest & out & Cut & Trace & After & At & Done).
    exists events,w,rest,out,(S j),answer,(Cell g (checker_object ps pl act nodes)).
    split;[exact Cut|]. split;[exact Trace|]. split;[exact After|]. split;[exact At|].
    split;[now rewrite (NativeCxxFrames.update_self _ _ _ Obj)|].
    split;[unfold j;lia|]. intros y Eq. rewrite (Bad y Eq). split.
    - exists g,nodes. exact (conj eq_refl Count).
    - right. exists descent_depth_error. reflexivity. }
  destruct (serve (actual i) j 0 (descend_request act d)) as [err|] eqn:Paid.
  { left. exact (Early (Thrown err) Entry ltac:(intros;discriminate)). }
  destruct (Z.of_nat d =? 4294967295)%Z eqn:G.
  { left. exact (Early (Normal depth_refusal) Entry ltac:(intros y Eq;now injection Eq)). }
  destruct Entry as (ret & Begin & Exit).
  destruct (Begin (turn (actual i))) as (fs & Work & _).
  replace (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) with (actual i) in Work
    by (generalize (actual i);intros [];reflexivity).
  destruct (NativeUnrTablePathSingleton.trace_client i tau own h _ _ _ Work I Seen)
    as (live & Walk & Hidden & Done).
  destruct (to_next_call _ _ _ Walk _ _ _ _ Tail Here Call) as (mid & rest & Cut & Head & Rest & There).
  set (F := descending_frame n k K).
  set (N := recursive_store M n m d a (S g) ps pl act nodes).
  assert (Vis : src own live = State N (S (S j))) by exact (running_view _ _ _ _ _ _ _ Done).
  assert (Store : memory (src own live) = N) by now rewrite Vis.
  assert (Later : next (src own live) = S (S j)) by now rewrite Vis.
  assert (Ext' : NativeCxxLogic.extends M0 (memory (src own live))).
  { rewrite Store. unfold N,recursive_store,descending_heap.
    do 2 (eapply NativeCxxLogic.extends_cons;[|exact Below|lia]).
    eapply NativeCxxFrames.extends_update;[exact Ext|exact Below|lia|exact Obj]. }
  assert (Obj' : lookup a (memory (src own live)) =
      Some (Cell (S g) (checker_object ps pl (act ++ [m]) nodes))).
  { rewrite Store. unfold N,recursive_store,descending_heap.
    do 2 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
    exact (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Obj). }
  assert (Len : fits_size (List.length (act ++ [m]))).
  { unfold descend_request in Paid. rewrite G in Paid.
    pose proof (Forall_inv (serve_held _ _ _ _ Paid)) as Bound.
    cbn [NativeCxxPlatform.held] in Bound. rewrite length_map in Bound.
    pose proof (existing_distance _ _ _ Bound) as Width.
    rewrite length_app,Nat.add_1_r. unfold fits_size. change (Z.of_nat (S (List.length act)) <= 2^63-1)%Z in Width. lia. }
  assert (D : (Z.of_nat (S d) < 4294967296)%Z) by (apply Z.eqb_neq in G;lia).
  destruct (Child (pre ++ fs) rest mid tau own live ret F M0 a q (S g) ps pl (act ++ [m]) nodes
    L (KU 32) (S d) sys v r' b s u rho cmd J held mem ltac:(now rewrite Split,Cut,app_assoc)
    (routed_join _ _ _ _ _ Start Head) There Rest End Table Ext' Below Obj' Sys Shape System
    Limits Fits Cert Size (NativeKernelLogic.every_app _ _ _ _ Valid Added) Len Count D)
    as [(events & w & tail & out & f & answer & cl & Parts & Trace & Continue &
      (arm & name & Last) & At & Grew & Right)|Read];[|now right].
  rewrite Later in Grew. rewrite Store in At.
  assert (Clean : exists cl' end_time, f <= end_time /\
    passage (actual i) [] (ends ret F (State (update a cl N) f) answer)
      (ends k K (State (update a cl' M) end_time) answer) /\
    checked_cell_with_result concrete ps pl act L sys (act ++ [m]) cert cl' answer).
  { unfold N,recursive_store,descending_heap.
    do 2 rewrite NativeCxxHeapLogic.update_cons_ne by lia. rewrite NativeCxxHeapLogic.update_update.
    destruct answer as [rv'|err].
    - destruct (Right rv' eq_refl) as [(gen & used & -> & Bound) Value].
      exists (Cell (S gen) (checker_object ps pl act used)),(S f).
      split;[lia|]. split.
      + destruct Value as [(ok & -> & _)|(text & ->)]; apply Exit;unfold j in *;lia.
      + intros y Eq. injection Eq as <-. split;[|exact Value].
        exists (S gen),used. exact (conj eq_refl Bound).
    - exists cl,f. split;[lia|]. split;[apply unwind_descend|intros;discriminate]. }
  destruct Clean as (cl' & end_time & Monotone & Move & Answer).
  destruct (before_request i tau own out ret F (update a cl N) f answer w arm name tail z dest
    [] k K (update a cl' M) end_time answer Last Continue Call At Move)
    as (back & end_at & suffix & after & Cut' & Leave & Later' & Final & Reply).
  left. exists ((fs ++ events) ++ back),end_at,suffix,after,end_time,answer,cl'.
  split;[now rewrite Cut,Parts,Cut',!app_assoc|].
  split;[exact (routed_join _ _ _ _ _ (routed_join _ _ _ _ _ Head Trace) Leave)|].
  split;[exact Later'|]. split;[exact Final|]. split;[exact Reply|].
  split;[unfold j in *;lia|exact Answer].
Qed.

Theorem descend_until_return : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall cert, check_invocations i init es z cert ->
  descents i init es z cert.
Proof. exact (descend_until_return_with_result false). Qed.

Theorem by_certificate_with_result (concrete : bool) : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  (forall ts c l r, descents_with_result concrete i init es z l -> descents_with_result concrete i init es z r ->
    check_invocations_with_result concrete i init es z (IntegerSplit ts c l r)) ->
  (forall j l r, descents_with_result concrete i init es z l -> descents_with_result concrete i init es z r ->
    check_invocations_with_result concrete i init es z (DisjunctionCases j l r)) ->
  forall cert, check_invocations_with_result concrete i init es z cert.
Proof.
  intros * Ready Ow Fit Earlier Prior Split Cases cert.
  induction cert.
  - exact (sum_invocations_with_result concrete _ _ _ _ Ready Ow Fit Earlier Prior _).
  - apply Split;apply (descend_until_return_with_result concrete _ _ _ _ Ready Ow Fit Earlier);assumption.
  - apply Cases;apply (descend_until_return_with_result concrete _ _ _ _ Ready Ow Fit Earlier);assumption.
Qed.

Theorem by_certificate : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  (forall ts c l r, descents i init es z l -> descents i init es z r ->
    check_invocations i init es z (IntegerSplit ts c l r)) ->
  (forall j l r, descents i init es z l -> descents i init es z r ->
    check_invocations i init es z (DisjunctionCases j l r)) ->
  forall cert, check_invocations i init es z cert.
Proof. exact (by_certificate_with_result false). Qed.
