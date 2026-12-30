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
From CppL Require NativeCxxFrames NativeUnrTablePathSingleton.
From CppL Require NativeKernelRefutes.
From CppL Require NativeUnrTableEndpoint.
Module Host := NativeUnrTableEndpoint.
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class
  NativeUnrMarks.table_entry NativeUnrMarks.given_here.

Import NativeKernelContradiction.
Local Opaque NativeCxxInteger.convert.
(* refutes passes a signed literal at the root. Recursive calls supply
   the unsigned result of depth + 1. Both enter the same uint32_t parameter. *)
Definition depth_call a q kind d := Invoke 315 [RLoc (at_cell a); RLoc q; RVal (VInt kind (Z.of_nat d))].
Definition check_node a q := depth_call a q (KU 32).
Definition depth_store M (n : nat) d : NativeCxxLogic.heap := (n,Cell 0 (V_index d))::M.
Definition counted_store N a g ps pl act nodes :=
  update a (Cell g (checker_object ps pl act (S nodes))) N.

Definition checking_code := Eval vm_compute in match kernel_function 315 with
  | Some f => match fn_body f with Some (SBlock (SSeq _ (SSeq _ (SSeq _ tail)))) => tail | _ => SSkip end
  | _ => SSkip end.
Definition branch_cont ctl := NativeUnrSource.returned sum_kind ctl (fun v => Leave (Return v)).
Definition after_limits a q n :=
  combine_run sum_kind None [("depth",LObj (RInt (KU 32)) (at_cell n));
    ("certificate",LRef (RClass C_ArithmeticCertificate) q); ("this",checker (at_cell a))]
    checking_code (fun _ => done CNext)
    (fun ctl => match ctl with CNext => done CNext | _ => done ctl end branch_cont).
Definition depth_frame n k K := Automatic n::Caller k::K.
Definition rejected_text (v : rv) := exists text, v = RVal (VExp RUnit RStr false (VStr text)).
Definition rejected_at E start M n d k K :=
  exists cmd, passage E [] start (Running cmd (depth_frame n k K) (State (depth_store M n d) (S n))) /\
    diagnosis rejected_text E (depth_store M n d) (depth_frame n k K) branch_cont cmd (S n).

Lemma rejection_reply : forall E M K n msg,
  diagnosis rejected_text E M K branch_cont (Leave (Return (RVal (VExp RUnit RStr false (VStr msg))))) n.
Proof.
  intros. exists [],n,(Normal (RVal (VExp RUnit RStr false (VStr msg)))).
  split;[constructor|split;[intros e Bad;discriminate Bad|split;[lia|now eexists]]].
Qed.

Lemma check_depth_limits : forall E a q kind d cert M n k K g ps pl act nodes L,
  let N := counted_store M a g ps pl act nodes in
  let start := Running (depth_call a q kind d k) K (State M n) in
  NativeCxxLogic.below n M ->
  lookup a M = Some (Cell g (checker_object ps pl act nodes)) ->
  fetch M pl = Some (enc_limits L) -> limits_fit L ->
  fetch M q = Some (enc_certificate cert) ->
  (Z.of_nat d < 4294967296)%Z -> root pl <> a -> nodes <= max_certificate_nodes L ->
  (max_certificate_nodes L <= nodes -> rejected_at E start M n d k K) /\
  (nodes < max_certificate_nodes L ->
    (max_term_depth L < d -> rejected_at E start N n d k K) /\
    (d <= max_term_depth L -> passage E [] start
      (Running (after_limits a q n) (depth_frame n k K) (State (depth_store N n d) (S n))))).
Proof.
  intros * Low Obj Limits Fits Cert D Lp Count.
  pose proof (Low _ _ Obj) as An.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Limits Low) as Ln.
  assert (Chk : lookup a (depth_store M n d) = Some (Cell g (checker_object ps pl act nodes)))
    by (unfold depth_store;rewrite NativeCxxHeapLogic.lookup_cons_ne by lia;exact Obj).
  pose proof (NativeCxxHeapLogic.fetch_cell _ _ _ _ Chk) as Pc.
  pose proof (NativeCxxLogic.fetch_member _ _ F_nodes_ _ (VInt (KU 64) (Z.of_nat nodes)) Pc eq_refl) as Ns.
  pose proof (NativeCxxLogic.fetch_member _ _ F_limits_ _ (VRef pl) Pc eq_refl) as Pl.
  assert (Lc : fetch (depth_store M n d) pl = Some (enc_limits L))
    by (unfold depth_store;rewrite NativeCxxLogic.fetch_there by lia;exact Limits).
  pose proof (NativeCxxLogic.fetch_member _ _ F_max_certificate_nodes _ (V_index (max_certificate_nodes L)) Lc eq_refl) as Cap.
  destruct Fits as (_ & Fit & _ & _ & _ & Size).
  assert (Bound : fits_size (max_certificate_nodes L)) by (unfold fits_size;unfold fits_index in Size;lia).
  assert (Small : fits_size nodes) by (unfold fits_size in *;lia).
  cut (exists c, passage E [] start (Running c (depth_frame n k K) (State (depth_store M n d) (S n))) /\
    (max_certificate_nodes L <= nodes -> diagnosis rejected_text E (depth_store M n d)
      (depth_frame n k K) branch_cont c (S n)) /\
    (nodes < max_certificate_nodes L -> exists next,
      passage E [] (Running c (depth_frame n k K) (State (depth_store M n d) (S n)))
        (Running next (depth_frame n k K) (State (depth_store N n d) (S n))) /\
      (max_term_depth L < d -> diagnosis rejected_text E (depth_store N n d)
        (depth_frame n k K) branch_cont next (S n)) /\
      (d <= max_term_depth L -> next = after_limits a q n))).
  { intros (c & Pre & No & Yes). split.
    - intro Large. exists c. exact (conj Pre (No Large)).
    - intro Room. destruct (Yes Room) as (next & Step & End & More).
      pose proof (passage_join _ [] _ _ [] _ Pre Step) as Checked.
      split;[intro Deep;exists next;exact (conj Checked (End Deep))|].
      intro Depth. now rewrite <- (More Depth). }
  eexists. split.
  { unfold start,depth_call. nested_call. expose_source.
  eapply pass_peek; [exact Cert|reflexivity|]. expose_source.
  rewrite NativeCxxInteger.convert_in_kind by
    (change ((0 <=? Z.of_nat d) && (Z.of_nat d <? 4294967296) = true)%Z;
     apply Bool.andb_true_iff;split; [apply Z.leb_le;lia|exact (proj2 (Z.ltb_lt _ _) D)]).
  apply pass_begin. expose_source.
  eapply pass_load;[exact Ns|reflexivity|reflexivity|expose_source].
  eapply pass_peek;[exact Pl|reflexivity|expose_source].
  eapply pass_load;[exact Cap|reflexivity|reflexivity|expose_source].
  change (Z.max 64 32) with 64%Z.
  rewrite (size_converted _ Bound),(size_converted _ Small).
  apply resting. }
  split.
  2: { intro Room.
  assert (Kept : forall p v, root p <> a -> fetch M p = Some v -> fetch (depth_store N n d) p = Some v).
  { intros p v Ne Read. unfold depth_store. rewrite NativeCxxLogic.fetch_there
      by (pose proof (NativeCxxLogic.fetch_root _ _ _ _ Read Low);lia).
    unfold N,counted_store,fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Ne. exact Read. }
  assert (Here : lookup a (depth_store N n d) = Some (Cell g (checker_object ps pl act (S nodes)))).
  { unfold depth_store,N,counted_store. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
    exact (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Obj). }
  eexists. split.
  { rewrite (proj2 (Z.leb_gt _ _) (proj1 (Nat2Z.inj_lt _ _) Room)). expose_source.
  eapply pass_load;[exact Ns|reflexivity|reflexivity|expose_source].
  eapply pass_peek;[exact Ns|reflexivity|expose_source].
  assert (Next : fits_size (S nodes)) by (unfold fits_size in *; lia).
  assert (Kind : NativeCxxInteger.in_kind (KU 64) (Z.of_nat (S nodes)) = true).
  { apply NativeCxxHeapLogic.in_kind_size. unfold fits_size in Next. unfold NativeCxxHeapLogic.word. lia. }
  change (Z.leb 32 64) with true. cbn beta iota.
  rewrite (size_converted _ Small),(NativeCxxInteger.convert_in_kind (KU 64) 1 eq_refl).
  replace (Z.of_nat nodes + 1)%Z with (Z.of_nat (S nodes)) by lia.
  rewrite Kind,(size_converted _ Next).
  assert (Inc : assign false (depth_store M n d) (NativeCxxValue.member (at_cell a) F_nodes_)
     (VInt (KU 64) (Z.of_nat (S nodes))) = Some (depth_store N n d)).
  { unfold N,depth_store,counted_store. rewrite <- NativeCxxHeapLogic.update_cons_ne by lia.
    eapply NativeCxxHeapLogic.assign_field;[exact Chk|reflexivity]. }
  eapply pass_write;[exact Pc|reflexivity|exact Inc|expose_source].
  pose proof (NativeCxxLogic.fetch_member _ _ F_limits_ _ (VRef pl)
    (NativeCxxHeapLogic.fetch_cell _ _ _ _ Here) eq_refl) as Pl'.
  pose proof (NativeCxxLogic.fetch_member _ _ F_max_term_depth _ (V_index (max_term_depth L))
    (Kept _ _ Lp Limits) eq_refl) as Max.
  eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  eapply pass_peek;[exact Pl'|reflexivity|expose_source].
  eapply pass_load;[exact Max|reflexivity|reflexivity|expose_source].
  change (Z.max 32 32) with 32%Z.
  assert (Safe : forall b, (Z.of_nat b < 4294967296)%Z ->
    NativeCxxInteger.convert (KU 32) (Z.of_nat b) = Z.of_nat b).
  { intros b B. apply NativeCxxInteger.convert_in_kind.
    apply andb_true_iff. split;[apply Z.leb_le;lia|apply Z.ltb_lt;exact B]. }
  rewrite (Safe d D),(Safe (max_term_depth L) ltac:(unfold fits_index in Fit;lia)).
  apply resting. }
  split.
  2: { intro Depth. rewrite (proj2 (Z.ltb_ge _ _) (proj1 (Nat2Z.inj_le _ _) Depth)). reflexivity. }
  intro Deep. rewrite (proj2 (Z.ltb_lt _ _) (proj1 (Nat2Z.inj_lt _ _) Deep)). guard_open.
  guard_acquisition. apply rejection_reply. }
  intro Large. rewrite (proj2 (Z.leb_le _ _) (proj1 (Nat2Z.inj_le _ _) Large)).
  guard_pair.
  all: guard_remember.
  2: guard_acquisition;guard_unchanged;guard_remember.
  all: guard_pair;guard_remember.
  Local Ltac read_max Pl Cap :=
    guard_step ltac:(eapply pass_peek;[exact Pl|reflexivity|]);
    guard_step ltac:(eapply pass_load;[exact Cap|reflexivity|reflexivity|]).
  all: try read_max Pl Cap.
  all: guard_acquisition;guard_unchanged;guard_remember.
  all: try read_max Pl Cap.
  all: guard_acquisition;guard_unchanged.
  all: guard_acquisition;guard_unchanged.
  1,2: guard_remember;guard_acquisition;guard_unchanged.
  all: guard_acquisition.
  all: apply rejection_reply.
Qed.

Lemma check_limits : forall E a q d cert M n k K g ps pl act nodes L,
  let N := counted_store M a g ps pl act nodes in
  let start := Running (check_node a q d k) K (State M n) in
  NativeCxxLogic.below n M ->
  lookup a M = Some (Cell g (checker_object ps pl act nodes)) ->
  fetch M pl = Some (enc_limits L) -> limits_fit L ->
  fetch M q = Some (enc_certificate cert) ->
  (Z.of_nat d < 4294967296)%Z -> root pl <> a -> nodes <= max_certificate_nodes L ->
  (max_certificate_nodes L <= nodes -> rejected_at E start M n d k K) /\
  (nodes < max_certificate_nodes L ->
    (max_term_depth L < d -> rejected_at E start N n d k K) /\
    (d <= max_term_depth L -> passage E [] start
      (Running (after_limits a q n) (depth_frame n k K) (State (depth_store N n d) (S n))))).
  intros E a q. exact (check_depth_limits E a q (KU 32)).
Qed.

Definition checker_frame n k K := Automatic (S n)::Automatic n::Caller k::K.
Definition sum_store N n d (p : place) := (S n,Cell 0 (VPtr (Some p)))::depth_store N n d.
Definition branch_reply (ret : rv -> command) :=
  ret (RVal (VExp RUnit RStr true VUnit)) = Leave (Leave (Return (RVal (VExp RUnit RStr true VUnit)))) /\
  forall msg, ret (RVal (VExp RUnit RStr false (VStr msg))) =
    Leave (Leave (Return (RVal (VExp RUnit RStr false (VStr msg))))).

Lemma select_sum : forall E a q d ms N n k K g ps pl act count,
  lookup a N = Some (Cell g (checker_object ps pl act count)) -> a < n ->
  fetch N q = Some (enc_certificate (FarkasSum ms)) -> root q < n ->
  exists sum ret,
    let frame := sum_store N n d sum in
    branch_reply ret /\
    fetch frame (at_cell a) = Some (checker_object ps pl act count) /\
    fetch frame sum = Some (sum_input ms) /\
    passage E [] (Running (after_limits a q n) (depth_frame n k K) (State (depth_store N n d) (S n)))
      (Running (check_call (at_cell a) sum ret) (checker_frame n k K) (State frame (S (S n)))).
Proof.
  intros * Obj An Cert Qn.
  assert (Here : lookup a (depth_store N n d) = Some (Cell g (checker_object ps pl act count))).
  { unfold depth_store. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact Obj. }
  assert (Read : fetch (depth_store N n d) q = Some (enc_certificate (FarkasSum ms))).
  { unfold depth_store. rewrite NativeCxxLogic.fetch_there by lia. exact Cert. }
  pose proof (NativeCxxLogic.fetch_member _ _ F_node _ (VAlt 0 (sum_input ms)) Read eq_refl) as Node.
  assert (CellAt : exists cl, lookup (root q) (depth_store N n d) = Some cl).
  { unfold fetch in Read. destruct (lookup (root q) (depth_store N n d));[eexists;reflexivity|discriminate]. }
  destruct CellAt as (cl & Stored).
  set (sum := extend (generation cl) (NativeCxxValue.member q F_node) (PAlt 0)).
  assert (Got : fetch (depth_store N n d) sum = Some (sum_input ms)).
  { exact (NativeCxxLogic.fetch_extend _ (NativeCxxValue.member q F_node) (PAlt 0) _ _ _ Stored Node eq_refl). }
  assert (Mark : fetch (memory (born (VPtr (Some sum)) (State (depth_store N n d) (S n)))) (at_cell a)
      = Some (checker_object ps pl act count)).
  { cbn [born memory next]. rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell];lia).
    exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Here). }
  exists sum. eexists. split;[|split;[exact Mark|split]].
  3: { expose_source.
  eapply pass_load;[exact Node|reflexivity|reflexivity|expose_source].
  assert (Live : current (NativeCxxValue.member q F_node) cl = true).
  { unfold fetch in Read. rewrite Stored in Read.
    destruct (current q cl) eqn:Now;[exact Now|discriminate]. }
  eapply pass_part;[exact Stored|exact Live|expose_source].
  apply pass_begin. expose_source.
  do 3 (eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source]).
  eapply pass_peek;[exact Mark|reflexivity|expose_source].
  apply resting. }
  - split;[reflexivity|intros;reflexivity].
  - unfold sum_store. rewrite NativeCxxLogic.fetch_there;[exact Got|].
    change (root q <> S n).
    lia.
Qed.

Lemma leave_branch : forall E N n d p ret k K f act ms result,
  branch_reply ret -> contradiction_answer act ms result ->
  passage E [] (ends ret (checker_frame n k K) (State (sum_store N n d p) f) result)
    (ends k K (State N f) result).
Proof.
  intros * [Yes No] Good. unfold checker_frame,sum_store,depth_store.
  destruct result as [v|e];cbn [ends].
  - assert (Reply : ret v = Leave (Leave (Return v))).
    { destruct Good as [[_ ->]|[text ->]];[exact Yes|apply No]. }
    rewrite Reply. do 2 apply pass_leave. step_control. apply resting.
  - do 2 apply pass_drop.
    refine (crossing E _ (Action Unwind) _ _ [] _ _ _);[exact I|intros;reflexivity|apply resting].
Qed.

Local Abbreviation actual_plan i := (turn (actual i)).
Local Abbreviation charged := NativeUnrTableStack.charged.
Local Abbreviation reached i := (reaches drawing reply event count (stepping i)).

Lemma response_below : forall i tau own h k K M f answer,
  client_at i (response_point (actual i) tau own h k K answer 0)
    (tau,ends k K (State M f) answer) -> NativeCxxLogic.below f M.
Proof.
  intros * ([_ Seen] & _). destruct answer;cbn [response_point ends snd] in Seen.
  all: eapply NativeUnrTableBuilder.caller_below with (E := actual i) (own := own) (h := h);
       [inversion Seen;assumption|inversion Seen;reflexivity].
Qed.

Lemma rejected_walk : forall i sigma own h k K c M n N d,
  let start := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in
  client_at i first start -> rejected_at (actual i) (snd start) N n d k K ->
  exists full held f result events,
    let target := (sigma,ends k K (State N f) result) in
    let final := response_point (actual i) sigma own held k K result 0 in
    (forall v, result = Normal v -> rejected_text v) /\
    charged (actual i) result (requests full) /\
    requests events = requests full /\
    (forall a cq before, terms_run a cq before first events before final) /\
    through_call i start (table_reply i (actual_plan i)) full target /\ client_at i final target /\
    walk NativeUnrBufferEndpoint.point event non_table_step first events final /\ n < f.
Proof.
  intros * Client (cmd & Run & Fail).
  set (F := depth_frame n k K).
  set (S0 := depth_store N n d).
  set (ret := fun v => branch_cont (CReturn v)).
  destruct (diagnostic_return i sigma own h c K M n S0 F branch_cont rejected_text cmd (S n)
    Client Run Fail) as (es & saved & f & result & Path & Text & At & Paid & Last & Good).
  assert (Grew : n < f).
  { pose proof (response_below i sigma own saved ret F S0 f result At) as Low.
    exact (Low n (Cell 0 (V_index d)) ltac:(unfold S0,depth_store;cbn [lookup];now rewrite Nat.eqb_refl)). }
  assert (Exit : passage (actual i) [] (ends ret F (State S0 f) result) (ends k K (State N f) result)).
  { unfold F,depth_frame,S0,depth_store. destruct result as [v|e];cbn [ends].
    - apply pass_leave. step_control. apply resting.
    - apply pass_drop.
      refine (crossing _ _ (Action Unwind) _ _ [] _ _ _);[exact I|intros;reflexivity|apply resting]. }
  destruct (response_progress i start es (actual_plan i) sigma own saved ret F S0 f result
    k K (State N f) result [] Text At Exit) as (post & events & held & Free & Fee & Walk & Ended & AtEnd).
  exists (es ++ post),held,f,result,(es ++ events). split;[intros v Eq;subst result;exact Good|]. split.
  - intros e Bad Lost. destruct (Paid e Bad Lost) as (op & j & ns & Present & Serve).
    exists op,j,ns. split;[|exact Serve].
    unfold requests. rewrite flat_map_app. apply in_or_app. now left.
  - split;[exact (charges_app _ _ _ _ eq_refl (eq_trans Fee (eq_sym Free)))|].
    split;[|exact (conj Ended (conj AtEnd (conj (walks_together _ _ _ Path _ _ Walk) Grew)))]. intros a cq before.
    exact (terms_join _ _ _ _ _ _ _ _ _ _ (terms_client _ _ _ _ _ _ Path) (terms_client _ _ _ _ _ _ Walk)).
Qed.

Lemma rejected_check : forall i sigma own h k K c M n N d,
  let start := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in
  client_at i first start -> rejected_at (actual i) (snd start) N n d k K ->
  exists full held f result events,
    let target := (sigma,ends k K (State N f) result) in
    let final := response_point (actual i) sigma own held k K result 0 in
    (forall v, result = Normal v -> rejected_text v) /\
    charged (actual i) result (requests full) /\
    requests events = requests full /\
    (forall a cq before, terms_run a cq before first events before final) /\
    through_call i start (table_reply i (actual_plan i)) full target /\ client_at i final target.
Proof.
  intros * Client Fail.
  destruct (rejected_walk _ _ _ _ _ _ _ _ _ _ _ Client Fail)
    as (full & held & f & result & events & Bad & Paid & Same & Untouched & Text & At & _).
  exists full,held,f,result,events. exact (conj Bad (conj Paid (conj Same (conj Untouched (conj Text At))))).
Qed.

(* Share the exact cost and depth checks on the route to #317. *)
Lemma enter_farkas : forall i sigma own h k K M0 M n a q g ps pl act nodes L kind d ms,
  let c := depth_call a q kind d k in
  let start := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in
  let N := counted_store M a g ps pl act nodes in
  client_at i first start ->
  let memory_after := if nodes <? max_certificate_nodes L then N else M in
  NativeCxxLogic.extends M0 M -> NativeCxxLogic.below a M0 ->
  lookup a M = Some (Cell g (checker_object ps pl act nodes)) ->
  fetch M0 pl = Some (enc_limits L) -> limits_fit L ->
  fetch M0 q = Some (enc_certificate (FarkasSum ms)) ->
  nodes <= max_certificate_nodes L -> (Z.of_nat d < 4294967296)%Z ->
  ((nodes < max_certificate_nodes L -> d <= max_term_depth L -> False) /\
   rejected_at (actual i) (snd start) memory_after n d k K) \/
  (memory_after = N /\ exists p ret pre live,
   let store := sum_store N n d p in
   let cmd := check_call (at_cell a) p ret in
   let F := checker_frame n k K in
   let dest := (sigma,Running cmd F (State store (S (S n)))) in
   branch_reply ret /\
   fetch store (at_cell a) = Some (checker_object ps pl act (S nodes)) /\
   fetch store p = Some (sum_input ms) /\
   through_call i start (table_reply i (actual_plan i)) pre dest /\
   walk NativeUnrBufferEndpoint.point event non_table_step first pre (at_host i sigma own live cmd F) /\
   keeps_hidden own h live /\ client_at i (at_host i sigma own live cmd F) dest).
Proof.
  intros * Client memory_after Ext Below Obj Limits Fits Cert Count Safe.
  pose proof (running_below _ _ _ _ _ _ _ _ Client) as Low.
  destruct (check_depth_limits (actual i) a q kind d (FarkasSum ms) M n k K g ps pl act nodes L Low Obj
    (NativeCxxLogic.fetch_extends _ _ _ _ Limits Ext) Fits (NativeCxxLogic.fetch_extends _ _ _ _ Cert Ext)
    Safe (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Limits Below)) Count) as [Full Open].
  destruct (le_lt_dec (max_certificate_nodes L) nodes) as [No|Room].
  { left;split;[lia|]. unfold memory_after. rewrite (proj2 (Nat.ltb_ge _ _) No). apply Full, No. }
  destruct (Open Room) as [TooDeep Passed].
  assert (Stored : memory_after = N)
    by (unfold memory_after;now rewrite (proj2 (Nat.ltb_lt _ _) Room)).
  destruct (le_lt_dec d (max_term_depth L)) as [Depth|Deep].
  2: { left;split;[lia|]. rewrite Stored. apply TooDeep,Deep. }
  right. split;[exact Stored|].
  assert (Keep : NativeCxxLogic.extends M0 N).
  { exact (NativeCxxFrames.extends_update _ _ _ _ _ _ Ext Below (le_n _) Obj). }
  pose proof (Low _ _ Obj) as An.
  destruct (select_sum (actual i) a q d ms N n k K g ps pl act (S nodes)
    (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Obj) An (NativeCxxLogic.fetch_extends _ _ _ _ Cert Keep)
    (Nat.lt_trans _ _ _ (NativeCxxLogic.fetch_root _ _ _ _ Cert Below) An))
    as (p & ret & Reply & Pc & Sum & Part).
  pose proof (passage_join _ [] _ _ [] _ (Passed Depth) Part) as Entry.
  set (F := checker_frame n k K).
  set (store := sum_store N n d p).
  set (cmd := check_call (at_cell a) p ret).
  destruct (Entry (actual_plan i)) as (pre & Steps & Price).
  assert (Done : through_call i start (table_reply i (actual_plan i)) pre
      (sigma,Running cmd F (State store (S (S n))))).
  { apply keep_course;[exact (trace_course _ _ _ _ _ Steps sigma)|intros [Lost|Lost];discriminate]. }
  replace (NativeCxxOrderBridge.turning (actual i) (actual_plan i)) with (actual i) in Steps
    by (generalize (actual i);intros [];reflexivity).
  destruct (NativeUnrTablePathSingleton.trace_client i sigma own h _ _ _ Steps I Client)
    as (live & Move & Hidden & Seen).
  exists p,ret,pre,live.
  exact (conj Reply (conj Pc (conj Sum (conj Done (conj Move (conj Hidden Seen)))))).
Qed.

(* Use the same caller heap and certificate as NativeKernelRefutes.check_at. *)
Theorem checked_farkas : forall i init old sigma own h k K M0 M n a q g ps pl act nodes L d ms,
  let c := check_node a q d k in
  let start := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in
  let N := counted_store M a g ps pl act nodes in
  ready i -> reached i old (begun i init) start -> NativeUnrBufferEndpoint.observes i first start ->
  let memory_after := if nodes <? max_certificate_nodes L then N else M in
  NativeCxxLogic.extends M0 M -> NativeCxxLogic.below a M0 ->
  lookup a M = Some (Cell g (checker_object ps pl act nodes)) ->
  fetch M0 pl = Some (enc_limits L) -> limits_fit L ->
  fetch M0 q = Some (enc_certificate (FarkasSum ms)) -> fits_certificate (FarkasSum ms) ->
  every constraint_fits act -> fits_size (List.length act) ->
  nodes <= max_certificate_nodes L -> (Z.of_nat d < 4294967296)%Z ->
  exists full held f result events st,
    let target := (sigma,ends k K (State memory_after f) result) in
    let final := response_point (actual i) sigma own held k K result 0 in
    (forall s v, result = Normal v -> NativeKernelRefutes.answers s act (FarkasSum ms) v) /\
    (nodes < max_certificate_nodes L -> d <= max_term_depth L -> ms <> [] ->
      exists t ks, natural_table T_terms st 0 0 t ks /\ table_gone (actual i) st 0 t result) /\
    terms_run (S (S n)) 0 (sum_table h (S (S n))) first events st final /\
    charged (actual i) result (requests full) /\
    resumed_trace i init old start first (actual_plan i) full sigma own held k K memory_after f result events /\
    Host.returns_to i (Host.outside false (stored_at (at_cell (S (S n))) 0 (sum_table h (S (S n)))) first)
      events (stored_at (at_cell (S (S n))) 0 st) final target /\
    through_call i start (table_reply i (actual_plan i)) full target /\ client_at i final target.
Proof.
  intros * Ready Past (_ & Owed & Fit & Raw & Track) memory_after Ext Below Obj Limits Fits Cert [Size All] Valid Len Count Safe.
  assert (Client : client_at i first start) by exact (conj Raw (conj Track I)).
  destruct (enter_farkas i sigma own h k K M0 M n a q g ps pl act nodes L (KU 32) d ms
    Client Ext Below Obj Limits Fits Cert Count Safe)
    as [[Blocked Fail]|[Stored (p & ret & pre & live & Reply & Pc & Sum & Done & Move & Hidden & Seen)]].
  {
    destruct (rejected_check _ _ _ _ _ _ _ _ _ _ _ Client Fail)
      as (full & held & f & result & events & Bad & Paid & Same & Untouched & Text & At).
    specialize (Untouched (S (S n)) 0 (sum_table h (S (S n)))).
    exists full,held,f,result,events,(sum_table h (S (S n))). split;[intros s v Eq;right;exact (Bad v Eq)|].
    split;[intros Room Depth;exact (False_rect _ (Blocked Room Depth))|].
    pose proof (resume_equal_requests i init old start first (actual_plan i) full sigma own held k K
      memory_after f result events Ready Owed Fit Past (proj1 Untouched) Same Text At Paid) as Resume.
    split;[exact Untouched|]. split;[exact Paid|]. split;[exact Resume|]. split;[|exact (conj Text At)].
    eapply Host.resumed_run;[exact Ready|exact Resume|exact (proj2 Untouched)]. }
  change (memory_after = N) in Stored. rewrite Stored.
  set (F := checker_frame n k K).
  set (store := sum_store N n d p).
  set (cmd := check_call (at_cell a) p ret).
  pose proof (contradiction_invoked i sigma own live store (S (S n)) (at_cell a) p ps pl act (S nodes)
    ms ret F Pc Sum Valid Len Size All Seen) as Mid.
  destruct (before_contradiction i sigma own store ret F act ms 0 (S (S n))
    (sum_table live (S (S n))) (sum_table live (S (S n))) first start _ _ pre pre
    (terms_client _ _ _ _ _ _ Move) eq_refl Done Mid)
    as (es & events & after & f & result & st & Good & Gone & Active & Paid & Path & Same & Run & At).
  destruct (response_progress i start es (actual_plan i) sigma own after ret F store f result
    k K (State N f) result [] Run At
    (leave_branch _ _ _ _ _ _ _ _ _ _ _ _ Reply Good))
    as (post & last & held & Free & Fee & Walk & Ended & AtEnd).
  exists (es ++ post),held,f,result,(events ++ last),st. split.
  - intros s v Eq. subst result. destruct Good as [[Ok ->]|[text ->]].
    + left. exists VUnit. split;[reflexivity|exact (native_farkas_refines _ _ Ok)].
    + right. now exists text.
  - split;[intros _ _;exact Gone|].
    assert (Whole : terms_run (S (S n)) 0 (sum_table h (S (S n))) first (events ++ last) st
      (response_point (actual i) sigma own held k K result 0)).
    { assert (SameSite : stored_at (at_cell (S (S n))) 0 (sum_table h (S (S n))) =
        stored_at (at_cell (S (S n))) 0 (sum_table live (S (S n)))).
      { unfold stored_at,sum_table. cbn [placed blocks operation asked autos]. now rewrite (proj1 Hidden). }
      unfold terms_run. rewrite SameSite.
      exact (terms_join _ _ _ _ _ _ _ _ _ _ Active (terms_client _ _ _ _ _ _ Walk)). }
    assert (Charge : charged (actual i) result (requests (es ++ post))).
    { intros e Bad Fail. destruct (Paid e Bad Fail) as (op & j & ns & Present & Serve).
      exists op,j,ns. split;[|exact Serve].
      unfold requests. rewrite flat_map_app. apply in_or_app. now left. }
    pose proof (resume_equal_requests i init old start first (actual_plan i) (es ++ post) sigma own held k K
      N f result (events ++ last) Ready Owed Fit Past (proj1 Whole) (charges_app _ _ _ _ Same (eq_trans Fee (eq_sym Free)))
      Ended AtEnd Charge) as Resume.
    split;[exact Whole|]. split;[exact Charge|]. split;[exact Resume|]. split;[|exact (conj Ended AtEnd)].
    eapply Host.resumed_run;[exact Ready|exact Resume|exact (proj2 Whole)].
Qed.
