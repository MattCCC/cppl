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
From CppL Require Import NativeUnrTableCheckDescend.
From CppL Require Import NativeUnrTableBuildBoundsReturn NativeUnrTablePathConvertScope.
From CppL Require NativeCxxFrames NativeKernelLogic.
From CppL Require Import NativeUnrTablePathWrapPush.

Definition case_object j l r := VObj C_DisjunctionCases
  [(F_disjunction,V_index j);(F_first,box (enc_certificate l));(F_second,box (enc_certificate r))].
Definition case_slot q cl := extend (generation cl) (NativeCxxValue.member q F_node) (PAlt 2).

Definition boxed_at p c := extend (generation c) (NativeCxxValue.member p F_own) POwn.
Lemma pass_box : forall E M n p c v k K,
  fetch M p = Some (box v) -> lookup (root p) M = Some c ->
  passage E [] (Running (Invoke 15 [RLoc p] k) K (State M n))
    (Running (k (RLoc (boxed_at p c))) K (State M n)).
Proof.
  intros * Get At.
  pose proof (NativeCxxLogic.fetch_member _ _ F_own _ (VUniq (Some v)) Get eq_refl) as U.
  assert (Live : current p c = true).
  { unfold fetch in Get. rewrite At in Get. destruct (current p c);[reflexivity|discriminate]. }
  nested_call. expose_source.
  eapply pass_peek;[exact Get|reflexivity|expose_source].
  nested_call. expose_source.
  do 3 (eapply pass_load;[exact U|reflexivity|reflexivity|expose_source]).
  eapply pass_part;[exact At|exact Live|expose_source].
  step_control. expose_source. step_control. apply resting.
Qed.

(* A parameter copy can allocate and a move can change its source.
   In either case both other operands must allow the same reads on
   either side of that step, including when a copy refuses. *)
Lemma prepared_argument : forall E M N n f rs (o p q : NativeUnrLibrary.operand)
    r u v A (fn : list rv -> NativeUnrLibrary.prog A) k K,
  (forall c, passage E rs (Running (act o c) K (State M (S n))) (ends c K (State N f) r)) ->
  (forall H j, H = M \/ H = N -> reads_argument E K (State H j) p u) ->
  (forall H j, H = M \/ H = N -> reads_argument E K (State H j) q v) ->
  passage E rs
    (Running (Choose (fun i => in_any_order i [o;p;q] fn k)) K (State M n))
    (ends (fun w => fn [w;u;v] k) K (State N f) r).
Proof.
  intros * Copy Get Bound. apply pass_order. intro digit.
  NativeUnrTablePathWrapPush.factory_permutation digit.
  all: cbn [tick memory next].
  all: repeat first
    [eapply (passage_join E [] _ _ _ _ (Get M (S n) (or_introl eq_refl) _))
    |eapply (passage_join E [] _ _ _ _ (Bound M (S n) (or_introl eq_refl) _))].
  all: rewrite <- (app_nil_r rs);eapply (passage_join E rs _ _ [] _ (Copy _)).
  all: destruct r;cbn [ends];try apply resting.
  all: repeat first
    [eapply (passage_join E [] _ _ _ _ (Get N f (or_intror eq_refl) _))
    |eapply (passage_join E [] _ _ _ _ (Bound N f (or_intror eq_refl) _))].
  all: apply resting.
Qed.

(* Exactly the first parameter can allocate. Both other arguments read
   the same values before and after that request. A refusal aborts the
   group at the actual position of the copy. *)
Lemma copied_argument : forall E M n f rs (o p q : NativeUnrLibrary.operand)
    r u v A (fn : list rv -> NativeUnrLibrary.prog A) k K,
  (forall c, passage E rs (Running (act o c) K (State M (S n))) (ends c K (State M f) r)) ->
  (forall j, reads_argument E K (State M j) p u) ->
  (forall j, reads_argument E K (State M j) q v) ->
  passage E rs
    (Running (Choose (fun i => in_any_order i [o;p;q] fn k)) K (State M n))
    (ends (fun w => fn [w;u;v] k) K (State M f) r).
Proof.
  intros * Copy Get Bound.
  apply (prepared_argument E M M n f rs o p q r u v A fn k K Copy);
    intros H j [-> | ->];auto.
Qed.

Local Abbreviation marks := NativeUnrRun.kernel_marks.
Definition case_members ps cs j := extend (generation cs) (NativeCxxValue.member ps F_disjunctions) (PIdx j).
Definition cases_env a q n cases rows :=
  [("members",LRef RAny rows);("cases",LRef RAny cases);
   ("depth",LObj (RInt (KU 32)) (at_cell n));
   ("certificate",LRef (RClass C_ArithmeticCertificate) q);("this",checker (at_cell a))].
Definition case_args a q n cases rows (later : bool) :=
  let env := cases_env a q n cases rows in
  let args := [EIndex (EId "members" []) (EInt (if later then 1 else 0)%Z SufNone);
    EUn UDeref (EMember (EId "cases" []) (if later then "second" else "first")); EId "depth" []] in
  NativeUnrSource.machine_prepared kernel_layout marks None 0
    (map argument_mode (combine
      [(false,Some (RClass C_LinearConstraint));(true,Some (RClass C_ArithmeticCertificate));
         (false,Some (RInt (KU 32)))] args))
    (NativeUnrSource.roles_in (NativeUnrSource.drops_self env)
      (NativeUnrSource.rests kernel_names kernel_global kernel_layout kernel_tables checker_scope env)
      (NativeUnrSource.eval kernel_names kernel_global kernel_layout kernel_tables marks checker_scope env) args).
Definition case_invoke a q n cases rows later k :=
  Choose (fun digit => in_any_order digit (case_args a q n cases rows later)
    (NativeUnrSource.call_member C_Checker 316 (RLoc (at_cell a))) k).

Definition case_cost n m :=
  if owns_storage (enc_constraint m) then [(S n,0,copy_needs (enc_constraint m))] else [].
Definition case_time n m := if owns_storage (enc_constraint m) then S (S n) else S n.
Definition case_charge E n m :=
  if owns_storage (enc_constraint m) then serve E (S n) 0 (copy_needs (enc_constraint m)) else None.
Definition case_result E n m :=
  match case_charge E n m with Some e => Thrown e | None => Normal (RVal (enc_constraint m)) end.
Definition branch_child cases cc (later : bool) :=
  boxed_at (NativeCxxValue.member cases (if later then F_second else F_first)) cc.

Lemma prepare_case : forall E M n a q cases rows f k K j l r m0 m1 cc cr d (later : bool) g ps pl act count,
  let m := if later then m1 else m0 in let child := branch_child cases cc later in
  fetch M cases = Some (case_object j l r) -> lookup (root cases) M = Some cc ->
  fetch M rows = Some (enc_disjunction (m0,m1)) -> lookup (root rows) M = Some cr -> current rows cr = true ->
  NativeCxxValue.path rows <> [] -> fetch M (at_cell n) = Some (V_index d) -> (Z.of_nat d < 4294967296)%Z ->
  lookup a M = Some (Cell g (checker_object ps pl act count)) ->
  passage E (case_cost f m)
    (Running (case_invoke a q n cases rows later k) K (State M f))
    (match case_charge E f m with
     | Some e => Unwound e K (State M (case_time f m))
     | None => Running (descend_call a m child d k) K (State M (case_time f m))
     end).
Proof.
  intros * Cases Ec Rows Er Now Inside Dep D Obj.
  pose proof (NativeCxxLogic.fetch_member _ _ F_first _ (box (enc_certificate l)) Cases eq_refl) as L.
  pose proof (NativeCxxLogic.fetch_member _ _ F_second _ (box (enc_certificate r)) Cases eq_refl) as R.
  set (fn := NativeUnrSource.call_member C_Checker 316 (RLoc (at_cell a))).
  rewrite <- (app_nil_r (case_cost f m)).
  refine (passage_join E (case_cost f m) _
    (ends (fun v => fn [v;RLoc child;RVal (V_index d)] k) K (State M (case_time f m)) (case_result E f m))
    [] _ _ _).
  2: { unfold case_result. destruct (case_charge E f m);cbn [ends];[apply resting|].
       unfold fn. expose_source.
       eapply pass_peek;[exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Obj)|reflexivity|expose_source]. apply resting. }
  destruct later; unfold case_invoke; eapply (copied_argument E M f (case_time f m) (case_cost f m) _ _ _
    (case_result E f m) (RLoc child) (RVal (V_index d)) _ fn k K).
  2,5: intros h c;expose_source.
  2: eapply pass_load;[exact R|reflexivity|reflexivity|expose_source];
     exact (pass_box E M h _ cc _ c K R Ec).
  2: eapply pass_load;[exact L|reflexivity|reflexivity|expose_source];
     exact (pass_box E M h _ cc _ c K L Ec).
  2,4: intros h c;expose_source;
    eapply pass_load;[exact Dep|reflexivity|reflexivity|expose_source];
    rewrite NativeCxxInteger.convert_in_kind by (apply andb_true_iff;split;[apply Z.leb_le;lia|apply Z.ltb_lt;exact D]);
    apply resting.
  all: intro c;expose_source;
    change (NativeUnrSource.object_class marks _ _ _) with (@None string);expose_source;
    change (NativeUnrMarks.table_here marks _ _) with false;expose_source;
    do 2 (eapply pass_inside_load;[exact Rows|reflexivity|exact Inside|expose_source]);
    eapply pass_part;[exact Er|exact Now|expose_source].
  1: eapply pass_load;[exact (NativeCxxLogic.fetch_extend _ _ (PIdx 1) _ (enc_constraint m1) _ Er Rows eq_refl)|reflexivity|reflexivity|].
  2: eapply pass_load;[exact (NativeCxxLogic.fetch_extend _ _ (PIdx 0) _ (enc_constraint m0) _ Er Rows eq_refl)|reflexivity|reflexivity|].
  all: assert (Copies : NativeCxxValue.copying (enc_constraint m) = CopyOk) by apply NativeKernelRefutes.constraint_copies.
  all: cbv beta; unfold copy at 1;fold m; rewrite Copies.
  all: unfold case_result,case_charge,case_time,case_cost;destruct (owns_storage (enc_constraint m));expose_source.
  2,4: apply resting.
  all: apply pass_acquire;cbn [next];destruct (serve _ _ 0 _);[apply resting|expose_source;apply resting].
Qed.

Definition case_return E a q n d cases rows k K ret :=
  exists second,
    (forall M f w, passage E []
      (Running (ret (RVal (VExp RUnit RStr true w))) (depth_frame n k K) (State (depth_store M n d) f))
      (Running (case_invoke a q n cases rows true second) (depth_frame n k K)
        (State (depth_store M n d) (S f)))) /\
    (forall M f text, let bad := RVal (VExp RUnit RStr false (VStr text)) in
      passage E [] (Running (ret bad) (depth_frame n k K) (State (depth_store M n d) f))
        (Running (k bad) K (State M (S f)))) /\
    forall ok z, let r := RVal (VExp RUnit RStr ok z) in second r = Leave (Return r).

Definition after_cases n := S (S (S (S n))).
Lemma case_selection : forall E M n a q k K g ps pl act count d j l r sys v cc cs,
  let N := depth_store M n d in let F := depth_frame n k K in
  let cases := case_slot q cc in let rows := case_members ps cs j in
  let start := Running (after_limits a q n) F (State N (S n)) in
  lookup a M = Some (Cell g (checker_object ps pl act count)) -> a < n ->
  fetch M q = Some (enc_certificate (DisjunctionCases j l r)) -> root q < n ->
  fetch M ps = Some v -> root ps < n -> system_object sys v -> system_fits sys ->
  fits_index j -> lookup (root q) M = Some cc -> lookup (root ps) M = Some cs ->
  (exists rs f answer, n < f /\ passage E rs start (ends k K (State M f) answer) /\
    (forall y, answer = Normal y -> rejected_text y)) \/
  (j < List.length (disjunctions sys) /\ exists ret,
    passage E [] start (Running (case_invoke a q n cases rows false ret) F (State N (after_cases n))) /\
    case_return E a q n d cases rows k K ret).
Proof.
  intros * Obj An Cert Qn Sys Ps Shape Fits Bound At Em.
  assert (Read : fetch (depth_store M n d) q = Some (enc_certificate (DisjunctionCases j l r))).
  { unfold depth_store. rewrite NativeCxxLogic.fetch_there by lia. exact Cert. }
  pose proof (NativeCxxLogic.fetch_member _ _ F_node _ (VAlt 2 (case_object j l r)) Read eq_refl) as Node.
  assert (Stored : lookup (root q) N = Some cc).
  { unfold N,depth_store. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact At. }
  assert (Live : current q cc = true).
  { unfold fetch in Cert. rewrite At in Cert. destruct (current q cc);[reflexivity|discriminate]. }
  assert (Entry : lookup (root ps) N = Some cs).
  { unfold N,depth_store. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact Em. }
  assert (Current : current ps cs = true).
  { unfold fetch in Sys. rewrite Em in Sys. destruct (current ps cs);[reflexivity|discriminate]. }
  assert (Case : fetch (depth_store M n d) (case_slot q cc) = Some (case_object j l r)).
  { exact (NativeCxxLogic.fetch_extend _ (NativeCxxValue.member q F_node) (PAlt 2) _ _ _ Stored Node eq_refl). }
  pose proof (NativeCxxLogic.fetch_member _ _ F_disjunction _ (V_index j) Case eq_refl) as Index.
  assert (Here : lookup a (depth_store M n d) = Some (Cell g (checker_object ps pl act count))).
  { unfold depth_store. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact Obj. }
  pose proof (NativeCxxHeapLogic.fetch_cell _ _ _ _ Here) as Pc.
  pose proof (NativeCxxLogic.fetch_member _ _ F_system_ _ (VRef ps) Pc eq_refl) as Ref.
  destruct Shape as (vs & Len & ->).
  pose proof (NativeCxxLogic.fetch_member _ _ F_disjunctions _
    (VVec (RVec (RClass C_LinearConstraint)) (map enc_disjunction (disjunctions sys))) Sys eq_refl) as Ds.
  assert (Rows : fetch (depth_store M n d) (NativeCxxValue.member ps F_disjunctions) =
    Some (VVec (RVec (RClass C_LinearConstraint)) (map enc_disjunction (disjunctions sys)))).
  { unfold depth_store. rewrite NativeCxxLogic.fetch_there by (cbn [root NativeCxxValue.member];lia). exact Ds. }
  cut (exists c, passage E [] start (Running c F (State N (after_cases n))) /\
    ((exists rs f answer, n < f /\ passage E rs (Running c F (State N (after_cases n)))
       (ends k K (State M f) answer) /\ (forall y, answer = Normal y -> rejected_text y)) \/
     (j < List.length (disjunctions sys) /\ exists ret,
       passage E [] (Running c F (State N (after_cases n)))
         (Running (case_invoke a q n cases rows false ret) F (State N (after_cases n))) /\
       case_return E a q n d cases rows k K ret))).
  { intros (c & Pre & [(rs & f & answer & Grew & Leave & Fail)|(Inside & ret & More & Next)]).
    - left. exists rs,f,answer. exact (conj Grew (conj (passage_join E [] _ _ _ _ Pre Leave) Fail)).
    - right. split;[exact Inside|]. exists ret. exact (conj (passage_join E [] _ _ _ _ Pre More) Next). }
  eexists. split.
  { unfold start. expose_source.
  eapply pass_load;[exact Node|reflexivity|reflexivity|expose_source].
  apply pass_begin. expose_source.
  eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  apply pass_leave. expose_source.
  eapply pass_load;[exact Node|reflexivity|reflexivity|expose_source].
  apply pass_begin. expose_source.
  eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  apply pass_leave. expose_source.
  eapply pass_load;[exact Node|reflexivity|reflexivity|expose_source].
  eapply pass_part;[exact Stored|exact Live|expose_source].
  apply pass_order. intro ticket. binary_arguments. expose_source. apply pass_remember. expose_source.
  eapply pass_peek;[exact Ref|reflexivity|expose_source].
  change (NativeUnrMarks.table_here NativeUnrRun.kernel_marks _ _) with false. expose_source.
  eapply pass_inside_load;[exact Rows|reflexivity|cbn [NativeCxxValue.member NativeCxxValue.path];
    destruct (NativeCxxValue.path ps);discriminate|expose_source].
  apply pass_unchanged;[reflexivity|expose_source].
  eapply pass_load;[exact Index|reflexivity|reflexivity|expose_source].
  pose proof Fits as (_ & _ & _ & Length & Valid).
  assert (Safe : fits_size j) by (unfold fits_size;unfold fits_index in Bound;lia).
  change (Z.max 32 64) with 64%Z.
  rewrite length_map,(size_converted _ Length),(size_converted _ Safe). apply resting. }
  destruct (Z.of_nat (List.length (disjunctions sys)) <=? Z.of_nat j)%Z eqn:G.
  { left.
    set (ds := [Text (String.length "the certificate names a disjunction the system does not have")]).
    exists [(after_cases n,0,ds)],(S (after_cases n)).
    destruct (serve E (after_cases n) 0 ds) as [e|] eqn:Serve.
    - exists (Thrown e). split;[unfold after_cases;lia|]. split;[|intros;discriminate].
      expose_source. apply pass_acquire. cbn [next]. rewrite Serve. apply pass_drop.
      refine (crossing _ _ (Action Unwind) _ _ _ _ _ _);[exact I|intros;reflexivity|apply resting].
    - exists (Normal (RVal (VExp RUnit RStr false (VStr "the certificate names a disjunction the system does not have")))).
      split;[unfold after_cases;lia|]. split;[|intros y Eq;injection Eq as <-;eexists;reflexivity].
      expose_source. apply pass_acquire. cbn [next]. rewrite Serve. expose_source. apply pass_leave. expose_source. step_control. apply resting. }
  right. assert (Inside : j < List.length (disjunctions sys)) by (apply Z.leb_gt in G;lia).
  split;[exact Inside|]. eexists. split.
  { expose_source.
  eapply pass_peek;[exact Ref|reflexivity|expose_source].
  change (NativeUnrMarks.table_here NativeUnrRun.kernel_marks _ _) with false. expose_source.
  eapply pass_inside_load;[exact Rows|reflexivity|cbn [NativeCxxValue.member NativeCxxValue.path];
    destruct (NativeCxxValue.path ps);discriminate|expose_source].
  eapply pass_load;[exact Index|reflexivity|reflexivity|expose_source].
  rewrite NativeKernelContradiction.index_value_unsigned by lia. rewrite Nat2Z.id. expose_source.
  eapply pass_inside_load;[exact Rows|reflexivity|cbn [NativeCxxValue.member NativeCxxValue.path];
    destruct (NativeCxxValue.path ps);discriminate|].
  cbn beta iota. rewrite length_map,(proj2 (Nat.ltb_lt _ _) Inside). expose_source.
  eapply pass_part;[exact Entry|exact Current|expose_source]. apply resting. }
  unfold case_return. eexists. split.
  { intros B t w. expose_source. apply pass_begin. expose_source.
    eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
    apply pass_leave. expose_source. apply resting. }
  split;[|intros [] z;reflexivity].
  intros B t msg. cbv zeta. expose_source. apply pass_begin. expose_source.
  eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  change (NativeUnrMarks.given_here NativeUnrRun.kernel_marks _ _) with false. expose_source.
  eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  do 2 (apply pass_leave;expose_source). step_control. apply resting.
Qed.

Lemma recursive_limits_with_result (concrete : bool) : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall pre post x tau own h k K M0 a q g ps pl act nodes L kind d sys cert dest,
  let c := depth_call a q kind d k in let first := at_host i tau own h c K in
  let n := next (src own h) in let M := memory (src own h) in
  let N := counted_store M a g ps pl act nodes in
  es = pre ++ post -> runs (initial i init) pre x -> on_client x first -> runs x post z ->
  calling (snd z) = Some dest ->
  NativeCxxLogic.extends M0 M -> NativeCxxLogic.below a M0 ->
  lookup a M = Some (Cell g (checker_object ps pl act nodes)) ->
  fetch M0 pl = Some (enc_limits L) -> limits_fit L ->
  fetch M0 q = Some (enc_certificate cert) ->
  nodes <= max_certificate_nodes L -> (Z.of_nat d < 4294967296)%Z ->
  checker_return_with_result concrete i tau own x post z k K M n a ps pl act L sys act cert \/
  (exists flag st,
    snd x = (A.outside flag st first,0) /\ client_at i first (tau,Running c K (State M n)) /\
    a < n /\ S nodes <= max_certificate_nodes L /\ NativeCxxLogic.extends M0 N /\
    lookup a N = Some (Cell g (checker_object ps pl act (S nodes))) /\
    passage (actual i) [] (Running c K (State M n))
      (Running (after_limits a q n) (depth_frame n k K) (State (depth_store N n d) (S n)))).
Proof.
  intros * Ready Ow Fit Earlier. intros * Split Start At Tail Call Ext Below Obj Limits Fits Cert Count Safe.
  assert (Bound : List.length pre <= List.length es) by (rewrite Split,length_app;lia).
  destruct (checking_client i init pre x Ready Ow Fit (prior_dispatch _ _ _ _ Earlier Bound)
    tau own h 315 [RLoc (at_cell a);RLoc q;RVal (VInt kind (Z.of_nat d))] k K Start At)
    as [(flag & site & Frame) Seen].
  pose proof (running_below i tau own h c K M n Seen) as Low.
  assert (Reject : forall used, used <= max_certificate_nodes L ->
    rejected_at (actual i) (Running c K (State M n))
      (update a (Cell g (checker_object ps pl act used)) M) n d k K ->
    checker_return_with_result concrete i tau own x post z k K M n a ps pl act L sys act cert).
  { intros used Good Fail.
    destruct (rejected_walk i tau own h k K c M n _ d Seen Fail)
      as (full & out & f & answer & events & Text & Price & Cost & _ & _ & Done & Walk & Later).
    destruct (to_next_call _ _ _ Walk _ _ _ _ Tail At Call)
      as (y & rest & Cut & Trace & After & There).
    exists events,y,rest,out,f,answer,(Cell g (checker_object ps pl act used)).
    split;[exact Cut|]. split;[exact Trace|]. split;[exact After|].
    split;[exact (proj2 (client_gap _ _ _ Walk _ _ _ _ Frame Trace))|].
    split;[exact Done|]. split;[exact Later|]. intros v Eq. split.
    - exists g,used. exact (conj eq_refl Good).
    - right. exact (Text v Eq). }
  destruct (check_depth_limits (actual i) a q kind d cert M n k K g ps pl act nodes L
    Low Obj (NativeCxxLogic.fetch_extends _ _ _ _ Limits Ext) Fits
    (NativeCxxLogic.fetch_extends _ _ _ _ Cert Ext) Safe
    (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Limits Below)) Count) as [Full Check].
  destruct (Nat.lt_ge_cases nodes (max_certificate_nodes L)) as [Room|No].
  2: { left. apply (Reject nodes Count). rewrite (NativeCxxFrames.update_self _ _ _ Obj). exact (Full No). }
  destruct (Check Room) as [Too Proceed].
  destruct (Nat.lt_ge_cases (max_term_depth L) d) as [Deep|Small].
  { left. exact (Reject (S nodes) Room (Too Deep)). }
  right. exists flag,site. split;[exact Frame|]. split;[exact Seen|].
  split;[exact (Low _ _ Obj)|]. split;[exact Room|].
  split;[exact (NativeCxxFrames.extends_update _ _ _ _ _ _ Ext Below (le_n _) Obj)|].
  split;[exact (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Obj)|exact (Proceed Small)].
Qed.

Lemma recursive_limits : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall pre post x tau own h k K M0 a q g ps pl act nodes L kind d sys cert dest,
  let c := depth_call a q kind d k in let first := at_host i tau own h c K in
  let n := next (src own h) in let M := memory (src own h) in
  let N := counted_store M a g ps pl act nodes in
  es = pre ++ post -> runs (initial i init) pre x -> on_client x first -> runs x post z ->
  calling (snd z) = Some dest ->
  NativeCxxLogic.extends M0 M -> NativeCxxLogic.below a M0 ->
  lookup a M = Some (Cell g (checker_object ps pl act nodes)) ->
  fetch M0 pl = Some (enc_limits L) -> limits_fit L ->
  fetch M0 q = Some (enc_certificate cert) ->
  nodes <= max_certificate_nodes L -> (Z.of_nat d < 4294967296)%Z ->
  checker_return i tau own x post z k K M n a ps pl act L sys act cert \/
  (exists flag st,
    snd x = (A.outside flag st first,0) /\ client_at i first (tau,Running c K (State M n)) /\
    a < n /\ S nodes <= max_certificate_nodes L /\ NativeCxxLogic.extends M0 N /\
    lookup a N = Some (Cell g (checker_object ps pl act (S nodes))) /\
    passage (actual i) [] (Running c K (State M n))
      (Running (after_limits a q n) (depth_frame n k K) (State (depth_store N n d) (S n)))).
Proof. exact (recursive_limits_with_result false). Qed.

Lemma follow_descent_with_result (concrete : bool) : forall i init es z pre post x tau own h from K0 M0 f0 prior b0 st0
    N f time a child g ps pl act nodes L sys v m d cert k K R b s u rho cmd J held mem rs,
  let first := response_point (actual i) tau own h from K0 prior 0 in
  let dest := at_host i rho held mem cmd J in
  let start := ends from K0 (State M0 f0) prior in
  forall base,
  descents_with_result concrete i init es z cert ->
  es = pre ++ post -> runs (initial i init) pre x -> runs x post z ->
  snd x = (A.outside b0 st0 first,0) -> client_at i first (tau,start) ->
  z = (R,(A.Point (b,AtClient s dest) dest [] u,0)) -> at_table dest = true ->
  NativeCxxLogic.extends base N -> NativeCxxLogic.below a base ->
  lookup a N = Some (Cell g (checker_object ps pl act nodes)) ->
  fetch base ps = Some v -> system_object sys v -> system_fits sys ->
  fetch base pl = Some (enc_limits L) -> limits_fit L ->
  fetch base child = Some (enc_certificate cert) -> fits_certificate cert ->
  every constraint_fits act -> constraint_fits m ->
  nodes <= max_certificate_nodes L -> (Z.of_nat d < 4294967296)%Z ->
  f < time -> passage (actual i) rs start (Running (descend_call a m child d k) K (State N time)) ->
  checker_return_with_result concrete i tau own x post z k K N f a ps pl act L sys (act ++ [m]) cert \/
  NativeUnrTableSumCalls.checker_request concrete i init (List.length es) (fst R) cmd (src held mem).
Proof.
  intros * Branch Split Start Tail Last Here End Table Kept Below Chk Sys Shape System Limits Fits
    Sub Size Valid Good Count Depth Later Work.
  assert (Call : calling (snd z) = Some dest).
  { rewrite End. change ((if at_table dest then Some dest else None) = Some dest). now rewrite Table. }
  set (invoke := descend_call a m child d k).
  destruct (before_request i tau own h from K0 M0 f0 prior x b0 st0 post z dest
    rs (fun _ => invoke) K N time (Normal (RVal VUnit)) Last Tail Call Here Work)
    as (events & w & rest & out & Cut & Trace & After & (flag & st & Frame) & Done).
  assert (Vis : src own out = State N time) by exact (running_view i tau own out invoke K _ Done).
  assert (AtCall : on_client w (at_host i tau own out invoke K)) by (rewrite Frame;exists st;reflexivity).
  assert (Next : NativeCxxLogic.extends base (memory (src own out))) by now rewrite Vis.
  assert (Lookup : lookup a (memory (src own out)) = Some (Cell g (checker_object ps pl act nodes)))
    by now rewrite Vis.
  destruct (Branch (pre ++ events) rest w tau own out k K base a child g ps pl act nodes L m d sys v
    R b s u rho cmd J held mem ltac:(now rewrite Split,Cut,app_assoc)
    (routed_join _ _ _ _ _ Start Trace) AtCall After End Table Next Below Lookup Sys Shape System
    Limits Fits Sub Size Valid Good Count Depth) as [Finished|Read];[|now right].
  rewrite Vis in Finished.
  destruct Finished as (more & y & suffix & final & t & answer & cl & Parts & Head & Rest & Point &
    Seen & Grew & Right).
  left. exists (events ++ more),y,suffix,final,t,answer,cl.
  split;[now rewrite Cut,Parts,app_assoc|].
  split;[exact (routed_join _ _ _ _ _ Trace Head)|].
  exact (conj Rest (conj Point (conj Seen (conj (Nat.lt_trans _ _ _ Later Grew) Right)))).
Qed.

Lemma follow_descent : forall i init es z pre post x tau own h from K0 M0 f0 prior b0 st0
    N f time a child g ps pl act nodes L sys v m d cert k K R b s u rho cmd J held mem rs,
  let first := response_point (actual i) tau own h from K0 prior 0 in
  let dest := at_host i rho held mem cmd J in
  let start := ends from K0 (State M0 f0) prior in
  forall base,
  descents i init es z cert ->
  es = pre ++ post -> runs (initial i init) pre x -> runs x post z ->
  snd x = (A.outside b0 st0 first,0) -> client_at i first (tau,start) ->
  z = (R,(A.Point (b,AtClient s dest) dest [] u,0)) -> at_table dest = true ->
  NativeCxxLogic.extends base N -> NativeCxxLogic.below a base ->
  lookup a N = Some (Cell g (checker_object ps pl act nodes)) ->
  fetch base ps = Some v -> system_object sys v -> system_fits sys ->
  fetch base pl = Some (enc_limits L) -> limits_fit L ->
  fetch base child = Some (enc_certificate cert) -> fits_certificate cert ->
  every constraint_fits act -> constraint_fits m ->
  nodes <= max_certificate_nodes L -> (Z.of_nat d < 4294967296)%Z ->
  f < time -> passage (actual i) rs start (Running (descend_call a m child d k) K (State N time)) ->
  checker_return i tau own x post z k K N f a ps pl act L sys (act ++ [m]) cert \/
  row_origin i init (List.length es) (fst R) cmd (src held mem).
Proof. exact (follow_descent_with_result false). Qed.

Lemma one_case_with_result (concrete : bool) : forall i init es z pre post x tau own h from K0 M0 f0 prior b0 st0
    j l r q cc ps cs m0 m1 M n d a g pl act nodes L sys v f k K (later : bool) R b s u rho cmd J held mem,
  let cert := if later then r else l in let m := if later then m1 else m0 in
  let cases := case_slot q cc in let rows := case_members ps cs j in
  let N := depth_store M n d in
  let first := response_point (actual i) tau own h from K0 prior 0 in
  let dest := at_host i rho held mem cmd J in
  let start := ends from K0 (State M0 f0) prior in
  forall base,
  descents_with_result concrete i init es z cert ->
  es = pre ++ post -> runs (initial i init) pre x -> runs x post z ->
  snd x = (A.outside b0 st0 first,0) -> client_at i first (tau,start) ->
  z = (R,(A.Point (b,AtClient s dest) dest [] u,0)) -> at_table dest = true ->
  NativeCxxLogic.extends base M -> NativeCxxLogic.below a base -> a < n ->
  lookup a M = Some (Cell g (checker_object ps pl act nodes)) ->
  fetch base ps = Some v -> system_object sys v -> system_fits sys ->
  fetch base pl = Some (enc_limits L) -> limits_fit L ->
  fetch base q = Some (enc_certificate (DisjunctionCases j l r)) -> fits_certificate cert ->
  lookup (root q) base = Some cc -> lookup (root ps) base = Some cs ->
  nth_error (disjunctions sys) j = Some (m0,m1) -> every constraint_fits act ->
  nodes <= max_certificate_nodes L -> (Z.of_nat d < 4294967296)%Z ->
  passage (actual i) [] start (Running (case_invoke a q n cases rows later k) K (State N f)) ->
  checker_return_with_result concrete i tau own x post z k K N f a ps pl act L sys (act ++ [m]) cert \/
  NativeUnrTableSumCalls.checker_request concrete i init (List.length es) (fst R) cmd (src held mem).
Proof.
  intros * Branch Split Start Tail Last Here End Table Ext Below An Obj Sys Shape System Limits Fits
    Cert Size At Entry Row Valid Count Depth Begin.
  assert (Call : calling (snd z) = Some dest).
  { rewrite End. change ((if at_table dest then Some dest else None) = Some dest). now rewrite Table. }
  assert (Kept : NativeCxxLogic.extends base N).
  { unfold N,depth_store. eapply NativeCxxLogic.extends_cons;[exact Ext|exact Below|lia]. }
  assert (Chk : lookup a N = Some (Cell g (checker_object ps pl act nodes))).
  { unfold N,depth_store. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact Obj. }
  pose proof (NativeCxxLogic.fetch_member _ _ F_node _ (VAlt 2 (case_object j l r)) Cert eq_refl) as Node.
  assert (Case : fetch base cases = Some (case_object j l r)).
  { exact (NativeCxxLogic.fetch_extend _ (NativeCxxValue.member q F_node) (PAlt 2) _ _ _ At Node eq_refl). }
  set (child := branch_child cases cc later).
  assert (Sub : fetch base child = Some (enc_certificate cert)).
  { set (p := NativeCxxValue.member cases (if later then F_second else F_first)).
    assert (Box : fetch base p = Some (box (enc_certificate cert))).
    { unfold p,cert. destruct later; (eapply NativeCxxLogic.fetch_member;[exact Case|reflexivity]). }
    pose proof (NativeCxxLogic.fetch_member _ _ F_own _ (VUniq (Some (enc_certificate cert))) Box eq_refl) as Owner.
    exact (NativeCxxLogic.fetch_extend _ (NativeCxxValue.member p F_own) POwn _ _ _ At Owner eq_refl). }
  assert (Pair : fetch base rows = Some (enc_disjunction (m0,m1))).
  { destruct Shape as (vs & Len & Eq).
    assert (Ds : fetch base (NativeCxxValue.member ps F_disjunctions) =
        Some (VVec (RVec (RClass C_LinearConstraint)) (map enc_disjunction (disjunctions sys)))).
    { rewrite Eq in Sys. exact (NativeCxxLogic.fetch_member _ _ F_disjunctions _ _ Sys eq_refl). }
    unfold rows,case_members. eapply NativeCxxLogic.fetch_extend;[exact Entry|exact Ds|].
    cbn [step_get]. rewrite nth_error_map,Row. reflexivity. }
  assert (Current : current rows cs = true).
  { unfold fetch in Pair. change (root rows) with (root ps) in Pair.
    rewrite Entry in Pair. destruct (current rows cs);[reflexivity|discriminate]. }
  assert (Inside : NativeCxxValue.path rows <> []).
  { unfold rows,case_members,extend. cbn [NativeCxxValue.path]. destruct (NativeCxxValue.path (NativeCxxValue.member ps F_disjunctions));discriminate. }
  pose proof (prepare_case (actual i) N n a q cases rows f k K j l r m0 m1 cc cs d later g ps pl act nodes
    (NativeCxxLogic.fetch_extends _ _ _ _ Case Kept) (Kept _ _ At)
    (NativeCxxLogic.fetch_extends _ _ _ _ Pair Kept) (Kept _ _ Entry) Current Inside
    (NativeCxxLogic.fetch_here _ _ _ [] _) Depth Chk) as Inputs.
  fold m child in Inputs.
  pose proof (passage_join _ [] _ _ _ _ Begin Inputs) as Work.
  set (time := case_time f m).
  assert (Later : f < time) by (unfold time,case_time;destruct (owns_storage _);lia).
  destruct (case_charge (actual i) f m) as [e|] eqn:Denied.
  { left. destruct (before_request i tau own h from K0 M0 f0 prior x b0 st0 post z dest
      (case_cost f m) k K N time (Thrown e) Last Tail Call Here Work)
      as (events & w & rest & out & Cut & Trace & After & Frame & Done).
    exists events,w,rest,out,time,(Thrown e),(Cell g (checker_object ps pl act nodes)).
    split;[exact Cut|]. split;[exact Trace|]. split;[exact After|]. split;[exact Frame|].
    rewrite (NativeCxxFrames.update_self _ _ _ Chk). split;[exact Done|].
    split;[exact Later|]. intros;discriminate. }
  pose proof (every_nth _ _ _ _ _ (proj2 (proj2 (proj2 (proj2 System)))) Row) as Both.
  assert (Good : constraint_fits m) by (unfold m;destruct later;[exact (proj2 Both)|exact (proj1 Both)]).
  exact (follow_descent_with_result concrete i init es z pre post x tau own h from K0 M0 f0 prior b0 st0
    N f time a child g ps pl act nodes L sys v m d cert k K R b s u rho cmd J held mem
    (case_cost f m) base Branch Split Start Tail Last Here End Table Kept Below Chk Sys Shape System
    Limits Fits Sub Size Valid Good Count Depth Later Work).
Qed.

Lemma one_case : forall i init es z pre post x tau own h from K0 M0 f0 prior b0 st0
    j l r q cc ps cs m0 m1 M n d a g pl act nodes L sys v f k K (later : bool) R b s u rho cmd J held mem,
  let cert := if later then r else l in let m := if later then m1 else m0 in
  let cases := case_slot q cc in let rows := case_members ps cs j in
  let N := depth_store M n d in
  let first := response_point (actual i) tau own h from K0 prior 0 in
  let dest := at_host i rho held mem cmd J in
  let start := ends from K0 (State M0 f0) prior in
  forall base,
  descents i init es z cert ->
  es = pre ++ post -> runs (initial i init) pre x -> runs x post z ->
  snd x = (A.outside b0 st0 first,0) -> client_at i first (tau,start) ->
  z = (R,(A.Point (b,AtClient s dest) dest [] u,0)) -> at_table dest = true ->
  NativeCxxLogic.extends base M -> NativeCxxLogic.below a base -> a < n ->
  lookup a M = Some (Cell g (checker_object ps pl act nodes)) ->
  fetch base ps = Some v -> system_object sys v -> system_fits sys ->
  fetch base pl = Some (enc_limits L) -> limits_fit L ->
  fetch base q = Some (enc_certificate (DisjunctionCases j l r)) -> fits_certificate cert ->
  lookup (root q) base = Some cc -> lookup (root ps) base = Some cs ->
  nth_error (disjunctions sys) j = Some (m0,m1) -> every constraint_fits act ->
  nodes <= max_certificate_nodes L -> (Z.of_nat d < 4294967296)%Z ->
  passage (actual i) [] start (Running (case_invoke a q n cases rows later k) K (State N f)) ->
  checker_return i tau own x post z k K N f a ps pl act L sys (act ++ [m]) cert \/
  row_origin i init (List.length es) (fst R) cmd (src held mem).
Proof. exact (one_case_with_result false). Qed.

Lemma return_after_branch_with_result (concrete : bool) : forall i tau own x post z k K M n a ps pl act L sys proof dest F
    (slots : NativeCxxLogic.heap -> NativeCxxLogic.heap),
  calling (snd z) = Some dest ->
  forall ev w tail H t result cell b0 site cb end_time,
    let base := update a cell M in
    post = ev ++ tail -> runs x ev w -> runs w tail z ->
    snd w = (A.outside b0 site (response_point (actual i) tau own H cb F result 0),0) ->
    client_at i (response_point (actual i) tau own H cb F result 0)
      (tau,ends cb F (State (slots base) t) result) ->
    n < end_time -> checked_cell_with_result concrete ps pl act L sys act proof cell result ->
    passage (actual i) [] (ends cb F (State (slots base) t) result)
      (ends k K (State base end_time) result) ->
    checker_return_with_result concrete i tau own x post z k K M n a ps pl act L sys act proof.
Proof.
  intros * Call. intros * Parts Trace Later Point AtEnd More Value Exit.
  destruct (before_request i tau own H cb F (slots base) t result w b0 site tail z
      dest [] k K base end_time result Point Later Call AtEnd Exit)
      as (events & finish & tail' & h' & Cut' & Leave & Rest' & Frame' & Seen').
  exists (ev ++ events),finish,tail',h',end_time,result,cell.
  split;[now rewrite Parts,Cut',app_assoc|].
  split;[exact (routed_join _ _ _ _ _ Trace Leave)|].
  exact (conj Rest' (conj Frame' (conj Seen' (conj More Value)))).
Qed.

Lemma return_after_branch : forall i tau own x post z k K M n a ps pl act L sys proof dest F
    (slots : NativeCxxLogic.heap -> NativeCxxLogic.heap),
  calling (snd z) = Some dest ->
  forall ev w tail H t result cell b0 site cb end_time,
    let base := update a cell M in
    post = ev ++ tail -> runs x ev w -> runs w tail z ->
    snd w = (A.outside b0 site (response_point (actual i) tau own H cb F result 0),0) ->
    client_at i (response_point (actual i) tau own H cb F result 0)
      (tau,ends cb F (State (slots base) t) result) ->
    n < end_time -> checked_cell ps pl act L sys act proof cell result ->
    passage (actual i) [] (ends cb F (State (slots base) t) result)
      (ends k K (State base end_time) result) ->
    checker_return i tau own x post z k K M n a ps pl act L sys act proof.
Proof. exact (return_after_branch_with_result false). Qed.

Theorem disjunction_checks_with_result (concrete : bool) : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall j l r, descents_with_result concrete i init es z l -> descents_with_result concrete i init es z r ->
  check_invocations_with_result concrete i init es z (DisjunctionCases j l r).
Proof.
  intros * Ready Ow Fit Earlier j l r Left Right.
  intros pre post x tau own h k K M0 a q g ps pl act nodes L kind d sys v R b s u rho cmd J held mem
    c first n M dest Split Start Here Tail End Table Ext Below Obj Sys Shape System Limits Fits Cert
    Size Valid Len Count Safe.
  set (proof := DisjunctionCases j l r).
  set (F := depth_frame n k K).
  set (N := counted_store M a g ps pl act nodes).
  assert (Call : calling (snd z) = Some dest).
  { rewrite End. change ((if at_table dest then Some dest else None) = Some dest). now rewrite Table. }
  destruct (recursive_limits_with_result concrete _ _ _ _ Ready Ow Fit Earlier pre post x tau own h k K M0 a q g ps pl act
    nodes L kind d sys proof dest Split Start Here Tail Call Ext Below Obj Limits Fits Cert Count Safe)
    as [Early|(flag & st & Frame & Seen & An & Room & Kept & Lookup & Begin)];[now left|].
  destruct Size as (Index & SizeL & SizeR).
  assert (Boxes : exists cc, lookup (root q) M0 = Some cc).
  { unfold fetch in Cert. destruct (lookup (root q) M0);[eexists;reflexivity|discriminate]. }
  assert (SystemAt : exists cs, lookup (root ps) M0 = Some cs).
  { unfold fetch in Sys. destruct (lookup (root ps) M0);[eexists;reflexivity|discriminate]. }
  destruct Boxes as (cc & At). destruct SystemAt as (cs & Entry).
  destruct (case_selection (actual i) N n a q k K g ps pl act (S nodes) d j l r sys v cc cs Lookup An
    (NativeCxxLogic.fetch_extends _ _ _ _ Cert Kept) (Nat.lt_trans _ _ _ (Below _ _ At) An)
    (NativeCxxLogic.fetch_extends _ _ _ _ Sys Kept) (Nat.lt_trans _ _ _ (Below _ _ Entry) An)
    Shape System Index (Kept _ _ At) (Kept _ _ Entry))
    as [(rs & f & answer & Grew & Skip & Fail)|(Inside & ret & Select & second & Next & Bad & Back)].
  { left. destruct (before_request i tau own h (fun _ => c) K M n (Normal (RVal VUnit)) x flag st post z
      dest rs k K N f answer Frame Tail Call Seen (passage_join _ [] _ _ _ _ Begin Skip))
      as (events & w & rest & out & Cut & Trace & After & Point & Done).
    exists events,w,rest,out,f,answer,(Cell g (checker_object ps pl act (S nodes))).
    split;[exact Cut|]. split;[exact Trace|]. split;[exact After|]. split;[exact Point|].
    split;[exact Done|]. split;[exact Grew|]. intros y Eq. split.
    - exists g,(S nodes). exact (conj eq_refl Room).
    - right. exact (Fail y Eq). }
  destruct (nth_error (disjunctions sys) j) as [[m0 m1]|] eqn:Row;
    [|apply nth_error_None in Row;lia].
  destruct (one_case_with_result concrete i init es z pre post x tau own h (fun _ => c) K M n (Normal (RVal VUnit)) flag st
    j l r q cc ps cs m0 m1 N n d a g pl act (S nodes) L sys v (after_cases n) ret F false
    R b s u rho cmd J held mem M0 Left Split Start Tail Frame Seen End Table Kept Below An Lookup Sys Shape
    System Limits Fits Cert SizeL At Entry Row Valid Room Safe (passage_join _ [] _ _ [] _ Begin Select))
    as [(fs & y & rest & out & f & answer & cl & Cut & Head & Rest & (arm & name & Last) & Done & Grew & Answer)
       |Read];[|now right].
  unfold depth_store,N,counted_store in Done. rewrite NativeCxxHeapLogic.update_cons_ne in Done by lia.
  rewrite NativeCxxHeapLogic.update_update in Done.
  pose proof (return_after_branch_with_result concrete i tau own x post z k K M n a ps pl act L sys proof dest F
    (fun base => depth_store base n d) Call) as Close.
  assert (Went : n < f) by (unfold after_cases in Grew;lia).
  destruct answer as [rv0|e].
  2: { left. apply (Close fs y rest out f (Thrown e) cl arm name ret f Cut Head Rest Last Done Went).
       - intros;discriminate.
       - apply pass_drop.
         refine (crossing _ _ (Action Unwind) _ _ _ _ _ _);[exact I|intros;reflexivity|apply resting]. }
  destruct (Answer _ eq_refl) as [Cell0 [(w & -> & Refuted)|(msg & ->)]].
  2: { left. apply (Close fs y rest out f _ cl arm name ret (S f) Cut Head Rest Last Done ltac:(lia)).
       - intros val Eq. injection Eq as <-. split;[exact Cell0|right;now exists msg].
       - exact (Bad _ f msg). }
  destruct Cell0 as (g0 & used & -> & Limit).
  set (B := update a (Cell g0 (checker_object ps pl act used)) M).
  assert (Ext' : NativeCxxLogic.extends M0 B).
  { unfold B. exact (NativeCxxFrames.extends_update _ _ _ _ _ _ Ext Below (le_n _) Obj). }
  assert (Obj' : lookup a B = Some (Cell g0 (checker_object ps pl act used)))
    by exact (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Obj).
  destruct (one_case_with_result concrete i init es z (pre ++ fs) rest y tau own out ret F (depth_store B n d) f
    (Normal (RVal (VExp RUnit RStr true w))) arm name j l r q cc ps cs m0 m1 B n d a g0 pl act
    used L sys v (S f) second F true R b s u rho cmd J held mem M0 Right
    ltac:(now rewrite Split,Cut,app_assoc) (routed_join _ _ _ _ _ Start Head) Rest Last Done End Table
    Ext' Below An Obj' Sys Shape System Limits Fits Cert SizeR At Entry Row Valid Limit Safe (Next B f w))
    as [(events & m & suffix & final & t & result & cell & Parts & Trace & After &
      (flag' & st' & Last') & Ended & Grew' & Value)|Read];[|now right].
  unfold depth_store,B in Ended.
  rewrite NativeCxxHeapLogic.update_cons_ne in Ended by lia.
  rewrite NativeCxxHeapLogic.update_update in Ended.
  left. apply (Close (fs ++ events) m suffix final t result cell flag' st' second t
    ltac:(now rewrite Cut,Parts,app_assoc) (routed_join _ _ _ _ _ Head Trace) After Last' Ended ltac:(lia)).
  - intros val Eq. destruct (Value val Eq) as [Ok [(w' & -> & Second)|(msg & ->)]].
    + split;[exact Ok|left;exists w';split;[reflexivity|]].
      exact (returned_by_right _ _ _ _ _ _ (refutes_cases sys act j l r m0 m1 Row) Refuted Second).
    + split;[exact Ok|right;now exists msg].
  - destruct result as [val|e].
    + destruct (proj2 (Value val eq_refl)) as [(w' & -> & _)|(msg & ->)];cbn [ends];
        rewrite Back;apply pass_leave;step_control;apply resting.
    + apply pass_drop.
      refine (crossing _ _ (Action Unwind) _ _ _ _ _ _);[exact I|intros;reflexivity|apply resting].
Qed.

Theorem disjunction_checks : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall j l r, descents i init es z l -> descents i init es z r ->
  check_invocations i init es z (DisjunctionCases j l r).
Proof. exact (disjunction_checks_with_result false). Qed.
