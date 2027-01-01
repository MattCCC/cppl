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
From CppL Require Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues NativeKernelLinearMembers
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeUnrTableRank NativeUnrTableValues NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeCxxOrderBridge NativeUnrCalls NativeUnrBufferTags.
From CppL Require Import NativeUnrTableDispatch NativeUnrTableSource
  NativeUnrTableBirth NativeUnrTableArguments NativeUnrTablePathStep NativeUnrTableRegistrationHost NativeUnrTableSubtractCalls
  NativeUnrTableSubtractBridge NativeUnrTableSubtractReference NativeUnrTableSubtractDispatch NativeUnrTableClientPath NativeUnrTableRegistrationConstrain.
From CppL Require Import NativeUnrTableSubtractResult NativeUnrTableSubtractText NativeUnrTableRangeSteps NativeUnrTableBuildEmpty.
From CppL Require NativeUnrTablePathRepeat NativeKernelSubtractDiagnostic.
From CppL Require NativeCxxFrames Linear Normalize NativeKernelLinearTranslation NativeKernelCheckRefinement NativeKernelLinearConstraints NativeUnrTablePathRecurse NativeUnrBufferFuel.
From CppL Require Import NativeUnrTableRegistrationInput.
From CppL Require Import NativeUnrTableBuildPrefix NativeUnrTableBuildPrefixKey NativeUnrTableBuildPrefixExit.
From CppL Require Import NativeUnrTableBuildPrefixFlow NativeUnrTableCache.
From CppL Require NativeUnrTablePathConvertScope NativeUnrTablePathValue NativeKernelPolynomial NativeKernelLinearValue NativeKernelLinearSteps.
From CppL Require Import NativeUnrTableBuildPoly NativeUnrTableBuildWrapTail NativeUnrTableBuildWrapRange.
From CppL Require Import NativeUnrTableBuildWrapProduct NativeUnrTableScaleMultiply NativeUnrTableBuildWrapSums.
From CppL Require Import NativeUnrTableBuildBounded NativeUnrTableBuildWrapTools NativeUnrTableDepth.
From CppL Require NativeUnrTablePathMove NativeUnrTableIndexGuard.
From CppL Require Import NativeUnrTableBuildRecord.
From CppL Require Import NativeUnrTableRegistrationBound NativeUnrTableScaleText
  NativeUnrTableFinishText NativeUnrTableFinishInvocation NativeUnrTableBuildText.
Import BodySteps NativeUnrRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation diagnostic_cost := NativeUnrTablePathRepeat.diagnostic_cost.

Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry NativeUnrMarks.given_here.
From CppL Require Import NativeUnrTableBuildConstrain.
From CppL Require NativeKernelRefutes.
From CppL Require Import NativeUnrTablePathGuard.
Local Opaque NativeCxxInteger.convert.

Definition either_args a p x q y :=
  [RLoc (at_cell a); RLoc p; RVal (VInt (KI 32) x); RLoc q; RVal (VInt (KI 32) y)].
Definition either_env a p q n :=
  [("b",LObj (RInt (KI 128)) (at_cell (S n)));("second",LRef (RClass C_Expression) q);
   ("a",LObj (RInt (KI 128)) (at_cell n));("first",LRef (RClass C_Expression) p);
   ("this",LRef RAny (at_cell a))].
Definition finished_local ok v := VExp (RClass C_LinearConstraint) (RClass C_CoreError) ok v.
Definition finished_type := RExp (RClass C_LinearConstraint) (RClass C_CoreError).
Definition either_rest := Eval vm_compute in
  match kernel_function 450 with
  | Some f => match fn_body f with Some (SBlock (SSeq _ rest)) => rest | _ => SSkip end
  | None => SSkip end.
Definition either_return c := then_ (done c) (done CNext)
  (fun u => NativeUnrSource.returned division_kind u (fun x => Leave (Leave (Return x)))).
Definition one_after a p q n r :=
  NativeUnrLibrary.into kernel_layout RAny r (fun v =>
    NativeUnrSource.with_object kernel_tables kernel_marks None RAny v
      (fun slot => run_statement division_kind None
        (("one",LObj finished_type slot) :: either_env a p q n) either_rest (fun _ => done CNext))
      either_return).
Definition either_stack n ret K := Automatic (S n) :: result_stack n ret K.
Definition either_memory M n x y := factor_memory (S n) y (factor_memory n x M).

Lemma either_first : forall E M n a p q rs x vs y j k ret K,
  let N := either_memory M n j k in
  fetch M p = Some (enc_expression rs x) -> fetch M q = Some (enc_expression vs y) ->
  root q < n -> fits_wide j -> fits_wide k ->
  passage E [] (Running (Invoke 450 (either_args a p j q k) ret) K (State M n))
    (Running (Invoke 463 [RLoc p;RVal (V_wide j)] (one_after a p q n))
      (either_stack n ret K) (State N (S (S (S n))))).
Proof.
  intros * Get Read Older J KFit. nested_call. expose_source.
  eapply pass_peek; [exact Get|reflexivity|expose_source].
  rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind j) J)).
  apply pass_begin. expose_source. eapply pass_peek with (v:=enc_expression vs y).
  - cbn [born memory next]. rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Older). exact Read.
  - reflexivity.
  - expose_source. rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind k) KFit)).
    apply pass_begin. expose_source. apply pass_order; intro digit. cbv beta. binary_arguments. expose_source.
    eapply pass_load with (v:=V_wide j).
    { cbn [tick born memory next]. rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell];lia).
      exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
    { reflexivity. } { reflexivity. }
    expose_source. rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind j) J)).
    apply resting.
Qed.

Definition either_push := Eval vm_compute in
  match either_rest with SSeq _ (SSeq _ tail) => tail | _ => SSkip end.
Definition other_after a p q n d r :=
  NativeUnrLibrary.into kernel_layout RAny r (fun v =>
    NativeUnrSource.with_object kernel_tables kernel_marks None RAny v
      (fun slot => run_statement division_kind None
        (("other",LObj finished_type slot) :: ("one",LObj finished_type (at_cell d)) ::
         either_env a p q n) either_push (fun _ => done CNext))
      (fun c => Leave (either_return c))).
Definition one_memory (M : NativeCxxLogic.heap) d v := (d,Cell 0 (finished_local true v)) :: M.

Lemma either_second : forall E M n a p q j k ret K d v,
  let N := either_memory M n j k in let J := either_stack n ret K in
  S n < d -> fits_wide k ->
  passage E [] (ends (one_after a p q n) J (State N d) (constraint_reply true v))
    (Running (Invoke 463 [RLoc q;RVal (V_wide k)] (other_after a p q n d))
      (Automatic d :: J) (State (one_memory N d v) (S (S d)))).
Proof.
  intros * Before Wide. cbn [ends constraint_reply].
  expose_source. apply pass_begin. expose_source.
  eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  apply pass_order; intro digit. cbv beta. binary_arguments. expose_source.
  eapply pass_load with (v:=V_wide k).
  { cbn [tick born memory next]. rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell];lia).
    exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
  { reflexivity. } { reflexivity. }
  expose_source. rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind k) Wide)).
  apply resting.
Qed.

Definition disj_element := RVec (RClass C_LinearConstraint).
Definition with_disjunctions H ds :=
  Surroundings (saved_context H) (saved_locals H) (saved_limits H) (saved_fuel H) (saved_variables H)
    [(F_disjunctions,VVec disj_element ds)] (builder_tail H).
Definition disj_change a M H cs L result :=
  (L = M /\ (exists e, result = Thrown e)) \/
  (exists tag ds, L = update a (Cell tag (around (with_disjunctions H ds) cs)) M /\
    result = Normal (accepted VUnit)).

(* outside keeps the negated expression alive between its two constraints.
   either and differ hold only the two constraints here. *)
Definition appended_pair a M g H cs ds v w N result :=
  let pair := VVec (RClass C_LinearConstraint) [v;w] in
  (N = M /\ exists e, result = Thrown e /\ NativeCxxLogic.only_allocation e) \/
  (N = update a (Cell (S g) (around (with_disjunctions H (ds ++ [pair])) cs)) M /\
    result = Normal (accepted VUnit)).

Lemma appended_change : forall a M g H cs ds v w N result,
  appended_pair a M g H cs ds v w N result -> disj_change a M H cs N result.
Proof.
  intros * [[-> (err & -> & _)]|[-> ->]].
  - left;split;[reflexivity|now exists err].
  - right;do 2 eexists;split;reflexivity.
Qed.

Definition pair_with (extra : option (nat * cell)) after a p q n d r :=
  NativeUnrLibrary.into kernel_layout RAny r (fun v =>
    NativeUnrSource.with_object kernel_tables kernel_marks None RAny v
      (fun slot => run_statement division_kind None
        (("other",LObj finished_type slot) :: ("one",LObj finished_type (at_cell d)) ::
         either_env a p q n) either_push (fun _ => done CNext))
      (fun c => let tail := then_ (done c) (done CNext) (fun u => NativeUnrSource.returned division_kind u after) in
        Leave (match extra with Some _ => Leave tail | None => tail end))).

Definition pair_after := pair_with None.
Definition around_local (extra : option (nat * cell)) (M : list (nat * cell)) :=
  match extra with Some item => item::M | None => M end.
Lemma append_locals_exact : forall (extra : option (nat * cell)) E M n a p q ret K d f g H cs ds xs x ys y,
  let v := constraint_value xs x in let w := constraint_value ys y in
  let L := around_local extra (one_memory M d v) in
  let J := match extra with Some (j,_) => Automatic j :: Automatic d :: K | None => Automatic d :: K end in
  let node := ends (pair_with extra ret a p q n d) J (State L f) (constraint_reply true w) in
  a < d -> d < f -> (match extra with Some (j,_) => d < j < f | None => True end) ->
  lookup a M = Some (Cell g (around (with_disjunctions H ds) cs)) ->
  exists price N tick result,
    passage E price node (ends ret K (State N tick) result) /\ appended_pair a M g H cs ds v w N result.
Proof.
  intros * Before Later Between Old.
  pose proof (NativeCxxHeapLogic.fetch_cell _ _ _ _ Old) as Get.
  pose proof (NativeCxxLogic.fetch_member _ _ F_system_ _ _ Get eq_refl) as System.
  pose proof (NativeCxxLogic.fetch_member _ _ F_disjunctions _ (VVec disj_element ds) System eq_refl) as Vector.
  assert (Skip : forall ix heap, ix <= d -> lookup ix (around_local extra heap) = lookup ix heap).
  { intros ix heap Le. destruct extra as [[j obj]|];[apply NativeCxxHeapLogic.lookup_cons_ne;cbn in Between;lia|reflexivity]. }
  unfold node,L,J,one_memory.
  cbn [ends constraint_reply].
  set (arg := VVec (RClass C_LinearConstraint) [v;w]).
  set (need := [Append disj_element (S (List.length ds))]).
  set (copy := copy_needs arg).
  assert (Safe : copying arg = CopyOk).
  { unfold arg. rewrite NativeKernelValues.copying_vector. unfold NativeKernelValues.copying_all.
    change (match copying v with CopyOk => match copying w with CopyOk => CopyOk | r => r end | r => r end = CopyOk).
    assert (C : copying v = CopyOk) by exact (NativeKernelRefutes.constraint_copies xs x).
    assert (D : copying w = CopyOk) by exact (NativeKernelRefutes.constraint_copies ys y).
    now rewrite C,D. }
  set (price := (S f,0,need) :: match serve E (S f) 0 need with
    | Some _ => [] | None => [(S (S f),0,copy)] end).
  set (store := update a (Cell (S g) (around (with_disjunctions H (ds ++ [arg])) cs)) M).
  set (answer := match serve E (S f) 0 need with
    | Some e => (M,S (S f),Thrown e)
    | None => match serve E (S (S f)) 0 copy with
      | Some e => (M,S (S (S f)),Thrown e)
      | None => (store,S (S (S f)),Normal (accepted VUnit)) end end).
  exists price,(fst (fst answer)),(snd (fst answer)),(snd answer). split.
  - unfold price,answer.
    expose_source. apply pass_begin. expose_source.
    eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
    eapply pass_peek.
    + cbn [born memory next]. destruct extra as [[j obj]|];cbn [around_local] in Between |- *;
        rewrite !NativeCxxLogic.fetch_there by (cbn [member root at_cell];lia);
      exact System.
    + reflexivity.
    + cbn [born memory next].
      assert (One : lookup d ((f,Cell 0 (finished_local true w)) ::
          around_local extra ((d,Cell 0 (finished_local true v)) :: M)) = Some (Cell 0 (finished_local true v))).
      { destruct extra as [[j obj]|];cbn [around_local] in Between |- *;
        repeat rewrite NativeCxxHeapLogic.lookup_cons_ne by lia; apply NativeCxxHeapLogic.lookup_cons_eq. }
      pose proof (NativeCxxHeapLogic.fetch_cell _ _ _ _ One) as Located.
      do 2 (expose_source; eapply pass_load; [exact Located|reflexivity|reflexivity|]).
      expose_source. eapply pass_part; [exact One|reflexivity|].
      expose_source. eapply pass_load with (v:=v).
      { unfold fetch. cbn [born next memory root at_cell extend]. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
        rewrite Skip by lia. rewrite NativeCxxHeapLogic.lookup_cons_eq. reflexivity. }
      { reflexivity. } { reflexivity. }
      expose_source. eapply pass_write; [exact Located|reflexivity| |].
      { unfold assign. cbn [born next memory root extend at_cell]. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
        rewrite Skip by lia. rewrite NativeCxxHeapLogic.lookup_cons_eq. reflexivity. }
      assert (Write : forall item, update d item (around_local extra ((d,Cell 0 (finished_local true v)) :: M)) =
          around_local extra ((d,item)::M)).
      { intro item. destruct extra as [[j obj]|];cbn [around_local] in Between |- *;
          try rewrite NativeUnrTableTree.update_cons_ne by lia;rewrite NativeUnrTableTree.update_cons_eq;reflexivity. }
      rewrite NativeUnrTableTree.update_cons_ne by lia. rewrite Write.
      do 2 (expose_source; eapply pass_load;
        [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|]).
      expose_source. eapply pass_part; [apply NativeCxxHeapLogic.lookup_cons_eq|reflexivity|].
      expose_source. eapply pass_load with (v:=w).
      { exact (NativeCxxLogic.fetch_here_at _ _ _ [PSome] _). }
      { reflexivity. } { reflexivity. }
      expose_source. eapply pass_write;
        [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity| |].
      { unfold assign. cbn [born next memory root extend at_cell]. rewrite NativeCxxHeapLogic.lookup_cons_eq. reflexivity. }
      rewrite NativeUnrTableTree.update_cons_eq.
      assert (Mark : NativeUnrMarks.table_here kernel_marks division_scope
        (EMember (EId "system_" []) "disjunctions") = false) by (vm_compute; reflexivity).
      expose_source. rewrite Mark. expose_source.
      eapply pass_inside_load with (v:= VVec disj_element ds).
      * cbn [memory]. destruct extra as [[j obj]|];cbn [around_local] in Between |- *;
        rewrite !NativeCxxLogic.fetch_there by (cbn [member root at_cell];lia);
        exact Vector.
      * reflexivity.
      * discriminate.
      * expose_source. apply pass_acquire. cbn [born next memory tick]. fold need.
        destruct (serve E (S f) 0 need) as [err|].
        { destruct extra as [[j obj]|];repeat apply pass_drop;apply resting. }
        change (NativeUnrLibrary.into kernel_layout disj_element (RVal (VInit [v;w]))) with
          (NativeUnrLibrary.copy arg).
        unfold NativeUnrLibrary.copy. rewrite Safe.
        change (owns_storage arg) with true.
        expose_source. apply pass_acquire. cbn [tick next memory]. fold copy.
        destruct (serve E (S (S f)) 0 copy) as [err|].
        { destruct extra as [[j obj]|];repeat apply pass_drop;apply resting. }
        expose_source. eapply pass_write.
        { cbn [born tick next memory]. destruct extra as [[j obj]|];cbn [around_local] in Between |- *;
        rewrite !NativeCxxLogic.fetch_there by (cbn [member root at_cell];lia);
          exact Get. }
        { reflexivity. }
        { unfold assign. cbn [tick born memory next root member at_cell].
          rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. rewrite Skip by lia.
          rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. rewrite Old. reflexivity. }
        destruct extra as [[j obj]|];cbn [around_local] in Between |- *;
          rewrite !NativeUnrTableTree.update_cons_ne by lia;
          repeat (expose_source;apply pass_leave);expose_source;apply resting.
  - unfold answer. destruct (serve E (S f) 0 need) as [err|] eqn:Allocate.
    { left;split;[reflexivity|exists err;exact (conj eq_refl (serve_kind _ _ _ _ _ Allocate))]. }
    destruct (serve E (S (S f)) 0 copy) as [err|] eqn:Copy.
    { left;split;[reflexivity|exists err;exact (conj eq_refl (serve_kind _ _ _ _ _ Copy))]. }
    right. split;reflexivity.
Qed.

Lemma append_locals : forall (extra : option (nat * cell)) E M n a p q ret K d f g H cs ds xs x ys y,
  let v := constraint_value xs x in let w := constraint_value ys y in
  let L := around_local extra (one_memory M d v) in
  let J := match extra with Some (j,_) => Automatic j :: Automatic d :: K | None => Automatic d :: K end in
  let node := ends (pair_with extra ret a p q n d) J (State L f) (constraint_reply true w) in
  a < d -> d < f -> (match extra with Some (j,_) => d < j < f | None => True end) ->
  lookup a M = Some (Cell g (around (with_disjunctions H ds) cs)) ->
  exists price N tick result,
    passage E price node (ends ret K (State N tick) result) /\ disj_change a M H cs N result.
Proof.
  intros * Before Later Between Old.
  destruct (append_locals_exact extra E M n a p q ret K d f g H cs ds xs x ys y Before Later Between Old)
    as (price & N & tick & result & Text & Effect).
  exists price,N,tick,result. exact (conj Text (appended_change _ _ _ _ _ _ _ _ _ _ Effect)).
Qed.

Lemma push_pair : forall E M n a p q ret K d f g H cs ds xs x ys y,
  let v := constraint_value xs x in let w := constraint_value ys y in
  let L := one_memory M d v in
  let J := Automatic d :: K in
  let node := ends (pair_after ret a p q n d) J (State L f) (constraint_reply true w) in
  a < d -> d < f ->
  lookup a M = Some (Cell g (around (with_disjunctions H ds) cs)) ->
  exists price N tick result,
    passage E price node (ends ret K (State N tick) result) /\ disj_change a M H cs N result.
Proof.
  intros * Early Later Read.
  exact (append_locals None E M n a p q ret K d f g H cs ds xs x ys y Early Later I Read).
Qed.

Lemma either_append_exact : forall E M n a p q j k ret K d f g H cs ds xs x ys y,
  let v := constraint_value xs x in let w := constraint_value ys y in
  let L := one_memory (either_memory M n j k) d v in
  let J := Automatic d :: either_stack n ret K in
  let node := ends (other_after a p q n d) J (State L f) (constraint_reply true w) in
  a < n -> S n < d -> d < f ->
  lookup a M = Some (Cell g (around (with_disjunctions H ds) cs)) ->
  exists price N tick result,
    passage E price node (ends ret K (State N tick) result) /\ appended_pair a M g H cs ds v w N result.
Proof.
  intros * Early Before Later Old.
  set (base := either_memory M n j k).
  assert (Get : lookup a base = Some (Cell g (around (with_disjunctions H ds) cs))).
  { unfold base,either_memory,factor_memory. do 2 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact Old. }
  destruct (append_locals_exact None E base n a p q (fun x => Leave (Leave (Return x))) (either_stack n ret K)
      d f g H cs ds xs x ys y ltac:(lia) Later I Get) as (price & N & clock & result & Push & Effect).
  destruct Effect as [(-> & e & -> & Allocation)|(-> & ->)].
  - exists price,M,clock,(Thrown e).
    split;[|left;split;[reflexivity|exists e;now split]].
    rewrite <- (app_nil_r price). eapply passage_join;[exact Push|].
    apply pass_drop. apply linear_throw.
  - set (cl := Cell (S g) (around (with_disjunctions H (ds ++ [VVec (RClass C_LinearConstraint) [v;w]])) cs)).
    exists price,(update a cl M),clock,(Normal (accepted VUnit)).
    split;[|right;split;reflexivity].
    rewrite <- (app_nil_r price). eapply passage_join;[exact Push|].
    unfold base,either_memory,factor_memory. do 2 rewrite NativeUnrTableTree.update_cons_ne by lia.
    apply pass_leave. apply pass_leave. step_control. apply resting.
Qed.

Lemma either_append : forall E M n a p q j k ret K d f g H cs ds xs x ys y,
  let v := constraint_value xs x in let w := constraint_value ys y in
  let L := one_memory (either_memory M n j k) d v in
  let J := Automatic d :: either_stack n ret K in
  let node := ends (other_after a p q n d) J (State L f) (constraint_reply true w) in
  a < n -> S n < d -> d < f ->
  lookup a M = Some (Cell g (around (with_disjunctions H ds) cs)) ->
  exists price N tick result,
    passage E price node (ends ret K (State N tick) result) /\ disj_change a M H cs N result.
Proof.
  intros * Early Before Later Old.
  destruct (either_append_exact E M n a p q j k ret K d f g H cs ds xs x ys y Early Before Later Old)
    as (price & N & tick & result & Text & Effect).
  exists price,N,tick,result. exact (conj Text (appended_change _ _ _ _ _ _ _ _ _ _ Effect)).
Qed.

Lemma failed_finish : forall E M n a p q j k ret K d f v,
  let N := either_memory M n j k in
  let L := one_memory N d v in
  let J := either_stack n ret K in
  let msg := constant_message in
  let error := constraint_reply false (NativeKernelSubtractDiagnostic.malformed msg) in
  passage E (diagnostic_cost (S d) msg)
     (ends (one_after a p q n) J (State N d) error)
     (ends ret K (State M (S (S d))) (constraint_failure E (S d) msg)) /\
  passage E (diagnostic_cost (S f) msg)
     (ends (other_after a p q n d) (Automatic d :: J) (State L f) error)
     (ends ret K (State M (S (S f))) (constraint_failure E (S f) msg)).
Proof.
  intros *. split.
  all: unfold error; cbn [ends constraint_reply];expose_source;apply pass_begin;expose_source;
    eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  1: error_member "one".
  2: error_member "other".
  all: eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  all: eapply pass_part; [exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)|reflexivity|expose_source].
  all: eapply pass_load with (v:=NativeKernelSubtractDiagnostic.malformed msg);
    [exact (NativeCxxLogic.fetch_here_at _ _ _ [PError] _)|reflexivity|reflexivity|expose_source].
  all: apply pass_acquire; cbn [born memory next]; unfold constraint_failure;
    change (copy_needs (NativeKernelSubtractDiagnostic.malformed msg)) with [Text (String.length msg)];
    destruct (serve E _ 0 [Text (String.length msg)]).
  1: do 2 apply pass_drop; apply linear_throw.
  2: do 3 apply pass_drop; apply linear_throw.
  1: do 3 (expose_source;apply pass_leave);expose_source;step_control;apply resting.
  do 4 (expose_source;apply pass_leave);expose_source;step_control;apply resting.
Qed.

Lemma finish_called : forall i origin first u head sigma own h k K M n p rs x y D donor,
  let c := Invoke 463 [RLoc p; RVal (V_wide y)] k in
  let node := at_host i sigma own h c K in let site := (sigma, Running c K (State M n)) in
  followed first head node -> through_call i origin (table_reply i u) head site ->
  client_at i node site -> fetch M p = Some (enc_expression rs x) ->
  holds_terms (memory (blocks D)) donor rs -> NativeCxxLogic.below (next (blocks D)) (memory (blocks D)) ->
  fits_wide x -> fits_wide y ->
  exists history saved f result,
    let target := (sigma,ends k K (State M f) result) in
    let final := response_point (actual i) sigma own saved k K result 0 in
    n <= f /\ finish_answer (kept_pairs rs) (x+y) result /\
    followed first history final /\ through_call i origin (table_reply i u) history target /\
    client_at i final target.
Proof.
  intros * Prefix Before At Get Held Small X Y.
  destruct (finish_invoked i u sigma own h K M n p rs x (RVal (V_wide y)) (KI 128) y k D donor
    Get eq_refl Held Small X Y At)
    as (es & events & saved & last & Path & Keeps & Same & Costs & Through & Ready &
        Charge & Answer & New & Terms).
  remember (finish_plan (actual i) (S (S n)) [] rs (x+y)) as plan eqn:Plan.
  destruct plan as (cost & d & prior).
  cbn [fst snd] in Through,Ready,Path,Answer.
  exists (head ++ es),saved,d,prior.
  split.
  { destruct prior; refine (proj1 (proj2 (course_interval _ _ _ _ _ (proj1 Through) _)));
    intros [Bad|Bad];discriminate. }
  split; [exact Answer|]. split; [exact (follow_part _ _ _ _ _ _ Prefix Path Same)|].
  split; [|exact Ready].
  apply keep_course; [eapply course_app; [exact (proj1 Before)|exact (proj1 Through)]|].
  destruct prior;intros [Lost|Lost];discriminate.
Qed.

Definition either_effect a M H cs L result :=
  disj_change a M H cs L result \/
  (L = M /\ result = Normal (rejected (NativeKernelSubtractDiagnostic.malformed constant_message))).

Lemma reject_either : forall E clock a M H cs,
  either_effect a M H cs M (constraint_failure E clock constant_message).
Proof.
  intros. unfold constraint_failure. destruct (serve E _ _ _) as [err|].
  - left. left. split; [reflexivity|now exists err].
  - right. now split.
Qed.

Definition either_path i origin first u sigma own ret K a M H cs :=
  exists es saved N clock result,
    let target := (sigma,ends ret K (State N clock) result) in
    let final := response_point (actual i) sigma own saved ret K result 0 in
    followed first es final /\ through_call i origin (table_reply i u) es target /\
    client_at i final target /\ either_effect a M H cs N result.

Lemma close_either : forall i origin first u sigma own ret K a M H cs
    head h k F L f prior,
  let node := response_point (actual i) sigma own h k F prior 0 in
  let site := (sigma, ends k F (State L f) prior) in
  followed first head node -> through_call i origin (table_reply i u) head site -> client_at i node site ->
  (exists price N clock result, passage (actual i) price (snd site) (ends ret K (State N clock) result) /\
     either_effect a M H cs N result) ->
  either_path i origin first u sigma own ret K a M H cs.
Proof.
  intros * Prefix Before At (price & N & clock & result & Exit & Effect).
  destruct (response_progress i origin head u sigma own h k F L f prior ret K (State N clock) result price
    Before At Exit) as (es & events & saved & Cost & Paid & Step & Run & Seen).
  exists (head ++ es),saved,N,clock,result. split.
  - exact (follow_part _ _ _ _ _ _ Prefix (physical_client _ _ _ Step) (eq_trans Paid (eq_sym Cost))).
  - exact (conj Run (conj Seen Effect)).
Qed.

(* Both alternatives use the complete finish loop. The disjunction
   becomes visible only after the two moves and vector allocations. *)
Theorem either_invoked : forall i u sigma own h ret K M n a p q rs x vs y j k
    A left B right g H cs ds,
  let c := Invoke 450 (either_args a p j q k) ret in
  let origin := (sigma,Running c K (State M n)) in let first := at_host i sigma own h c K in
  lookup a M = Some (Cell g (around (with_disjunctions H ds) cs)) ->
  fetch M p = Some (enc_expression rs x) -> fetch M q = Some (enc_expression vs y) ->
  holds_terms (memory (blocks A)) left rs -> NativeCxxLogic.below (next (blocks A)) (memory (blocks A)) ->
  holds_terms (memory (blocks B)) right vs -> NativeCxxLogic.below (next (blocks B)) (memory (blocks B)) ->
  fits_wide x -> fits_wide y -> fits_wide j -> fits_wide k -> client_at i first origin ->
  either_path i origin first u sigma own ret K a M H cs.
Proof.
  intros * Get Read1 Read2 Terms1 Low1 Terms2 Low2 X Y P Q At.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
  pose proof (Below _ _ Get) as Early.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Read1 Below) as Old.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Read2 Below) as Older.
  set (N := either_memory M n j k). set (J := either_stack n ret K).
  destruct (reads_client i u sigma own _ _ _ _ _ _
    (either_first (actual i) M n a p q rs x vs y j k ret K Read1 Read2 Older P Q) h At)
    as (pre & out & front & Path & Free & Empty & Run & Seen).
  assert (Rx : fetch N p = Some (enc_expression rs x)).
  { unfold N,either_memory,factor_memory. do 2 rewrite NativeCxxLogic.fetch_there by lia. exact Read1. }
  destruct (finish_called i origin first u pre sigma own front (one_after a p q n) J N (S (S (S n)))
    p rs x j A left (ex_intro _ out (conj Path (eq_trans Empty (eq_sym Free)))) Run Seen Rx Terms1 Low1 X P)
    as (es & saved & d & prior & Time & Answer & Prefix & Through & Ready).
  destruct prior as [one|err].
  2: { eapply close_either; [exact Prefix|exact Through|exact Ready|].
       exists [],M,d,(Thrown err). split; [apply pass_drop; apply linear_throw|].
       left. left. split; [reflexivity|now exists err]. }
  cbn [finish_answer] in Answer.
  destruct (NativeCxxInteger.in_kind (KI 128) (x+j)) eqn:OK.
  2: { eapply close_either; [exact Prefix|exact Through|exact Ready|].
       exists (diagnostic_cost (S d) constant_message),M,(S (S d)),
         (constraint_failure (actual i) (S d) constant_message).
       split; [cbn [snd];rewrite Answer;exact (proj1 (failed_finish (actual i) M n a p q j k ret K d d VUnit))|apply reject_either]. }
  set (v := constraint_value (kept_pairs rs) (x+j)).
  change (Normal one = constraint_reply true v) in Answer.
  rewrite Answer in Prefix,Through,Ready.
  set (L := one_memory N d v). set (F := Automatic d :: J).
  set (next := Invoke 463 [RLoc q;RVal (V_wide k)] (other_after a p q n d)).
  destruct (response_progress i origin es u sigma own saved (one_after a p q n) J N d (constraint_reply true v)
      (fun _ => next) F (State L (S (S d))) (Normal (RVal VUnit)) [] Through Ready
      (either_second (actual i) M n a p q j k ret K d v ltac:(lia) Q))
    as (more & events & held & Cost & No & Move & AtSecond & There).
  pose proof (follow_part _ _ _ _ _ _ Prefix (physical_client _ _ _ Move) (eq_trans No (eq_sym Cost))) as ToSecond.
  assert (Ry : fetch L q = Some (enc_expression vs y)).
  { unfold L,one_memory,N,either_memory,factor_memory. do 3 rewrite NativeCxxLogic.fetch_there by lia. exact Read2. }
  destruct (finish_called i origin first u (es ++ more) sigma own held (other_after a p q n d) F L (S (S d))
    q vs y k B right ToSecond AtSecond There Ry Terms2 Low2 Y Q)
    as (hist & last & f & result & Later & Good & Walk & Call & End).
  eapply close_either; [exact Walk|exact Call|exact End|].
  destruct result as [other|err].
  2: { exists [],M,f,(Thrown err). split; [do 2 apply pass_drop;apply linear_throw|].
       left. left. split; [reflexivity|now exists err]. }
  cbn [finish_answer] in Good. cbn [snd]. rewrite Good. destruct (NativeCxxInteger.in_kind (KI 128) (y+k)) eqn:Enough.
  - destruct (either_append (actual i) M n a p q j k ret K d f g H cs ds
        (kept_pairs rs) (x+j) (kept_pairs vs) (y+k) Early ltac:(lia) ltac:(lia) Get)
      as (price & Z & clock & final & Exit & Result).
    exists price,Z,clock,final. split; [exact Exit|now left].
  - exists (diagnostic_cost (S f) constant_message),M,(S (S f)),
      (constraint_failure (actual i) (S f) constant_message).
    split; [exact (proj2 (failed_finish (actual i) M n a p q j k ret K d f v))|apply reject_either].
Qed.
