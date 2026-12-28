From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTablePickedHost NativeUnrTableCallbacks NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues NativeKernelLinearMembers
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeUnrTableRank NativeUnrTableValues NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeCxxOrderBridge NativeUnrCalls NativeUnrBufferTags.
From CppL Require Import NativeUnrTableDispatch NativeUnrTableSource
  NativeUnrTablePathStep NativeUnrTableClientPath NativeUnrTableRangeSteps.
From CppL Require Import NativeUnrTableSubtractRange NativeUnrTableSubtractText NativeUnrTableSubtractCopy NativeUnrTableQueries.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

From CppL Require Import NativeUnrTableBuildEmpty NativeUnrTableArguments.
From CppL Require Import NativeUnrTableStaticTypes NativeUnrTableStaticSites.
From CppL Require Linear Semantics.
From CppL Require Import NativeUnrTableStaticEntry NativeUnrTableStaticBounds.
From CppL Require NativeKernelLinearWrap.
From CppL Require NativeKernelLinearStatic NativeKernelLinearConstraints.
From CppL Require LinearCanonical.
From CppL Require Import NativeUnrTablePathRanges NativeUnrTableStaticMath.
Local Abbreviation actual i := (allocator (environment i)).
From CppL Require Import NativeUnrTableBuildWrapRange NativeUnrTableStaticRow.
Local Abbreviation iter q idx := (RVal (VIter q idx)).
Local Abbreviation turns := (NativeUnrSource.turns_over 123 125).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation charged := NativeUnrTableStack.charged.
From CppL Require Import NativeUnrTableRegistrationConstrain.
From CppL Require Import NativeUnrTableStaticInvocation.
Import BodySteps.
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry
  NativeUnrMarks.given_here NativeUnrMarks.iterator_here NativeCxxInteger.convert.
Local Opaque static_math static_found static_body narrowed_start bounds_command.
Definition product_method := Eval vm_compute in match kernel_function 445 with
    Some d => match fn_body d with Some b => b | _ => SSkip end | _ => SSkip end.
Definition product_kind := ByValue (RExp (RInt KBool) (RClass C_CoreError)).
Definition product_env a p :=
  [("primitive",LRef (RClass C_Prim) p); ("this",LRef RAny (at_cell a))].
Definition product_leave := fun c => NativeUnrSource.returned product_kind c Return.
Definition expression_kind := RExp (RClass C_Expression) (RClass C_CoreError).
Definition range_type := ROpt (RPair (RInt (KI 128)) (RInt (KI 128))).
Definition product_lhs a p l := ("lhs", LObj expression_kind (at_cell l)) :: product_env a p.
Definition product_rhs a p l r := ("rhs", LObj expression_kind (at_cell r)) :: product_lhs a p l.
Definition product_left a p l r m := ("left", LObj range_type (at_cell m)) :: product_rhs a p l r.
Definition product_right a p l r m n := ("right", LObj range_type (at_cell n)) :: product_left a p l r m.
Definition product_drop (ret : control -> command) out := Leave (ret out).
Definition product_one := product_drop (fun out => then_ (done out) (done CNext) product_leave).
Definition product_two := product_drop product_one.
Definition product_three := product_drop product_two.
Definition product_four := product_drop product_three.

Definition after_second_value := Eval vm_compute in match product_method with
  SBlock (SSeq _ (SSeq _ (SSeq _ (SSeq _ rest)))) => rest | _ => SSkip end.
Definition after_left_range := Eval vm_compute in match after_second_value with
  SSeq _ (SSeq _ rest) => rest | _ => SSkip end.
Definition after_right_range := Eval vm_compute in match after_left_range with SSeq _ rest => rest | _ => SSkip end.

Definition check_second a p l r :=
  run_statement product_kind None (product_rhs a p l r) after_second_value (fun _ => done CNext) product_two.
Definition call_second_range a p l r m :=
  run_statement product_kind None (product_left a p l r m) after_left_range (fun _ => done CNext) product_three.
Definition check_ranges a p l r m n :=
  run_statement product_kind None (product_right a p l r m n) after_right_range (fun _ => done CNext) product_four.
Definition expression_ok rs z := VExp (RClass C_Expression) (RClass C_CoreError) true (enc_expression rs z).
Definition expression_part l := extend 0 (at_cell l) PSome.
Definition call_range a l k := Invoke 446 [RLoc (at_cell a);RLoc (expression_part l)] k.
Definition range_cell choice :=
  VOpt (RPair (RInt (KI 128)) (RInt (KI 128))) (option_map (fun p => VPair (V_wide (fst p)) (V_wide (snd p))) choice).

Lemma first_range : forall E M n a p l r lhs x rhs y fields K,
  lookup l M = Some (Cell 0 (expression_ok lhs x)) ->
  lookup r M = Some (Cell 0 (expression_ok rhs y)) ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  exists k,
    (forall choice, exists enter, k (static_option choice) = Begin (range_cell choice) enter /\
      forall slot, enter (at_cell slot) = call_second_range a p l r slot) /\
    passage E [] (Running (check_second a p l r) K (State M n))
      (Running (call_range a l k) K (State M n)).
Proof.
  intros * L R See.
  pose proof (NativeCxxHeapLogic.fetch_cell _ _ _ _ L) as Left.
  pose proof (NativeCxxHeapLogic.fetch_cell _ _ _ _ R) as Right.
  eexists. split.
  2: { expose_source. eapply pass_load; [exact Right|reflexivity|reflexivity|]. expose_source.
    eapply pass_load; [exact Left|reflexivity|reflexivity|]. expose_source.
    eapply pass_load; [exact Left|reflexivity|reflexivity|]. expose_source.
    eapply pass_part; [exact L|reflexivity|]. expose_source.
    eapply pass_peek; [exact See|reflexivity|]. apply resting. }
  intros. eexists. split; [reflexivity|intros; reflexivity].
Qed.

Lemma second_range : forall E M n a p l r m rhs y fields K,
  lookup r M = Some (Cell 0 (expression_ok rhs y)) ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  exists k,
    (forall choice, exists enter, k (static_option choice) = Begin (range_cell choice) enter /\
      forall slot, enter (at_cell slot) = check_ranges a p l r m slot) /\
    passage E [] (Running (call_second_range a p l r m) K (State M n))
      (Running (call_range a r k) K (State M n)).
Proof.
  intros * R See.
  pose proof (NativeCxxHeapLogic.fetch_cell _ _ _ _ R) as Right.
  eexists. split.
  2: { expose_source. eapply pass_load; [exact Right|reflexivity|reflexivity|]. expose_source.
    eapply pass_load; [exact Right|reflexivity|reflexivity|]. expose_source.
    eapply pass_part; [exact R|reflexivity|]. expose_source.
    eapply pass_peek; [exact See|reflexivity|]. apply resting. }
  intros. eexists. split; [reflexivity|intros; reflexivity].
Qed.

Definition range_heap (M : list (nat * cell)) (m n : nat) x y :=
  (n,Cell 0 (range_cell y)) :: (m,Cell 0 (range_cell x)) :: M.
Definition fits_range (choice : option (Z * Z)) :=
  forall x y, choice = Some (x,y) -> fits_wide x /\ fits_wide y.

Lemma both_ranges : forall i u sigma own (A : state) B (m op j : nat) cq gq t
    M c a p l r lhs x rhs y ds limits G fuel St K D dc dg left T tc tg right,
  NativeKernelLinear.builder_at M a ds limits G fuel St -> range_link a M B m cq gq t ->
  NativeCxxLogic.below c M ->
  lookup l M = Some (Cell 0 (expression_ok lhs x)) -> lookup r M = Some (Cell 0 (expression_ok rhs y)) ->
  natural_table T_terms D dc dg left (map fst lhs) -> rows left = enc_terms lhs -> rows_fit lhs -> fits_wide x ->
  natural_table T_terms T tc tg right (map fst rhs) -> rows right = enc_terms rhs -> rows_fit rhs -> fits_wide y ->
  exists f d lo hi,
    S (S c) <= f /\ S (S (S f)) <= d /\ fits_range lo /\ fits_range hi /\
    reads_to i u sigma own (check_second a p l r) K (State M c)
      (check_ranges a p l r f d) (Automatic d::Automatic f::K) (State (range_heap M f d lo hi) (S d)).
Proof.
  intros i u sigma own A B m op j cq gq t M c a p l r lhs x rhs y ds limits G fuel St K
    D dc dg left T tc tg right Model Link Low L R Input Ls Lfit X Other Rs Rfit Y.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as [fields Obj].
  destruct (first_range (actual i) M c a p l r lhs x rhs y fields K L R Obj) as (k & Accept & Before).
  assert (Read : fetch M (expression_part l) = Some (enc_expression lhs x)).
  { exact (NativeCxxLogic.fetch_extend M (at_cell l) PSome _ _
      _ L (NativeCxxHeapLogic.fetch_cell _ _ _ _ L) eq_refl). }
  destruct (static_range_table i u sigma own A B m op j cq gq t K M c a (expression_part l) k
    ds limits G fuel St lhs x D dc dg left Model Link Low Read X Input Ls Lfit)
    as (f & lo & Next & Good & First).
  set (N := (f,Cell 0 (range_cell lo))::M).
  assert (Ext : NativeCxxLogic.extends M N) by (unfold N;
    eapply NativeCxxLogic.extends_cons; [apply NativeCxxLogic.extends_refl|exact Low|lia]).
  assert (Small : NativeCxxLogic.below (S f) N).
  { unfold N. apply NativeCxxLogic.below_cons; [|lia].
    eapply NativeCxxLogic.below_later; [exact Low|lia]. }
  assert (Stay : range_link a N B m cq gq t).
  { destruct Link as (Table & Earlier & Field). split; [exact Table|]. split; [exact Earlier|].
    eapply NativeCxxLogic.fetch_extends; eassumption. }
  pose proof (NativeKernelLinearConstraints.builder_at_extends _ _ _ _ _ _ _ _ Model Ext) as Current.
  pose proof (Ext _ _ R) as Rnow.
  destruct (second_range (actual i) N (S f) a p l r f rhs y fields (Automatic f::K) Rnow
    (NativeCxxLogic.fetch_extends _ _ _ _ Obj Ext)) as (h & Finish & Between).
  assert (Read' : fetch N (expression_part r) = Some (enc_expression rhs y)).
  { exact (NativeCxxLogic.fetch_extend N (at_cell r) PSome _ _
      _ Rnow (NativeCxxHeapLogic.fetch_cell _ _ _ _ Rnow) eq_refl). }
  destruct (static_range_table i u sigma own A B m op j cq gq t (Automatic f::K) N (S f)
    a (expression_part r) h ds limits G fuel St rhs y T tc tg right Current Stay Small Read' Y Other Rs Rfit)
    as (d & hi & Time & Fine & Second).
  exists f,d,lo,hi. split; [exact Next|]. split; [exact Time|].
  split; [exact Good|]. split; [exact Fine|].
  eapply reads_join; [apply reads_client; exact Before|].
  eapply reads_join; [exact First|].
  destruct (Accept lo) as (enter & Cell1 & Tail). rewrite Cell1.
  eapply reads_join; [|eapply reads_join; [exact Second|]].
  - apply reads_client. apply pass_begin. cbn [next]. rewrite Tail. exact Between.
  - destruct (Finish hi) as (leave & Cell2 & Last). rewrite Cell2.
    apply reads_client. apply pass_begin. cbn [next]. rewrite Last. apply resting.
Qed.
