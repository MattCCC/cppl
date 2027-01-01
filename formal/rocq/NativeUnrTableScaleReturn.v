From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxSemantics
  NativeCxxMachine NativeCxxPlatform NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelLinearState NativeKernelOrderedTable NativeUnrTarget NativeUnrMachine NativeUnrLibrary
  NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers NativeUnrPlatforms
  NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableTree NativeUnrTablePickedHost
  NativeUnrTablePicks NativeUnrTableStored NativeUnrTableOrigin NativeUnrTableOwnership
  NativeUnrTableBufferFrame NativeUnrTableProjection NativeUnrTableStorage NativeUnrTableRouting NativeUnrTableAgreement
  NativeUnrTableClientPath NativeUnrTableAlive NativeUnrTableReceivers NativeUnrTableRowAccess
  NativeUnrTableSumRequest NativeUnrTableRequests NativeUnrTableRevisit.
From CppL Require NativeCxxLogic NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferSource.
From CppL Require Import NativeUnrTableRegistrationFlow NativeUnrTableSubtractText
  NativeUnrTableSubtractReference NativeUnrTableSites NativeUnrTableInitialBuilder NativeUnrTableCacheMiss NativeUnrTableRegistrationTerms
  NativeUnrTableBirth NativeUnrTableAllocation NativeUnrTableSearch NativeUnrTableLogic.
From CppL Require NativeUnrTableCacheTag NativeUnrTableRecorded NativeCxxHeapLogic
  NativeUnrSource NativeUnrMarks NativeUnrTableBuilder NativeKernelLinearConstraints.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Local Abbreviation runs := (walk NativeUnrTableRouting.point event NativeUnrTableRouting.stepP).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.

From CppL Require Import NativeUnrTableBuildNegated NativeUnrTableScaleProduct NativeUnrTableScaleText
  NativeUnrTableSubtractResult NativeUnrTableRangeSteps NativeUnrTablePathStep NativeUnrTableInsert
  NativeUnrTableScaleInvocation NativeUnrTableSubtractLoop NativeUnrTableCopiedRows NativeUnrTableSumCalls.
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class
  NativeUnrMarks.table_entry NativeUnrMarks.given_here.
Local Abbreviation row_iter q j := (RVal (VIter q j)).
Local Abbreviation range_loop := (NativeUnrSource.turns_over 123 125).

From CppL Require Import NativeUnrTableScaleMultiply NativeUnrTableArguments NativeUnrTableRegistrationConstrain
  NativeUnrTableCopyReceipt NativeUnrTableRegionUpdate NativeUnrTableSubtractRange NativeUnrTableRouting.
From CppL Require NativeUnrRun NativeUnrCalls NativeUnrBufferClient NativeUnrBufferTags NativeCxxOrderBridge.
From CppL Require Import NativeUnrTableExpressionFrame.
Import BodySteps.
Local Abbreviation kernel_marks := NativeUnrRun.kernel_marks.
Definition bound_loop f n :=
  let q := stamped 1 (terms f) in
  turn_cont q 0 1 0 (scale_body (S n) n (at_cell f)) (scale_ret n (at_cell f)).
Definition negative_terms : list (nat * Z) := [(0,(-1)%Z)].
Definition product_frame L n := working (S n) (factor_memory n (-1) L) 1 negative_terms 0.
Definition after_product n := S (product_clock (S (S n))).
Definition after_negation n := S (S (S (S (after_product n)))).

Lemma retained_single : forall f n L,
  let N := product_frame L n in
  f < n -> lookup f L = Some (Cell 1 (enc_expression [(0,1%Z)] 0)) ->
  map_at T_terms [(V_index 0,V_wide 1)] 1 (State N (after_product n)) (terms f) /\
  fetch N (constant_field (at_cell f)) = Some (V_wide 0).
Proof.
  intros * Old CellAt.
  assert (There : lookup f N = Some (Cell 1 (enc_expression [(0,1%Z)] 0))).
  { unfold N,product_frame,working,factor_memory.
    do 2 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact CellAt. }
  split.
  - exists (enc_expression [(0,1%Z)] 0). exact (conj There (conj (or_introl eq_refl) eq_refl)).
  - exact (NativeCxxLogic.fetch_member _ _ F_constant _ _
      (NativeCxxHeapLogic.fetch_cell _ _ _ _ There) eq_refl).
Qed.

From CppL Require NativeCxxInteger NativeKernelLinear.
Lemma scale_ready_at : forall E L q n ret K g rs x c,
  let N := working (S n) (factor_memory n (-1) L) g rs 0 in
  let F := scale_stack n negated_return (Caller ret :: K) in
  let src := at_cell (S n) in let out := constant_field src in
  let z := (x * -1)%Z in
  NativeCxxLogic.below c N ->
  fetch N (constant_field q) = Some (V_wide x) ->
  fits_wide x -> fits_wide z ->
  exists k,
    recording E [ChangeCell false out (V_wide z)]
      (Running (scale_ret n q CNext) F (State N c))
      (Running (Invoke 129 [RMove src] k) F
        (State (working (S n) (factor_memory n (-1) L) g rs z) (S (S (S (S c)))))) /\
    k (RVal (enc_expression rs z)) = Leave (Leave (Return (successful rs z))).
Proof.
  intros * Low Read X ZOK.
  set (v := enc_expression rs 0).
  pose proof (NativeCxxLogic.fetch_here (S n) g v [] (factor_memory n (-1)%Z L)) as Root.
  assert (Old : fetch N out = Some (V_wide 0)).
  { exact (NativeCxxLogic.fetch_member _ _ F_constant _ _ Root eq_refl). }
  assert (Factor : fetch N (at_cell n) = Some (V_wide (-1)%Z)).
  { unfold N,working. rewrite NativeCxxLogic.fetch_there by (change (n <> S n);lia).
    exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
  assert (Put : assign false N out (V_wide (NativeCxxInteger.convert (KI 128) z)) =
      Some (working (S n) (factor_memory n (-1) L) g rs (NativeCxxInteger.convert (KI 128) z))).
  { apply NativeCxxLogic.assign_here. reflexivity. }
  assert (Y : NativeKernelObjects.fits_wide (-1)%Z) by (unfold NativeKernelObjects.fits_wide;lia).
  eexists. split.
  - expose_source. eapply (product_order_observed ask_event write_event
      (constant_field q) (at_cell n) out x (-1)%Z).
    { intro;reflexivity. } { intro;reflexivity. } { intro;reflexivity. }
    { exact Read. } { exact Factor. } { exact X. } { exact Y. }
    expose_source.
    lazymatch goal with |- recording _ _ (Running (Invoke ?id _ _) _ _) _ => change id with 425%positive end.
    pose proof (@multiply_given_observed ClientOnly event ask_event write_event E N (S c)
      out v 0 x (-1)%Z _ (RVal (V_wide x)) (RVal (V_wide (-1)%Z))
      (NativeCxxLogic.below_later _ _ _ Low (Nat.le_succ_diag_r _)) Root eq_refl Old
      eq_refl eq_refl X Y Put) as Mul.
    pose proof (proj2 (NativeKernelLinear.wide_in_kind z) ZOK) as Fit.
    fold z in Mul. rewrite (NativeCxxInteger.convert_in_kind _ _ Fit),Fit in Mul.
    refine (seen_passage_join ask_event write_event E [ChangeCell false out (V_wide z)] _ _ [] _ (Mul _ _) _).
    assert (Move : NativeUnrMarks.given_here kernel_marks division_scope "result" = true)
      by (vm_compute; reflexivity).
    assert (Give : NativeUnrMarks.table_entry kernel_marks NativeUnrMarks.Gives [true] = Some 129%positive)
      by (vm_compute; reflexivity).
    expose_source.
    lazymatch goal with |- recording _ _ (Running ?cmd _ _) _ =>
      lazymatch cmd with context [NativeUnrMarks.given_here _ ?sc _] => change sc with division_scope end
    end.
    rewrite Move,Give. expose_source. apply (seen_resting ask_event write_event).
  - reflexivity.
Qed.

Lemma scale_ready : forall E L f n ret K g rs x c,
  let N := working (S n) (factor_memory n (-1) L) g rs 0 in
  let F := scale_stack n negated_return (Caller ret :: K) in
  let src := at_cell (S n) in let out := constant_field src in
  let z := (x * -1)%Z in
  NativeCxxLogic.below c N ->
  fetch N (constant_field (at_cell f)) = Some (V_wide x) ->
  fits_wide x -> fits_wide z ->
  exists k,
    recording E [ChangeCell false out (V_wide z)]
      (Running (scale_ret n (at_cell f) CNext) F (State N c))
      (Running (Invoke 129 [RMove src] k) F
        (State (working (S n) (factor_memory n (-1) L) g rs z) (S (S (S (S c)))))) /\
    k (RVal (enc_expression rs z)) = Leave (Leave (Return (successful rs z))).
Proof. intros E L f. exact (scale_ready_at E L (at_cell f)). Qed.

Lemma ready_to_give : forall E L f n ret K,
  let N := product_frame L n in let F := scale_stack n negated_return (Caller ret :: K) in
  let src := at_cell (S n) in let out := constant_field src in
  let v := enc_expression negative_terms 0 in
  NativeCxxLogic.below (after_product n) N ->
  fetch N (constant_field (at_cell f)) = Some (V_wide 0) ->
  exists k,
    recording E [ChangeCell false out (V_wide 0)]
      (Running (scale_ret n (at_cell f) CNext) F (State N (after_product n)))
      (Running (Invoke 129 [RMove src] k) F (State N (after_negation n))) /\
    k (RVal v) = Leave (Leave (Return (successful negative_terms 0))).
Proof.
  intros * Low Read. exact (scale_ready E L f n ret K 1 negative_terms 0%Z (after_product n)
    Low Read ltac:(unfold fits_wide;lia) ltac:(unfold fits_wide;lia)).
Qed.

Definition exit_events n :=
  [Action Control;Action Access;Action Control;EndCell (S n);EndCell n;Action Control;Action Control].

Definition give_head a tail :=
  Action Control :: Action Access :: Action Control :: EndCell a :: tail.

Definition give_events n tail := give_head (S n) (EndCell n :: tail).

Lemma expression_give_trace : forall E L a K k g rs x d c tail final,
  let N := working a L g rs x in let F := Automatic a :: K in
  let p := at_cell a in let v := enc_expression rs x in
  k (RVal v) = Leave c ->
  @client_trace_in ClientOnly E (Running c K (State L d)) tail final ->
  @client_trace_in ClientOnly E (Running (Invoke 129 [RMove p] k) F (State N d))
    (give_head a tail) final.
Proof.
  intros * Give Tail. unfold give_head.
  assert (Mark : NativeUnrMarks.mark_at kernel_marks 129 = None) by (vm_compute;reflexivity).
  assert (Call : NativeUnrRun.kernel_enter 129 [RMove p] =
    Load p (fun x => Return (RVal x))).
  { rewrite (NativeUnrRun.kernel_tabled 129 NativeUnrMarks.Gives [RMove p] ltac:(vm_compute;reflexivity)).
    reflexivity. }
  refine (More _ _ _ _ _ _ _ _ _).
  - split;[exact I|]. intros own _. split;[apply outside_number;exact Mark|].
    cbn [H.strayb]. now rewrite (outside_number _ Mark).
  - intros. reflexivity.
  - rewrite Call.
    assert (Read : fetch N p = Some v) by exact (NativeCxxLogic.fetch_here _ _ _ [] _).
    refine (More _ _ _ (Running (Return (RVal v)) (Caller k :: F) (State N d)) _ _ _ _ _).
    + split;[reflexivity|intros own Tags]. split;[exact I|].
      refine (NativeUnrTableBirth.reads_value _ _ _ _ Tags Read _). intros cls xs Bad. discriminate Bad.
    + intros. cbn [step NativeUnrMachine.perform memory]. now rewrite Read.
    + refine (More _ _ _ (Running (k (RVal v)) F (State N d)) _ _ _ _ _).
      { split;[reflexivity|intros;exact (conj I eq_refl)]. }
      { intros;reflexivity. }
      rewrite Give.
      refine (More _ _ _ (Running c K (State L d)) _ _ _ _ _).
      { split;[reflexivity|intros;exact (conj I eq_refl)]. }
      { intros. cbn [step NativeUnrMachine.perform release memory next N working F].
        now rewrite Nat.eqb_refl. }
      exact Tail.
Qed.

Lemma local_give_trace : forall E L n item K k g rs x d c tail final,
  let N := working (S n) ((n,item)::L) g rs x in let F := Automatic (S n) :: Automatic n :: K in
  let p := at_cell (S n) in let v := enc_expression rs x in
  k (RVal v) = Leave (Leave c) ->
  @client_trace_in ClientOnly E (Running c K (State L d)) tail final ->
  @client_trace_in ClientOnly E (Running (Invoke 129 [RMove p] k) F (State N d))
    (give_events n tail) final.
Proof.
  intros * Give Tail.
  refine (expression_give_trace E ((n,item)::L) (S n) (Automatic n :: K) k g rs x d (Leave c)
    (EndCell n :: tail) final Give _).
  refine (More _ _ _ (Running c K (State L d)) _ _ _ _ _).
  - split;[reflexivity|intros;exact (conj I eq_refl)].
  - intros. cbn [step NativeUnrMachine.perform release memory next].
    now rewrite Nat.eqb_refl.
  - exact Tail.
Qed.

Lemma scale_give_trace : forall E L n ret K k g rs x d,
  let N := working (S n) (factor_memory n (-1) L) g rs x in let F := scale_stack n negated_return (Caller ret :: K) in
  let p := at_cell (S n) in let v := enc_expression rs x in
  let result := successful rs x in
  k (RVal v) = Leave (Leave (Return result)) ->
  @client_trace_in ClientOnly E (Running (Invoke 129 [RMove p] k) F (State N d))
    (exit_events n) (Running (ret result) K (State L d)).
Proof.
  intros * Give.
  refine (local_give_trace E L n (Cell 0 (V_wide (-1))) (Caller negated_return :: Caller ret :: K)
    k g rs x d (Return result) [Action Control;Action Control] _ Give _).
  do 2 (econstructor;[split;[reflexivity|intros;exact (conj I eq_refl)]|intros;reflexivity|]).
  constructor.
Qed.

Lemma give_trace : forall E L n ret K k,
  let N := product_frame L n in let F := scale_stack n negated_return (Caller ret :: K) in
  let p := at_cell (S n) in let v := enc_expression negative_terms 0 in
  let result := successful negative_terms 0 in let d := after_negation n in
  k (RVal v) = Leave (Leave (Return result)) ->
  @client_trace_in ClientOnly E (Running (Invoke 129 [RMove p] k) F (State N d))
    (exit_events n) (Running (ret result) K (State L d)).
Proof. intros * Give. exact (scale_give_trace E L n ret K k 1 negative_terms 0%Z d Give). Qed.

From CppL Require NativeUnrTableBuildReturn.
Lemma traced_client : forall i tau own h cmd K M n events next J L d,
  client_at i (at_host i tau own h cmd K) (tau,Running cmd K (State M n)) ->
  @client_trace_in ClientOnly (actual i) (Running cmd K (State M n)) events (Running next J (State L d)) ->
  exists final, walk NativeUnrBufferEndpoint.point event non_table_step
    (at_host i tau own h cmd K) events (at_host i tau own final next J) /\
    client_at i (at_host i tau own final next J) (tau,Running next J (State L d)).
Proof.
  exact NativeUnrTableBuildReturn.client_from_trace.
Qed.

Lemma expression_give_steps : forall i tau own h K p k M d rs amount,
  let c := Invoke 129 [RMove p] k in
  let v := enc_expression rs amount in let J := Caller k :: K in
  let read := Load p (fun x => Return (RVal x)) in
  let back := Return (RVal v) in
  client_at i (at_host i tau own h c K) (tau,Running c K (State M d)) ->
  fetch M p = Some v ->
  non_table_step (at_host i tau own h c K) = Some (Action Control,at_host i tau own h read J) /\
  non_table_step (at_host i tau own h read J) = Some (Action Access,at_host i tau own h back J) /\
  non_table_step (at_host i tau own h back J) = Some (Action Control,at_host i tau own h (k (RVal v)) K).
Proof.
  intros * ((_ & Seen) & (_ & _ & _ & Tags) & _) Read.
  assert (Mark : NativeUnrMarks.mark_at kernel_marks 129 = None) by (vm_compute;reflexivity).
  assert (Call : NativeUnrRun.kernel_enter 129 [RMove p] = read).
  { rewrite (NativeUnrRun.kernel_tabled 129 NativeUnrMarks.Gives [RMove p] ltac:(vm_compute;reflexivity)).
    reflexivity. }
  split.
  - unfold non_table_step,NativeUnrBufferEndpoint.stepP,NativeUnrBufferEndpoint.advance,H.ppace,H.pstep,H.pperform.
    cbn [fst snd at_table c calls_table].
    rewrite (outside_number 129 Mark),NativeUnrCalls.same_entered,Call. reflexivity.
  - split;[|reflexivity].
    assert (Off : H.whole own p = false).
    { refine (NativeUnrTableBirth.reads_value _ _ _ _ Tags Read _). intros a xs Bad. discriminate Bad. }
    assert (Get : fetch (memory (view NativeUnrBufferSource.kernel_anatomy own h)) p = Some v).
    { assert (Eq : view NativeUnrBufferSource.kernel_anatomy own h = State M d) by (inversion Seen;reflexivity).
      now rewrite Eq. }
    unfold non_table_step,NativeUnrBufferEndpoint.stepP,NativeUnrBufferEndpoint.advance,H.ppace,H.pstep,H.pperform.
    cbn [fst snd at_table read calls_table]. rewrite Off.
    destruct (resolve NativeUnrBufferSource.kernel_anatomy own h p) as [l|] eqn:Place.
    + rewrite (NativeUnrBufferClient.resolve_reads _ _ _ _ Place (H.whole_false _ _ Off)) in Get.
      rewrite Get. reflexivity.
    + rewrite (NativeUnrBufferClient.resolve_none _ _ _ Place) in Get. discriminate.
Qed.

Lemma give_steps : forall i tau own h K p k M d,
  let c := Invoke 129 [RMove p] k in
  let v := enc_expression negative_terms 0 in let J := Caller k :: K in
  let read := Load p (fun x => Return (RVal x)) in
  let back := Return (RVal v) in
  client_at i (at_host i tau own h c K) (tau,Running c K (State M d)) ->
  fetch M p = Some v ->
  non_table_step (at_host i tau own h c K) = Some (Action Control,at_host i tau own h read J) /\
  non_table_step (at_host i tau own h read J) = Some (Action Access,at_host i tau own h back J) /\
  non_table_step (at_host i tau own h back J) = Some (Action Control,at_host i tau own h (k (RVal v)) K).
Proof.
  intros * At Read. exact (expression_give_steps i tau own h K p k M d negative_terms 0%Z At Read).
Qed.

Lemma unarmed_head : forall p e next, non_table_step p = Some (e,next) ->
  forall r site events z, runs (r,(A.outside false site p,0)) (e::events) z ->
  exists t, stepP (r,(A.outside false site p,0)) = Some (e,(t,(A.outside false site next,0))) /\
    runs (t,(A.outside false site next,0)) events z.
Proof.
  intros * One r site events z Run.
  inversion Run as [|? j [t w] fs ? Step More];subst j fs.
  pose proof (unarmed_step _ _ _ _ _ _ _ One Step) as Eq. subst w. exists t. now split.
Qed.

Lemma retire_local : forall n r v z tail, snd (snd r) = None ->
  runs (r,v) (EndCell n :: tail) z -> Forall cleanup_event tail ->
  outgoing (fst (fst z)) = outgoing (fst r).
Proof.
  intros * Clear Run Clean. inversion Run as [|? j [t w] fs ? One More];subst j fs.
  rewrite (cleanup_walk _ _ _ More Clean).
  destruct (step_edit _ _ _ _ _ One) as [(E & st & l & x & ds & Copy)|
    [(l & site & raw & Mark & _)|[Eq|[(b & site & client0 & Active & Eq)|(s & Wrote & Eq)]]]].
  - discriminate (proj1 (acquire_prepared _ _ _ _ _ _ _ _ _ _ Copy One)).
  - congruence.
  - cbn [fst]. now rewrite Eq.
  - cbn [fst]. rewrite Eq. unfold client_event. destruct (snd (snd client0));reflexivity.
  - cbn [fst]. now rewrite Eq.
Qed.

Lemma retire_factor : forall n r v z, snd (snd r) = None ->
  runs (r,v) [EndCell n;Action Control;Action Control] z ->
  outgoing (fst (fst z)) = outgoing (fst r).
Proof.
  intros * Clear Run. refine (retire_local _ _ _ _ _ Clear Run _).
  constructor;[exact I|constructor;[exact I|constructor]].
Qed.

Lemma expression_rows_given : forall i tau own h K L a cont k r site last z q g tree stamp rs amount d tail,
  let N := working a L stamp rs amount in let F := Automatic a :: K in
  let p := at_cell a in let v := enc_expression rs amount in
  let c := Invoke 129 [RMove p] k in let first := at_host i tau own h c F in
  k (RVal v) = Leave cont ->
  client_at i first (tau,Running c F (State N d)) ->
  walk NativeUnrBufferEndpoint.point event non_table_step first (give_head a tail) last ->
  runs (r,(A.outside false site first,0)) (give_head a tail) z ->
  addresses (fst r) (terms a) = Some q -> table_in (memory (space (fst r))) q g tree ->
  exists u after, outgoing (fst u) = Some tree /\ snd (snd u) = None /\
    runs (u,(A.outside false site after,0)) tail z.
Proof.
  intros * Give At Walk Run Addr Header.
  destruct (expression_give_steps i tau own h F p k N d rs amount At (NativeCxxLogic.fetch_here _ _ _ [] _))
    as (First & Second & Third).
  unfold v in Give. rewrite Give in Third.
  destruct (unarmed_head _ _ _ First _ _ _ _ Run) as (x & Call & Next).
  destruct (unarmed_head _ _ _ Second _ _ _ _ Next) as (y & Read & Tail).
  destruct (unarmed_head _ _ _ Third _ _ _ _ Tail) as (t & Back & More).
  set (leave := Leave cont).
  assert (Steps : walk NativeUnrBufferEndpoint.point event non_table_step first
    [Action Control;Action Access;Action Control] (at_host i tau own h leave F)).
  { econstructor;[exact First|]. econstructor;[exact Second|]. econstructor;[exact Third|constructor]. }
  pose proof (drop_walk _ _ _ _ _ Steps (EndCell a :: tail) last Walk) as Ends.
  inversion Ends as [|? j after fs ? Last Rest];subst j fs.
  destruct (unarmed_head _ _ _ Last _ _ _ _ More) as (u & End & Post).
  destruct (given_header r site (actual i) tau own h K
    p k v cont x y t u after q g tree
    Call Read Back End Addr Header) as [Out Done].
  exists u,after. exact (conj Out (conj Done Post)).
Qed.

Lemma local_rows_given : forall i tau own h K L n item cont k r site last z q g tree stamp rs amount d tail,
  let N := working (S n) ((n,item)::L) stamp rs amount in let F := Automatic (S n) :: Automatic n :: K in
  let p := at_cell (S n) in let v := enc_expression rs amount in
  let c := Invoke 129 [RMove p] k in let first := at_host i tau own h c F in
  k (RVal v) = Leave (Leave cont) -> Forall cleanup_event tail ->
  client_at i first (tau,Running c F (State N d)) ->
  walk NativeUnrBufferEndpoint.point event non_table_step first (give_events n tail) last ->
  runs (r,(A.outside false site first,0)) (give_events n tail) z ->
  addresses (fst r) (terms (S n)) = Some q -> table_in (memory (space (fst r))) q g tree ->
  outgoing (fst (fst z)) = Some tree /\ (tail = [] -> snd (snd (fst z)) = None).
Proof.
  intros * Give Clean At Walk Run Addr Header.
  destruct (expression_rows_given i tau own h (Automatic n :: K) ((n,item)::L) (S n)
    (Leave cont) k r site last z q g tree stamp rs amount d (EndCell n :: tail) Give At Walk Run Addr Header)
    as (u & after & Out & Done & Post).
  split;[now rewrite (retire_local _ _ _ _ _ Done Post Clean)|].
  intros ->. inversion Post as [|? j [b w] fs ? Step Nil];subst j fs. inversion Nil; subst.
  unfold stepP in Step.
  destruct (select _ _) as [start|] eqn:Pick;[|discriminate].
  destruct (P.stepP _) as [[ev y']|];[|discriminate].
  destruct (prepare _ _) as [ready|];[|discriminate].
  injection Step as -> <- <-. cbn [fst snd]. unfold next_return. rewrite Done.
  destruct (snd (A.active (fst start))); reflexivity.
Qed.

Lemma rows_given : forall i tau own h K L n ret k r site last z q g tree stamp rs amount d,
  let N := working (S n) (factor_memory n (-1) L) stamp rs amount in let F := scale_stack n negated_return (Caller ret :: K) in
  let p := at_cell (S n) in let v := enc_expression rs amount in
  let c := Invoke 129 [RMove p] k in let first := at_host i tau own h c F in
  k (RVal v) = Leave (Leave (Return (successful rs amount))) ->
  client_at i first (tau,Running c F (State N d)) ->
  walk NativeUnrBufferEndpoint.point event non_table_step first (exit_events n) last ->
  runs (r,(A.outside false site first,0)) (exit_events n) z ->
  addresses (fst r) (terms (S n)) = Some q -> table_in (memory (space (fst r))) q g tree ->
  outgoing (fst (fst z)) = Some tree.
Proof.
  intros * Give At Walk Run Addr Header.
  refine (proj1 (local_rows_given i tau own h (Caller negated_return :: Caller ret :: K) L n (Cell 0 (V_wide (-1)))
    (Return (successful rs amount)) k r site last z q g tree stamp rs amount d
    [Action Control;Action Control] Give _ At Walk Run Addr Header)).
  constructor;[exact I|constructor;[exact I|constructor]].
Qed.

Lemma result_given : forall i tau own h K L n ret k r site last z q g tree,
  let N := product_frame L n in let F := scale_stack n negated_return (Caller ret :: K) in
  let p := at_cell (S n) in let v := enc_expression negative_terms 0 in
  let c := Invoke 129 [RMove p] k in let first := at_host i tau own h c F in
  let d := after_negation n in
  k (RVal v) = Leave (Leave (Return (successful negative_terms 0))) ->
  client_at i first (tau,Running c F (State N d)) ->
  walk NativeUnrBufferEndpoint.point event non_table_step first (exit_events n) last ->
  runs (r,(A.outside false site first,0)) (exit_events n) z ->
  addresses (fst r) (terms (S n)) = Some q -> table_in (memory (space (fst r))) q g tree ->
  outgoing (fst (fst z)) = Some tree.
Proof.
  intros * Give At Walk Run Addr Header.
  exact (rows_given i tau own h K L n ret k r site last z q g tree 1 negative_terms 0%Z d
    Give At Walk Run Addr Header).
Qed.

From CppL Require Import NativeUnrTableIterators.

Lemma cursor_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data site e rest tau own h K M c p g T rows index id k dest,
  let q := stamped g p in let arg := row_iter q index in let cmd := Invoke id [arg] k in
  let first := at_host i tau own h cmd K in let x := (data,(A.outside false site first,0)) in
  let run := k (iterator_reply id q index) in
  es = prefix ++ e :: rest -> runs (initial i init) prefix x -> runs x (e::rest) z ->
  calling (snd z) = Some dest -> src own h = State M c ->
  map_at T rows g (State M c) p -> index < List.length rows ->
  (id = 123%positive \/ id = 125%positive) ->
  exists fs y post out,
    let start := at_host i tau own h run K in
    only_reads i init prefix (prefix ++ fs) /\
    e :: rest = fs ++ post /\ runs x fs y /\ runs y post z /\
    snd y = (A.outside false out start,0) /\ client_at i start (tau,Running run K (State M c)) /\
    read_transfer data (fst y) /\
    headers (fst (fst y)) = headers (fst data) /\ memory (space (fst (fst y))) = memory (space (fst data)).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End Source Map Valid Id.
  assert (Base : map_at T rows g (State M c) (table_location p)).
  { destruct Map as (obj & Read & _ & Found). exists obj. split;[exact Read|]. split;[now left|exact Found]. }
  assert (Lt : List.length prefix < List.length es) by (rewrite Cut,length_app;cbn [List.length];lia).
  assert (Call : calling (snd x) = Some first) by (unfold x,first,cmd;destruct Id as [->| ->];reflexivity).
  destruct (read_rows _ _ _ Ready Ow Fit Earlier Prior prefix data (snd x) e rest z dest tau own h K
    id [arg] k M c (table_location p) T rows Lt Beg Call Tail End Source
    ltac:(destruct Id as [->| ->];reflexivity) ltac:(destruct Id as [->| ->];reflexivity)
    (map_fetch _ _ _ _ _ Base))
    as (At & s & slot & tag & fs & y & post & out & back & tree & Parts & Head & More & Found & Text &
      Returned & Saved & _ & Addr & Stored & Count & Transfer & Blocks).
  pose proof (located_at (fst data) (actual i) tau own h id [arg] k K
    (table_location p) slot s ltac:(destruct Id as [->| ->];reflexivity) Addr Found) as Located.
  pose proof (proj2 (numbered_run _ _ _ _ _ Beg)) as Low.
  assert (Safe : only_reads i init prefix (prefix ++ fs)).
  { assert (Reader : mutates (Invoke id [arg] k) = false) by (destruct Id as [->| ->];reflexivity).
    exact (through_member _ _ _ _ _ _ _ _ _ _ _ _ _ id _ _ _ Beg Call eq_refl
      (or_introl Reader) Found Text). }
  rewrite Located in Text. destruct (space (fst data)) as [D m] eqn:Heap.
  destruct (nth_error (cells tree) index) as [node|] eqn:Here.
  2: { apply nth_error_None in Here. lia. }
  assert (Arg : iterator_arg id p (stamped g (table_location p)) index = arg)
    by (destruct Id as [->| ->];reflexivity).
  destruct (iterator_segment i (turn (actual i)) tau T rows g (table_location p) M c id tree slot tag
    (local_store s) D m (calls (fst data)) (claims (fst data)) k K own h p index node
    ltac:(destruct Id;[now left|right;now right]) Count Base Low Stored Here
    ltac:(destruct Id as [->| ->];discriminate) ltac:(rewrite Arg;exact At))
    as (events & ns & Path & _ & _ & _ & Trace & Seen).
  rewrite Arg in Path. rewrite (caller_clock _ _ _ _ _ _ _ _ At) in Path,Seen.
  destruct (NativeUnrTableRecorded.one_receipt _ _ _ Text eq_refl _ _ Path eq_refl) as [_ Eq].
  injection Eq as Site Back. subst back.
  exists fs,y,post,out. split;[exact Safe|]. split;[exact Parts|]. split;[exact Head|]. split;[exact More|].
  split;[exact Returned|]. split;[exact Seen|]. split;[exact Transfer|]. rewrite Saved. exact (conj eq_refl Blocks).
Qed.

Lemma table_cursor : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data site post tau own h K M c p g ps slot tag t index id k rho held mem cmd J,
  let q := stamped g p in
  let op := Invoke id [row_iter q index] k in
  let first := at_host i tau own h op K in let x := (data,(A.outside false site first,0)) in
  let run := k (iterator_reply id q index) in let dest := at_host i rho held mem cmd J in
  es = prefix ++ post -> runs (initial i init) prefix x -> runs x post z ->
  calling (snd z) = Some dest -> client_at i first (tau,Running op K (State M c)) ->
  map_at T_terms (enc_terms ps) g (State M c) p -> addresses (fst data) p = Some slot ->
  table_in (memory (space (fst data))) slot tag t -> rows t = enc_terms ps ->
  index < List.length (enc_terms ps) -> (id = 123%positive \/ id = 125%positive) ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  exists pre R suffix out,
    let start := at_host i tau own h run K in let y := (R,(A.outside false out start,0)) in
    only_reads i init prefix pre /\
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    client_at i start (tau,Running run K (State M c)) /\
    read_transfer data R /\
    headers (fst R) = headers (fst data) /\ memory (space (fst R)) = memory (space (fst data)).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End At Map Addr Stored Rows Valid Id.
  pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At) as View.
  destruct post as [|e post].
  - assert (Eq : x = z) by now inversion Tail.
    assert (Same : Some dest = Some first).
    { rewrite <- End,<- Eq. unfold x,first,op. destruct Id as [->| ->];reflexivity. }
    unfold dest,first in Same. injection Same as Rho Op Stack Held Mem. subst rho cmd J held mem.
    left. left. left. rewrite <- Eq. unfold local_attachment,op. rewrite View. intros.
    assert (Arg : iterator_arg id p q index = row_iter q index) by (destruct Id as [->| ->];reflexivity).
    rewrite <- Arg.
    refine (AtCursor _ _ _ _ T_terms (enc_terms ps) g (table_location p) id t slot tag k p index
      Addr _ eq_refl _ _ Stored Valid _).
    + destruct Id;[now left|right;now right].
    + rewrite <- Rows. apply NativeUnrTableInsert.rows_cells.
    + destruct Map as (o & Look & _ & Found). exists o. split;[exact Look|]. split;[now left|exact Found].
    + destruct Id as [->| ->];discriminate.
  - destruct (cursor_in_run _ _ _ _ Ready Ow Fit Earlier Prior prefix data site e post tau own h K M c
      p g T_terms (enc_terms ps) index id k dest Cut Beg Tail End View Map Valid Id)
      as (fs & [r node] & suffix & out & Flow & Split & Before & Keep & Call & Live & Transfer & Headers & Blocks).
    cbn [snd] in Call. subst node.
    right. exists (prefix ++ fs),r,suffix,out.
    split;[exact Flow|]. split;[now rewrite Cut,Split,app_assoc|]. split;[exact (routed_join _ _ _ _ _ Beg Before)|].
    split;[exact Keep|]. split;[exact Live|].
    exact (conj Transfer (conj Headers Blocks)).
Qed.

Lemma terms_cursor_from : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data site post tau own h K M c a g ps index id k rho held mem cmd J,
  let p := terms a in let q := stamped g p in
  let op := Invoke id [row_iter q index] k in
  let first := at_host i tau own h op K in let x := (data,(A.outside false site first,0)) in
  let run := k (iterator_reply id q index) in let dest := at_host i rho held mem cmd J in
  es = prefix ++ post -> runs (initial i init) prefix x -> runs x post z ->
  calling (snd z) = Some dest -> client_at i first (tau,Running op K (State M c)) ->
  map_at T_terms (enc_terms ps) g (State M c) p -> stored_terms (fst data) a ps ->
  index < List.length (enc_terms ps) -> (id = 123%positive \/ id = 125%positive) ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  exists pre R suffix out,
    let start := at_host i tau own h run K in let y := (R,(A.outside false out start,0)) in
    only_reads i init prefix pre /\
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    client_at i start (tau,Running run K (State M c)) /\
    (forall f rows, stored_terms (fst data) f rows -> stored_terms (fst R) f rows).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End At Map (loc & stamp & tree & Find & Live & Read) Valid Id.
  destruct (table_cursor _ _ _ _ Ready Ow Fit Earlier Prior prefix data site post tau own h K M c p g ps
    loc stamp tree index id k rho held mem cmd J Cut Beg Tail End At Map Find Live Read Valid Id)
    as [Done|(before & r & after & current & Flow & Split & Before & Keep & Seen & _ & Headers & Blocks)];[now left|].
  right. exists before,r,after,current. split;[exact Flow|].
  split;[exact Split|]. split;[exact Before|]. split;[exact Keep|]. split;[exact Seen|].
  intros f rows (slot & tag & t & Addr & Stored & Rows).
  exists slot,tag,t. split;[unfold addresses;now rewrite Headers|]. split;[now rewrite Blocks|exact Rows].
Qed.

Lemma terms_cursor : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data site post tau own h K M c a g ps index id k rho held mem cmd J,
  let p := terms a in let q := stamped g p in
  let op := Invoke id [row_iter q index] k in
  let first := at_host i tau own h op K in let x := (data,(A.outside false site first,0)) in
  let run := k (iterator_reply id q index) in let dest := at_host i rho held mem cmd J in
  es = prefix ++ post -> runs (initial i init) prefix x -> runs x post z ->
  calling (snd z) = Some dest -> client_at i first (tau,Running op K (State M c)) ->
  map_at T_terms (enc_terms ps) g (State M c) p -> stored_terms (fst data) a ps ->
  index < List.length (enc_terms ps) -> (id = 123%positive \/ id = 125%positive) ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  exists pre R suffix out,
    let start := at_host i tau own h run K in let y := (R,(A.outside false out start,0)) in
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    client_at i start (tau,Running run K (State M c)) /\
    (forall f rows, stored_terms (fst data) f rows -> stored_terms (fst R) f rows).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End At Map Terms Valid Id.
  destruct (terms_cursor_from i init es z Ready Ow Fit Earlier Prior prefix data site post tau own h K M c
    a g ps index id k rho held mem cmd J Cut Beg Tail End At Map Terms Valid Id)
    as [Done|(before & R & suffix & out & _ & Next)];[now left|right;now exists before,R,suffix,out].
Qed.

Lemma one_advance : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data site e rest tau own h F M c p g T key val code leave dest,
  let q := stamped g p in
  let cmd := turn_cont q 0 1 0 code leave CNext in
  let first := at_host i tau own h cmd F in let x := (data,(A.outside false site first,0)) in
  es = prefix ++ e :: rest -> runs (initial i init) prefix x -> runs x (e::rest) z ->
  calling (snd z) = Some dest -> src own h = State M c ->
  map_at T [(key,val)] g (State M c) p ->
  exists fs y post out,
    let start := at_host i tau own h (leave CNext) F in
    only_reads i init prefix (prefix ++ fs) /\
    e :: rest = fs ++ post /\ runs x fs y /\ runs y post z /\
    snd y = (A.outside false out start,0) /\ client_at i start (tau,Running (leave CNext) F (State M c)) /\
    headers (fst (fst y)) = headers (fst data) /\ memory (space (fst (fst y))) = memory (space (fst data)).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End Source Map.
  destruct (cursor_in_run _ _ _ _ Ready Ow Fit Earlier Prior prefix data site e rest tau own h F M c
    p g T [(key,val)] 0 125 (fun it => range_loop 0 it (row_iter q 1) code leave) dest
    Cut Beg Tail End Source Map (Nat.lt_0_succ _) (or_intror eq_refl))
    as (fs & y & post & out & Flow & Parts & Head & Rem & Back & At & _ & Frame).
  exists fs,y,post,out. exact (conj Flow (conj Parts (conj Head (conj Rem (conj Back (conj At Frame)))))).
Qed.

Lemma scale_given_at : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data site post tau own h K q n L ret dest v g rs c,
  let M := working (S n) (factor_memory n (-1) L) g rs 0 in
  let F := scale_stack n negated_return (Caller ret::K) in
  let leave := scale_ret n q in let first := at_host i tau own h (leave CNext) F in
  let x := (data,(A.outside false site first,0)) in
  let u := (v * -1)%Z in let d := S (S (S (S c))) in
  es = prefix ++ post -> runs (initial i init) prefix x -> runs x post z ->
  calling (snd z) = Some dest -> client_at i first (tau,Running (leave CNext) F (State M c)) ->
  fetch M (constant_field q) = Some (V_wide v) -> fits_wide v -> fits_wide u ->
  exists pre y suffix saved,
    let start := at_host i tau own saved (ret (successful rs u)) K in
    only_reads i init prefix pre /\
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    snd y = (A.outside false site start,0) /\
    client_at i start (tau,Running (ret (successful rs u)) K (State L d)) /\
    (forall p gen ys amount, p < n -> lookup p L = Some (Cell gen (enc_expression ys amount)) ->
      stored_terms (fst data) p ys -> stored_terms (fst (fst y)) p ys) /\
    forall slot tag t, addresses (fst data) (terms (S n)) = Some slot ->
      table_in (memory (space (fst data))) slot tag t -> outgoing (fst (fst y)) = Some t.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End AtLeave Const Wide Neg.
  set (N := working (S n) (factor_memory n (-1) L) g rs u).
  destruct (scale_ready_at (actual i) L q n ret K g rs v c (running_below _ _ _ _ _ _ _ _ AtLeave) Const Wide Neg)
    as (k & Start & Give).
  destruct (Start (turn (actual i))) as (gap & Steps & Cost).
  replace (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) with (actual i) in Steps
    by (generalize (actual i);intros [];reflexivity).
  set (give := Invoke 129 [RMove (at_cell (S n))] k).
  destruct (traced_client i tau own h (leave CNext) F M c gap give F N d AtLeave Steps)
    as (live & Walk & AtGive).
  set (after := ret (successful rs u)).
  pose proof (scale_give_trace (actual i) L n ret K k g rs u d Give) as Giving.
  destruct (traced_client i tau own live give F N d (exit_events n) after K L d AtGive Giving)
    as (final & Exit & Last).
  destruct (client_prefix _ _ _ Walk data site post z dest Tail End)
    as (now & later & Split & Next & Remain).
  destruct (client_prefix _ _ _ Exit now site later z dest Remain End)
    as (passed & suffix & Cut' & Hand & Remaining).
  set (pt := (now,(A.outside false site (at_host i tau own live give F),0))).
  set (endpt := (passed,(A.outside false site (at_host i tau own final after K),0))).
  exists ((prefix ++ gap) ++ exit_events n),endpt,suffix,final.
  split.
  { refine (through_join _ _ _ (prefix ++ gap) _ _ _ _).
    - exact (through_client _ _ _ _ _ _ _ _ Beg (ex_intro _ site eq_refl) Walk).
    - exact (through_client _ _ _ _ _ _ _ _ (routed_join _ _ _ _ _ Beg Next) (ex_intro _ site eq_refl) Exit). }
  split;[now rewrite Cut,Split,Cut',!app_assoc|].
  split;[exact (routed_join _ _ _ _ _ (routed_join _ _ _ _ _ Beg Next) Hand)|].
  split;[exact Remaining|]. split;[reflexivity|]. split;[exact Last|].
  assert (Len : List.length prefix + List.length gap <= List.length es)
    by (rewrite Cut,Split,!length_app;lia).
  pose proof (expression_frame i init (List.length es) Ready Ow Fit Earlier Prior
    prefix data site gap pt tau own h (leave CNext) F M c live give F N d
    Beg Next Len eq_refl AtLeave AtGive Steps Walk) as Kept.
  split.
  - intros p gen ys amount Low CellP (slot & tag & t & Found & Table & Rows).
    assert (Before : lookup p M = Some (Cell gen (enc_expression ys amount))).
    { unfold M,working,factor_memory. now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. }
    assert (After : lookup p N = Some (Cell gen (enc_expression ys amount))).
    { unfold N,working,factor_memory. now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. }
    destruct (Kept p _ _ _ _ slot tag t Before After Found Table) as [Addr Held].
    assert (Bound : List.length (prefix ++ gap) + List.length (exit_events n) <= List.length es)
      by (rewrite Cut,Split,Cut',!length_app;lia).
    destruct (expression_frame i init (List.length es) Ready Ow Fit Earlier Prior
      (prefix ++ gap) now site (exit_events n) endpt tau own live give F N d final after K L d
      (routed_join _ _ _ _ _ Beg Next) Hand Bound eq_refl AtGive Last
      Giving Exit p _ _ _ _ slot tag t After CellP Addr Held) as [Location Stored].
    exists slot,tag,t. exact (conj Location (conj Stored Rows)).
  - intros addr version result FoundAt Physical.
    assert (Src : lookup (S n) M = Some (Cell g (enc_expression rs 0))) by apply NativeCxxHeapLogic.lookup_cons_eq.
    assert (New : lookup (S n) N = Some (Cell g (enc_expression rs u))) by apply NativeCxxHeapLogic.lookup_cons_eq.
    destruct (Kept (S n) _ _ _ _ addr version result Src New FoundAt Physical) as [Slot Table].
    exact (rows_given i tau own live K L n ret k now site _ endpt addr version result g rs u d
      Give AtGive Exit Hand Slot Table).
Qed.

Lemma scale_given_frame : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data site post tau own h K f n L ret dest stamp ps v g rs c,
  let M := working (S n) (factor_memory n (-1) L) g rs 0 in
  let F := scale_stack n negated_return (Caller ret::K) in
  let leave := scale_ret n (at_cell f) in let first := at_host i tau own h (leave CNext) F in
  let x := (data,(A.outside false site first,0)) in
  let u := (v * -1)%Z in let d := S (S (S (S c))) in
  es = prefix ++ post -> runs (initial i init) prefix x -> runs x post z ->
  calling (snd z) = Some dest -> client_at i first (tau,Running (leave CNext) F (State M c)) ->
  f < n -> lookup f L = Some (Cell stamp (enc_expression ps v)) -> fits_wide v -> fits_wide u ->
  exists pre y suffix saved,
    let start := at_host i tau own saved (ret (successful rs u)) K in
    only_reads i init prefix pre /\
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    snd y = (A.outside false site start,0) /\
    client_at i start (tau,Running (ret (successful rs u)) K (State L d)) /\
    (forall p gen ys amount, p < n -> lookup p L = Some (Cell gen (enc_expression ys amount)) ->
      stored_terms (fst data) p ys -> stored_terms (fst (fst y)) p ys) /\
    forall slot tag t, addresses (fst data) (terms (S n)) = Some slot ->
      table_in (memory (space (fst data))) slot tag t -> outgoing (fst (fst y)) = Some t.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End AtLeave Old CellAt Wide Neg.
  assert (Read : lookup f M = Some (Cell stamp (enc_expression ps v))).
  { unfold M,working,factor_memory. now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. }
  refine (scale_given_at i init es z Ready Ow Fit Earlier Prior prefix data site post tau own h K
    (at_cell f) n L ret dest v g rs c Cut Beg Tail End AtLeave _ Wide Neg).
  exact (NativeCxxLogic.fetch_member _ _ F_constant _ (V_wide v)
    (NativeCxxHeapLogic.fetch_cell _ _ _ _ Read) eq_refl).
Qed.

Lemma scale_given : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data site post tau own h K f n L ret dest stamp ps v g rs c,
  let M := working (S n) (factor_memory n (-1) L) g rs 0 in
  let F := scale_stack n negated_return (Caller ret::K) in
  let leave := scale_ret n (at_cell f) in let first := at_host i tau own h (leave CNext) F in
  let x := (data,(A.outside false site first,0)) in
  let u := (v * -1)%Z in let d := S (S (S (S c))) in
  es = prefix ++ post -> runs (initial i init) prefix x -> runs x post z ->
  calling (snd z) = Some dest -> client_at i first (tau,Running (leave CNext) F (State M c)) ->
  f < n -> lookup f L = Some (Cell stamp (enc_expression ps v)) -> fits_wide v -> fits_wide u ->
  exists pre y suffix saved,
    let start := at_host i tau own saved (ret (successful rs u)) K in
    only_reads i init prefix pre /\
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    snd y = (A.outside false site start,0) /\
    client_at i start (tau,Running (ret (successful rs u)) K (State L d)) /\
    (stored_terms (fst data) f ps -> stored_terms (fst (fst y)) f ps) /\
    forall slot tag t, addresses (fst data) (terms (S n)) = Some slot ->
      table_in (memory (space (fst data))) slot tag t -> outgoing (fst (fst y)) = Some t.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End AtLeave Old CellAt Wide Neg.
  destruct (scale_given_frame i init es z Ready Ow Fit Earlier Prior prefix data site post tau own h K f n L
    ret dest stamp ps v g rs c Cut Beg Tail End AtLeave Old CellAt Wide Neg)
    as (pre & y & suffix & saved & Flow & Split & Start & Path & Place & At & Keep & Given).
  exists pre,y,suffix,saved. split;[exact Flow|].
  split;[exact Split|]. split;[exact Start|]. split;[exact Path|]. split;[exact Place|].
  exact (conj At (conj (Keep _ _ _ _ Old CellAt) Given)).
Qed.

Lemma advance_bound : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data site e rest tau own h K f n L ret dest,
  let M := product_frame L n in let c := after_product n in
  let cmd := bound_loop f n CNext in let G := Caller ret :: K in let F := scale_stack n negated_return G in
  let first := at_host i tau own h cmd F in let x := (data,(A.outside false site first,0)) in
  es = prefix ++ e :: rest -> runs (initial i init) prefix x -> runs x (e::rest) z ->
  calling (snd z) = Some dest -> src own h = State M c ->
  f < n -> lookup f L = Some (Cell 1 (enc_expression [(0,1%Z)] 0)) ->
  exists pre y suffix out saved,
    let start := at_host i tau own saved (ret (successful negative_terms 0)) K in
    only_reads i init prefix pre /\
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    snd y = (A.outside false out start,0) /\
    client_at i start (tau,Running (ret (successful negative_terms 0)) K (State L (after_negation n))) /\
    (stored_terms (fst data) f [(0,1%Z)] -> stored_terms (fst (fst y)) f [(0,1%Z)]) /\
    forall slot tag t, addresses (fst data) (terms (S n)) = Some slot ->
      table_in (memory (space (fst data))) slot tag t -> outgoing (fst (fst y)) = Some t.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End Source Old CellAt.
  destruct (retained_single f n L Old CellAt) as [Map Zero].
  set (p := terms f). set (q := stamped 1 p).
  set (code := scale_body (S n) n (at_cell f)). set (leave := scale_ret n (at_cell f)).
  destruct (one_advance i init es z Ready Ow Fit Earlier Prior prefix data site e rest tau own h F M c
    p 1 T_terms (V_index 0) (V_wide 1) code leave dest Cut Beg Tail End Source Map)
    as (fs & y & post & out & Flow & Parts & Head & More & Returned & AtLeave & Headers & Blocks).
  destruct y as [before state]. cbn [snd] in Returned. subst state.
  destruct (scale_given _ _ _ _ Ready Ow Fit Earlier Prior (prefix ++ fs) before out post tau own h K
    f n L ret dest 1 [(0,1%Z)] 0%Z 1 negative_terms c ltac:(now rewrite Cut,Parts,app_assoc)
    (routed_join _ _ _ _ _ Beg Head) More End AtLeave Old CellAt ltac:(unfold fits_wide;lia) ltac:(unfold fits_wide;lia))
    as (pre & z0 & suffix & saved & Safe & Length & Start & Rest & Point & Seen & Kept & Given).
  exists pre,z0,suffix,out,saved. split;[exact (through_join _ _ _ _ _ _ Flow Safe)|].
  split;[exact Length|]. split;[exact Start|]. split;[exact Rest|].
  split;[exact Point|]. split;[exact Seen|]. cbn [fst] in Headers,Blocks.
  split.
  - intros (slot & tag & t & Found & Table & Rows). apply Kept. exists slot,tag,t.
    split;[unfold addresses;now rewrite Headers|]. split;[now rewrite Blocks|exact Rows].
  - intros slot tag t Found Table. apply (Given slot tag t);[unfold addresses;now rewrite Headers|now rewrite Blocks].
Qed.

Local Abbreviation body := (walk segment event segment_step).
Lemma coefficient_history : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n ->
  forall prefix data site tau own h K k idx arg f from events y out back gap z
    flag st u rho cmd J held mem last rows,
  let c := Invoke 137 [RLoc (terms f);RLoc idx;arg] k in
  let first := at_host i tau own h c K in
  let x := (data,(A.outside false site first,0)) in
  let dest := at_host i rho held mem cmd J in
  List.length prefix < n -> runs (initial i init) prefix x ->
  fetch (memory (src own h)) idx = Some (V_index 0) ->
  locate (fst data) first = Some from ->
  body (AtSite from first) events (AtClient out back) ->
  runs x events y -> fst (fst y) = save (fst data) out ->
  snd y = (A.outside false out back,0) ->
  List.length (prefix ++ events) + List.length gap <= n ->
  runs y gap z -> walk NativeUnrBufferEndpoint.point event non_table_step back gap last ->
  effects gap = [] -> f < P.clock (snd y) ->
  z = (fst z,(A.Point (flag,AtClient st dest) dest [] u,0)) ->
  fetch (memory (src held mem)) (terms f) = Some (map_value T_terms rows) ->
  indexed_history i init n (fst (fst z)) (src held mem) (terms f) T_terms rows.
Proof.
  intros * Ready Ow Fit Earlier. intros * Lt Run Ix Found Text Head Store Back Bound Tail Walk Safe Old End Get.
  pose proof (routed_join _ _ _ _ _ Run Head) as Before.
  split;[exact Get|]. apply IndexedHere. right. right.
  exists prefix,data,(snd x),tau,own,h,K,137%positive,idx,0,[arg],k,
    from,events,out,back,out,(response_memory back),(prefix ++ events),y,gap,z.
  split;[exact Lt|]. split;[exact Run|]. split;[reflexivity|]. split;[reflexivity|].
  split;[exact Ix|]. split;[exact Found|]. split;[exact Text|]. split.
  - left. exact (conj (or_introl (conj eq_refl eq_refl)) Store).
  - split;[exact Bound|]. split;[exact Before|]. split;[exact Tail|]. split;[reflexivity|].
    right. split;[exact I|]. split.
    + exists out,back,last. split;[exact Back|]. split;[exact Walk|].
      exact (terms_quiet _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ flag st u rho cmd J held mem last f rows
        Bound Before Tail Back Walk Safe Old End Get).
    + split.
      * exists out,back. now rewrite Back.
      * exists flag,st,u,rho,held,mem,cmd,J. split;[reflexivity|]. now rewrite End.
Qed.

Definition coefficient_at f := NativeUnrSource.row_at (stamped 1 (terms f)) 0.
Definition scaled_put f n := put_product (S n) (coefficient_at f) (S (S n)) (bound_loop f n).

Definition product_request origin i init es z f n M tau own K :=
  exists prefix data e rest site h slot tag,
    let c := S (S n) in let N := product_memory M c (-1) in
    let cmd := scaled_put f n in let F := Automatic c :: K in
    let first := at_host i tau own h cmd F in let x := (data,(A.outside false site first,0)) in
    es = prefix ++ e :: rest /\ runs (initial i init) prefix x /\ runs x (e::rest) z /\
    src own h = State N (product_clock c) /\ addresses (fst data) (terms (S n)) = Some slot /\
    table_in (memory (space (fst data))) slot tag Leaf /\ local_attachment i (fst data) cmd (src own h) /\
    exists events y suffix out saved donor version tree,
      let reply := coefficient_result (actual i) (State N (product_clock c)) (S n) 0 (-1) in
      let k := drop_product (bound_loop f n) in
      let back := response_point (actual i) tau own saved k F (snd reply) 0 in
      terms_only i init origin (prefix ++ events) /\
      e :: rest = events ++ suffix /\ runs x events y /\ runs y suffix z /\
      snd y = (A.outside false out back,0) /\ fst (fst y) = save (fst data) out /\
      client_at i back (tau,ends k F (fst reply) (snd reply)) /\
      addresses (fst (fst y)) (terms f) = Some donor /\
      table_in (memory (space (fst (fst y)))) donor version tree /\ rows tree = [(V_index 0,V_wide 1)] /\
      exists from, locate (fst data) first = Some from /\ body (AtSite from first) events (AtClient out back) /\
        fetch (memory (src own h)) (variable_field (coefficient_at f)) = Some (V_index 0).

Definition negation_reached origin i init es z f n L tau own ret K :=
  let c := S (S n) in let d := after_product n in
  let M := product_memory (working (S n) (factor_memory n (-1) L) 0 [] 0) c (-1) in
  let F := Automatic c :: scale_stack n negated_return (Caller ret :: K) in
  match serve (actual i) (product_clock c) 0 [Row (RInt (KU 32)) (RInt (KI 128))] with
  | Some err =>
      exists prefix data post site h,
        let back := (actual i,(tau,NativeUnrBufferHost.PUnwound err F own h)) in
        let y := (data,(A.outside false site back,0)) in
        es = prefix ++ post /\ runs (initial i init) prefix y /\ runs y post z /\
        client_at i back (tau,Unwound err F (State M d))
  | None =>
      exists prefix y post site h,
        let next := at_host i tau own h (ret (successful negative_terms 0)) K in
        terms_only i init origin prefix /\
        es = prefix ++ post /\ runs (initial i init) prefix y /\ runs y post z /\
        snd y = (A.outside false site next,0) /\
        client_at i next (tau,Running (ret (successful negative_terms 0)) K (State L (after_negation n))) /\
        stored_terms (fst (fst y)) f [(0,1%Z)] /\
        exists t keys, outgoing (fst (fst y)) = Some t /\ keyed_by t keys /\ rows t = enc_terms negative_terms
  end.

Lemma product_resumed : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall origin tau own K f n L ret r b st u rho cmd J held mem,
  let N := working (S n) (factor_memory n (-1) L) 0 [] 0 in
  let F := scale_stack n negated_return (Caller ret :: K) in
  let dest := at_host i rho held mem cmd J in
  f < n -> lookup f L = Some (Cell 1 (enc_expression [(0,1%Z)] 0)) ->
  product_request origin i init es z f n N tau own F ->
  z = (r,(A.Point (b,AtClient st dest) dest [] u,0)) -> calling (snd z) = Some dest ->
  row_origin i init (List.length es) (fst r) cmd (src held mem) \/ negation_reached origin i init es z f n L tau own ret K.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Old CellAt Posted End Call.
  destruct Posted as (pre & data & e & rest & site & h & slot & tag & Split & Before & _ & _ & _ & _ & _ &
    events & y & post & out & saved & donor & version & tree & Product & Parts & Head & Tail & Back & Save & At &
    Addr & Stored & Rows & from & FoundAt & Text & Key).
  set (c := S (S n)). set (d := after_product n).
  set (M := product_frame L n). set (turning := bound_loop f n CNext).
  set (cleanup := Leave turning). set (G := Automatic c :: F).
  set (mem0 := (c,Cell 0 (V_wide (-1))) :: M).
  assert (Len : es = (pre ++ events) ++ post) by now rewrite Split,Parts,app_assoc.
  pose proof (routed_join _ _ _ _ _ Before Head) as Start.
  destruct y as [before state]. cbn [snd] in Back. subst state.
  unfold coefficient_result in At,Start,Tail,Head,Text. unfold negation_reached.
  cbn [next memory] in At,Start,Tail,Head,Text.
  destruct (serve (actual i) (product_clock (S (S n))) 0 [Row (RInt (KU 32)) (RInt (KI 128))]) as [err|] eqn:Serve.
  { right. exists (pre ++ events),before,post,out,saved. exact (conj Len (conj Start (conj Tail At))). }
  assert (Protected : update (S n) (Cell 1 (enc_expression negative_terms 0))
    (product_memory N c (-1)) = mem0).
  { unfold product_memory,N,working. rewrite NativeCxxHeapLogic.update_cons_ne by (unfold c;lia).
    now rewrite NativeCxxHeapLogic.update_cons_eq. }
  set (client0 := at_host i tau own saved cleanup G).
  change (client_at i client0 (tau,Running cleanup G
    (State (update (S n) (Cell 1 (enc_expression negative_terms 0)) (product_memory N c (-1))) d))) in At.
  rewrite Protected in At.
  destruct (read_only_walk i tau own saved cleanup G mem0 d turning F M d At
    (seen_pass_leave ask_event write_event (actual i) c (Cell 0 (V_wide (-1))) M d turning F [] _
      (seen_resting ask_event write_event _ _))) as (gap & live & Path & Quiet & StateAt).
  destruct (client_prefix _ _ _ Path before out post z dest Tail Call)
    as (now & suffix & Cut & More & Remaining).
  set (current := at_host i tau own live turning F). set (pt := (now,(A.outside false out current,0))).
  assert (Length : es = ((pre ++ events) ++ gap) ++ suffix) by now rewrite Len,Cut,app_assoc.
  set (entry := (before,(A.outside false out client0,0))).
  assert (Small : List.length (pre ++ events) + List.length gap <= List.length es)
    by (rewrite Length,!length_app;lia).
  assert (Early : S n < P.clock (snd entry)).
  { change (S n < next (client saved) + 0).
    assert (Time : next (client saved) = d).
    { destruct At as ([_ Base] & _). cbn [snd] in Base. inversion Base. reflexivity. }
    rewrite Time. unfold d,after_product,product_clock. lia. }
  destruct (retained_single f n L Old CellAt) as [Map Zero].
  assert (OldEnough : f < P.clock (snd entry)) by lia.
  assert (Kept : client_suffix (terms f) entry gap).
  { exists out,client0,current. split;[reflexivity|]. split;[exact Path|].
    refine (terms_quiet _ _ _ Ready Ow Fit Earlier (pre ++ events) entry out client0 gap pt
      false out (turn (actual i)) tau turning F own live current f [(V_index 0,V_wide 1)]
      Small Start More eq_refl Path Quiet OldEnough eq_refl _).
    rewrite StateAt. exact (map_fetch _ _ _ _ _ Map). }
  destruct (table_path_frame NativeUnrTableCacheTag.launched_cache
    _ _ _ Ready Ow Fit Earlier Prior entry gap pt More (pre ++ events) (terms f) donor version tree Small Start
    (client_table_frame _ _ _ Ready Ow Fit Earlier entry gap pt More _ (terms f) donor Start Small OldEnough Kept)
    Addr Stored) as (Found & DonorTable & _).
  destruct suffix as [|e0 rest0].
  2: { right. destruct (advance_bound i init es z Ready Ow Fit Earlier Prior ((pre ++ events) ++ gap)
      now out e0 rest0 tau own live K f n L ret dest Length (routed_join _ _ _ _ _ Start More)
      Remaining Call StateAt Old CellAt)
      as (prefix & y & rest' & where_ & final & Flow & Split' & Lead & After & Place & Last & Preserve & Out).
    exists prefix,y,rest',where_,final.
    split.
    { refine (through_join _ _ _ (pre ++ events) _ _ Product _).
      refine (through_join _ _ _ ((pre ++ events) ++ gap) _ _ _ (reads_terms_only _ _ _ _ Flow)).
      exact (through_client _ _ _ _ _ _ _ _ Start (ex_intro _ out eq_refl) Path). }
    refine (conj Split' (conj Lead (conj After (conj Place (conj Last _))))).
    split;[apply Preserve;exists donor,version,tree;exact (conj Found (conj DonorTable Rows))|].
    assert (History : indexed_history i init (List.length es) (fst now) (src own live)
      (terms (S n)) T_terms (enc_terms negative_terms)).
    { refine (coefficient_history i init (List.length es) Ready Ow Fit Earlier pre data site tau own h
        G (drop_product (bound_loop f n)) (variable_field (coefficient_at f)) (RLoc (at_cell c)) (S n)
        from events entry out client0 gap pt false out (turn (actual i)) tau turning F own live current _
        ltac:(rewrite Split,length_app;cbn [List.length];lia) Before Key FoundAt Text Head Save eq_refl
        Small More Path Quiet Early eq_refl _).
      rewrite StateAt. eapply NativeCxxLogic.fetch_member;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity]. }
    destruct (indexed_table NativeUnrTableCacheTag.launched_cache _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ _ History)
      as (q & gen & t & keys & stamp & Address & Table & Sorted & _ & Content).
    exists t,keys. exact (conj (Out q gen t Address Table) (conj Sorted Content)). }
  assert (Same : Some dest = Some current).
  { rewrite <- Call. inversion Remaining;subst;reflexivity. }
  unfold dest,current in Same. injection Same as Rho Op Stack Held Mem. subst rho cmd J held mem.
  assert (Heap : fst r = fst now).
  { assert (Eq : pt = z) by (inversion Remaining;reflexivity).
    rewrite End in Eq. inversion Eq. reflexivity. }
  rewrite Heap. left. left. left. rewrite StateAt.
  intros _ _ _ _. refine (AtCursor _ _ _ _ T_terms [(V_index 0,V_wide 1)] 1 (terms f) 125 tree donor version
    (fun it => range_loop 0 it (row_iter (stamped 1 (terms f)) 1) (scale_body (S n) n (at_cell f))
      (scale_ret n (at_cell f))) (at_cell f) 0 Found (or_intror (or_intror eq_refl)) eq_refl _ Map DonorTable _ _).
  - now rewrite <- rows_cells,Rows.
  - cbn [List.length];lia.
  - discriminate.
Qed.

From CppL Require Import NativeUnrTableNaturalInsert NativeUnrTableSecured NativeUnrTablePathSingleton
  NativeUnrTableSubtractBridge NativeUnrTablePathWrapTerm.
From CppL Require NativeUnrTableCoefficientReturn NativeUnrTablePosted NativeUnrTableStack NativeUnrTableCombination NativeUnrTableCallbacks.

Lemma other_terms : forall R s a q,
  addresses R (terms a) = Some q -> ordinary_update R s q ->
  forall f ps, f <> a -> stored_terms R f ps -> stored_terms (save R s) f ps.
Proof.
  intros * Address [Spared _] f ps Other (slot & tag & t & Addr & Stored & Rows).
  assert (Apart : slot <> q).
  { intro Same. rewrite Same in Addr.
    pose proof (slot_unique (save R s) (terms a) (terms f) q
      (directory_owned _ (proj1 Spared)) Address Addr) as Equal.
    change ((f =? a)%nat && true = true) in Equal.
    rewrite (proj2 (Nat.eqb_neq f a) Other) in Equal. discriminate. }
  exists slot,tag,t. split;[exact Addr|].
  exact (conj (saved_table _ _ _ _ _ _ _ Spared Addr Apart Stored) Rows).
Qed.

From CppL Require Import NativeUnrTablePathRangeInsert.

Lemma range_append_link : forall pair R a g ix M c ps x q arg v k,
  lookup a M = Some (Cell g (enc_expression ps x)) ->
  fetch M q = Some (V_index ix) -> fits_index ix -> fits_wide v ->
  insert_arguments T_terms M (range_method pair) [arg] (V_wide v) (V_wide v) ->
  (forall t, rows t = enc_terms ps -> keyed_by t (map fst ps)) ->
  stored_terms R a ps ->
  linked R M c (memory (space R)) (Invoke (range_method pair) [RLoc (terms a);RLoc q;arg] k).
Proof.
  intros * Get Key Index Wide Args Ordered (slot & tag & t & Addr & Stored & Rows).
  refine (AtNumericInsert R M c _ T_terms slot tag t (map fst ps) g (terms a) q ix (range_method pair)
    [arg] (V_wide v) (V_wide v) k Addr eq_refl eq_refl Stored (Ordered t Rows)
    _ _ Key Index Args (wide_coerces _ Wide)).
  - rewrite Rows. exists (enc_expression ps x). split;[exact Get|]. split;[now left|reflexivity].
  - split;[reflexivity|]. constructor;[eexists;reflexivity|constructor].
Qed.

Lemma append_link : forall R a g ix M c ps x q arg v k,
  lookup a M = Some (Cell g (enc_expression ps x)) ->
  fetch M q = Some (V_index ix) -> fits_index ix -> fits_wide v ->
  insert_arguments T_terms M 137 [arg] (V_wide v) (V_wide v) ->
  (forall t, rows t = enc_terms ps -> keyed_by t (map fst ps)) ->
  stored_terms R a ps ->
  linked R M c (memory (space R)) (Invoke 137 [RLoc (terms a);RLoc q;arg] k).
Proof. exact (range_append_link true). Qed.

Lemma placed_range_physical : forall pair (rank : nat) i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data site e rest tau own h K L c a g ps x q ix arg v k dest,
  let p := terms a in let cmd := Invoke (range_method pair) [RLoc p;RLoc q;arg] k in
  let first := at_host i tau own h cmd K in let y := (data,(A.outside false site first,0)) in
  es = prefix ++ e :: rest -> runs (initial i init) prefix y -> runs y (e::rest) z ->
  calling (snd z) = Some dest -> client_at i first (tau,Running cmd K (State L c)) ->
  lookup a L = Some (Cell g (enc_expression ps x)) -> fetch L q = Some (V_index ix) ->
  fits_wide v -> insert_arguments T_terms L (range_method pair) [arg] (V_wide v) (V_wide v) -> fits_index ix ->
  (forall j hit, stands (map fst ps) ix j hit -> hit = false /\ j = rank) ->
  (forall t, rows t = enc_terms ps -> keyed_by t (map fst ps)) ->
  exists fs (r : NativeUnrTableRouting.point) post out raw result g' N tree,
    let ys := NativeUnrTablePathWrapTerm.placed_rows ps rank ix v result in
    let saved := NativeUnrTableCallbacks.at_clock raw (S c) in
    let back := response_point (actual i) tau own saved k K result 0 in
    snd (fst r) = (None,None) /\
    outgoing (fst (fst r)) = outgoing (fst data) /\
    terms_only i init prefix (prefix ++ fs) /\
    e :: rest = fs ++ post /\ runs y fs r /\ runs r post z /\
    snd r = (A.outside false out back,0) /\ client_at i back (tau,ends k K (State N (S c)) result) /\
    row_saved T_terms own h raw L N p g g' tree /\
    map_at T_terms (rows tree) g' (State N (S c)) p /\ rows tree = enc_terms ys /\
    stored_terms (fst (fst r)) a ys /\
    (forall f terms, f <> a -> stored_terms (fst data) f terms -> stored_terms (fst (fst r)) f terms) /\
    NativeUnrTableStack.charged (actual i) result (requests fs) /\
    requests fs = [(c,0,[Row (i_key T_terms) (i_value T_terms)])] /\
    serve (actual i) c 0 [Row (i_key T_terms) (i_value T_terms)] = match result with Thrown err => Some err | Normal _ => None end.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End At Get Key Wide Args Index Below Ordered.
  assert (Call : calling (snd y) = Some first) by (destruct pair;reflexivity).
  destruct (prior_link (storage_at_launch NativeUnrTableCacheTag.launched_cache) _ _ _ Ready Ow Fit Earlier Prior
    prefix data (snd y) tau own h K (range_method pair) [RLoc p;RLoc q;arg] k
    ltac:(rewrite Cut,length_app;cbn [List.length];lia) Beg Call) as (pi & Past & View & Owned & Link).
  rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At) in View,Link.
  assert (Read : fetch L p = Some (map_value T_terms (enc_terms ps))).
  { eapply NativeCxxLogic.fetch_member;[exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Get)|reflexivity]. }
  destruct (NativeUnrTableCoefficientReturn.inserted_terms pair _ _ _ _ _ _ _ _ ps Link Read)
    as (slot & tag & t & Addr & Stored & Rows).
  assert (Map : map_at T_terms (rows t) g (State L c) p).
  { rewrite Rows. exists (enc_expression ps x). split;[exact Get|]. split;[now left|reflexivity]. }
  destruct (member_until_client _ _ _ _ _ _ Tail Call (calling_client _ _ End))
    as (from & fs & r & post & out & back & num & Found & Split & Head & Rest & Text & Back & Save & Cleared & Done & Time).
  pose proof (NativeUnrTablePosted.put_mode i tau own h k K L c (range_method pair) p [RLoc q;arg]
    T_terms (rows t) View (map_fetch _ _ _ _ _ Map)) as Mode.
  specialize (Time ltac:(destruct pair;exact Mode)). subst num.
  pose proof (located_at (fst data) (actual i) tau own h (range_method pair) [RLoc p;RLoc q;arg] k K
    p slot from ltac:(destruct pair;reflexivity) Addr Found) as Located.
  pose proof (proj2 (numbered_run _ _ _ _ _ Beg)) as Small.
  assert (Flow : terms_only i init prefix (prefix ++ fs)).
  { refine (through_member i init prefix y first from fs out back tau own h K (range_method pair)
      [RLoc p;RLoc q;arg] k terms_receiver Beg Call eq_refl _ Found Text).
    right. exists a. eexists. reflexivity. }
  rewrite Located in Text.
  destruct (space (fst data)) as [D m] eqn:Heap.
  set (stored := HStore (State [] c) (State L c) (State D m) (calls (fst data)) (claims (fst data))).
  assert (Natural : natural_table T_terms stored slot tag t (map fst ps)).
  { split;[reflexivity|]. split;[reflexivity|]. split;[exact Stored|]. exact (conj (Ordered t Rows) Small). }
  assert (Own : own_object p) by (split;[reflexivity|constructor;[eexists;reflexivity|constructor]]).
  destruct (insert_segment i (turn (actual i)) (local_store from) T_terms tau own h k K L c D m
    (calls (fst data)) (claims (fst data)) slot tag t (map fst ps) g p q ix (range_method pair) [arg]
    (V_wide v) (V_wide v) Natural Map Own Key Index
    Args (wide_coerces _ Wide) At)
    as (full & physical & events & steps & ns & saved & N & endc & result & t' & keys & stamp &
      Walk & _ & _ & Alike & _ & _ & _ & _ & Clock & _ & Charge & _ & Seen & New & Field & Written & Body & Put & _).
  destruct (NativeUnrTableRecorded.one_receipt _ _ _ Text eq_refl _ _ Walk eq_refl) as [Length Same].
  injection Same as -> ->.
  destruct (NativeUnrTablePathWrapTerm.place_missing _ stored _ _ ps (map fst ps) _ _ _ _ _ _ _ _ rank
    Stored (proj1 (proj2 (proj2 New))) Rows Below Alike Put) as (Spent & Tick & WrittenRows).
  assert (Cost : endc = S c) by exact (eq_trans (eq_sym Clock) Tick). clear Clock. subst endc.
  pose proof (closed_term _ _ _ _ _ _ Body) as Exit.
  pose proof (truns_questions _ _ _ _ _ _ Exit) as Bill. rewrite Spent in Bill.
  eexists fs,r,post,_,saved,result,stamp,N,t'.
  split;[exact Cleared|]. split;[now rewrite Save|].
  split;[exact Flow|].  split;[exact Split|]. split;[exact Head|]. split;[exact Rest|].
  split;[refine (eq_trans Back _);destruct pair,result;reflexivity|]. split;[exact Seen|].
  split;[exact Written|]. split;[exact Field|]. split;[exact WrittenRows|]. split.
  - rewrite Save. exists slot,tag,t'. exact (conj Addr (conj (proj1 (proj2 (proj2 New))) WrittenRows)).
  - split.
    { rewrite Save. apply (other_terms _ _ a slot Addr).
      refine (natural_put _ _ _ _ _ _ stored _ _ _ _ _ full _ _ _ p Owned
        (eq_sym Heap) Addr ltac:(change ((a =? a)%nat && false = false);apply andb_false_r) Natural Put _).
      reflexivity. }
    rewrite Length. split;[exact Charge|]. split;[exact Bill|].
    destruct Put as (_ & _ & _ & _ & j & [(u & _ & _ & Empty & _)|(_ & _ & _ & Result)]).
    + rewrite Spent in Empty. discriminate.
    + cbn [next client] in Result.
      destruct (serve (actual i) c 0 [Row (i_key T_terms) (i_value T_terms)]) as [err|].
      * destruct Result as [-> _]. destruct result;[contradiction|]. now f_equal.
      * destruct Result as [-> _]. destruct result;[reflexivity|contradiction].
Qed.

Lemma placed_range : forall pair (rank : nat) i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data site e rest tau own h K L c a g ps x q ix arg v k dest,
  let p := terms a in let cmd := Invoke (range_method pair) [RLoc p;RLoc q;arg] k in
  let first := at_host i tau own h cmd K in let y := (data,(A.outside false site first,0)) in
  es = prefix ++ e :: rest -> runs (initial i init) prefix y -> runs y (e::rest) z ->
  calling (snd z) = Some dest -> client_at i first (tau,Running cmd K (State L c)) ->
  lookup a L = Some (Cell g (enc_expression ps x)) -> fetch L q = Some (V_index ix) ->
  fits_wide v -> insert_arguments T_terms L (range_method pair) [arg] (V_wide v) (V_wide v) -> fits_index ix ->
  (forall j hit, stands (map fst ps) ix j hit -> hit = false /\ j = rank) ->
  (forall t, rows t = enc_terms ps -> keyed_by t (map fst ps)) ->
  exists fs r post out raw result g' N tree,
    let ys := NativeUnrTablePathWrapTerm.placed_rows ps rank ix v result in
    let saved := NativeUnrTableCallbacks.at_clock raw (S c) in
    let back := response_point (actual i) tau own saved k K result 0 in
    terms_only i init prefix (prefix ++ fs) /\
    e :: rest = fs ++ post /\ runs y fs r /\ runs r post z /\
    snd r = (A.outside false out back,0) /\ client_at i back (tau,ends k K (State N (S c)) result) /\
    row_saved T_terms own h raw L N p g g' tree /\
    map_at T_terms (rows tree) g' (State N (S c)) p /\ rows tree = enc_terms ys /\
    stored_terms (fst (fst r)) a ys /\
    (forall f terms, f <> a -> stored_terms (fst data) f terms -> stored_terms (fst (fst r)) f terms) /\
    NativeUnrTableStack.charged (actual i) result (requests fs) /\
    requests fs = [(c,0,[Row (i_key T_terms) (i_value T_terms)])] /\
    serve (actual i) c 0 [Row (i_key T_terms) (i_value T_terms)] = match result with Thrown err => Some err | Normal _ => None end.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End At Get Key Wide Args Index Below Ordered.
  destruct (placed_range_physical pair rank i init es z Ready Ow Fit Earlier Prior prefix data site e rest tau own h K L c a g ps x q ix arg v k dest Cut Beg Tail End At Get Key Wide Args Index Below Ordered)
    as (fs & r & post & out & raw & result & gen & N & tree & _ & _ & Result).
  exists fs,r,post,out,raw,result,gen,N,tree. exact Result.
Qed.

Lemma appended_range : forall pair i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data site e rest tau own h K L c a g ps x q ix arg v k dest,
  let p := terms a in let cmd := Invoke (range_method pair) [RLoc p;RLoc q;arg] k in
  let first := at_host i tau own h cmd K in let y := (data,(A.outside false site first,0)) in
  es = prefix ++ e :: rest -> runs (initial i init) prefix y -> runs y (e::rest) z ->
  calling (snd z) = Some dest -> client_at i first (tau,Running cmd K (State L c)) ->
  lookup a L = Some (Cell g (enc_expression ps x)) -> fetch L q = Some (V_index ix) ->
  fits_wide v -> insert_arguments T_terms L (range_method pair) [arg] (V_wide v) (V_wide v) -> fits_index ix ->
  Forall (fun n => n < ix) (map fst ps) ->
  (forall t, rows t = enc_terms ps -> keyed_by t (map fst ps)) ->
  exists fs r post out raw result g' N tree,
    let ys := reduced_rows ps ix v result in
    let saved := NativeUnrTableCallbacks.at_clock raw (S c) in
    let back := response_point (actual i) tau own saved k K result 0 in
    terms_only i init prefix (prefix ++ fs) /\
    e :: rest = fs ++ post /\ runs y fs r /\ runs r post z /\
    snd r = (A.outside false out back,0) /\ client_at i back (tau,ends k K (State N (S c)) result) /\
    row_saved T_terms own h raw L N p g g' tree /\
    map_at T_terms (rows tree) g' (State N (S c)) p /\ rows tree = enc_terms ys /\
    stored_terms (fst (fst r)) a ys /\
    (forall f terms, f <> a -> stored_terms (fst data) f terms -> stored_terms (fst (fst r)) f terms) /\
    NativeUnrTableStack.charged (actual i) result (requests fs) /\
    requests fs = [(c,0,[Row (i_key T_terms) (i_value T_terms)])] /\
    serve (actual i) c 0 [Row (i_key T_terms) (i_value T_terms)] = match result with Thrown err => Some err | Normal _ => None end.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End At Get Key Wide Args Index Below Ordered.
  destruct (placed_range pair (List.length (map fst ps)) i init es z Ready Ow Fit Earlier Prior
    prefix data site e rest tau own h K L c a g ps x q ix arg v k dest
    Cut Beg Tail End At Get Key Wide Args Index
    (fun j hit => NativeUnrTablePathWrapTerm.beyond_rank _ _ j hit Below) Ordered)
    as (fs & r & post & out & raw & result & gen & N & tree & Done).
  exists fs,r,post,out,raw,result,gen,N,tree.
  destruct result;[|exact Done].
  cbn [NativeUnrTablePathWrapTerm.placed_rows] in Done.
  now rewrite length_map,NativeKernelLinearSteps.insert_last in Done.
Qed.

Lemma appended_rows : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data site e rest tau own h K L c a g ps x q ix arg v k dest,
  let p := terms a in let cmd := Invoke 137 [RLoc p;RLoc q;arg] k in
  let first := at_host i tau own h cmd K in let y := (data,(A.outside false site first,0)) in
  es = prefix ++ e :: rest -> runs (initial i init) prefix y -> runs y (e::rest) z ->
  calling (snd z) = Some dest -> client_at i first (tau,Running cmd K (State L c)) ->
  lookup a L = Some (Cell g (enc_expression ps x)) -> fetch L q = Some (V_index ix) ->
  fits_wide v -> insert_arguments T_terms L 137 [arg] (V_wide v) (V_wide v) -> fits_index ix ->
  Forall (fun n => n < ix) (map fst ps) ->
  (forall t, rows t = enc_terms ps -> keyed_by t (map fst ps)) ->
  exists fs r post out raw result g' N tree,
    let ys := reduced_rows ps ix v result in
    let saved := NativeUnrTableCallbacks.at_clock raw (S c) in
    let back := response_point (actual i) tau own saved k K result 0 in
    terms_only i init prefix (prefix ++ fs) /\
    e :: rest = fs ++ post /\ runs y fs r /\ runs r post z /\
    snd r = (A.outside false out back,0) /\ client_at i back (tau,ends k K (State N (S c)) result) /\
    row_saved T_terms own h raw L N p g g' tree /\
    map_at T_terms (rows tree) g' (State N (S c)) p /\ rows tree = enc_terms ys /\
    stored_terms (fst (fst r)) a ys /\
    (forall f terms, f <> a -> stored_terms (fst data) f terms -> stored_terms (fst (fst r)) f terms) /\
    NativeUnrTableStack.charged (actual i) result (requests fs) /\
    requests fs = [(c,0,[Row (i_key T_terms) (i_value T_terms)])] /\
    serve (actual i) c 0 [Row (i_key T_terms) (i_value T_terms)] = match result with Thrown err => Some err | Normal _ => None end.
Proof. exact (appended_range true). Qed.

Definition product_post origin i init es z tau own f a M c K ps xs v ix ret :=
  let clock := product_clock c in let k := drop_product ret in let J := Automatic c :: K in
  exists pre y suffix out saved result g',
    let ys := reduced_rows xs ix v result in
    let N := product_memory (working a M g' ys 0) c v in
    let back := response_point (actual i) tau own saved k J result 0 in
    terms_only i init origin pre /\
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    snd y = (A.outside false out back,0) /\ client_at i back (tau,ends k J (State N (S clock)) result) /\
    stored_terms (fst (fst y)) f ps /\ stored_terms (fst (fst y)) a ys /\
    serve (actual i) clock 0 [Row (i_key T_terms) (i_value T_terms)] =
      match result with Thrown err => Some err | Normal _ => None end.

Lemma posted_product : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data site e rest tau own h f a M c K g ps xs v ix row ret dest,
  let N := product_memory (working a M g xs 0) c v in let J := Automatic c :: K in
  let op := put_product a row c ret in let first := at_host i tau own h op J in
  let x := (data,(A.outside false site first,0)) in
  es = prefix ++ e :: rest -> runs (initial i init) prefix x -> runs x (e::rest) z ->
  calling (snd z) = Some dest -> client_at i first (tau,Running op J (State N (product_clock c))) ->
  f <> a -> a <> c -> fetch N (variable_field row) = Some (V_index ix) -> fits_index ix -> fits_wide v ->
  Forall (fun n => n < ix) (map fst xs) ->
  (forall t, rows t = enc_terms xs -> keyed_by t (map fst xs)) -> stored_terms (fst data) f ps ->
  product_post prefix i init es z tau own f a M c K ps xs v ix ret.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End At Old Fresh Key Index Wide Below Ordered Donor.
  assert (Get : lookup a N = Some (Cell g (enc_expression xs 0))).
  { unfold N,product_memory. rewrite NativeCxxHeapLogic.lookup_cons_ne by exact Fresh.
    apply NativeCxxHeapLogic.lookup_cons_eq. }
  assert (Val : fetch N (at_cell c) = Some (V_wide v)) by exact (NativeCxxLogic.fetch_here _ _ _ [] _).
  destruct (appended_rows _ _ _ _ Ready Ow Fit Earlier Prior prefix data site e rest tau own h J N (product_clock c)
    a g xs 0%Z (variable_field row) ix (RLoc (at_cell c)) v (drop_product ret) dest Cut Beg Tail End At Get Key
    Wide (EmplaceLocal T_terms N _ _ Val (simple_wide _ Wide)) Index Below Ordered)
    as (fs & r & post & out & raw & result & gen & L & t & Flow & Split & Head & Rest & Back & Seen &
      Written & Field & Rows & Saved & Frame & _ & _ & Served).
  pose proof (product_saved c v a M g xs 0%Z own h raw L gen t _ _ Fresh Written Field Rows) as Update.
  subst L. exists (prefix ++ fs),r,post,out,(NativeUnrTableCallbacks.at_clock raw (S (product_clock c))),result,gen.
  split;[exact Flow|].
  split;[now rewrite Cut,Split,app_assoc|]. split;[exact (routed_join _ _ _ _ _ Beg Head)|]. split;[exact Rest|].
  split;[exact Back|]. split;[exact Seen|]. exact (conj (Frame f ps Old Donor) (conj Saved Served)).
Qed.
