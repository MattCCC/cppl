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
From CppL Require Import NativeUnrTableBuildTruthTests NativeUnrTableBuildNormalCompare NativeUnrTableBuildFactCompare
  NativeUnrTableBuildNormalized NativeUnrTableBuildDiffer NativeUnrTableBuildQuotient
  NativeUnrTableTree NativeUnrTablePathEqualityCall.
From CppL Require NativeKernelLiteral.
From CppL Require Import NativeUnrTableBuildTruthCall NativeUnrTableRegistrationConstrain.
From CppL Require NativeKernelCheckRefinement NativeKernelSizes.
Local Opaque NativeCxxInteger.convert.
From CppL Require Import NativeUnrTableBuildTruthEntry NativeUnrTableIndexGuard NativeUnrTableBuildBoundsReturn.

From CppL Require Import NativeUnrTableBuildTruthNegation NativeUnrTableBuildTruthDispatch
  NativeUnrTableStored NativeUnrTableMachine NativeUnrTableBuildWrapTools
  NativeUnrTableBuildSameSign NativeUnrTableBuildEither NativeUnrTableBuildLiteral.
From CppL Require Import NativeUnrTableBuildTruthLiteral NativeUnrTableStaticProductRanges
  NativeUnrTableBuildLimitText NativeUnrTableBuildLimitRun NativeUnrTableStaticTypes
  NativeUnrTableFinishText NativeUnrTableFinishInvocation NativeUnrTableSubtractResult.
From CppL Require NativeKernelLinearConstraints NativeKernelSubtractDiagnostic Semantics.

Definition outside_params a p ty :=
  [("type",LRef (RClass C_IntType) ty);("expression",LRef (RClass C_Expression) p);
   ("this",LRef RAny (at_cell a))].
Definition outside_rest := Eval vm_compute in
  match kernel_function 447 with
  | Some f => match fn_body f with Some (SBlock (SSeq _ (SSeq _ rest))) => rest | _ => SSkip end
  | None => SSkip end.
Definition outside_below a p ty r :=
  NativeUnrLibrary.into kernel_layout RAny r (fun v =>
    NativeUnrSource.with_object kernel_tables NativeUnrRun.kernel_marks None RAny v
      (fun slot => run_statement division_kind None
        (("below",LObj finished_type slot) :: outside_params a p ty) outside_rest (fun _ => done CNext))
      differ_return).
Definition outside_mid := Eval vm_compute in match outside_rest with
  SSeq _ (SSeq _ tail) => tail | _ => SSkip end.
Definition outside_opposite a p ty d r :=
  NativeUnrLibrary.into kernel_layout RAny r (fun v =>
    NativeUnrSource.with_object kernel_tables NativeUnrRun.kernel_marks None RAny v
      (fun slot => run_statement division_kind None
        (("opposite",LObj expression_kind slot) :: ("below",LObj finished_type (at_cell d)) ::
         outside_params a p ty) outside_mid (fun _ => done CNext))
      (fun c => Leave (differ_return c))).
Definition outside_push := Eval vm_compute in match outside_mid with
  SSeq _ (SSeq _ tail) => tail | _ => SSkip end.
Definition outside_above a p ty d j r :=
  NativeUnrLibrary.into kernel_layout RAny r (fun v =>
    NativeUnrSource.with_object kernel_tables NativeUnrRun.kernel_marks None RAny v
      (fun slot => run_statement division_kind None
        (("above",LObj finished_type slot) :: ("opposite",LObj expression_kind (at_cell j)) ::
         ("below",LObj finished_type (at_cell d)) :: outside_params a p ty) outside_push (fun _ => done CNext))
      (fun c => Leave (Leave (differ_return c)))).
Lemma outside_pair : forall a p ty d j v,
  outside_above a p ty d j (RVal (finished_local true v)) =
    pair_with (Some (j,Cell 0 VUnit)) Return a p ty 0 d (RVal (finished_local true v)).
Proof. intros. reflexivity. Qed.

Definition outside_call a p ty := Invoke 447 [RLoc (at_cell a);RLoc p;RLoc ty].
Definition lower_amount w s := (1 - Semantics.min_int w s)%Z.
Definition upper_amount w s := (Semantics.max_int w s + 1)%Z.

Lemma outside_first : forall E M n a p ty w s rows x ret K,
  fetch M p = Some (enc_expression rows x) -> fetch M ty = Some (type_value (S w) s) ->
  Syntax.int_ty_ok (S w) s = true ->
  passage E [] (Running (outside_call a p ty ret) K (State M n))
    (Running (Invoke 463 [RLoc p;RVal (V_wide (lower_amount (S w) s))] (outside_below a p ty))
      (Caller ret::K) (State M (S (S n)))).
Proof.
  intros * Get Ty OK. unfold outside_call. nested_call. expose_source.
  eapply pass_peek; [exact Get|reflexivity|expose_source].
  eapply pass_peek; [exact Ty|reflexivity|expose_source].
  eapply (passage_join _ [] _ _ [] _ (unbounded_passage E (State M n) _ _ _ Ty OK _ _)).
  cbn [ends]. expose_source. apply pass_order. intro digit. cbv beta.
  binary_arguments. expose_source.
  eapply two_inputs with (v:=RVal (V_wide 1)) (w:=RVal (V_wide (Semantics.min_int (S w) s))).
  - intros h J. expose_source. apply pass_remember. expose_source. apply pass_unchanged;[reflexivity|apply resting].
  - intros h J. expose_source. apply pass_remember. expose_source.
    eapply (passage_join E [] _ _ [] _ (proj1 (factor_bounds E (State M (S (S n))) ty _ _ Ty OK) _ _)).
    cbn [ends]. expose_source. apply pass_unchanged;[reflexivity|apply resting].
  - expose_source.
    pose proof (NativeKernelLinearConstraints.bounds_wide _ s
      (NativeKernelLinearConstraints.type_machine _ _ OK (Nat.neq_succ_0 _))) as Bounds.
    assert (Wide : NativeCxxInteger.in_kind (KI 128) (lower_amount (S w) s) = true)
      by (apply NativeKernelLinear.wide_in_kind;unfold lower_amount,fits_wide;lia).
    assert (Subtract : NativeCxxInteger.arith BSub (KI 128) 1 (KI 128) (Semantics.min_int (S w) s) =
      Some (KI 128,lower_amount (S w) s)).
    { eapply NativeCxxLogic.arith_exact;[reflexivity|reflexivity| |reflexivity|exact Wide|discriminate].
      apply NativeKernelLinear.wide_in_kind. unfold fits_wide. lia. }
    rewrite Subtract. expose_source. rewrite (NativeCxxInteger.convert_in_kind _ _ Wide). apply resting.
Qed.

Lemma outside_negate : forall E M n a p ty ret K v,
  passage E [] (ends (outside_below a p ty) (Caller ret :: K) (State M n) (constraint_reply true v))
    (Running (Invoke 461 [RLoc p] (outside_opposite a p ty n)) (Automatic n :: Caller ret :: K)
      (State (one_memory M n v) (S n))).
Proof.
  intros *. cbn [ends constraint_reply]. expose_source. apply pass_begin. expose_source.
  eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|apply resting].
Qed.

Lemma outside_last : forall E M a p ty d j v rs z w s ret K,
  let N := held_sub j rs z (one_memory M d v) in let J := Automatic d :: Caller ret :: K in
  fetch N ty = Some (type_value (S w) s) -> Syntax.int_ty_ok (S w) s = true ->
  passage E [] (Running (outside_opposite a p ty d (successful rs z)) J (State (one_memory M d v) j))
    (Running (Invoke 463 [RLoc (expression_pointer j);RVal (V_wide (upper_amount (S w) s))]
       (outside_above a p ty d j)) (Automatic j::J) (State N (S (S j)))).
Proof.
  intros * Ty OK. expose_source. apply pass_begin. expose_source.
  eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  pose proof (NativeKernelLinearConstraints.bounds_wide _ s
    (NativeKernelLinearConstraints.type_machine _ _ OK (Nat.neq_succ_0 _))) as Bounds.
  assert (Wide : NativeCxxInteger.in_kind (KI 128) (upper_amount (S w) s) = true)
    by (apply NativeKernelLinear.wide_in_kind;unfold upper_amount,fits_wide;lia).
  assert (Add : NativeCxxInteger.arith BAdd (KI 128) (Semantics.max_int (S w) s) (KI 32) 1 =
    Some (KI 128,upper_amount (S w) s)).
  { eapply NativeCxxLogic.arith_exact;[reflexivity| |reflexivity|reflexivity|exact Wide|discriminate].
    apply NativeKernelLinear.wide_in_kind. unfold fits_wide. lia. }
  eapply two_inputs with (v:=RLoc (expression_pointer j)) (w:=RVal (V_wide (upper_amount (S w) s))).
  - intros h F. expose_source.
    do 2 (eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source]).
    eapply pass_part;[exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)|reflexivity|apply resting].
  - intros h F. expose_source.
    eapply (passage_join E [] _ _ [] _ (proj2 (factor_bounds E (State N (S (S j))) ty _ _ Ty OK) _ _)).
    cbn [ends]. expose_source. rewrite Add. expose_source.
    rewrite (NativeCxxInteger.convert_in_kind _ _ Wide). apply resting.
  - apply resting.
Qed.

Lemma outside_append : forall E M a p ty ret K d j f rs z g H cs ds xs x ys y,
  let v := constraint_value xs x in let w := constraint_value ys y in
  let L := held_sub j rs z (one_memory M d v) in
  let J := Automatic j :: Automatic d :: Caller ret :: K in
  let node := ends (outside_above a p ty d j) J (State L f) (constraint_reply true w) in
  a < d -> d < j -> j < f -> lookup a M = Some (Cell g (around (with_disjunctions H ds) cs)) ->
  exists price N tick result,
    passage E price node (ends ret K (State N tick) result) /\ disj_change a M H cs N result.
Proof.
  intros * Early Later Last Old.
  set (item := Cell 0 (expression_ok rs z)).
  destruct (append_locals (Some (j,item)) E M 0 a p ty Return (Caller ret :: K) d f g H cs ds xs x ys y
    Early ltac:(lia) (conj Later Last) Old) as (price & N & clock & result & Push & Effect).
  exists price,N,clock,result. split;[|exact Effect].
  unfold node. change (ends (outside_above a p ty d j) J (State L f) (constraint_reply true w)) with
    (Running (outside_above a p ty d j (RVal (finished_local true w))) J (State L f)).
  rewrite (outside_pair a p ty d j w).
  rewrite <- (app_nil_r price). eapply passage_join;[exact Push|].
  destruct result;[step_control;apply resting|drop_values].
Qed.

Lemma outside_rejected : forall E a p ty M K c d j v rs z err,
  core_error err ->
  passage E (rejection_cost c err)
    (ends (outside_below a p ty) K (State M c) (constraint_reply false err))
    (ends Return K (State M (rejection_clock c err)) (rejected_type E c err)) /\
  passage E (rejection_cost c err)
    (ends (outside_opposite a p ty d) (Automatic d::K) (State (one_memory M d v) c) (value_error err))
    (ends Return K (State M (rejection_clock c err)) (rejected_type E c err)) /\
  passage E (rejection_cost c err)
    (ends (outside_above a p ty d j) (Automatic j::Automatic d::K)
      (State (held_sub j rs z (one_memory M d v)) c) (constraint_reply false err))
    (ends Return K (State M (rejection_clock c err)) (rejected_type E c err)).
Proof.
  intros * Err. split;[|split];revert err Err;cbn [ends constraint_reply value_error].
  - reject_operand "below" 1.
  - reject_operand "opposite" 2.
  - reject_operand "above" 3.
Qed.

Lemma finished_status : forall rs z result,
  finish_answer rs z result -> linear_status result.
Proof.
  intros rs z [v|e] Finish;[|left;now exists e].
  cbn [finish_answer] in Finish.
  destruct (NativeCxxInteger.in_kind (KI 128) z);rewrite Finish.
  - right;right. now exists rs,z.
  - right;left. eexists. split;[reflexivity|exists 6%Z,constant_message;split;[lia|reflexivity]].
Qed.

Lemma outside_machine : forall i u sigma own h k K M n a p ty rs x w s tag H ds cs,
  let c := outside_call a p ty k in
  let site := (sigma,Running c K (State M n)) in let first := at_host i sigma own h c K in
  lookup a M = Some (Cell tag (around (with_disjunctions H ds) cs)) ->
  fetch M p = Some (enc_expression rs x) -> donor_rows rs x ->
  fetch M ty = Some (type_value (S w) s) -> Syntax.int_ty_ok (S w) s = true ->
  client_at i first site ->
  bounds_exit i site first u sigma own k K a M H.
Proof.
  intros * Get Read Donor TypeOf OK At.
  pose proof Donor as (Wide & D & lt & Held & Small).
  pose proof (NativeKernelLinearConstraints.bounds_wide _ s
    (NativeKernelLinearConstraints.type_machine _ _ OK (Nat.neq_succ_0 _))) as Bounds.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  pose proof (Low _ _ Get) as Old.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Read Low) as Early.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ TypeOf Low) as Back.
  pose proof (unchanged_comparison _ _ _ _ _ _ Get) as Same.
  destruct (reads_client i u sigma own c K (State M n) _ _ _
    (outside_first (actual i) M n a p ty w s rs x k K Read TypeOf OK) h At)
    as (pre & out & front & Path & Free & Empty & Run & Seen).
  set (J := Caller k :: K).
  destruct (finish_called i site first u pre sigma own front (outside_below a p ty) J M (S (S n))
    p rs x (lower_amount (S w) s) D lt (ex_intro _ out (conj Path (eq_trans Empty (eq_sym Free)))) Run Seen
    Read Held Small Wide ltac:(unfold lower_amount,fits_wide;lia))
    as (es & saved & d & prior & Time & Answer & Prefix & Through & Ready).
  destruct (finished_status _ _ _ Answer) as [(err & ->)|[(err & -> & Bad)|(xs & z & ->)]].
  - eapply close_bounds;[exact Prefix|exact Through|exact Ready|].
    exists [],M,d,(Thrown err). split;[drop_values|exact (conj I Same)].
  - eapply close_bounds;[exact Prefix|exact Through|exact Ready|].
    exists (rejection_cost d err),M,(rejection_clock d err),(rejected_type (actual i) d err).
    destruct (rejection_exit (actual i) d err K (State M (rejection_clock d err)) k) as [Exit Unit].
    split;[|exact (conj Unit Same)]. rewrite <- (app_nil_r (rejection_cost d err)).
    eapply passage_join;[exact (proj1 (outside_rejected (actual i) a p ty M J d 0 0 VUnit [] 0 err Bad))|exact Exit].
  - set (v := constraint_value xs z).
    set (L := one_memory M d v). set (F := Automatic d :: J).
    set (next := Invoke 461 [RLoc p] (outside_opposite a p ty d)).
    destruct (response_progress i site es u sigma own saved (outside_below a p ty) J M d (constraint_reply true v)
      (fun _ => next) F (State L (S d)) (Normal (RVal VUnit)) [] Through Ready
      (outside_negate (actual i) M d a p ty k K v))
      as (more & events & held & Cost & No & Move & AtSecond & There).
    pose proof (follow_part _ _ _ _ _ _ Prefix (physical_client _ _ _ Move) (eq_trans No (eq_sym Cost))) as ToSecond.
    assert (Rx : fetch L p = Some (enc_expression rs x)).
    { unfold L,one_memory. rewrite NativeCxxLogic.fetch_there by lia. exact Read. }
    destruct (negated_called i site first u (es ++ more) sigma own held (outside_opposite a p ty d) F L (S d)
      p rs x ToSecond AtSecond There Rx Donor)
      as (hist & last & j & result & Later & Good & Walk & Call & End).
    destruct result as [rv|err].
    2: { eapply close_bounds;[exact Walk|exact Call|exact End|].
      exists [],M,j,(Thrown err). split;[apply pass_drop;drop_values|exact (conj I Same)]. }
    destruct Good as [(ys & y & -> & Size & Y & t & Terms & Room)|(msg & _ & ->)].
    2: { eapply close_bounds;[exact Walk|exact Call|exact End|].
      set (err := NativeKernelSubtractDiagnostic.malformed msg).
      assert (Bad : core_error err) by (exists 6%Z,msg;split;[lia|reflexivity]).
      exists (rejection_cost j err),M,(rejection_clock j err),(rejected_type (actual i) j err).
      destruct (rejection_exit (actual i) j err K (State M (rejection_clock j err)) k) as [Exit Unit].
      split;[|exact (conj Unit Same)]. rewrite <- (app_nil_r (rejection_cost j err)).
      eapply passage_join;[exact (proj1 (proj2 (outside_rejected (actual i) a p ty M J j d 0 v [] 0 err Bad)))|exact Exit]. }
    set (Q := held_sub j ys y L). set (A := Automatic j :: F).
    set (cb := outside_above a p ty d j).
    set (target := Invoke 463 [RLoc (expression_pointer j);RVal (V_wide (upper_amount (S w) s))] cb).
    assert (View : fetch Q ty = Some (type_value (S w) s)).
    { unfold Q,L,held_sub,one_memory. do 2 rewrite NativeCxxLogic.fetch_there by lia. exact TypeOf. }
    destruct (response_progress i site hist u sigma own last (outside_opposite a p ty d) F L j
      (Normal (successful ys y)) (fun _ => target) A (State Q (S (S j))) (Normal (RVal VUnit)) [] Call End
      (outside_last (actual i) M a p ty d j v ys y w s k K View OK))
      as (tail & steps & top & Paid & None & Reach & AtThird & Live).
    pose proof (follow_part _ _ _ _ _ _ Walk (physical_client _ _ _ Reach) (eq_trans None (eq_sym Paid))) as ToThird.
    assert (Ry : fetch Q (expression_pointer j) = Some (enc_expression ys y))
      by exact (NativeCxxLogic.fetch_here_at _ _ _ [PSome] _).
    destruct (finish_called i site first u (hist ++ tail) sigma own top cb A Q (S (S j)) (expression_pointer j)
      ys y (upper_amount (S w) s) Y t ToThird AtThird Live Ry Terms Room Size
      ltac:(unfold upper_amount,fits_wide;lia))
      as (qs & final & f & outc & Late & Exit & Done & Last & Here).
    eapply close_bounds;[exact Done|exact Last|exact Here|].
    destruct (finished_status _ _ _ Exit) as [(err & ->)|[(err & -> & Bad)|(zs & b & ->)]].
    + exists [],M,f,(Thrown err). split;[do 2 apply pass_drop;drop_values|exact (conj I Same)].
    + exists (rejection_cost f err),M,(rejection_clock f err),(rejected_type (actual i) f err).
      destruct (rejection_exit (actual i) f err K (State M (rejection_clock f err)) k) as [Stop Unit].
      split;[|exact (conj Unit Same)]. rewrite <- (app_nil_r (rejection_cost f err)).
      eapply passage_join;[exact (proj2 (proj2 (outside_rejected (actual i) a p ty M J f d j v ys y err Bad)))|exact Stop].
    + destruct (outside_append (actual i) M a p ty k K d j f ys y tag H cs ds xs z zs b ltac:(lia) Later ltac:(lia) Get)
        as (price & N & clock & answer & Append & Effect).
      exists price,N,clock,answer. split;[exact Append|].
      destruct Effect as [(-> & e & ->)|(new & ns & -> & ->)].
      * exact (conj I Same).
      * split;[now exists true,VUnit|now exists new,ns,cs].
Qed.

Lemma zero_limit : forall E M n a p ty rs x k K,
  fetch M p = Some (enc_expression rs x) -> fetch M ty = Some (type_value 0 true) ->
  passage E [] (Running (limit_call a p ty k) K (State M n))
    (Running (k (accepted VUnit)) K (State M n)).
Proof.
  intros * Get Ty. unfold limit_call. nested_call. expose_source.
  eapply pass_peek;[exact Get|reflexivity|expose_source].
  eapply pass_peek;[exact Ty|reflexivity|expose_source].
  nested_call. expose_source. eapply pass_peek;[exact Ty|reflexivity|expose_source].
  call_number 495%positive. expose_source. eapply pass_peek;[exact Ty|reflexivity|expose_source].
  eapply pass_load;[exact (NativeCxxLogic.fetch_member _ _ F_width _ (VInt (KU 16) 0) Ty eq_refl)
    |reflexivity|reflexivity|expose_source].
  do 3 (step_control;expose_source). apply resting.
Qed.
Lemma zero_outside : forall E M n a p ty rs x k K fields,
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M p = Some (enc_expression rs x) -> fetch M ty = Some (type_value 0 true) ->
  exists cb, (forall ok v, let result := RVal (VExp RUnit (RClass C_CoreError) ok v) in cb result = Return result) /\
  passage E [] (Running (outside_call a p ty k) K (State M n))
    (Running (impossible_call a cb) (Caller k::K) (State M (S n))).
Proof.
  intros * Obj Get Ty. eexists. split. 2: { unfold outside_call. nested_call. expose_source.
  eapply pass_peek;[exact Get|reflexivity|expose_source].
  eapply pass_peek;[exact Ty|reflexivity|expose_source].
  eapply (passage_join _ [] _ _ [] _ (unbounded_passage E (State M n) _ _ _ Ty eq_refl _ _)).
  cbn [ends]. expose_source. apply pass_order. intro digit. cbv beta. binary_arguments. expose_source.
  eapply pass_peek;[exact Obj|reflexivity|expose_source]. apply resting. }
  intros [] v;reflexivity.
Qed.

Definition checked_exact (holds : bool) a p ty :=
  if holds then limit_call a p ty else outside_call a p ty.

Theorem exact_invoked : forall i u sigma own h k K M n holds a p ty rs x w s tag H ds cs,
  let c := checked_exact holds a p ty k in
  let site := (sigma,Running c K (State M n)) in let first := at_host i sigma own h c K in
  lookup a M = Some (Cell tag (around (with_disjunctions H ds) cs)) ->
  fetch M p = Some (enc_expression rs x) -> root p <> a -> donor_rows rs x ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> Syntax.int_ty_ok w s = true ->
  client_at i first site ->
  bounds_exit i site first u sigma own k K a M H.
Proof.
  intros * Get Read Off Donor TypeOf Away OK At.
  destruct w as [|w].
  - destruct s;[|discriminate OK]. destruct holds.
    + destruct (reads_client i u sigma own c K (State M n) _ _ _
        (zero_limit (actual i) M n a p ty rs x k K Read TypeOf) h At)
        as (es & events & top & Path & Cost & Free & Trace & End).
      exists es,top,M,n,(Normal (accepted VUnit)).
      split;[exists events;exact (conj Path (eq_trans Free (eq_sym Cost)))|].
      split;[exact Trace|]. split;[exact End|]. split;[now exists true,VUnit|].
      exact (unchanged_comparison _ _ _ _ _ _ Get).
    + destruct (bounds_builder _ _ _ _ _ Get) as (fields & Obj).
      destruct (zero_outside (actual i) M n a p ty rs x k K fields Obj Read TypeOf)
        as (cb & Exit & Text).
      destruct (reads_client i u sigma own c K (State M n) _ _ _ Text h At)
        as (pre & out & live & Path & Cost & Free & Trace & Seen).
      destruct (impossible_invoked i u sigma own live cb (Caller k::K) M (S n) a tag H ds cs Get Seen)
        as (es & top & R & f & prior & (steps & More & Same) & Next & Here & Unit & Changed).
      pose proof (follow_part _ _ _ _ _ _ (ex_intro _ out (conj Path (eq_trans Free (eq_sym Cost)))) More Same)
        as Walk.
      eapply (close_bounds i site first u sigma own k K a M H (pre ++ es) top cb (Caller k::K) R f prior);
        [exact Walk| |exact Here|].
      * apply keep_course;[eapply course_app;[exact (proj1 Trace)|exact (proj1 Next)]|].
        destruct prior;intros [Lost|Lost];discriminate Lost.
      * exists [],R,f,prior. split;[|exact (conj Unit Changed)].
        destruct prior;[destruct Unit as (ok & value & ->);cbn [snd ends];rewrite Exit;step_control;apply resting|drop_values].
  - destruct holds.
    + destruct Donor as (Wide & D & t & Held & Small).
      assert (Width : Syntax.int_ok (S w) = true).
      { unfold Syntax.int_ty_ok in OK. now rewrite andb_false_l,orb_false_r in OK. }
      destruct (limit_invoked i u sigma own h K M a p ty n (S w) s (with_disjunctions H ds) tag cs x rs k D t
        Get Read Off TypeOf Away Width Held Small Wide At)
        as (R & f & result & es & events & top & Path & Same & Trace & End & _ & Answer & gen & ys & -> & _).
      exists es,top,(update a (Cell gen (around (with_disjunctions H ds) ys)) M),f,result. split;[exists events;now split|]. split;[exact Trace|]. split;[exact End|].
      split;[|now exists gen,ds,ys].
      destruct result as [rv|e];[|exact I]. destruct Answer as [->|(msg & -> & _)].
      * now exists true,VUnit.
      * now exists false,(NativeKernelSubtractDiagnostic.malformed msg).
    + exact (outside_machine i u sigma own h k K M n a p ty rs x w s tag H ds cs Get Read Donor TypeOf OK At).
Qed.
