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
From CppL Require Import NativeUnrTableCheckDescend NativeUnrTableCheckCases.
From CppL Require Import NativeUnrTableBuildBoundsReturn NativeUnrTablePathConvertScope.
From CppL Require NativeCxxFrames NativeKernelLogic.
From CppL Require Import NativeUnrTablePathWrapPush.
From CppL Require Import NativeUnrTableFinishText.

Definition split_value ts c l r :=
  VObj C_IntegerSplit
    [(F_terms,VVec (RPair (RInt (KU 32)) (RInt (KI 64))) (map (enc_row (KI 64)) ts));
     (F_constant,VInt (KI 64) c);
     (F_at_most_zero,box (enc_certificate l));(F_at_least_one,box (enc_certificate r))].
Definition split_slot q cc := extend (generation cc) (NativeCxxValue.member q F_node) (PAlt 1).
Definition split_address n := S (S n).
Definition form_address n := S (split_address n).
Definition index_address n := S (form_address n).

Definition split_loop_and_tail := Eval vm_compute in
  match checking_code with
  | SSeq _ (SSeq (SIf _ _ _ (SBlock (SSeq _ (SSeq _ (SSeq loop tail)))) _) _) => (loop,tail)
  | _ => (SSkip,SSkip)
  end.
Definition split_body := Eval vm_compute in
  match fst split_loop_and_tail with SFor _ _ _ body => body | _ => SSkip end.
Definition split_condition := Eval vm_compute in
  match fst split_loop_and_tail with SFor _ cond _ _ => cond | _ => EInt 0 SufNone end.
Definition split_test env (k : bool -> command) :=
  index_eval env split_condition (fun r => NativeUnrSource.truth (casts kernel_tables) r k).
Definition body_command_split env := combine_run sum_kind None env split_body (fun _ => done CNext).
Definition split_control env (go : bool) :=
  if go then body_command_split env (more_control env) else Turn (Some CNext).
Definition split_turn env := split_test env (split_control env).
Lemma split_text :
  match fst split_loop_and_tail with SFor _ _ step _ => step = index_step | _ => False end.
Proof. vm_compute. reflexivity. Qed.

Definition form_environment a q n :=
  [("form",LObj (RClass C_LinearConstraint) (at_cell (form_address n)));
   ("split",LObj RPtr (at_cell (split_address n)));
   ("depth",LObj (RInt (KU 32)) (at_cell n));
   ("certificate",LRef (RClass C_ArithmeticCertificate) q);("this",checker (at_cell a))].
Definition split_env a q n := ("index",index_local (split_address n))::form_environment a q n.
Definition with_pointer M n d p : NativeCxxLogic.heap :=
  (split_address n,Cell 0 (VPtr (Some p)))::depth_store M n d.
Definition with_form M n d p g ts c : NativeCxxLogic.heap :=
  (form_address n,Cell g (enc_constraint {| terms:=ts;constant:=c |}))::with_pointer M n d p.
Definition with_index M n d p g ts c j : NativeCxxLogic.heap :=
  (index_address n,Cell 0 (index_object j))::with_form M n d p g ts c.
Definition split_frame n k K := Automatic (split_address n)::depth_frame n k K.
Definition form_frame n k K := Automatic (form_address n)::split_frame n k K.
Definition after_form a q n :=
  combine_run sum_kind None (form_environment a q n) (snd split_loop_and_tail) (fun _ => done CNext).
Definition cases_tail := Eval vm_compute in
  match checking_code with SSeq _ (SSeq _ tail) => tail | _ => SSkip end.
Definition finish_split a q n ctl :=
  Leave ((match ctl with
    | CNext => combine_run sum_kind None [("depth",LObj (RInt (KU 32)) (at_cell n));
        ("certificate",LRef (RClass C_ArithmeticCertificate) q);("this",checker (at_cell a))]
        cases_tail (fun _ => done CNext)
    | _ => done ctl end) (after_index branch_cont)).
Definition split_end a q n ctl := Leave (after_index (finish_split a q n) ctl).
Definition after_indexed a q n ctl :=
  Leave ((match ctl with CNext => after_form a q n | _ => done ctl end) (split_end a q n)).
Definition split_frames a q n k K :=
  Turns (split_turn (split_env a q n)) (after_indexed a q n) ::
    Automatic (index_address n) :: form_frame n k K.

Lemma build_form : forall E M n a q k K d ts c l r cc,
  fetch M q = Some (enc_certificate (IntegerSplit ts c l r)) -> root q < n ->
  lookup (root q) M = Some cc -> (-9223372036854775808 <= c < 9223372036854775808)%Z ->
  passage E []
    (Running (after_limits a q n) (depth_frame n k K) (State (depth_store M n d) (S n)))
    (Running (split_turn (split_env a q n)) (split_frames a q n k K)
      (State (with_index M n d (split_slot q cc) 0 [] c 0) (S (index_address n)))).
Proof.
  intros * Cert Qn At Constant.
  assert (Read : fetch (depth_store M n d) q = Some (enc_certificate (IntegerSplit ts c l r))).
  { unfold depth_store. rewrite NativeCxxLogic.fetch_there by lia. exact Cert. }
  pose proof (NativeCxxLogic.fetch_member _ _ F_node _ (VAlt 1 (split_value ts c l r)) Read eq_refl) as Node.
  assert (Stored : lookup (root q) (depth_store M n d) = Some cc).
  { unfold depth_store. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact At. }
  assert (Live : current q cc = true).
  { unfold fetch in Cert. rewrite At in Cert. destruct (current q cc);[reflexivity|discriminate]. }
  set (p := split_slot q cc).
  assert (Part : fetch (depth_store M n d) p = Some (split_value ts c l r)).
  { exact (NativeCxxLogic.fetch_extend _ (NativeCxxValue.member q F_node) (PAlt 1) _ _ _ Stored Node eq_refl). }
  expose_source.
  eapply pass_load;[exact Node|reflexivity|reflexivity|expose_source].
  apply pass_begin. expose_source.
  eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  apply pass_leave. expose_source.
  eapply pass_load;[exact Node|reflexivity|reflexivity|expose_source].
  eapply pass_part;[exact Stored|exact Live|expose_source]. apply pass_begin. expose_source.
  eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  apply pass_begin. expose_source.
  assert (Ptr : fetch ((S (S (S n)),Cell 0 (enc_constraint {|terms:=[];constant:=0%Z|})) ::
      (S (S n), Cell 0 (VPtr (Some p))) :: depth_store M n d) (at_cell (S (S n))) = Some (VPtr (Some p))).
  { rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell];lia).
    exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
  do 2 (eapply pass_load;[exact Ptr|reflexivity|reflexivity|expose_source]).
  pose proof (NativeCxxLogic.fetch_member _ _ F_constant _ (VInt (KI 64) c) Part eq_refl) as Given.
  eapply pass_load;[cbn [born memory next];do 2 rewrite NativeCxxLogic.fetch_there by
    (change (root (NativeCxxValue.member p F_constant)) with (root q);lia);exact Given|reflexivity|reflexivity|expose_source].
  eapply pass_peek;[unfold fetch;cbn [born memory next root NativeCxxValue.member at_cell];
    rewrite NativeCxxHeapLogic.lookup_cons_eq;reflexivity|reflexivity|expose_source].
  rewrite NativeCxxInteger.convert_in_kind by (apply (proj2 (NativeKernelLinear.wide_in_kind _));unfold NativeKernelObjects.fits_wide;lia).
  eapply pass_write;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity| |].
  { unfold assign;cbn [born memory next root NativeCxxValue.member at_cell];
    rewrite NativeCxxHeapLogic.lookup_cons_eq;reflexivity. }
  rewrite NativeUnrTableTree.update_cons_eq. expose_source.
  apply pass_begin. expose_source.
  step_control. apply resting.
Qed.

Lemma split_unmarked : NativeUnrMarks.table_here NativeUnrRun.kernel_marks checker_scope
    (EArrow (EId "split" []) "terms") = false.
Proof. vm_compute. reflexivity. Qed.

Definition split_vector ts :=
  VVec (RPair (RInt (KU 32)) (RInt (KI 64))) (map (enc_row (KI 64)) ts).

Lemma split_more : forall E N f K a q n p ts j k,
  let env := split_env a q n in
  fetch N (at_cell (index_address n)) = Some (index_object j) ->
  fetch N (at_cell (split_address n)) = Some (VPtr (Some p)) ->
  fetch N (NativeCxxValue.member p F_terms) = Some (split_vector ts) ->
  fits_size j -> fits_size (List.length ts) ->
  passage E [] (Running (split_test env k) K (State N f))
    (Running (k (Nat.ltb j (List.length ts))) K (State N (S f))).
Proof.
  intros * Ix Ptr Terms J Size.
  expose_source. apply pass_order. intro ticket. binary_arguments.
  expose_source. apply pass_remember.
  expose_source. eapply pass_load; [exact Ptr|reflexivity|reflexivity|].
  expose_source. eapply pass_load; [exact Ptr|reflexivity|reflexivity|].
  expose_source. rewrite split_unmarked. expose_source. eapply pass_load; [exact Terms|reflexivity|reflexivity|].
  expose_source. apply pass_unchanged; [reflexivity|].
  expose_source. eapply pass_load; [exact Ix|reflexivity|reflexivity|].
  expose_source.
  change (Z.max 64 64) with 64%Z.
  cbn [split_vector]. rewrite length_map, (size_converted _ J), (size_converted _ Size).
  destruct (Z.ltb_spec (Z.of_nat j) (Z.of_nat (List.length ts)));
    destruct (Nat.ltb_spec j (List.length ts)); try lia; apply resting.
Qed.

Lemma split_next : forall E M n d p g ts c j a q K f k,
  let N := with_index M n d p g ts c j in
  let env := split_env a q n in
  fits_size (S j) ->
  passage E [] (Running (index_eval env index_step (fun _ => k)) K (State N f))
    (Running k K (State (with_index M n d p g ts c (S j)) f)).
Proof.
  intros * J. expose_source.
  eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
  expose_source.
  eapply pass_peek; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|].
  expose_source.
  assert (Prev : fits_size j) by (unfold fits_size in *; lia).
  assert (Next : NativeCxxInteger.in_kind (KU 64) (Z.of_nat (S j)) = true).
  { apply NativeCxxHeapLogic.in_kind_size. unfold fits_size in J. unfold NativeCxxHeapLogic.word. lia. }
  change (Z.leb 32 64) with true.
  cbn beta iota.
  rewrite (size_converted _ Prev), (NativeCxxInteger.convert_in_kind (KU 64) 1 eq_refl).
  replace (Z.of_nat j + 1)%Z with (Z.of_nat (S j)) by lia.
  rewrite Next, (size_converted _ J).
  eapply pass_write; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|
    apply NativeCxxHeapLogic.assign_cell_here|apply resting].
Qed.

Definition split_after_bind := Eval vm_compute in match split_body with
  SBlock (SSeq _ rest) => rest | _ => SSkip end.
Definition split_bound env row :=
  ("coefficient",LRef RAny (coefficient_field row)) :: ("variable",LRef RAny (variable_field row)) :: env.
Definition split_guard env row ret :=
  combine_run sum_kind None (split_bound env row) split_after_bind (fun _ => done CNext) (after_index ret).
Definition split_row_at p cl j := indexed_place (NativeCxxValue.member p F_terms) cl j.

Lemma split_read : forall N p ts cl j w y,
  fetch N (NativeCxxValue.member p F_terms) = Some (split_vector ts) ->
  lookup (root p) N = Some cl -> nth_error ts j = Some (w,y) ->
  fetch N (split_row_at p cl j) = Some (enc_row (KI 64) (w,y)).
Proof.
  intros * Get At Item. unfold split_row_at,indexed_place.
  eapply NativeCxxLogic.fetch_extend; [exact At|exact Get|].
  cbn [step_get split_vector]. rewrite nth_error_map,Item. reflexivity.
Qed.

Local Opaque index_value.
Lemma split_bind : forall E N f K a q n p ts j cl w y ret,
  let env := split_env a q n in
  fetch N (at_cell (index_address n)) = Some (index_object j) ->
  fetch N (at_cell (split_address n)) = Some (VPtr (Some p)) ->
  fetch N (NativeCxxValue.member p F_terms) = Some (split_vector ts) ->
  lookup (root p) N = Some cl -> current (NativeCxxValue.member p F_terms) cl = true ->
  nth_error ts j = Some (w,y) ->
  passage E [] (Running (body_command_split env ret) K (State N f))
    (Running (split_guard env (split_row_at p cl j) ret) K (State N f)).
Proof.
  intros * Ix Ptr Terms Here Now Item.
  expose_source.
  do 2 (eapply pass_load; [exact Ptr|reflexivity|reflexivity|expose_source]).
  rewrite split_unmarked. expose_source.
  eapply pass_load; [exact Terms|reflexivity|reflexivity|].
  expose_source. eapply pass_load; [exact Ix|reflexivity|reflexivity|].
  expose_source. unfold index_object.
  rewrite NativeKernelContradiction.index_value_unsigned by lia. rewrite Nat2Z.id.
  expose_source.
  eapply pass_load; [exact Terms|reflexivity|reflexivity|].
  assert (Range : (j <? List.length ts) = true)
    by (apply Nat.ltb_lt, nth_error_Some; rewrite Item; discriminate).
  cbn [split_vector]. rewrite length_map,Range.
  expose_source. eapply pass_part; [exact Here|exact Now|].
  expose_source.
  eapply pass_load; [exact (split_read N p ts cl j w y Terms Here Item)|reflexivity|reflexivity|].
  apply resting.
Qed.

Definition split_test_text := Eval vm_compute in match split_after_bind with
  SSeq (SIf _ _ (CExpr e) _ _) _ => e | _ => EInt 0 SufNone end.
Definition split_fits ts := every (fun m : nat * Z => fits_index (fst m) /\
    (-9223372036854775808 <= snd m < 9223372036854775808)%Z) ts.
Definition legal_row size ts (j w:nat) y :=
  w < size /\ y <> 0%Z /\
  (j = 0 \/ exists b z, nth_error (ts:list (nat * Z)) (j - 1) = Some (b,z) /\ b < w).
Definition previous_bad (ts:list (nat * Z)) j w :=
  match j with
  | 0 => false
  | S i => match nth_error ts i with Some (b,_) => Z.leb (Z.of_nat w) (Z.of_nat b) | _ => false end
  end.
Lemma split_tests : forall E N f K a q n p ts j cl w y ps vs k,
  let env := split_env a q n in
  let row := split_row_at p cl j in
  fetch N (at_cell (index_address n)) = Some (index_object j) ->
  fetch N (at_cell (split_address n)) = Some (VPtr (Some p)) ->
  fetch N (NativeCxxValue.member p F_terms) = Some (split_vector ts) ->
  lookup (root p) N = Some cl -> current (NativeCxxValue.member p F_terms) cl = true ->
  nth_error ts j = Some (w,y) ->
  fetch N (NativeCxxValue.member (at_cell a) F_system_) = Some (VRef ps) ->
  fetch N (NativeCxxValue.member ps F_variables) = Some (VVec (RClass C_ArithmeticVariable) vs) ->
  split_fits ts -> fits_size j -> fits_size (List.length vs) ->
  exists h bad, f <= h /\
    passage E [] (Running (index_eval (split_bound env row) split_test_text k) K (State N f))
      (Running (k (RVal (VBool bad))) K (State N h)) /\
    (bad = false -> legal_row (List.length vs) ts j w y).
Proof.
  intros * Ix Ptr Terms Here Now Item Ref Vars All J Size.
  pose proof (split_read N p ts cl j w y Terms Here Item) as Read.
  pose proof (NativeCxxLogic.fetch_member _ _ F_first _ (V_index w) Read eq_refl) as Var.
  pose proof (NativeCxxLogic.fetch_member _ _ F_second _ (VInt (KI 64) y) Read eq_refl) as Coeff.
  destruct (NativeKernelObjects.every_nth _ _ _ _ _ All Item) as [W Y].
  cbn [fst snd] in W,Y.
  set (invalid := Z.leb (Z.of_nat (List.length vs)) (Z.of_nat w) || Z.eqb y 0).
  exists (if invalid then S f else match j with 0 => S f | S _ => S (S f) end),
    (invalid || previous_bad ts j w).
  split;[destruct invalid,j;lia|]. split. unfold invalid.
  expose_source. apply pass_order. intro size_order. binary_arguments. expose_source. apply pass_remember.
  expose_source. eapply pass_peek;[exact Ref|reflexivity|expose_source].
  change (NativeUnrMarks.table_here NativeUnrRun.kernel_marks _ _) with false. expose_source.
  eapply pass_inside_load;[exact Vars|reflexivity|cbn [NativeCxxValue.member NativeCxxValue.path];
    destruct (NativeCxxValue.path ps);discriminate|expose_source].
  apply pass_unchanged;[reflexivity|expose_source].
  eapply pass_load;[exact Var|reflexivity|reflexivity|expose_source].
  assert (W' : fits_size w) by (unfold fits_index in W; unfold fits_size; lia).
  change (Z.max 32 64) with 64%Z.
  rewrite (size_converted _ Size), (size_converted _ W').
  destruct (Z.leb (Z.of_nat (List.length vs)) (Z.of_nat w)) eqn:Outside; [apply resting|].
  expose_source. eapply pass_load;[exact Coeff|reflexivity|reflexivity|expose_source].
  change (Z.max 64 32) with 64%Z.
  assert (Fits : NativeCxxInteger.in_kind (KI 64) y = true)
    by (unfold NativeCxxInteger.in_kind;apply andb_true_intro;split;[apply Z.leb_le|apply Z.ltb_lt];exact (proj1 Y) || exact (proj2 Y)).
  rewrite (NativeCxxInteger.convert_in_kind _ _ Fits), (NativeCxxInteger.convert_in_kind (KI 64) 0 eq_refl).
  destruct (Z.eqb y 0) eqn:Zero;[apply resting|].
  destruct j as [|j].
  { expose_source. eapply pass_load;[exact Ix|reflexivity|reflexivity|expose_source].
    change (Z.leb 32 64) with true. cbn beta iota.
    rewrite (NativeCxxInteger.convert_in_kind (KU 64) 0 eq_refl). apply resting. }
  destruct (nth_error ts j) as [[b z]|] eqn:Before;[|apply nth_error_None in Before;
    assert (S j < List.length ts) by (apply nth_error_Some;rewrite Item;discriminate);lia].
  pose proof (proj1 (NativeKernelObjects.every_nth _ _ _ _ _ All Before)) as B. cbn [fst] in B.
  cbn [previous_bad]. rewrite Before.
  expose_source.
  eapply pass_load; [exact Ix|reflexivity|reflexivity|].
  expose_source.
  change (Z.leb 32 64) with true. cbn beta iota.
  rewrite (NativeCxxInteger.convert_in_kind (KU 64) 0 eq_refl), (size_converted _ J).
  rewrite (proj2 (Z.ltb_lt 0 (Z.of_nat (S j))) ltac:(lia)).
  expose_source. apply pass_order. intro ticket. binary_arguments.
  expose_source. apply pass_remember. expose_source.
  do 2 (eapply pass_load; [exact Ptr|reflexivity|reflexivity|expose_source]).
  eapply pass_load; [exact Ix|reflexivity|reflexivity|].
  expose_source.
  change (Z.leb 32 64) with true. cbn beta iota.
  rewrite (NativeCxxInteger.convert_in_kind (KU 64) 1 eq_refl), (size_converted _ J).
  replace (Z.of_nat (S j) - 1)%Z with (Z.of_nat j) by lia.
  assert (IndexFits : NativeCxxInteger.in_kind (KU 64) (Z.of_nat j) = true).
  { apply NativeCxxHeapLogic.in_kind_size. unfold fits_size in J. unfold NativeCxxHeapLogic.word. lia. }
  rewrite IndexFits. expose_source.
  rewrite split_unmarked. expose_source.
  eapply pass_load; [exact Terms|reflexivity|reflexivity|].
  expose_source. rewrite NativeKernelContradiction.index_value_unsigned by lia. rewrite Nat2Z.id.
  expose_source. eapply pass_load; [exact Terms|reflexivity|reflexivity|].
  assert (Range : (j <? List.length ts) = true)
    by (apply Nat.ltb_lt, nth_error_Some; rewrite Before; discriminate).
  cbn [split_vector]. rewrite length_map,Range.
  expose_source. eapply pass_part; [exact Here|exact Now|].
  expose_source. apply pass_unchanged; [reflexivity|].
  expose_source. eapply pass_load; [exact Var|reflexivity|reflexivity|].
  pose proof (split_read N p ts cl j b z Terms Here Before) as Get.
  assert (Left : fetch N (variable_field (split_row_at p cl j)) = Some (V_index b))
    by exact (NativeCxxLogic.fetch_member _ _ F_first _ _ Get eq_refl).
  expose_source. eapply pass_load; [exact Left|reflexivity|reflexivity|].
  expose_source. change (Z.max 32 32) with 32%Z.
  rewrite (NativeKernelLinearMembers.convert_index _ W),(NativeKernelLinearMembers.convert_index _ B).
  destruct (Z.leb (Z.of_nat w) (Z.of_nat b)); apply resting.
  unfold invalid. intro Bad. apply orb_false_iff in Bad.
  destruct Bad as [A O]. apply orb_false_iff in A as [V C].
  apply Z.leb_gt in V. apply Z.eqb_neq in C. split;[lia|]. split;[exact C|].
  destruct j as [|j];[left;reflexivity|right]. cbn [previous_bad] in O.
  destruct (nth_error ts j) as [[b z]|] eqn:Before;[|apply nth_error_None in Before;
    assert (S j < List.length ts) by (apply nth_error_Some;rewrite Item;discriminate);lia].
  apply Z.leb_gt in O. exists b,z. replace (S j - 1) with j by lia. split;[exact Before|lia].
Qed.

Definition split_append := Eval vm_compute in match split_after_bind with
  SSeq _ rest => rest | _ => SSkip end.
Definition split_error_text := Eval vm_compute in match split_after_bind with
  SSeq (SIf _ _ _ a _) _ => a | _ => SSkip end.
Definition split_resume env ret ctl :=
  match ctl with
  | CNext => combine_run sum_kind None env split_append (fun _ => done CNext)
  | _ => done ctl
  end (after_index ret).
Definition split_choice env ret r :=
  NativeUnrSource.truth (casts kernel_tables) r (fun x =>
    (if x then combine_run sum_kind None env split_error_text (fun _ => done CNext)
     else combine_run sum_kind None env SSkip (fun _ => done CNext))
    (split_resume env ret)).

Lemma split_select : forall env d ret,
  split_guard env d ret =
  index_eval (split_bound env d) split_test_text (split_choice (split_bound env d) ret).
Proof. reflexivity. Qed.

Local Ltac split_unwind :=
  refine (crossing _ _ (Action Unwind) _ _ [] _ _ _);
    [exact I|intros;reflexivity|].

Lemma append_form : forall E M n d p g ts c j w y row a q K f k,
  let N := with_index M n d p g ts c j in
  let env := split_env a q n in
  let F := split_frames a q n k K in
  fetch N row = Some (enc_row (KI 64) (w,y)) ->
  fits_index w -> (-9223372036854775808 <= y < 9223372036854775808)%Z ->
  passage E [(S f,0,add_pair ts)]
    (Running (split_choice (split_bound env row) (more_control env) (RVal (VBool false))) F (State N f))
    (match serve E (S f) 0 (add_pair ts) with
    | Some e => ends k K (State M (S (S f))) (Thrown e)
    | None => Running (more_control env CNext) F
        (State (with_index M n d p (S g) (ts ++ [(w,y)]) c j) (S (S f)))
    end).
Proof.
  intros * Get W Y.
  pose proof (NativeCxxLogic.fetch_member _ _ F_first _ (V_index w) Get eq_refl) as Var.
  pose proof (NativeCxxLogic.fetch_member _ _ F_second _ (VInt (KI 64) y) Get eq_refl) as Coeff.
  expose_source. apply pass_order. intro ticket. binary_arguments; expose_source.
  eapply pass_load;[exact Coeff|reflexivity|reflexivity|expose_source].
  assert (Wide : NativeKernelObjects.fits_wide y) by (unfold NativeKernelObjects.fits_wide;lia).
  change (coerce kernel_layout conversion_depth (RInt (KI 128)) (VInit [VInt (KI 64) y]))
    with (if NativeCxxInteger.in_kind (KI 128) y then Some (VInt (KI 128) y) else None).
  rewrite (proj2 (NativeKernelLinear.wide_in_kind y) Wide).
  expose_source. change (NativeUnrMarks.table_here NativeUnrRun.kernel_marks _ _) with false. expose_source.
  set (t := RPair (RInt (KU 32)) (RInt (KI 128))).
  assert (Root : fetch N (at_cell (form_address n)) =
      Some (enc_constraint {|terms:=ts;constant:=c|})).
  { unfold N,with_index. rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell];unfold index_address;lia).
    exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
  eapply pass_load with (v:=VVec t (map (enc_row (KI 128)) ts)).
  { exact (NativeCxxLogic.fetch_member _ _ F_terms _ _ Root eq_refl). }
  { reflexivity. } { reflexivity. }
  expose_source. rewrite length_map. refine (pass_acquire E _ _ _ _ [] _ _).
  cbn [tick next]. unfold add_pair. fold t.
  destruct (serve E (S f) 0 [Append t (S (List.length ts))]) as [err|].
  - split_unwind. do 4 apply pass_drop. split_unwind. apply resting.
  - expose_source. eapply pass_load;[exact Var|reflexivity|reflexivity|expose_source].
    rewrite (NativeKernelLinearMembers.convert_index _ W),
      (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind y) Wide)).
    assert (Put : assign true N (NativeCxxValue.member (at_cell (form_address n)) F_terms)
        (VVec t (map (enc_row (KI 128)) ts ++ [VPair (V_index w) (V_wide y)])) =
       Some (with_index M n d p (S g) (ts ++ [(w,y)]) c j)).
    { unfold N,with_index. apply NativeCxxLogic.assign_there;
        [cbn [root NativeCxxValue.member at_cell];unfold index_address;lia|].
      unfold with_form,enc_constraint. cbn [Certificate.terms].
      rewrite map_app. apply NativeCxxLogic.assign_here. reflexivity. }
    eapply pass_write;[exact Root|reflexivity|exact Put|expose_source]. apply resting.
Qed.

Definition split_failure E start M n k K :=
  exists rs f answer, n < f /\ passage E rs start (ends k K (State M f) answer) /\
    (forall y, answer = Normal y -> rejected_text y).

Lemma split_before : forall E start M n k K rs mid,
  passage E rs start mid -> split_failure E mid M n k K -> split_failure E start M n k K.
Proof.
  intros * Step (xs & f & answer & G & Run & Bad).
  exists (rs ++ xs),f,answer. exact (conj G (conj (passage_join _ _ _ _ _ _ Step Run) Bad)).
Qed.

Definition split_message :=
  "a split names its variables in increasing order, each once, each with a nonzero coefficient".
Lemma reject_form : forall E M n d p g ts c j row a q K f k,
  let N := with_index M n d p g ts c j in
  let env := split_env a q n in
  let F := split_frames a q n k K in
  n < f -> split_failure E
    (Running (split_choice (split_bound env row) (more_control env) (RVal (VBool true))) F (State N f))
    M n k K.
Proof.
  intros * Grew. set (ds := [Text (String.length split_message)]).
  exists [(f,0,ds)],(S f).
  destruct (serve E f 0 ds) as [e|] eqn:Serve.
  - exists (Thrown e). split;[lia|]. split;[|intros;discriminate].
    expose_source. apply pass_acquire. cbn [next]. fold split_message ds. rewrite Serve.
    split_unwind. do 4 apply pass_drop. split_unwind. apply resting.
  - exists (Normal (RVal (VExp RUnit RStr false (VStr split_message)))).
    split;[lia|]. split;[|intros y Eq;injection Eq as <-;eexists;reflexivity].
    expose_source. apply pass_acquire. cbn [next]. fold split_message ds. rewrite Serve.
    expose_source. step_control. do 4 (apply pass_leave;expose_source). step_control. apply resting.
Qed.

Lemma form_loop : forall E M n d p ts c a q k K ps vs,
  let env := split_env a q n in
  let F := split_frames a q n k K in
  fetch M (NativeCxxValue.member p F_terms) = Some (split_vector ts) -> root p < n ->
  fetch M (NativeCxxValue.member (at_cell a) F_system_) = Some (VRef ps) -> a < n ->
  fetch M (NativeCxxValue.member ps F_variables) = Some (VVec (RClass C_ArithmeticVariable) vs) ->
  root ps < n -> split_fits ts -> fits_size (List.length ts) -> fits_size (List.length vs) ->
  forall turns j g f,
  let N := with_index M n d p g (firstn j ts) c j in
  let start := Running (split_turn env) F (State N f) in
  turns = List.length ts - j -> j <= List.length ts -> index_address n < f ->
  increasing (map fst (firstn j ts)) = true ->
  forallb (NativeKernelRefutes.split_row (List.length vs)) (firstn j ts) = true ->
  split_failure E start M n k K \/
  (increasing (map fst ts) = true /\ forallb (NativeKernelRefutes.split_row (List.length vs)) ts = true /\
   exists rs gain h, index_address n < h /\ passage E rs start
     (Running (after_form a q n (split_end a q n)) (form_frame n k K)
       (State (with_form M n d p gain ts c) h))).
Proof.
  intros * Terms P Ref A Vars Ps All Size Limit.
  induction turns as [|turns IH]; intros j g f N start Left Range Clock Inc Rows;
    assert (Extend : forall x v, root x < n -> fetch M x = Some v -> fetch N x = Some v)
    by (intros x v Small Read;unfold N,with_index,with_form,with_pointer,depth_store;
       do 4 rewrite NativeCxxLogic.fetch_there by (unfold index_address,form_address,split_address in *;lia);
       exact Read);
    assert (Ptr : fetch N (at_cell (split_address n)) = Some (VPtr (Some p)))
    by (unfold N,with_index,with_form,with_pointer;
       do 2 rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell];unfold index_address,form_address;lia);
       exact (NativeCxxLogic.fetch_here _ _ _ [] _));
    pose proof (Extend (NativeCxxValue.member p F_terms) _ P Terms) as Vector;
    assert (Ix : fetch N (at_cell (index_address n)) = Some (index_object j))
      by exact (NativeCxxLogic.fetch_here _ _ _ [] _);
    assert (J : fits_size j) by (unfold fits_size in *;lia);
    pose proof (split_more E N f F a q n p ts j (split_control env) Ix Ptr Vector J Size) as Test.
  - right. assert (j = List.length ts) as -> by lia.
    rewrite firstn_all in Inc,Rows. split;[exact Inc|]. split;[exact Rows|].
    exists [],g,(S f). split;[lia|]. rewrite Nat.ltb_irrefl in Test.
    refine (passage_join _ _ _ _ [] _ Test _). step_control. apply pass_leave.
    unfold N,with_index. rewrite firstn_all. apply resting.
  - assert (InRange : j < List.length ts) by lia.
    rewrite (proj2 (Nat.ltb_lt _ _) InRange) in Test.
    destruct (nth_error ts j) as [[w y]|] eqn:Item;[|apply nth_error_None in Item;lia].
    assert (View : exists cl, lookup (root p) N = Some cl /\
      current (NativeCxxValue.member p F_terms) cl = true).
    { unfold fetch in Vector. change (root (NativeCxxValue.member p F_terms)) with (root p) in Vector.
      destruct (lookup (root p) N) as [cl|];[|discriminate].
      destruct (current _ cl) eqn:Now;[exists cl;split;[reflexivity|exact Now]|discriminate]. }
    destruct View as (cl & Here & Now).
    pose proof (split_bind E N (S f) F a q n p ts j cl w y (more_control env)
      Ix Ptr Vector Here Now Item) as Bind.
    rewrite split_select in Bind.
    set (row := split_row_at p cl j).
    destruct (split_tests E N (S f) F a q n p ts j cl w y ps vs
      (split_choice (split_bound env row) (more_control env))
      Ix Ptr Vector Here Now Item (Extend (NativeCxxValue.member (at_cell a) F_system_) _ A Ref) (Extend (NativeCxxValue.member ps F_variables) _ Ps Vars) All J Limit)
      as (h & bad & Later & Tests & Ok).
    pose proof (passage_join _ _ _ _ _ _ Test (passage_join _ _ _ _ _ _ Bind Tests)) as Start.
    destruct bad.
    { left. eapply split_before;[exact Start|]. apply reject_form.
      unfold index_address,form_address,split_address in Clock. lia. }
    destruct (Ok eq_refl) as (Bound & NZ & Order).
    destruct (NativeKernelObjects.every_nth _ _ _ _ _ All Item) as [W Y].
    pose proof (append_form E M n d p g (firstn j ts) c j w y row a q K h k
      (split_read N p ts cl j w y Vector Here Item) W Y) as Push.
    destruct (serve E (S h) 0 (add_pair (firstn j ts))) as [err|].
    { left. exists [(S h,0,add_pair (firstn j ts))],(S (S h)),(Thrown err).
      split;[unfold index_address,form_address,split_address in Clock;lia|].
      split;[exact (passage_join _ _ _ _ _ _ Start Push)|intros;discriminate]. }
    assert (Valid : forallb (NativeKernelRefutes.split_row (List.length vs)) (firstn (S j) ts) = true).
    { rewrite (firstn_snoc _ _ _ _ Item),forallb_app,Rows.
      unfold NativeKernelRefutes.split_row. cbn [forallb fst snd andb].
      now rewrite (proj2 (Nat.ltb_lt _ _) Bound),(proj2 (Z.eqb_neq _ _) NZ). }
    pose proof (increasing_firstn _ _ _ _ Item Inc Order) as Inc'.
    rewrite <- (firstn_snoc _ _ _ _ Item) in Push.
    pose proof (split_next E M n d p (S g) (firstn (S j) ts) c j a q F (S (S h)) (Turn None)
      ltac:(unfold fits_size in *;lia)) as Next.
    assert (Step : passage E [(S h,0,add_pair (firstn j ts))] start
      (Running (split_turn env) F (State (with_index M n d p (S g) (firstn (S j) ts) c (S j)) (S (S h))))).
    { refine (passage_join _ _ _ _ _ _ Start _).
      refine (passage_join _ _ _ _ [] _ Push _).
      refine (passage_join _ _ _ _ [] _ Next _). step_control. apply resting. }
    destruct (IH (S j) (S g) (S (S h)) ltac:(lia) ltac:(lia) ltac:(lia) Inc' Valid)
      as [Fail|(Done & Good & rs & gain & out & Later' & End)].
    + left. exact (split_before _ _ _ _ _ _ _ _ Step Fail).
    + right. split;[exact Done|]. split;[exact Good|]. eexists _,gain,out.
      split;[exact Later'|exact (passage_join _ _ _ _ _ _ Step End)].
Qed.

Theorem split_form : forall E M n a q k K g ps pl act count d ts c l r sys v cc,
  let start := Running (after_limits a q n) (depth_frame n k K) (State (depth_store M n d) (S n)) in
  lookup a M = Some (Cell g (checker_object ps pl act count)) -> a < n ->
  fetch M q = Some (enc_certificate (IntegerSplit ts c l r)) -> root q < n ->
  fetch M ps = Some v -> root ps < n -> system_object sys v -> system_fits sys ->
  fits_certificate (IntegerSplit ts c l r) -> lookup (root q) M = Some cc ->
  split_failure E start M n k K \/
  (increasing (map fst ts) = true /\ forallb (NativeKernelRefutes.split_row (nvars sys)) ts = true /\
   exists rs gain h, index_address n < h /\ passage E rs start
     (Running (after_form a q n (split_end a q n)) (form_frame n k K)
       (State (with_form M n d (split_slot q cc) gain ts c) h))).
Proof.
  intros * Obj An Cert Qn Sys Ps (vs & Len & ->) (Bound & _) (Size & All & Constant & _) At.
  pose proof (NativeCxxLogic.fetch_member _ _ F_variables _ (VVec (RClass C_ArithmeticVariable) vs)
    Sys eq_refl) as Vars.
  pose proof (NativeCxxLogic.fetch_member _ _ F_system_ _ (VRef ps)
    (NativeCxxHeapLogic.fetch_cell _ _ _ _ Obj) eq_refl) as Ref.
  pose proof (NativeCxxLogic.fetch_member _ _ F_node _ (VAlt 1 (split_value ts c l r)) Cert eq_refl) as Node.
  set (p := split_slot q cc).
  assert (Part : fetch M p = Some (split_value ts c l r))
    by exact (NativeCxxLogic.fetch_extend _ (NativeCxxValue.member q F_node) (PAlt 1) _ _ _ At Node eq_refl).
  pose proof (NativeCxxLogic.fetch_member _ _ F_terms _ (split_vector ts) Part eq_refl) as Terms.
  assert (Limit : fits_size (List.length vs)) by (rewrite Len;unfold fits_size;lia).
  pose proof (build_form E M n a q k K d ts c l r cc Cert Qn At Constant) as Begin.
  destruct (form_loop E M n d p ts c a q k K ps vs Terms Qn Ref An Vars Ps All Size Limit
    (List.length ts) 0 0 (S (index_address n)) ltac:(lia) ltac:(lia) ltac:(lia) eq_refl eq_refl)
    as [Bad|(Inc & Rows & rs & gain & h & Later & Run)].
  - left. exact (split_before _ _ _ _ _ _ _ _ Begin Bad).
  - right. rewrite Len in Rows. split;[exact Inc|]. split;[exact Rows|]. exists rs,gain,h.
    split;[exact Later|exact (passage_join _ _ _ _ _ _ Begin Run)].
Qed.
