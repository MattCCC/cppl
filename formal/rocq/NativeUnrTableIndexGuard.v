(* The outer loop of Checker::contradiction reads a multiplier and its
   predecessor at the original generation, before the next row is added. *)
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
  NativeUnrTableCombineRows.
From CppL Require NativeKernelContradiction.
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

Local Abbreviation kernel_marks := NativeUnrRun.kernel_marks.

Local Abbreviation F_active_ := ltac:(kernel_symbol "active_") (only parsing).
Definition index_cell a := at_cell (S (S a)).
Definition index_local a := LObj (RInt (KU 64)) (index_cell a).
Definition sum_local q := LRef (RClass C_FarkasSum) q.
Definition checker pc := LRef RAny pc.
Definition index_scope a ty q pc :=
  ("index",index_local a) :: sum_constants a ty (sum_local q) (checker pc).
Definition vector_at q := NativeCxxValue.member q F_multipliers.
Definition index_object j := VInt (KU 64) (Z.of_nat j).
Definition index_loop := Eval vm_compute in
  match kernel_function 317 with
  | Some f => match fn_body f with
    | Some (SBlock (SSeq _ (SSeq _ (SSeq _ (SSeq loop _))))) => loop
    | _ => SSkip end
  | _ => SSkip end.
Definition index_body := Eval vm_compute in
  match index_loop with SFor _ _ _ a => a | _ => SSkip end.
Definition index_eval env :=
  NativeUnrSource.eval kernel_names kernel_global kernel_layout kernel_tables kernel_marks checker_scope env.
Definition index_test := Eval vm_compute in match index_loop with SFor _ e _ _ => e | _ => EInt 0 SufNone end.
Definition index_step := Eval vm_compute in match index_loop with SFor _ _ e _ => e | _ => EInt 0 SufNone end.
Definition test_index env (k : bool -> command) :=
  index_eval env index_test (fun r => NativeUnrSource.truth (casts kernel_tables) r k).

Lemma pass_remember : forall E k K s rs z,
  passage E rs (Running (k (memory s)) K s) z ->
  passage E rs (Running (Remember k) K s) z.
Proof.
  intros * Tail. refine (crossing _ _ (Action Access) _ _ _ _ _ Tail);
    [split; [reflexivity|intros; exact (conj I eq_refl)]|intros; reflexivity].
Qed.
Lemma pass_unchanged : forall E M k K s rs z,
  memory s = M -> passage E rs (Running k K s) z ->
  passage E rs (Running (Unchanged M k) K s) z.
Proof.
  intros * <- Tail. refine (crossing _ _ (Action Access) _ _ _ _ _ Tail).
  - split; [reflexivity|intros; exact (conj I eq_refl)].
  - intros. cbn [step NativeUnrMachine.perform].
    rewrite (proj2 (NativeCxxOperands.heap_same_iff _ _) eq_refl). reflexivity.
Qed.

Lemma vector_unmarked : NativeUnrMarks.table_here kernel_marks checker_scope
    (EMember (EId "sum" []) "multipliers") = false.
Proof. vm_compute. reflexivity. Qed.
Lemma active_unmarked : NativeUnrMarks.table_here kernel_marks checker_scope
    (EId "active_" []) = false.
Proof. vm_compute. reflexivity. Qed.
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.table_entry NativeCxxInteger.convert.

Lemma size_converted : forall j, fits_size j ->
  NativeCxxInteger.convert (KU 64) (Z.of_nat j) = Z.of_nat j.
Proof.
  intros j J. apply NativeCxxInteger.convert_in_kind, NativeCxxHeapLogic.in_kind_size.
  unfold fits_size in J. unfold NativeCxxHeapLogic.word. lia.
Qed.
Lemma more_indices : forall E N n K a ty q pc ms j k,
  let env := index_scope a ty q pc in
  fetch N (index_cell a) = Some (index_object j) ->
  fetch N (vector_at q) = Some (row_vector ms) ->
  fits_size j -> fits_size (List.length ms) ->
  passage E [] (Running (test_index env k) K (State N n))
    (Running (k (Nat.ltb j (List.length ms))) K (State N (S n))).
Proof.
  intros * Ix Ms J Size.
  expose_source.
  apply pass_order. intro ticket. binary_arguments.
  expose_source. apply pass_remember.
  expose_source. rewrite vector_unmarked. expose_source. eapply pass_load; [exact Ms|reflexivity|reflexivity|].
  expose_source. apply pass_unchanged; [reflexivity|].
  expose_source. eapply pass_load; [exact Ix|reflexivity|reflexivity|].
  expose_source.
  change (Z.max 64 64) with 64%Z.
  cbn [row_vector]. rewrite length_map, (size_converted _ J), (size_converted _ Size).
  destruct (Z.ltb_spec (Z.of_nat j) (Z.of_nat (List.length ms)));
    destruct (Nat.ltb_spec j (List.length ms)); try lia; apply resting.
Qed.

Lemma next_index : forall E M n K a ty q pc j g rs c k,
  let N := indexed_sum M a g rs c j in
  let env := index_scope a ty q pc in
  fits_size (S j) ->
  passage E [] (Running (index_eval env index_step (fun _ => k)) K (State N n))
    (Running k K (State (indexed_sum M a g rs c (S j)) n)).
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

Definition body_command env := combine_run sum_kind None env index_body (fun _ => done CNext).
Definition indexed_place p cl j := extend (generation cl) p (PIdx j).
Definition selected_multiplier q cl j := indexed_place (vector_at q) cl j.
Definition selected_row pc cl j := indexed_place (NativeCxxValue.member pc F_active_) cl j.

Definition after_bind := Eval vm_compute in match index_body with
  SBlock (SSeq _ rest) => rest | _ => SSkip end.
Definition guarded_env env d :=
  ("multiplier",LRef RAny (coefficient_field d)) :: ("position",LRef RAny (variable_field d)) :: env.
Definition after_index ret ctl := match ctl with CNext => done CNext | _ => done ctl end ret.
Definition check_position env d ret :=
  combine_run sum_kind None (guarded_env env d) after_bind (fun _ => done CNext) (after_index ret).

Lemma read_multiplier : forall N ms q j p y cl,
  fetch N (vector_at q) = Some (row_vector ms) ->
  lookup (root q) N = Some cl -> nth_error ms j = Some (p,y) ->
  fetch N (selected_multiplier q cl j) = Some (enc_row (KI 128) (p,y)).
Proof.
  intros * Get At Item. unfold selected_multiplier,indexed_place.
  eapply NativeCxxLogic.fetch_extend; [exact At|exact Get|].
  cbn [step_get row_vector]. rewrite nth_error_map,Item. reflexivity.
Qed.

Local Opaque index_value.
Lemma take_multiplier : forall E N n K a ty pc q ms j p y cl ret,
  let env := index_scope a ty q pc in
  fetch N (index_cell a) = Some (index_object j) ->
  fetch N (vector_at q) = Some (row_vector ms) ->
  lookup (root q) N = Some cl -> current (vector_at q) cl = true ->
  nth_error ms j = Some (p,y) ->
  passage E [] (Running (body_command env ret) K (State N n))
    (Running (check_position env (selected_multiplier q cl j) ret) K (State N n)).
Proof.
  intros * Ix Ms Here Now Item.
  expose_source.
  rewrite vector_unmarked. expose_source.
  eapply pass_load; [exact Ms|reflexivity|reflexivity|].
  expose_source. eapply pass_load; [exact Ix|reflexivity|reflexivity|].
  expose_source. unfold index_object.
  rewrite NativeKernelContradiction.index_value_unsigned by lia. rewrite Nat2Z.id.
  expose_source.
  eapply pass_load; [exact Ms|reflexivity|reflexivity|].
  assert (Range : (j <? List.length ms) = true)
    by (apply Nat.ltb_lt, nth_error_Some; rewrite Item; discriminate).
  cbn [row_vector]. rewrite length_map,Range.
  expose_source. eapply pass_part; [exact Here|exact Now|].
  expose_source.
  eapply pass_load; [exact (read_multiplier N ms q j p y cl Ms Here Item)|reflexivity|reflexivity|].
  apply resting.
Qed.

Definition guard_text := Eval vm_compute in match after_bind with
  SSeq (SIf _ _ (CExpr e) _ _) _ => e | _ => EInt 0 SufNone end.
Definition first_tests := Eval vm_compute in match guard_text with
  EBin BLogOr a _ => a | _ => EInt 0 SufNone end.
Definition last_tests := Eval vm_compute in match guard_text with
  EBin BLogOr _ b => b | _ => EInt 0 SufNone end.
Definition outside act p y := Z.leb (Z.of_nat (List.length (act:list constraint))) (Z.of_nat p) || Z.leb y 0.

Lemma invalid_position : forall E N n K a ty pc q d act p y k,
  let env := index_scope a ty q pc in
  fetch N (variable_field d) = Some (V_index p) ->
  fetch N (coefficient_field d) = Some (V_wide y) ->
  fetch N (NativeCxxValue.member pc F_active_) =
    Some (VVec (RClass C_LinearConstraint) (map enc_constraint act)) ->
  fits_index p -> fits_size (List.length act) -> NativeKernelObjects.fits_wide y ->
  passage E [] (Running (index_eval (guarded_env env d) first_tests k) K (State N n))
    (Running (k (RVal (VBool (outside act p y)))) K (State N (S n))).
Proof.
  intros * Position Mult Active P L Y. expose_source.
  apply pass_order. intro ticket. binary_arguments.
  expose_source. apply pass_remember.
  expose_source. rewrite active_unmarked. expose_source.
  eapply pass_inside_load; [exact Active|reflexivity|destruct (NativeCxxValue.path pc) eqn:Location;
    cbn [NativeCxxValue.member NativeCxxValue.path]; rewrite Location; discriminate|].
  expose_source. apply pass_unchanged; [reflexivity|].
  expose_source. eapply pass_load; [exact Position|reflexivity|reflexivity|].
  expose_source.
  assert (W : fits_size p) by (unfold fits_index in P; unfold fits_size; lia).
  change (Z.max 32 64) with 64%Z.
  rewrite length_map, (size_converted _ L), (size_converted _ W).
  unfold outside. destruct (Z.leb (Z.of_nat (List.length act)) (Z.of_nat p)); [apply resting|].
  expose_source. eapply pass_load; [exact Mult|reflexivity|reflexivity|].
  expose_source. change (Z.max 128 32) with 128%Z.
  rewrite (NativeCxxInteger.convert_in_kind (KI 128) 0 eq_refl),
    (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind y) Y)).
  destruct (Z.leb y 0); apply resting.
Qed.

Lemma previous_position : forall E N n K a ty pc q d ms j p b z k cl,
  let env := index_scope a ty q pc in
  fetch N (index_cell a) = Some (index_object (S j)) ->
  fetch N (vector_at q) = Some (row_vector ms) ->
  lookup (root q) N = Some cl -> current (vector_at q) cl = true ->
  nth_error ms j = Some (b,z) -> fetch N (variable_field d) = Some (V_index p) ->
  fits_size (S j) -> fits_index b -> fits_index p ->
  passage E [] (Running (index_eval (guarded_env env d) last_tests k) K (State N n))
    (Running (k (RVal (VBool (Z.leb (Z.of_nat p) (Z.of_nat b))))) K (State N (S n))).
Proof.
  intros * Ix Ms Here Now Item Pos J B P. expose_source.
  eapply pass_load; [exact Ix|reflexivity|reflexivity|].
  expose_source.
  change (Z.leb 32 64) with true. cbn beta iota.
  rewrite (NativeCxxInteger.convert_in_kind (KU 64) 0 eq_refl), (size_converted _ J).
  rewrite (proj2 (Z.ltb_lt 0 (Z.of_nat (S j))) ltac:(lia)).
  expose_source. apply pass_order. intro ticket. binary_arguments.
  expose_source. apply pass_remember.
  expose_source. eapply pass_load; [exact Ix|reflexivity|reflexivity|].
  expose_source.
  change (Z.leb 32 64) with true. cbn beta iota.
  rewrite (NativeCxxInteger.convert_in_kind (KU 64) 1 eq_refl), (size_converted _ J).
  replace (Z.of_nat (S j) - 1)%Z with (Z.of_nat j) by lia.
  assert (Fits : NativeCxxInteger.in_kind (KU 64) (Z.of_nat j) = true).
  { apply NativeCxxHeapLogic.in_kind_size. unfold fits_size in J. unfold NativeCxxHeapLogic.word. lia. }
  rewrite Fits,vector_unmarked. expose_source.
  eapply pass_load; [exact Ms|reflexivity|reflexivity|].
  expose_source. rewrite NativeKernelContradiction.index_value_unsigned by lia. rewrite Nat2Z.id.
  expose_source. eapply pass_load; [exact Ms|reflexivity|reflexivity|].
  assert (Range : (j <? List.length ms) = true)
    by (apply Nat.ltb_lt, nth_error_Some; rewrite Item; discriminate).
  cbn [row_vector]. rewrite length_map,Range.
  expose_source. eapply pass_part; [exact Here|exact Now|].
  expose_source. apply pass_unchanged; [reflexivity|].
  expose_source. eapply pass_load; [exact Pos|reflexivity|reflexivity|].
  pose proof (read_multiplier N ms q j b z cl Ms Here Item) as Get.
  assert (Left : fetch N (variable_field (selected_multiplier q cl j)) = Some (V_index b))
    by exact (NativeCxxLogic.fetch_member _ _ F_first _ _ Get eq_refl).
  expose_source. eapply pass_load; [exact Left|reflexivity|reflexivity|].
  expose_source. change (Z.max 32 32) with 32%Z.
  rewrite (NativeKernelLinearMembers.convert_index _ P),(NativeKernelLinearMembers.convert_index _ B).
  destruct (Z.leb (Z.of_nat p) (Z.of_nat b)); apply resting.
Qed.

Definition ordered_here act ms (j p : nat) y :=
  p < List.length (act:list constraint) /\ (0 < y)%Z /\
  (j = 0 \/ exists b z, nth_error (ms:list (nat * Z)) (j - 1) = Some (b,z) /\ b < p).
Definition left_position env (k : rv -> command) r :=
  NativeUnrSource.truth (casts kernel_tables) r (fun x =>
    (if x then done (RVal (VBool true))
     else fun k' => index_eval env last_tests (fun v =>
      NativeUnrSource.truth (casts kernel_tables) v (fun y => k' (RVal (VBool y))))) k).
Definition fitting_positions := every (fun m : nat * Z =>
  fits_index (fst m) /\ NativeKernelObjects.fits_wide (snd m)).

Theorem check_indices : forall E N n K a ty pc q d act ms j p y cl k,
  let env := index_scope a ty q pc in
  let body := guarded_env env d in
  fetch N (index_cell a) = Some (index_object j) ->
  fetch N (vector_at q) = Some (row_vector ms) ->
  lookup (root q) N = Some cl -> current (vector_at q) cl = true ->
  nth_error ms j = Some (p,y) -> fetch N (variable_field d) = Some (V_index p) ->
  fetch N (coefficient_field d) = Some (V_wide y) ->
  fetch N (NativeCxxValue.member pc F_active_) =
    Some (VVec (RClass C_LinearConstraint) (map enc_constraint act)) ->
  fitting_positions ms -> fits_size j -> fits_size (List.length act) ->
  exists f bad,
    passage E [] (Running (index_eval body guard_text k) K (State N n))
      (Running (k (RVal (VBool bad))) K (State N f)) /\
    (bad = false -> ordered_here act ms j p y).
Proof.
  intros * Ix Ms Here Now Item Pos Mul Active All J L.
  destruct (NativeKernelObjects.every_nth _ _ _ _ _ All Item) as [P Y].
  pose proof (invalid_position E N n K a ty pc q d act p y (left_position body k)
    Pos Mul Active P L Y) as First.
  destruct (outside act p y) eqn:Bad.
  { exists (S n),true. split; [exact First|discriminate]. }
  unfold outside in Bad. apply orb_false_iff in Bad as [A B].
  apply Z.leb_gt in A. apply Z.leb_gt in B.
  assert (Range : p < List.length act) by lia.
  destruct j as [|j].
  - exists (S n),false. split; [|exact (fun _ => conj Range (conj B (or_introl eq_refl)))].
    refine (passage_join _ _ _ _ [] _ First _).
    expose_source. eapply pass_load; [exact Ix|reflexivity|reflexivity|].
    expose_source. change (Z.leb 32 64) with true. cbn beta iota.
    rewrite (NativeCxxInteger.convert_in_kind (KU 64) 0 eq_refl).
    apply resting.
  - assert (Bound : j < List.length ms).
    { assert (S j < List.length ms) by (apply nth_error_Some; rewrite Item; discriminate). lia. }
    apply nth_error_Some in Bound.
    destruct (nth_error ms j) as [[b z]|] eqn:Before; [|contradiction].
    pose proof (proj1 (NativeKernelObjects.every_nth _ _ _ _ _ All Before)) as Fit.
    exists (S (S n)), (Z.leb (Z.of_nat p) (Z.of_nat b)). split.
    + refine (passage_join _ _ _ _ [] _ First _).
      pose proof (previous_position E N (S n) K a ty pc q d ms j p b z
        (fun v => NativeUnrSource.truth (casts kernel_tables) v (fun w => k (RVal (VBool w)))) cl
        Ix Ms Here Now Before Pos J Fit P) as End.
      destruct (Z.leb (Z.of_nat p) (Z.of_nat b)); exact End.
    + intro Order. apply Z.leb_gt in Order. split; [exact Range|]. split; [exact B|].
      right. exists b,z. replace (S j - 1) with j by lia. split; [exact Before|lia].
Qed.
