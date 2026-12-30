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
From CppL Require Import NativeUnrTableSubtractLoop NativeUnrTableSubtractResult NativeUnrTableRangeSteps.
From CppL Require NativeUnrTablePathRepeat NativeKernelSubtractDiagnostic.
From CppL Require Import NativeUnrTableSubtractText NativeUnrTableSubtractRange.
From CppL Require Import NativeUnrTableNaturalInsert NativeUnrTableScaleMultiply.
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
Local Abbreviation fits z := (NativeCxxInteger.in_kind (KI 128) z).
Local Abbreviation diagnostic_cost := NativeUnrTablePathRepeat.diagnostic_cost.
Local Abbreviation diagnostic_result := NativeUnrTablePathRepeat.diagnostic_result.
Local Abbreviation diagnostic_clock := NativeUnrTablePathRepeat.diagnostic_clock.
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.table_entry NativeCxxInteger.convert.

Definition scale_loop := Eval vm_compute in
  match kernel_function 454 with
  | Some f => match fn_body f with
    | Some (SBlock (SSeq _ (SSeq (SForRange _ _ _ a) _))) => a
    | _ => SSkip end
  | None => SSkip end.

Definition scale_env p q :=
  [("factor",LObj (RInt (KI 128)) (at_cell p));("expression",LRef (RClass C_Expression) q)].
Definition scale_body a p q donor :=
  NativeUnrSource.declare_names kernel_layout division_scope (TyRef (TyConst TyAuto))
    ["variable";"coefficient"] (RLoc donor) (result_env a (scale_env p q))
    (fun scope => run_statement subtract_kind None scope scale_loop (fun _ => done CNext)).

Definition product_clock c := S (S (S (S (S c)))).
Definition product_memory M (c : nat) z := (c,Cell 0 (V_wide z)) :: M.
Definition drop_product (ret : control -> command) (_ : rv) := Leave (ret CNext).
Definition put_product a donor c ret :=
  Invoke 137 (inserting (result_terms a) (variable_field donor) [RLoc (at_cell c)]) (drop_product ret).
Definition report_product (ret : control -> command) (_ : rv) := ret (CReturn (diagnostic_value overflow_text)).

(* The loop temporary survives until the member has returned.
   Its scope ends before forwarding an overflow or unwinding. *)
Lemma product_evaluation : forall E M c a p q donor ix x y ret K,
  let f := product_clock c in let z := (x*y)%Z in
  NativeCxxLogic.below c M ->
  fetch M donor = Some (VPair (V_index ix) (V_wide x)) ->
  fetch M (at_cell p) = Some (V_wide y) -> fits_wide x -> fits_wide y ->
  exists next,
    recording E [ChangeCell false (at_cell c) (V_wide (NativeCxxInteger.convert (KI 128) z))]
      (Running (scale_body a p q donor ret) K (State M c)) next /\
    if fits z then
      recording E [] next
        (if Z.eqb z 0 then Running (ret CNext) K (State M f)
         else Running (put_product a donor c ret) (Automatic c :: K) (State (product_memory M c z) f))
    else passage E (diagnostic_cost f overflow_text) next
      (ends (report_product ret) K (State M (diagnostic_clock E f overflow_text))
        (diagnostic_result E f overflow_text)).
Proof.
  intros * Low Row Factor X Y.
  pose proof (NativeCxxLogic.fetch_member _ _ F_second _ (V_wide x) Row eq_refl) as Coeff.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Coeff Low) as Early.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Factor Low) as Prior.
  eexists. split.
  { expose_source. eapply (seen_pass_load ask_event write_event); [exact Row|reflexivity|reflexivity|].
  expose_source. rewrite (NativeCxxInteger.convert_in_kind (KI 128) 0 eq_refl).
  apply (seen_pass_begin ask_event write_event). expose_source.
  eapply (product_order_observed ask_event write_event (coefficient_field donor) (at_cell p) (at_cell c) x y).
  { intro; reflexivity. } { intro; reflexivity. } { intro; reflexivity. }
  { cbn [born memory next]. rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Early). exact Coeff. }
  { cbn [born memory next]. rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Prior). exact Factor. }
  { exact X. } { exact Y. }
  set (B := (c,Cell 0 (V_wide 0)) :: M).
  assert (Small : NativeCxxLogic.below (S (S c)) B).
  { apply NativeCxxLogic.below_cons;[eapply NativeCxxLogic.below_later;[exact Low|lia]|lia]. }
  pose proof (@multiply_given_observed ClientOnly event ask_event write_event E B (S (S c)) (at_cell c)
    (V_wide 0) 0 x y ((c,Cell 0 (V_wide (NativeCxxInteger.convert (KI 128) z))) :: M)
    (RVal (V_wide x)) (RVal (V_wide y)) Small
    (NativeCxxLogic.fetch_here _ _ _ [] _) eq_refl (NativeCxxLogic.fetch_here _ _ _ [] _)
    eq_refl eq_refl X Y ltac:(apply NativeCxxLogic.assign_here;reflexivity)) as Mul.
  expose_source.
  lazymatch goal with |- recording _ _ (Running (Invoke ?id _ _) _ _) _ => change id with 425%positive end.
  exact (Mul _ _). }
  fold z. destruct (fits z) eqn:Safe.
  - rewrite (NativeCxxInteger.convert_in_kind _ _ Safe).
    expose_source. eapply (seen_pass_load ask_event write_event); [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
    expose_source. change (Z.max 128 32) with 128%Z.
    rewrite (NativeCxxInteger.convert_in_kind (KI 128) 0 eq_refl),
      (NativeCxxInteger.convert_in_kind _ _ Safe).
    destruct (Z.eqb z 0) eqn:Zero.
    + expose_source. apply (seen_pass_leave ask_event write_event). apply (seen_resting ask_event write_event).
    + expose_source. rewrite (proj1 (proj2 range_marks)). expose_source.
      lazymatch goal with |- context [NativeUnrSource.forms [?l;?r]] =>
        rewrite (insert_entry "emplace" 137 l r (or_introl (conj eq_refl eq_refl)))
      end. apply (seen_resting ask_event write_event).
  - expose_source. apply pass_acquire. cbn [next].
    unfold diagnostic_clock,diagnostic_result,f,product_clock.
    change "an arithmetic coefficient overflows the core's integers" with overflow_text.
    destruct (serve E (S (S (S (S (S c))))) 0 [Text (String.length overflow_text)]).
    + apply pass_drop. apply resting.
    + expose_source. eapply (passage_join _ [] _ _ _ _
        (NativeUnrTablePathRepeat.report_reply E overflow_text _ _ _ _)).
      expose_source. apply pass_leave. apply resting.
Qed.

Lemma product_step : forall E M c a p q donor ix x y ret K,
  let f := product_clock c in let z := (x*y)%Z in
  NativeCxxLogic.below c M ->
  fetch M donor = Some (VPair (V_index ix) (V_wide x)) ->
  fetch M (at_cell p) = Some (V_wide y) -> fits_wide x -> fits_wide y ->
  passage E (if fits z then [] else diagnostic_cost f overflow_text)
    (Running (scale_body a p q donor ret) K (State M c))
    (if fits z then
       if Z.eqb z 0 then Running (ret CNext) K (State M f)
       else Running (put_product a donor c ret) (Automatic c :: K) (State (product_memory M c z) f)
     else ends (report_product ret) K (State M (diagnostic_clock E f overflow_text))
            (diagnostic_result E f overflow_text)).
Proof.
  intros * Low Row Factor X Y.
  destruct (product_evaluation E M c a p q donor ix x y ret K Low Row Factor X Y) as (next & First & Last).
  pose proof (recording_cost _ _ _ _ First) as Prefix.
  fold f z in Last. destruct (fits z).
  - exact (passage_join _ [] _ _ [] _ Prefix (recording_cost _ _ _ _ Last)).
  - exact (passage_join _ [] _ _ _ _ Prefix Last).
Qed.

(* Recover the coefficient rows from the physical outcome of emplace.
   A hit and a refused allocation both retain all previous rows. *)
Lemma inserted_terms : forall E h cq gq t keys ix z found made ns full r t' keys' rs,
  natural_table T_terms h cq gq t keys -> rows t = enc_terms rs -> rows_fit rs ->
  fits_index ix -> fits_wide z ->
  put_natural E T_terms ix (V_wide z) found made h cq gq t keys ns full r ->
  natural_table T_terms full cq gq t' keys' ->
  exists ys, rows t' = enc_terms ys /\ rows_fit ys.
Proof.
  intros * Table Rows Fit V Zok (_ & _ & _ & _ & j & Put) Next.
  pose proof (read_table_exact _ _ _ _ (proj1 (proj2 (proj2 Next)))) as After.
  assert (Kept : blocks full = blocks h -> t' = t).
  { intros Same. rewrite Same, (read_table_exact _ _ _ _ (proj1 (proj2 (proj2 Table)))) in After.
    now injection After. }
  destruct Put as [(a & _ & _ & _ & _ & Same & _)|(_ & _ & _ & New)].
  - rewrite (Kept Same). exists rs. now split.
  - destruct (serve E _ _ _) as [err|].
    + rewrite (Kept (proj2 New)). exists rs. now split.
    + destruct New as (_ & _ & _ & _ & tree & Stored & Added & _).
      rewrite (read_table_exact _ _ _ _ (proj1 (proj2 (proj2 Stored)))) in After.
      injection After as Eq. rewrite <- Eq,Added,Rows,NativeKernelLinear.insert_terms.
      eexists. split; [reflexivity|]. apply NativeKernelLinear.every_insert;
        [exact Fit|exact (conj V Zok)].
Qed.

Lemma product_saved : forall c z a M g rs k own h saved N g' t' ys f,
  root (result_terms a) <> c ->
  row_saved T_terms own h saved (product_memory (working a M g rs k) c z) N (result_terms a) g g' t' ->
  map_at T_terms (rows t') g' (State N f) (result_terms a) -> rows t' = enc_terms ys ->
  N = product_memory (working a M g' ys k) c z.
Proof.
  intros * Other Store Map Rows.
  assert (Earlier : exists U, N = product_memory U c z /\
                 term_saved own h saved (working a M g rs k) U (result_terms a) g g' t').
  { unfold term_saved,row_saved in *. destruct (Nat.eqb g' g).
    - destruct Store as [-> ->]. eexists; split; [reflexivity|now split].
    - destruct Store as [Write Put].
      destruct (NativeKernelLinearRanges.assign_below _ _ _ _ _ _ _ Other Put) as (U & SetU & ->).
      exists U. split; [reflexivity|now split]. }
  destruct Earlier as (U & -> & Saved).
  assert (Read : map_at T_terms (rows t') g' (State U f) (result_terms a)).
  { destruct Map as (v & There & Rest). cbn [memory] in There. unfold product_memory in There.
    rewrite NativeCxxHeapLogic.lookup_cons_ne in There by exact Other.
    exists v. exact (conj There Rest). }
  now rewrite (saved_working _ _ _ _ _ _ _ _ _ _ _ _ _ Saved Read Rows).
Qed.
