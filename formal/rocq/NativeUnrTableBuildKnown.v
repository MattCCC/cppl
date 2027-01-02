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
From CppL Require LinearCanonical NativeKernelRefutes.
From CppL Require Import NativeUnrTablePathGuard NativeUnrTableBuildEither
  NativeUnrTableBuildNegated NativeUnrTableScaleInvocation NativeUnrTablePathEqualityCall
  NativeUnrTablePathConvertText NativeUnrTablePathConverted NativeUnrTablePathConvertScope
  NativeUnrTableBuildLiteral.
From CppL Require Import NativeUnrTableBuildSameSign NativeUnrTableSubtractLoop
  NativeUnrTableSubtractInvocation NativeUnrTableSubtractCopy NativeUnrTableSubtractRelease.
Local Opaque NativeCxxInteger.convert.

From CppL Require Import NativeUnrTableBuildBoundsCalls.
From CppL Require Import NativeUnrTableBuildUnknown NativeUnrTableStaticTypes
  NativeUnrTableBuildWrapDiv NativeUnrTableBuildWrapMagnitude.
From CppL Require NativeKernelTypes.
Import MagnitudeSteps.

Definition known_args a p q z s :=
  [RLoc (at_cell a);RLoc p;RLoc q;RVal (V_wide z);RVal (VBool s)].
Definition check_args z := [RVal (type_value 0 true);RVal (V_wide z)].
Definition bound_memory M n z s :=
  (S n,Cell 0 (VBool s))::(n,Cell 0 (V_wide z))::M.
Definition bound_stack n ret K := Automatic (S n) :: Automatic n :: Caller ret :: K.

Definition outside_msg := "a division constant leaves the core's integers".
Definition bound_env a p q n :=
  ("is_signed",LObj (RInt KBool) (at_cell (S n))) ::
  ("divisor",LObj (RInt (KI 128)) (at_cell n)) :: sign_env a p q.
Definition bound_control c :=
  then_ (done c) (done CNext)
    (fun u => NativeUnrSource.returned division_kind u (fun x => Leave (Leave (Return x)))).
Definition bound_tail := Eval vm_compute in
  match kernel_function 452 with
  | Some f => match fn_body f with Some (SBlock (SSeq _ rest)) => rest | _ => SSkip end
  | None => SSkip end.
Definition largest_start a p q n :=
  run_statement division_kind None (bound_env a p q n) bound_tail (fun _ => done CNext) bound_control.
Definition limit_answer a p q n k :=
  k (RVal (VBool true)) = largest_start a p q n /\
  exists fail, k (RVal (VBool false)) = NativeUnrTablePathRepeat.diagnostic outside_msg fail /\
    fail (NativeUnrTablePathRepeat.malformed_reply outside_msg) =
      Leave (Leave (Return (rejected (NativeKernelSubtractDiagnostic.malformed outside_msg)))).

Local Ltac observed_magnitude :=
  expose_source; eapply (seen_pass_load ask_event write_event); [bit_get|reflexivity|reflexivity|].
Local Ltac observed_return :=
  repeat (expose_source;apply (seen_pass_leave ask_event write_event));
  expose_source; step_control; apply (seen_resting ask_event write_event).

Local Abbreviation scalar_call E j args s u r :=
  (forall k K, direct_recording E [] (Running (Invoke j args k) K s) (ends k K u r)).

Local Lemma pass_remember_observed : forall E k K s rs z,
  direct_recording E rs (Running (k (memory s)) K s) z ->
  direct_recording E rs (Running (Remember k) K s) z.
Proof.
  intros * Tail. refine (seen_crossing ask_event write_event _ _ (Action Access) _ _ _ _ _ Tail);
    [split; [reflexivity|intros; exact (conj I eq_refl)]|intros; reflexivity].
Qed.

Local Lemma pass_unchanged_observed : forall E M k K s rs z,
  memory s = M -> direct_recording E rs (Running k K s) z ->
  direct_recording E rs (Running (Unchanged M k) K s) z.
Proof.
  intros * <- Tail. refine (seen_crossing ask_event write_event _ _ (Action Access) _ _ _ _ _ Tail).
  - split; [reflexivity|intros; exact (conj I eq_refl)].
  - intros. cbn [step NativeUnrMachine.perform].
    rewrite (proj2 (NativeCxxOperands.heap_same_iff _ _) eq_refl). reflexivity.
Qed.

Local Lemma unbounded_observed : forall E s ty w sign, fetch (memory s) ty = Some (type_value w sign) ->
  Syntax.int_ty_ok w sign = true ->
  scalar_call E 501 [RLoc ty] s s (Normal (RVal (VBool (Nat.eqb w 0)))).
Proof.
  intros * Read OK k K. nested_call. expose_source.
  eapply (seen_pass_peek ask_event write_event); [exact Read|reflexivity|]. expose_source.
  eapply (seen_pass_load ask_event write_event); [exact Read|reflexivity|reflexivity|]. expose_source.
  destruct w as [|w],sign; try discriminate OK; expose_source; step_control; apply (seen_resting ask_event write_event).
Qed.

Lemma known_entry_trace : forall E M n a p q z s rs x vs y ret K,
  fetch M p = Some (enc_expression rs x) -> fetch M q = Some (enc_expression vs y) ->
  fits_wide z -> exists k, limit_answer a p q n k /\
    direct_recording E [] (Running (Invoke 452 (known_args a p q z s) ret) K (State M n))
      (Running (Invoke 506 (check_args z) k) (bound_stack n ret K) (State (bound_memory M n z s) (S (S (S n))))).
Proof.
  intros * P Q Wide. eexists. split.
  2: { nested_call. expose_source.
       eapply (seen_pass_peek ask_event write_event); [exact P|reflexivity|expose_source].
       eapply (seen_pass_peek ask_event write_event); [exact Q|reflexivity|expose_source].
       rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind z) Wide)).
       apply (seen_pass_begin ask_event write_event). expose_source.
       rewrite (NativeCxxInteger.convert_in_kind KBool (Z.b2z s) ltac:(destruct s;reflexivity)).
       apply (seen_pass_begin ask_event write_event). expose_source. apply (seen_pass_order ask_event write_event);intro digit. cbv beta. binary_arguments.
       observed_magnitude. expose_source.
       rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind z) Wide)).
       apply (seen_resting ask_event write_event). }
  split; [reflexivity|]. eexists. now split.
Qed.

Lemma known_entry : forall E M n a p q z s rs x vs y ret K,
  fetch M p = Some (enc_expression rs x) -> fetch M q = Some (enc_expression vs y) ->
  fits_wide z -> exists k, limit_answer a p q n k /\
    passage E [] (Running (Invoke 452 (known_args a p q z s) ret) K (State M n))
      (Running (Invoke 506 (check_args z) k) (bound_stack n ret K) (State (bound_memory M n z s) (S (S (S n))))).
Proof.
  intros * P Q Wide. destruct (known_entry_trace E M n a p q z s rs x vs y ret K P Q Wide)
    as (k & Answer & Entry).
  exists k. split;[exact Answer|]. exact (recording_cost _ _ _ _ (recorded_client _ _ _ _ Entry)).
Qed.

(* The unbounded integer test may skip its second comparison.
   Read the result from the source specification at the actual exit clock. *)
Lemma representable_trace : forall E M n z,
  NativeCxxLogic.below n M -> fits_wide z -> exists f, n <= f /\
  scalar_call E 506 (check_args z) (State M n)
    (State M f) (Normal (RVal (VBool (NativeKernelTypes.representable 0 0 z)))).
Proof.
  intros * Below Wide.
  assert (Shape : exists f out, n <= f /\ scalar_call E 506 (check_args z) (State M n)
      (State M f) (Normal out)).
  { destruct (-170141183460469231731687303715884105727 <=? z)%Z eqn:Lower.
    all: do 2 eexists;split.
    2,4: intros k K; nested_call; expose_source; apply (seen_pass_begin ask_event write_event); expose_source;
      rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind z) Wide));
      apply (seen_pass_begin ask_event write_event); expose_source;
      refine (seen_passage_join ask_event write_event E [] _ _ [] _ (unbounded_observed E _ (at_cell n) 0 true _ eq_refl _ _) _);[bit_get|];
      cbn [ends]; expose_source; apply (seen_pass_order ask_event write_event);intro digit; cbv beta; binary_arguments;
      expose_source; apply pass_remember_observed; expose_source;
      apply pass_unchanged_observed;[reflexivity|observed_magnitude; expose_source];
      change (Z.max 128 128) with 128%Z;
      rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind z) Wide)),
        (NativeCxxInteger.convert_in_kind (KI 128) (- (170141183460469231731687303715884105727)) eq_refl);
      change (- (170141183460469231731687303715884105727))%Z with (-170141183460469231731687303715884105727)%Z;
      rewrite Lower.
    2: observed_magnitude; expose_source.
    2,3: observed_return.
    all: cbn [tick born next];lia. }
  destruct Shape as (f & v & Later & Path). exists f. split; [exact Later|].
  pose proof (NativeKernelTypes.is_representable_spec (NativeUnrRun.choosing_as E)
       (RVal (type_value 0 true)) (RVal (V_wide z)) 0 0 z M n Below eq_refl eq_refl ltac:(unfold fits_width;cbn;lia) Wide) as Spec.
  pose proof (pure_path E 506 _ _ _ _ _ _ _ Spec
    (fun k K => recording_cost _ _ _ _ (recorded_client _ _ _ _ (Path k K)))) as Eq.
  change (v = RVal (VBool (NativeKernelTypes.representable 0 0 z))) in Eq. now subst v.
Qed.

Lemma representable_path : forall E M n z,
  NativeCxxLogic.below n M -> fits_wide z -> exists f, n <= f /\
  table_path E 506 (check_args z) (State M n) []
    (State M f) (Normal (RVal (VBool (NativeKernelTypes.representable 0 0 z)))).
Proof.
  intros * Low Wide. destruct (representable_trace E M n z Low Wide) as (f & Later & Run).
  exists f. split;[exact Later|]. intros k K. exact (recording_cost _ _ _ _ (recorded_client _ _ _ _ (Run k K))).
Qed.

Local Abbreviation actual_msg E n := (constraint_failure E n outside_msg).
Local Abbreviation bound_clock := NativeUnrTablePathRepeat.diagnostic_clock.

Lemma known_query_trace : forall E M n a p q z s rs x vs y ret K,
  let c := Running (Invoke 452 (known_args a p q z s) ret) K (State M n) in
  NativeCxxLogic.below n M ->
  fetch M p = Some (enc_expression rs x) -> fetch M q = Some (enc_expression vs y) ->
  fits_wide z -> exists f, S (S n) < f /\
   if NativeKernelTypes.representable 0 0 z then
    direct_recording E [] c (Running (largest_start a p q n) (bound_stack n ret K) (State (bound_memory M n z s) f))
   else passage E (diagnostic_cost f outside_msg) c
     (ends ret K (State M (bound_clock E f outside_msg)) (actual_msg E f)).
Proof.
  intros * Below P Q Fit.
  destruct (known_entry_trace E M n a p q z s rs x vs y ret K P Q Fit)
    as (k & (Ok & fail & Bad & Fail) & Start).
  assert (Low : NativeCxxLogic.below (S (S (S n))) (bound_memory M n z s)).
  { unfold bound_memory. do 2 (apply NativeCxxLogic.below_cons; [|lia]).
    eapply NativeCxxLogic.below_later; [exact Below|lia]. }
  destruct (representable_trace E _ _ z Low Fit) as (f & Next & Run).
  exists f. split; [lia|].
  pose proof (seen_passage_join ask_event write_event E [] _ _ [] _ Start (Run k (bound_stack n ret K))) as Check.
  cbn [ends] in Check. destruct (NativeKernelTypes.representable 0 0 z).
  - rewrite Ok in Check. exact Check.
  - rewrite Bad in Check.
    eapply (passage_join E [] _ _ (diagnostic_cost f outside_msg) _
      (recording_cost _ _ _ _ (recorded_client _ _ _ _ Check))).
    refine (passage_join E (diagnostic_cost f outside_msg) _ _ [] _
      (NativeUnrTablePathRepeat.report_passage E outside_msg _ f _ fail) _).
    unfold NativeUnrTablePathRepeat.diagnostic_result, NativeUnrTablePathRepeat.diagnostic_clock, constraint_failure.
    destruct (serve E f 0 [Text (String.length outside_msg)]).
    + bounds_unwind.
    + cbn [ends]. rewrite Fail. bounds_return.
Qed.

Lemma known_query : forall E M n a p q z s rs x vs y ret K,
  let c := Running (Invoke 452 (known_args a p q z s) ret) K (State M n) in
  NativeCxxLogic.below n M ->
  fetch M p = Some (enc_expression rs x) -> fetch M q = Some (enc_expression vs y) ->
  fits_wide z -> exists f, S (S n) < f /\
   if NativeKernelTypes.representable 0 0 z then
    passage E [] c (Running (largest_start a p q n) (bound_stack n ret K) (State (bound_memory M n z s) f))
   else passage E (diagnostic_cost f outside_msg) c
     (ends ret K (State M (bound_clock E f outside_msg)) (actual_msg E f)).
Proof.
  intros * Below P Q Fit. destruct (known_query_trace E M n a p q z s rs x vs y ret K Below P Q Fit)
    as (f & Later & Trace).
  exists f. split;[exact Later|]. destruct (NativeKernelTypes.representable 0 0 z);[|exact Trace].
  exact (recording_cost _ _ _ _ (recorded_client _ _ _ _ Trace)).
Qed.

Definition max_rest z := (Z.abs z - 1)%Z.
Definition largest_slot M n z s f :=
  (f,Cell 0 (V_wide (max_rest z)))::bound_memory M n z s.
Definition adjust a q z := argument_code a q (RVal (V_wide (-max_rest z))).

Local Ltac negative_wide z Wide :=
  unfold NativeCxxInteger.negate;
  change (NativeCxxInteger.promote (KI 128)) with (Some (KI 128));
  cbv beta iota;
  rewrite (NativeCxxInteger.represent_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind (-z)) Wide)).

Definition below_return a p q n f r :=
  let env := ("largest",LObj (RInt (KI 128)) (at_cell f))::bound_env a p q n in
  match bound_tail with
  | SSeq _ (SSeq (SIf _ (SDecl _ x init) cond yes no) rest) =>
    let t := declared_type kernel_names kernel_global kernel_tables division_scope (NativeUnrSource.declared env)
      RAny init in
    NativeUnrLibrary.into kernel_layout RAny r (fun v =>
      then_ (NativeUnrSource.with_object kernel_tables kernel_marks None RAny v
          (fun b => NativeUnrSource.test kernel_names kernel_global kernel_layout kernel_tables
             kernel_marks division_scope ((x,LObj t b)::env) cond (fun links test =>
              if test then run_statement division_kind None links yes (fun _ => done CNext)
                      else run_statement division_kind None links no (fun _ => done CNext))))
        (run_statement division_kind None env rest (fun _ => done CNext))
        (fun c => Leave (bound_control c)))
  | _ => Return (RVal VUnit)
  end.

Lemma adjust_entry_trace : forall E M n a p q z s f ret K g H cs,
  lookup a M = Some (Cell g (around H cs)) ->
  a < n -> S (S n) < f -> fits_wide z -> NativeKernelTypes.representable 0 0 z = true ->
  fits_wide (-max_rest z) /\
  direct_recording E [] (Running (largest_start a p q n) (bound_stack n ret K) (State (bound_memory M n z s) f))
    (Running (Invoke 459 (adjust a q z) (below_return a p q n f)) (Automatic f :: bound_stack n ret K)
      (State (largest_slot M n z s f) (S (S f)))).
Proof.
  intros * Get Earlier Later Wide Ok.
  change (((-170141183460469231731687303715884105727 <=? z) &&
    (z <=? 170141183460469231731687303715884105727))%Z = true) in Ok.
  apply andb_true_iff in Ok as [Lo Hi]. apply Z.leb_le in Lo,Hi.
  assert (Safe : fits_wide (max_rest z)) by (unfold fits_wide,max_rest;lia).
  assert (Minus : fits_wide (-max_rest z)) by (unfold fits_wide,max_rest;lia).
  split;[exact Minus|].
    destruct (Z.ltb z 0) eqn:Test.
    all: unfold bound_memory; observed_magnitude; expose_source.
    all: change (Z.max 128 32) with 128%Z;
      rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind z) Wide)),
        (NativeCxxInteger.convert_in_kind (KI 128) 0 eq_refl),Test.
    all: observed_magnitude; expose_source.
    1: assert (Neg : fits_wide (-z)) by (unfold fits_wide;lia);
       negative_wide z Neg; expose_source;
       replace (-z)%Z with (Z.abs z) by (apply Z.ltb_lt in Test;lia).
    2: replace (NativeCxxInteger.arith BSub (KI 128) z (KI 32) 1) with
        (NativeCxxInteger.arith BSub (KI 128) (Z.abs z) (KI 32) 1) by (f_equal;apply Z.ltb_ge in Test;lia).
    all: assert (Dec : NativeCxxInteger.arith BSub (KI 128) (Z.abs z) (KI 32) 1 =
      Some (KI 128,max_rest z)) by
      (eapply NativeCxxLogic.arith_exact;
         [reflexivity|apply NativeKernelLinear.wide_in_kind;unfold fits_wide;lia|reflexivity|reflexivity
         |apply NativeKernelLinear.wide_in_kind;exact Safe|discriminate]).
    all: rewrite Dec; expose_source;
         rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind _) Safe));
         apply (seen_pass_begin ask_event write_event);expose_source.
    all: apply (seen_pass_order ask_event write_event);intro digit;cbv beta;binary_arguments;observed_magnitude;expose_source.
    all: negative_wide (max_rest z) Minus; expose_source;
         rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind _) Minus));
         expose_source; eapply (seen_pass_peek ask_event write_event) with (v:=around H cs);[|reflexivity|apply (seen_resting ask_event write_event)].
    all: cbn [tick born memory next];do 3 rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell];lia);
         exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Get).
Qed.

Lemma adjust_entry : forall E M n a p q z s f ret K g H cs,
  lookup a M = Some (Cell g (around H cs)) ->
  a < n -> S (S n) < f -> fits_wide z -> NativeKernelTypes.representable 0 0 z = true ->
  fits_wide (-max_rest z) /\
  passage E [] (Running (largest_start a p q n) (bound_stack n ret K) (State (bound_memory M n z s) f))
    (Running (Invoke 459 (adjust a q z) (below_return a p q n f)) (Automatic f :: bound_stack n ret K)
      (State (largest_slot M n z s f) (S (S f)))).
Proof.
  intros * Get Earlier Later Wide Ok.
  destruct (adjust_entry_trace E M n a p q z s f ret K g H cs Get Earlier Later Wide Ok)
    as [Safe InvokeAt]. split;[exact Safe|]. exact (recording_cost _ _ _ _ (recorded_client _ _ _ _ InvokeAt)).
Qed.

Definition opposite_entry a p q n f r :=
  let env := ("largest",LObj (RInt (KI 128)) (at_cell f))::bound_env a p q n in
  match bound_tail with
  | SSeq _ (SSeq _ (SSeq _ (SSeq (SDecl ty x init) rest))) =>
    let t := declared_type kernel_names kernel_global kernel_tables division_scope (NativeUnrSource.declared env)
      RAny init in
    NativeUnrLibrary.into kernel_layout RAny r (fun v =>
      NativeUnrSource.with_object kernel_tables kernel_marks None RAny v
        (fun b => run_statement division_kind None ((x,LObj t b)::env) rest (fun _ => done CNext))
        (fun c => Leave (bound_control c)))
  | _ => Return (RVal VUnit)
  end.

Lemma below_rejected : forall E M n a p q z s f ret K b,
  let err := rejected (NativeKernelSubtractDiagnostic.malformed constant_message) in
  passage E [] (Running (below_return a p q n f err) (Automatic f :: bound_stack n ret K)
      (State (largest_slot M n z s f) b))
    (Running (ret err) K (State M (S b))).
Proof.
  intros. bounds_declare.
  assert (Mark : NativeUnrMarks.given_here kernel_marks division_scope "below" = false)
    by (vm_compute;reflexivity).
  rewrite Mark. expose_source. eapply pass_load;
    [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|bounds_return].
Qed.

Lemma below_accepted_trace : forall E M n a p q z s f ret K b,
  let L := largest_slot M n z s f in let frames := Automatic f :: bound_stack n ret K in
  S (S n) < f -> f < b ->
  direct_recording E [] (Running (below_return a p q n f (accepted VUnit)) frames (State L b))
    (if s then Running (Invoke 461 [RLoc q] (opposite_entry a p q n f)) frames (State L (S b))
     else Running (ret (accepted VUnit)) K (State M (S b))).
Proof.
  intros * Late Top. unfold L,largest_slot. destruct s.
  all: expose_source;apply (seen_pass_begin ask_event write_event);expose_source;
       eapply (seen_pass_load ask_event write_event);[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source];apply (seen_pass_leave ask_event write_event);expose_source.
  - eapply (seen_pass_load ask_event write_event) with (v:=VBool true).
    { cbn [born memory next]. rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell];lia).
      exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
    { reflexivity. } { reflexivity. } expose_source. apply (seen_resting ask_event write_event).
  - eapply (seen_pass_load ask_event write_event) with (v:=VBool false).
    { cbn [born memory next]. rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell];lia).
      exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
    { reflexivity. } { reflexivity. } observed_return.
Qed.

Lemma below_accepted : forall E M n a p q z s f ret K b,
  let L := largest_slot M n z s f in let frames := Automatic f :: bound_stack n ret K in
  S (S n) < f -> f < b ->
  passage E [] (Running (below_return a p q n f (accepted VUnit)) frames (State L b))
    (if s then Running (Invoke 461 [RLoc q] (opposite_entry a p q n f)) frames (State L (S b))
     else Running (ret (accepted VUnit)) K (State M (S b))).
Proof.
  intros * Late Top. exact (recording_cost _ _ _ _ (recorded_client _ _ _ _ (below_accepted_trace E M n a p q z s f ret K b Late Top))).
Qed.

Definition above_return a p q n f d r :=
  let env := ("opposite",LObj expression_type (at_cell d)) ::
             ("largest",LObj (RInt (KI 128)) (at_cell f))::bound_env a p q n in
  match bound_tail with
  | SSeq _ (SSeq _ (SSeq _ (SSeq _ (SSeq _ (SSeq (SIf _ (SDecl _ x init) cond yes no) rest))))) =>
    let t := declared_type kernel_names kernel_global kernel_tables division_scope (NativeUnrSource.declared env)
      RAny init in
    NativeUnrLibrary.into kernel_layout RAny r (fun v =>
      then_ (NativeUnrSource.with_object kernel_tables kernel_marks None RAny v
          (fun b => NativeUnrSource.test kernel_names kernel_global kernel_layout kernel_tables
             kernel_marks division_scope ((x,LObj t b)::env) cond (fun links test =>
              if test then run_statement division_kind None links yes (fun _ => done CNext)
                      else run_statement division_kind None links no (fun _ => done CNext))))
        (run_statement division_kind None env rest (fun _ => done CNext))
        (fun c => Leave (Leave (bound_control c))))
  | _ => Return (RVal VUnit)
  end.

Lemma opposite_entries : forall E M n a p q z f d rs x ret K g H cs,
  let N := largest_slot M n z true f in let L := held_sub d rs x N in
  let F := Automatic f :: bound_stack n ret K in
  a < n -> S (S n) < f -> f < d -> fits_wide (-max_rest z) -> lookup a M = Some (Cell g (around H cs)) ->
  direct_recording E [] (Running (opposite_entry a p q n f (successful rs x)) F (State N d))
    (Running (Invoke 459 (adjust a (difference_at d) z) (above_return a p q n f d))
      (Automatic d :: F) (State L (S (S d)))).
Proof.
  intros * Early Later Past Fit Get.
  assert (Stored : lookup a L = Some (Cell g (around H cs)))
    by (unfold L,held_sub,N,largest_slot,bound_memory; rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia;exact Get).
  expose_source. apply (seen_pass_begin ask_event write_event). expose_source.
  eapply (seen_pass_load ask_event write_event); [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  apply (seen_pass_order ask_event write_event). intro digit. cbv beta.
  refine (seen_passage_join ask_event write_event E [] _ _ [] _
    (NativeUnrTablePathConvertScope.arguments_observed ask_event write_event E _ _
       _ [RLoc (difference_at d);RVal (V_wide (-max_rest z))] digit _ _ _ _) _).
  - constructor.
    + intro k. expose_source.
      do 2 (eapply (seen_pass_load ask_event write_event); [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source]).
      eapply (seen_pass_part ask_event write_event); [exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)|reflexivity|apply (seen_resting ask_event write_event)].
    + constructor; [|constructor]. intro k. expose_source.
      eapply (seen_pass_load ask_event write_event) with (v:=V_wide (max_rest z)).
      { cbn [born memory next tick]. rewrite NativeCxxLogic.fetch_there by (change (f <> d);lia).
        exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
      { reflexivity. } { reflexivity. }
      expose_source. negative_wide (max_rest z) Fit. expose_source.
      rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind (-max_rest z)) Fit)).
      apply (seen_resting ask_event write_event).
  - expose_source. eapply (seen_pass_peek ask_event write_event); [exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Stored)|reflexivity|apply (seen_resting ask_event write_event)].
Qed.

Definition sign_return r :=
  NativeUnrSource.finish kernel_layout division_kind r (fun c => Leave (Leave (bound_control c))).

Lemma above_rejected : forall E M n a p q z f d rs x ret K b,
  let err := rejected (NativeKernelSubtractDiagnostic.malformed constant_message) in
  let L := held_sub d rs x (largest_slot M n z true f) in
  passage E [] (Running (above_return a p q n f d err) (Automatic d :: Automatic f :: bound_stack n ret K)
      (State L b))
    (Running (ret err) K (State M (S b))).
Proof.
  intros. bounds_declare.
  assert (Mark : NativeUnrMarks.given_here kernel_marks division_scope "above" = false)
    by (vm_compute;reflexivity).
  rewrite Mark. expose_source. eapply pass_load;
    [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|bounds_return].
Qed.

Lemma above_accepted_trace : forall E M n a p q z f d rs x ret K b g H cs,
  let L := held_sub d rs x (largest_slot M n z true f) in
  let F := Automatic d :: Automatic f :: bound_stack n ret K in
  lookup a L = Some (Cell g (around H cs)) ->
  direct_recording E [] (Running (above_return a p q n f d (accepted VUnit)) F (State L b))
    (Running (Invoke 451 (sign_args a p q) sign_return) F (State L (S b))).
Proof.
  intros * Get. expose_source. apply (seen_pass_begin ask_event write_event). expose_source.
  eapply (seen_pass_load ask_event write_event);
    [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  apply (seen_pass_leave ask_event write_event). expose_source.
  eapply (seen_pass_peek ask_event write_event);
    [exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Get)|reflexivity|apply (seen_resting ask_event write_event)].
Qed.

Lemma above_accepted : forall E M n a p q z f d rs x ret K b g H cs,
  let L := held_sub d rs x (largest_slot M n z true f) in
  let F := Automatic d :: Automatic f :: bound_stack n ret K in
  lookup a L = Some (Cell g (around H cs)) ->
  passage E [] (Running (above_return a p q n f d (accepted VUnit)) F (State L b))
    (Running (Invoke 451 (sign_args a p q) sign_return) F (State L (S b))).
Proof.
  intros * Get. refine (recording_cost _ [] _ _ _).
  apply recorded_client. exact (above_accepted_trace E M n a p q z f d rs x ret K b g H cs Get).
Qed.

Theorem known_invoked : forall i u sigma own h ret K M n a p q z s rs x vs y g H cs ds,
  let c := Invoke 452 (known_args a p q z s) ret in
  let origin := (sigma,Running c K (State M n)) in let first := at_host i sigma own h c K in
  lookup a M = Some (Cell g (around (with_disjunctions H ds) cs)) ->
  root p <> a -> root q <> a ->
  fetch M p = Some (enc_expression rs x) -> fetch M q = Some (enc_expression vs y) ->
  donor_rows rs x -> donor_rows vs y -> fits_wide z -> client_at i first origin ->
  bounds_exit i origin first u sigma own ret K a M H.
Proof.
  intros * Get Away Ne P Q Terms1 Terms2 Wide At.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
  pose proof (Below _ _ Get) as Earlier.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ P Below) as Old.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Q Below) as Older.
  assert (Kept : exists t ns xs, M = update a (Cell t (around (with_disjunctions H ns) xs)) M).
  { exists g,ds,cs. symmetry. now apply update_same. }
  destruct (known_query (actual i) M n a p q z s rs x vs y ret K Below P Q Wide) as (f & Later & Start).
  destruct (NativeKernelTypes.representable 0 0 z) eqn:Ok.
  2: { eapply (close_bounds i origin first u sigma own ret K a M H [] h
          (fun _ => c) K M n (Normal (RVal VUnit))).
       - exists []. split; [apply physical_client;constructor|reflexivity].
       - apply keep_course;[constructor|intros [Lost|Lost];discriminate].
       - exact At.
       - exists (diagnostic_cost f outside_msg),M,(bound_clock (actual i) f outside_msg),(actual_msg (actual i) f).
         split;[exact Start|]. split;[apply failure_unit|exact Kept]. }
  destruct (adjust_entry (actual i) M n a p q z s f ret K g (with_disjunctions H ds) cs
    Get Earlier Later Wide Ok) as [Minus Adjust].
  begin_bounds i u sigma own h c K M n 459%positive (adjust a q z).
  { exact (passage_join (actual i) [] _ _ [] _ Start Adjust). }
  set (L := largest_slot M n z s f).
  assert (Link : lookup a L = Some (Cell g (around (with_disjunctions H ds) cs))).
  { unfold L,largest_slot,bound_memory. do 3 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact Get. }
  assert (Ry : fetch L q = Some (enc_expression vs y)).
  { unfold L,largest_slot,bound_memory. do 3 rewrite NativeCxxLogic.fetch_there by lia. exact Q. }
  intros es saved node site W T A.
  destruct (constrain_called i origin first u es sigma own saved _ _ L (S (S f)) a q vs y
    (RVal (V_wide (-max_rest z))) (KI 128) (-max_rest z) g (with_disjunctions H ds) cs W T A
    Link Ry eq_refl Terms2 Minus) as (es1 & saved1 & N & b & reply & W1 & T1 & A1 & Done).
  destruct reply as [ans|err].
  2: { cbn [constraint_recorded] in Done. subst N. bounds_throw W1 T1 A1 M b err Kept. }
  destruct Done as [[-> [_ [_ Eq]]]|[-> ->]].
  2: { eapply close_bounds; [exact W1|exact T1|exact A1|].
       exists [],M,(S b),(Normal (rejected (NativeKernelSubtractDiagnostic.malformed constant_message))).
       split;[|split;[exists false,(NativeKernelSubtractDiagnostic.malformed constant_message);reflexivity|exact Kept]].
       exact (below_rejected (actual i) M n a p q z s f ret K b). }
  set (cs1 := cs ++ [constraint_value (kept_pairs vs) (y + -max_rest z)]) in Eq.
  unfold L,largest_slot,bound_memory in Eq.
  do 3 rewrite NativeUnrTableTree.update_cons_ne in Eq by lia. subst N.
  set (M1 := update a (Cell (S g) (around (with_disjunctions H ds) cs1)) M) in *.
  set (L1 := largest_slot M1 n z s f).
  assert (Get1 : lookup a M1 = Some (Cell (S g) (around (with_disjunctions H ds) cs1))).
  { exact (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Get). }
  assert (Q1 : fetch L1 q = Some (enc_expression vs y)).
  { unfold L1,largest_slot,bound_memory,M1. do 3 rewrite NativeCxxLogic.fetch_there by lia.
    unfold fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Ne. exact Q. }
  assert (Top : f < b).
  { apply (running_below _ _ _ _ _ _ _ _ A1 f (Cell 0 (V_wide (max_rest z)))).
    apply NativeCxxHeapLogic.lookup_cons_eq. }
  pose proof (below_accepted (actual i) M1 n a p q z s f ret K b Later Top) as BelowReply.
  destruct s.
  2: { eapply close_bounds; [exact W1|exact T1|exact A1|].
       exists [],M1,(S b),(Normal (accepted VUnit)).
       split;[exact BelowReply|split;[exists true,VUnit;reflexivity|bounds_store Kept]]. }
  bounds_next W1 T1 A1 461%positive [RLoc q].
  { exact BelowReply. }
  intros es2 saved2 node2 site2 W2 T2 A2.
  pose proof (running_below _ _ _ _ _ _ _ _ A2) as Low2.
  assert (Top2 : f < S b).
  { apply (Low2 f (Cell 0 (V_wide (max_rest z)))). apply NativeCxxHeapLogic.lookup_cons_eq. }
  on_rows i (negated_called i origin first u es2 sigma own saved2 _ _ L1 (S b) q
    vs y W2 T2 A2 Q1 Terms2) "opposite" M1 Kept r opp ox FitO Walk2 Run2 Seen2.
  bounds_next Walk2 Run2 Seen2 459%positive (adjust a (payload r) z).
  { exact (recording_cost _ _ _ _ (recorded_client _ _ _ _
      (opposite_entries (actual i) M1 n a p q z f r opp ox ret K (S g)
        (with_disjunctions H ds) cs1 Earlier Later ltac:(lia) Minus Get1))). }
  intros es3 saved3 node3 site3 W3 T3 A3.
  set (R := (r,Cell 0 (operand_box true (enc_expression opp ox)))::L1).
  assert (G3 : lookup a R = Some (Cell (S g) (around (with_disjunctions H ds) cs1))).
  { unfold R,L1,largest_slot,bound_memory. do 4 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact Get1. }
  assert (V3 : fetch R (payload r) = Some (enc_expression opp ox)).
  { exact (NativeCxxLogic.fetch_here_at _ _ _ [PSome] _). }
  destruct (constrain_called i origin first u es3 sigma own saved3 _ _ R (S (S r)) a (payload r) opp ox
    (RVal (V_wide (-max_rest z))) (KI 128) (-max_rest z) (S g) (with_disjunctions H ds) cs1 W3 T3 A3
    G3 V3 eq_refl FitO Minus) as (es4 & saved4 & N & b4 & reply & W4 & T4 & A4 & Done).
  destruct reply as [ans|err].
  2: { cbn [constraint_recorded] in Done. subst N. bounds_throw W4 T4 A4 M1 b4 err Kept. }
  destruct Done as [[-> [_ [_ Eq]]]|[-> ->]].
  2: { eapply close_bounds; [exact W4|exact T4|exact A4|].
       exists [],M1,(S b4),(Normal (rejected (NativeKernelSubtractDiagnostic.malformed constant_message))).
       split;[|split;[exists false,(NativeKernelSubtractDiagnostic.malformed constant_message);reflexivity|bounds_store Kept]].
       exact (above_rejected (actual i) M1 n a p q z f r opp ox ret K b4). }
  set (cs2 := cs1 ++ [constraint_value (kept_pairs opp) (ox + -max_rest z)]) in Eq.
  unfold R,L1,largest_slot,bound_memory,M1 in Eq.
  do 4 rewrite NativeUnrTableTree.update_cons_ne in Eq by lia.
  rewrite NativeCxxHeapLogic.update_update in Eq. subst N.
  set (M2 := update a (Cell (S (S g)) (around (with_disjunctions H ds) cs2)) M) in *.
  set (R2 := (r,Cell 0 (operand_box true (enc_expression opp ox)))::largest_slot M2 n z true f).
  assert (G5 : lookup a R2 = Some (Cell (S (S g)) (around (with_disjunctions H ds) cs2))).
  { unfold R2,largest_slot,bound_memory. do 4 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
    exact (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Get). }
  bounds_next W4 T4 A4 451%positive (sign_args a p q).
  { exact (above_accepted (actual i) M2 n a p q z f r opp ox ret K b4 (S (S g))
      (with_disjunctions H ds) cs2 G5). }
  intros es5 saved5 node5 site5 W5 T5 A5.
  assert (P5 : fetch R2 p = Some (enc_expression rs x)).
  { unfold R2,largest_slot,bound_memory,M2. do 4 rewrite NativeCxxLogic.fetch_there by lia.
    unfold fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Away. exact P. }
  assert (Q5 : fetch R2 q = Some (enc_expression vs y)).
  { unfold R2,largest_slot,bound_memory,M2. do 4 rewrite NativeCxxLogic.fetch_there by lia.
    unfold fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Ne. exact Q. }
  refine (last_sign i origin first u es5 sigma own saved5 _ _ R2 (S b4) a p q
    rs x vs y (S (S g)) H cs2 ds ret K M W5 T5 A5 G5 Ne P5 Q5 Terms1 Terms2 _).
  intros tag ns xs clock [out|err] Good cl.
  all: unfold R2,largest_slot,bound_memory,M2; do 4 rewrite NativeUnrTableTree.update_cons_ne by lia;
       rewrite NativeCxxHeapLogic.update_update.
  - destruct Good as (ok & value & ->). destruct ok;cbn [ends];bounds_return.
  - bounds_unwind.
Qed.
