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



(* Both the remainder itself and an opposite just produced by #461 can
   serve as the by-value input to #462. Keep the actual automatic slot. *)
Lemma subtract_called : forall i origin first u head sigma own h k K M n p q lhs rhs x y,
  let c := Invoke 462 [RLoc p;RLoc q] k in
  let node := at_host i sigma own h c K in let site := (sigma, Running c K (State M n)) in
  followed first head node -> through_call i origin (table_reply i u) head site ->
  client_at i node site ->
  ((exists d tag, p = at_cell d /\ lookup d M = Some (Cell tag (enc_expression lhs x))) \/
   (exists d, p = payload d /\ lookup d M = Some (Cell 0 (operand_box true (enc_expression lhs x))))) ->
  fetch M q = Some (enc_expression rhs y) -> donor_rows lhs x -> donor_rows rhs y ->
  exists history saved f result,
    let target := (sigma,ends k K (State M f) result) in
    let final := response_point (actual i) sigma own saved k K result 0 in
    n <= f /\ row_answer result /\
    followed first history final /\ through_call i origin (table_reply i u) history target /\
    client_at i final target.
Proof.
  intros * Prefix Before At Slot Read (X & A & left & L & Low) (Y & B & right & R & Small).
  assert (View : fetch M p = Some (enc_expression lhs x) /\
    exists D, blocks D = blocks A /\ next (client D) = n /\
      spot_fetch D (Auto p) = Some (expression_at left x)).
  { destruct Slot as [(d & tag & -> & Get)|(d & -> & Get)].
    - split; [exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Get)|].
      exists (expression_view M d n A left tag x). split; [reflexivity|]. split; [reflexivity|].
      exact (view_at _ _ _ _ _ _ _ _ Get).
    - split; [unfold fetch;change (root (payload d)) with d;rewrite Get;reflexivity|].
      set (v := operand_box true (expression_at left x)).
      exists (HStore (State [] n) (State (update d (Cell 0 v) M) n) (blocks A) (operation A) (asked A)).
      split; [reflexivity|]. split; [reflexivity|].
      change (fetch (update d (Cell 0 v) M) (payload d) = Some (expression_at left x)).
      unfold fetch. change (root (payload d)) with d.
      rewrite (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Get). reflexivity. }
  destruct View as (Get & D & Equal & Next & Physical). rewrite <- Equal in L,Low.
  destruct (subtract_invoked i u sigma own h K M n p q lhs rhs x y k D (Auto p) left right B
    Get Read Physical Next L Low R Small Y At)
    as (ready & es & events & saved & f & result & Copy & Path & Same & Through & Ready & Charge & Answer).
  exists (head ++ es),saved,f,result.
  split.
  { destruct result; refine (proj1 (proj2 (course_interval _ _ _ _ _ (proj1 Through) _)));
    intros [Bad|Bad];discriminate. }
  split.
  { unfold after_copy in Answer. destruct (copy_refusal (actual i) n lhs x).
    - rewrite Answer. exact I.
    - destruct Answer as (start & cq & full & t & keys & rs & _ & (_ & _ & _ & _ & Tiny) & Terms & Out & _).
      destruct result as [out|e]; [|exact I].
      destruct Out as [[Fit Eq]|[Eq|[_ Eq]]].
      + left. exists rs,(x-y)%Z. split; [exact Eq|]. split; [exact Fit|]. exists full,t. now split.
      + right. exists overflow_text. split; [discriminate|exact Eq].
      + right. exists constant_message. split; [discriminate|exact Eq]. }
  split; [exact (follow_part _ _ _ _ _ _ Prefix Path Same)|].
  split; [|exact Ready].
  apply keep_course; [eapply course_app; [exact (proj1 Before)|exact (proj1 Through)]|].
  destruct result;intros [Lost|Lost];discriminate.
Qed.

Lemma to_bound_call : forall i origin first u sigma own ret K a M H
    head h k F L f prior code args cont J N n,
  let node := response_point (actual i) sigma own h k F prior 0 in
  let site := (sigma, ends k F (State L f) prior) in
  let c := Invoke code args cont in
  let close := bounds_exit i origin first u sigma own ret K a M H in
  followed first head node -> through_call i origin (table_reply i u) head site -> client_at i node site ->
  passage (actual i) [] (snd site) (Running c J (State N n)) ->
  (forall es saved, let next := at_host i sigma own saved c J in
    let after := (sigma,Running c J (State N n)) in
    followed first es next -> through_call i origin (table_reply i u) es after ->
    client_at i next after -> close) -> close.
Proof.
  intros * Walk Run At Enter Finish.
  destruct (response_progress i origin head u sigma own h k F L f prior (fun _ => c) J (State N n)
     (Normal (RVal VUnit)) [] Run At Enter)
    as (es & events & front & Cost & Paid & Path & Through & Here).
  apply (Finish (head ++ es) front); [|exact Through|exact Here].
  exact (follow_part _ _ _ _ _ _ Walk (physical_client _ _ _ Path) (eq_trans Paid (eq_sym Cost))).
Qed.

Lemma last_sign : forall i origin first u head sigma own h k K M n a p q rs x vs y g H cs ds ret J N,
  let c := Invoke 451 (sign_args a p q) k in
  let node := at_host i sigma own h c K in let site := (sigma, Running c K (State M n)) in
  followed first head node -> through_call i origin (table_reply i u) head site ->
  client_at i node site -> lookup a M = Some (Cell g (around (with_disjunctions H ds) cs)) ->
  root q <> a -> fetch M p = Some (enc_expression rs x) -> fetch M q = Some (enc_expression vs y) ->
  donor_rows rs x -> donor_rows vs y ->
  (forall tag ns xs f result, unit_answer result ->
    let cl := Cell tag (around (with_disjunctions H ns) xs) in
    passage (actual i) [] (ends k K (State (update a cl M) f) result)
      (ends ret J (State (update a cl N) f) result)) ->
  bounds_exit i origin first u sigma own ret J a N H.
Proof.
  intros * Prefix Before At Link Away Read Get X Y Exit.
  destruct (same_sign_invoked i u sigma own h k K M n a p q rs x vs y g H cs ds Link Away Read Get X Y At)
    as (es & saved & L & clock & result & (events & Path & Same) & Through & Ready & Good &
       (tag & ns & xs & ->)).
  eapply close_bounds; [exact (follow_part _ _ _ _ _ _ Prefix Path Same)| |exact Ready|].
  - apply keep_course; [eapply course_app; [exact (proj1 Before)|exact (proj1 Through)]|].
    destruct result;intros [Lost|Lost];discriminate.
  - exists [],(update a (Cell tag (around (with_disjunctions H ns) xs)) N),clock,result.
    split; [apply Exit;exact Good|]. split; [exact Good|]. exists tag,ns,xs. reflexivity.
Qed.

Lemma constrain_called : forall i origin first u head sigma own h k K M n a q rows x arg kind y g H cs,
  let c := Invoke 459 (argument_code a q arg) k in
  let node := at_host i sigma own h c K in let site := (sigma, Running c K (State M n)) in
  followed first head node -> through_call i origin (table_reply i u) head site ->
  client_at i node site -> lookup a M = Some (Cell g (around H cs)) ->
  fetch M q = Some (enc_expression rows x) -> NativeCxxLogic.gives M arg (VInt kind y) ->
  donor_rows rows x -> fits_wide y ->
  exists history saved N clock result,
    let target := (sigma,ends k K (State N clock) result) in
    let final := response_point (actual i) sigma own saved k K result 0 in
    followed first history final /\ through_call i origin (table_reply i u) history target /\
    client_at i final target /\ constraint_recorded a M g H cs (kept_pairs rows) (x+y)%Z N result.
Proof.
  intros * Prefix Before At Link Read Arg (X & D & t & Held & Low) Fit.
  destruct (constrain_invoked_integer i u sigma own h K M n a q rows x arg kind y k D t g H cs
    Link Read Arg Held Low X Fit At)
    as (N & clock & result & es & events & saved & Path & Same & Through & Ready & Paid & Later & Effect).
  exists (head ++ es),saved,N,clock,result.
  split; [exact (follow_part _ _ _ _ _ _ Prefix Path Same)|].
  split; [|exact (conj Ready Effect)].
  apply keep_course; [eapply course_app; [exact (proj1 Before)|exact (proj1 Through)]|].
  destruct result;intros [Lost|Lost];discriminate.
Qed.

Definition unknown_args a p d q s :=
  [RLoc (at_cell a);RLoc p;RLoc (at_cell d);RLoc q;RVal (VBool s)].
Local Abbreviation signed_slot M n s := ((n,Cell 0 (VBool s)) :: M).


Ltac bounds_next Walk Run Seen id argv :=
  eapply to_bound_call with (code:=id) (args:=argv);
    [exact Walk|exact Run|exact Seen|cbn [snd ends]|].

Ltac begin_bounds i u sigma own h c K M n code args :=
  eapply (to_bound_call i _ _ u sigma own _ _ _ _ _ [] h (fun _ => c) K M n
    (Normal (RVal VUnit)) code args);
  [exists [];split;[apply physical_client;constructor|reflexivity]
  |apply keep_course;[constructor|intros [Lost|Lost];discriminate]
  |assumption|cbn [snd ends]|].

Definition unknown_tail := Eval vm_compute in
  match kernel_function 453 with
  | Some f => match fn_body f with Some (SBlock (SSeq _ rest)) => rest | _ => SSkip end
  | None => SSkip end.
Definition excess_after a p d q n r :=
  let env := ("is_signed",LObj (RInt KBool) (at_cell n)) ::
    ("divisor",LRef (RClass C_Expression) q) :: sign_env a p (at_cell d) in
  NativeUnrLibrary.into kernel_layout RAny r (fun v =>
    NativeUnrSource.with_object kernel_tables kernel_marks None RAny v
      (fun slot => run_statement division_kind None
        (("excess",LObj expression_type slot) :: env) unknown_tail (fun _ => done CNext))
      (fun ctl => then_ (done ctl) (done CNext)
        (fun u => NativeUnrSource.returned division_kind u (fun x => Leave (Return x))))).

Lemma unknown_start : forall E M n a p d q s rs x vs y ws z ret K,
  fetch M p = Some (enc_expression rs x) -> fetch M (at_cell d) = Some (enc_expression vs y) ->
  fetch M q = Some (enc_expression ws z) ->
  passage E [] (Running (Invoke 453 (unknown_args a p d q s) ret) K (State M n))
    (Running (Invoke 462 [RLoc (at_cell d);RLoc q] (excess_after a p d q n))
      (Automatic n :: Caller ret :: K) (State (signed_slot M n s) (S n))).
Proof.
  intros * P D Q. nested_call. expose_source.
  eapply pass_peek; [exact P|reflexivity|expose_source].
  eapply pass_peek; [exact D|reflexivity|expose_source].
  eapply pass_peek; [exact Q|reflexivity|expose_source].
  rewrite (NativeCxxInteger.convert_in_kind KBool (Z.b2z s) ltac:(destruct s;reflexivity)).
  apply pass_begin. expose_source. apply resting.
Qed.
