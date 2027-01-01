(* Source of the two ways to wrap a conversion. Both paths copy the
   operand before inserting the modulus, and end with the same call. *)
From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Sorted.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTableCompared NativeUnrTablePickedPolicy NativeUnrTablePickedWalk NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrTableBuilder NativeUnrTableBirth NativeUnrTableArguments NativeUnrTableDepth NativeUnrTableRegistration
  NativeUnrTableRegistrationInput NativeUnrTableRegistrationFlow NativeUnrTableRegistrationBound
  NativeUnrTableRegistrationClient NativeUnrTableRegistrationConstrain NativeUnrTableRegistrationTerms
  NativeUnrTableRegistrationHost NativeUnrTableRegistrationPhysical NativeUnrTableRegistrationNext
  NativeUnrTableClientPath
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableInsertCalls NativeUnrTableParked NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Linear Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferAgreement NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource NativeUnrTableDispatch
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeKernelSubtractDiagnostic.
From CppL Require Import NativeUnrTablePathStep NativeUnrTablePathRecurse NativeUnrTablePathFind
  NativeUnrTablePathMove NativeUnrTablePathEmplace NativeUnrTablePathWrite NativeUnrTablePathRepeat.
From CppL Require NativeKernelLinearConstraints NativeKernelLinearMembers NativeKernelLinearFactors
  NativeCxxOrderBridge NativeKernelCheckRefinement Normalize.
From CppL Require Import NativeUnrTablePathBorrow NativeUnrTablePathCoverage NativeUnrTablePathState.
From CppL Require Import NativeUnrTablePathProduct NativeUnrTableRegistrationReads NativeUnrTableRegistrationRange.
From CppL Require NativeUnrTablePathValue NativeKernelLinearVariable NativeKernelLinearLevels NativeKernelLinearSteps
  NativeKernelLinearValueModel NativeKernelLinearConversion.
From CppL Require Import NativeUnrTablePathConversion NativeUnrTablePathBound NativeUnrTableRangeSteps
  NativeUnrTablePathRank NativeUnrTablePathReturn.
From CppL Require Import NativeUnrTablePathPrepared NativeUnrTablePathGuard NativeUnrTablePathContinuation.
From CppL Require Import NativeUnrTablePathConvertScope NativeUnrTablePathOutcome.
From CppL Require Import NativeUnrTablePathConvertReturn.
From CppL Require Typing.
From CppL Require Import NativeUnrTablePathConvertText.
From CppL Require Import NativeUnrTablePathConvertValue NativeUnrTablePathSingleton.
From CppL Require Import NativeUnrTablePathConverted NativeUnrTablePathRangeInsert NativeUnrTablePathRanges
  NativeUnrTableStaticTypes.
From CppL Require Semantics.
From CppL Require Import NativeUnrTablePathConvertTarget NativeUnrTablePathConvertLift.
From CppL Require Import NativeUnrTablePathConvertMachine NativeUnrTablePathWrapTerm
  NativeUnrTableSubtractLoop NativeUnrTableSubtractResult NativeUnrTableSubtractCopy
  NativeUnrTableSubtractText NativeUnrTableSubtractRelease.
Import BodySteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP).


Definition wrap_index :=
  SDecl (TyConst TyAuto) "wrap" (IEq (ECast (TyName "std::uint32_t" []) variable_size)).
Definition reduced_local :=
  SDecl (TyName "Expression" []) "reduced" (IEq (EUn UDeref (EId "operand" []))).
Definition reduced_term (put : bool) :=
  SExpr (ECall (EMember (EMember (EId "reduced" []) "terms") (if put then "emplace" else "try_emplace"))
    [EId "wrap" [];EUn UNeg (type_query 429 "target")]).
Definition reduced_equal := SReturn (Some (ECall (EMethod EThis true C_Builder equal_method)
  [EId "converted" []; EId "reduced" []])).
Definition reduced_body put := SSeq reduced_local (SSeq (reduced_term put) reduced_equal).
Definition wrap_suffix put push := SSeq index_check (SSeq wrap_index (SSeq push (reduced_body put))).

Lemma wrap_site : forall body rest,
  kernel_function 448 =
    Some (conversion_method type_of_call (inspect_source (inspect_operand
      (inspect_target (inspect_machine body rest))))) ->
  exists add first second push,
    body = wrap_suffix false add /\
    rest = SSeq first (SSeq second (wrap_suffix true push)).
Proof.
  intros * Site.
  assert (At : exists add first second push, kernel_function 448 =
    Some (conversion_method type_of_call (inspect_source (inspect_operand
      (inspect_target (inspect_machine (wrap_suffix false add)
        (SSeq first (SSeq second (wrap_suffix true push))))))))).
  { let decl := eval vm_compute in (kernel_function 448) in
    change (exists add first second push, decl =
      Some (conversion_method type_of_call (inspect_source (inspect_operand
        (inspect_target (inspect_machine (wrap_suffix false add)
          (SSeq first (SSeq second (wrap_suffix true push))))))))).
    do 4 eexists. reflexivity. }
  destruct At as (add & first & second & push & At). rewrite At in Site.
  injection Site as <- <-. exists add,first,second,push. now split.
Qed.

Definition wrap_env a n p f d (put : bool) lo hi :=
  if put then
    ("greatest",LObj (RInt (KI 128)) (at_cell hi)) ::
    ("least",LObj (RInt (KI 128)) (at_cell lo)) :: conversion_env a n p f d
  else conversion_env a n p f d.
Definition reduced_env a n p f d put lo hi j :=
  ("wrap",LObj (RInt (KU 32)) (at_cell j)) :: wrap_env a n p f d put lo hi.
Definition reduced_source a n p f d put lo hi j cont :=
  run_statement division_kind None (reduced_env a n p f d put lo hi j)
    (reduced_body put) (fun _ => done CNext) cont.
Definition after_reduced a n p f d put lo hi j cont b rest :=
  run_statement division_kind None
    (("reduced",LObj (RClass C_Expression) (at_cell b)) :: reduced_env a n p f d put lo hi j)
    rest (fun _ => done CNext) (fun u => Leave (cont u)).

Local Ltac reduced_loads CellAt Box Read :=
  expose_source; eapply pass_load; [exact Box|reflexivity|reflexivity|];
  expose_source; eapply pass_load; [exact Box|reflexivity|reflexivity|];
  expose_source; eapply pass_part; [exact CellAt|reflexivity|];
  expose_source; eapply pass_load; [exact Read|reflexivity|reflexivity|].

Lemma reduced_begin : forall E a n p f d put lo hi j cont K M c x,
  lookup d M = Some (Cell 0 (operand_box true (enc_expression [] x))) ->
  exists k, passage E []
    (Running (reduced_source a n p f d put lo hi j cont) K (State M c))
    (Running (Begin (enc_expression [] x) k) K (State M c)).
Proof.
  intros * CellAt.
  pose proof (NativeCxxHeapLogic.fetch_cell _ _ _ _ CellAt) as Box.
  assert (Read : fetch M (payload d) = Some (enc_expression [] x)).
  { unfold fetch. change (root (payload d)) with d. rewrite CellAt. reflexivity. }
  destruct put; eexists; reduced_loads CellAt Box Read; expose_source; apply resting.
Qed.

Lemma start_reduced : forall E a n p f d put lo hi j cont K M c rs x,
  let b := copied_clock c rs x in
  lookup d M = Some (Cell 0 (operand_box true (enc_expression rs x))) ->
  passage E (copy_questions c rs x)
    (Running (reduced_source a n p f d put lo hi j cont) K (State M c))
    (match copy_refusal E c rs x with
     | Some e => Unwound e K (State M b)
     | None => Running (after_reduced a n p f d put lo hi j cont b (SSeq (reduced_term put) reduced_equal))
                (Automatic b :: K) (State (working b M 0 rs x) (S b))
     end).
Proof.
  intros * CellAt.
  pose proof (NativeCxxHeapLogic.fetch_cell _ _ _ _ CellAt) as Box.
  assert (Read : fetch M (payload d) = Some (enc_expression rs x)).
  { unfold fetch. change (root (payload d)) with d. rewrite CellAt. reflexivity. }
  destruct put.
  all: reduced_loads CellAt Box Read.
  all: unfold b,copied_clock,copy_refusal,copy_questions; unfold copy at 1;
    rewrite expression_copies; destruct (owns_storage (enc_expression rs x)).
  1,3: apply pass_acquire; cbn [next]; destruct (serve E c 0 _); [apply resting|].
  all: expose_source; apply pass_begin; apply resting.
Qed.

Definition negative_modulus w := (- (2 ^ Z.of_nat w))%Z.
Definition reduced_then a n p f d put lo hi j cont b (_ : rv) :=
  after_reduced a n p f d put lo hi j cont b reduced_equal.

Local Ltac two_args E x y digit :=
  lazymatch goal with |- passage _ _ (Running (@in_any_order ?A _ ?us ?fn ?k) _ ?state) _ =>
    let head := eval hnf in us in
    let list := lazymatch head with ?x :: ?t1 =>
      let tail := eval hnf in t1 in lazymatch tail with ?y :: _ => constr:([x;y]) end end in
    change us with list;
    refine (passage_join E [] _ _ [] _
      (arguments_in_order E _ state list [x;y] digit _ A fn k) _)
  end.

Lemma negative_modulus_fits : forall w, NativeKernelLinear.machine_width w ->
  fits_wide (negative_modulus w).
Proof.
  intros * Width. pose proof (NativeKernelLinear.machine_powers _ Width).
  unfold fits_wide,negative_modulus. lia.
Qed.

Lemma reduced_factor : forall E a n p f d put lo hi j cont b K M c w sign,
  fetch M (target_place p) = Some (type_value w sign) ->
  NativeKernelLinear.machine_width w ->
  passage E [] (Running (after_reduced a n p f d put lo hi j cont b (SSeq (reduced_term put) reduced_equal))
    K (State M c))
    (Running (reduced_call put b (at_cell j) (negative_modulus w) (reduced_then a n p f d put lo hi j cont b))
       K (State M (S c))).
Proof.
  intros * Target Width.
  pose proof (proj2 (NativeKernelLinear.wide_in_kind _) (negative_modulus_fits _ Width)) as Wide.
  unfold negative_modulus in Wide.
  assert (Mark : NativeUnrMarks.table_here NativeUnrRun.kernel_marks division_scope
       (EMember (EId "reduced" []) "terms") = true) by (vm_compute; reflexivity).
  destruct put.
  all: expose_source; apply pass_order; intro digit; cbv beta; rewrite Mark;
    two_args E (RLoc (at_cell j)) (RVal (V_wide (negative_modulus w))) digit.
  2,4: apply resting.
  all: constructor; [intro k; apply resting|]; constructor; [|constructor]; intro k; expose_source.
  all: refine (passage_join E [] _ _ [] _
    (modulus_passage E (tick (State M c)) _ _ _ Target Width _ K) _); cbn [ends]; expose_source.
  all: unfold NativeCxxInteger.negate;
    change (NativeCxxInteger.promote (KI 128)) with (Some (KI 128));
    cbv beta iota; rewrite (NativeCxxInteger.represent_in_kind _ _ Wide); apply resting.
Qed.

Definition reduced_equality a d b k :=
  Invoke equal_method [RLoc (at_cell a);RLoc (at_cell (S d));RLoc (at_cell b)] k.
Definition reduced_return (cont : control -> command) (call : rv -> command) :=
  forall ok v, call (RVal (VExp RUnit (RClass C_CoreError) ok v)) =
    Leave (cont (CReturn (RVal (VExp RUnit (RClass C_CoreError) ok v)))).

Lemma call_reduced : forall E a n p f d put lo hi j cont b K M c fields,
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  exists call, reduced_return cont call /\ passage E []
    (Running (after_reduced a n p f d put lo hi j cont b reduced_equal) K (State M c))
    (Running (reduced_equality a d b call) K (State M c)).
Proof.
  intros * Builder.
  destruct put; eexists; split.
  2,4: expose_source; eapply pass_peek; [exact Builder|reflexivity|apply resting].
  all: intros [] x; reflexivity.
Qed.

Definition ask_wrap a n p f d put lo hi j cont b w :=
  reduced_call put b (at_cell j) (negative_modulus w) (reduced_then a n p f d put lo hi j cont b).

Lemma reduced_prefix : forall E a n p f d put lo hi j cont K M c rs x w sign,
  let b := copied_clock c rs x in
  lookup d M = Some (Cell 0 (operand_box true (enc_expression rs x))) ->
  fetch M (target_place p) = Some (type_value w sign) ->
  NativeKernelLinear.machine_width w -> NativeCxxLogic.below c M ->
  passage E (copy_questions c rs x)
    (Running (reduced_source a n p f d put lo hi j cont) K (State M c))
    (match copy_refusal E c rs x with
     | Some e => Unwound e K (State M b)
     | None => Running (ask_wrap a n p f d put lo hi j cont b w)
                (Automatic b :: K) (State (working b M 0 rs x) (S (S b)))
     end).
Proof.
  intros * CellAt Target Width Below.
  pose proof (start_reduced E a n p f d put lo hi j cont K M c rs x CellAt) as Copy.
  destruct (copy_refusal E c rs x); [exact Copy|].
  assert (Older : root (target_place p) < b).
  { pose proof (NativeCxxLogic.fetch_root _ _ _ _ Target Below).
    unfold b,copied_clock. destruct (owns_storage _); lia. }
  assert (Read : fetch (working b M 0 rs x) (target_place p) = Some (type_value w sign)).
  { unfold working. rewrite NativeCxxLogic.fetch_there by lia. exact Target. }
  pose proof (reduced_factor E a n p f d put lo hi j cont b (Automatic b :: K)
    _ (S b) _ _ Read Width) as Factor.
  pose proof (passage_join E _ _ _ [] _ Copy Factor) as Both. now rewrite app_nil_r in Both.
Qed.
