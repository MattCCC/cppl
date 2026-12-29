(* Builder::define_conversion supplies the same by-value Term factory
   arguments in both wrap branches. Its vector is copied exactly once.
   The range hint is read only after that copy has succeeded. *)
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
From CppL Require Import NativeUnrTablePathWrapText NativeUnrTablePathConvertEqual.
From CppL Require NativeKernelLinearTranslation NativeKernelLogic.
From CppL Require Import NativeUnrTablePathWrapCopy.
From CppL Require NativeUnrTableFactory.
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


Module Factory := NativeUnrTableFactory.
Definition wrap_push (put : bool) :=
  SExpr (ECall (EMember (EMember (EId "system_" []) "variables") "push_back")
    [EBraced (TyName "ArithmeticVariable" [])
      [EId "VariableRole::Wrap" []; EId "target" [];
       ECall (EFunction 235) [EId "PrimOp::Convert" []; EId "target" []; EMember (EId "primitive" []) "arguments"];
       if put then EId "least" [] else EInt 1 SufNone;
       if put then EId "greatest" [] else EInt 0 SufNone]]).

Lemma pushed_site : forall body rest,
  kernel_function 448 =
    Some (conversion_method type_of_call (inspect_source (inspect_operand
      (inspect_target (inspect_machine body rest))))) ->
  exists first second,
    body = wrap_suffix false (wrap_push false) /\
    rest = SSeq first (SSeq second (wrap_suffix true (wrap_push true))).
Proof.
  intros * Site.
  assert (At : exists first second, kernel_function 448 =
    Some (conversion_method type_of_call (inspect_source (inspect_operand
      (inspect_target (inspect_machine (wrap_suffix false (wrap_push false))
        (SSeq first (SSeq second (wrap_suffix true (wrap_push true)))))))))).
  { let decl := eval vm_compute in (kernel_function 448) in
    change (exists first second, decl =
      Some (conversion_method type_of_call (inspect_source (inspect_operand
        (inspect_target (inspect_machine (wrap_suffix false (wrap_push false))
          (SSeq first (SSeq second (wrap_suffix true (wrap_push true)))))))))).
    do 2 eexists. reflexivity. }
  destruct At as (first & second & At). rewrite At in Site.
  injection Site as <- <-. exists first,second. now split.
Qed.

Definition wrap_fields w s x l h :=
  [(F_role,VEnum E_VariableRole 1); (F_type,type_value w s);
   (F_term,enc_of_term (Syntax.Prim Syntax.OConvert w s [x]));
   (F_lowest,V_wide l); (F_highest,V_wide h)].
Definition push_source a n p f d put lo hi j cont :=
  run_statement division_kind None (reduced_env a n p f d put lo hi j)
    (SSeq (wrap_push put) (reduced_body put)) (fun _ => done CNext) cont.
Definition after_wrap_push a n p f d put lo hi j cont (_ : rv) :=
  reduced_source a n p f d put lo hi j cont.
Definition wrap_copy x := copy_needs (Factory.arg_value [x]).
Definition factory_id w s x := Factory.primitive_args Syntax.OConvert w s [x].
Definition wrap_read (put : bool) M lo hi l h :=
  if put then fetch M (at_cell lo) = Some (V_wide l) /\ fetch M (at_cell hi) = Some (V_wide h)
  else l = 1%Z /\ h = 0%Z.
Definition wrap_prim w s x := Syntax.Prim Syntax.OConvert w s [x].

Ltac factory_permutation digit :=
  lazymatch goal with |- passage _ _ (Running (in_any_order _ ?us _ _) _ _) _ =>
    let head := eval hnf in us in
    let args := lazymatch head with ?x :: ?tail =>
      let rest := eval hnf in tail in
      lazymatch rest with ?y :: ?rest' =>
        let last := eval hnf in rest' in
        lazymatch last with ?z :: ?endargs => constr:([x;y;z]) end end end in
    change us with args
  end;
  assert (One : digit mod 3 = 0 \/ digit mod 3 = 1 \/ digit mod 3 = 2)
    by (pose proof (Nat.mod_upper_bound digit 3 ltac:(discriminate)); lia);
  assert (Two : digit / 3 mod 2 = 0 \/ digit / 3 mod 2 = 1)
    by (pose proof (Nat.mod_upper_bound (digit/3) 2 ltac:(discriminate)); lia);
  unfold in_any_order; cbn [List.length NativeCxxOperands.indexed NativeCxxOperands.ordered];
  destruct One as [-> | [-> | ->]]; cbn [NativeCxxOperands.taken_out];
    destruct Two as [-> | ->]; cbn [NativeCxxOperands.taken_out]; expose_source.

Ltac issue_factory Vector Target OK Inside :=
  lazymatch goal with |- passage _ (_::_) _ _ =>
    first [eapply pass_load; [exact Target|reflexivity|reflexivity|]; expose_source|idtac];
    eapply pass_inside_load; [exact Vector|reflexivity|exact Inside|];
    cbv beta; unfold copy at 1; rewrite OK; expose_source; apply pass_acquire;
    cbn [tick next]; unfold granted; try unfold wrap_copy; try unfold vector_copy; destruct (serve _ _ 0 _); [apply resting|];
    expose_source; first [apply resting|eapply pass_load; [exact Target|reflexivity|reflexivity|apply resting]]
    | _ => idtac
  end.

Lemma before_factory : forall i a n p f d put lo hi j cont K M c w s x xs cons dis l h,
  let ty := target_place p in let args := NativeCxxValue.member p F_arguments in
  let invoke k := Invoke 235 (factory_id w s x) k in
  let next_cmd := after_wrap_push a n p f d put lo hi j cont in
  fetch M (NativeCxxValue.member (at_cell a) F_system_) = Some (enc_system xs cons dis) ->
  fetch M ty = Some (type_value w s) -> fetch M args = Some (Factory.arg_value [x]) ->
  NativeKernelTrees.term_fits x -> wrap_read put M lo hi l h ->
  fits_wide l -> fits_wide h ->
  exists call,
    passage (actual i) [(S c,0,wrap_copy x)]
      (Running (push_source a n p f d put lo hi j cont) K (State M c))
      (ends (fun _ => invoke call) K (State M (S (S c))) (granted i (S c) (wrap_copy x))) /\
    passage (actual i) []
      (Running (call (RVal (enc_of_term (wrap_prim w s x)))) K (State M (quotient_cell c)))
      (Running (variable_push a (wrap_fields w s x l h) next_cmd) K (State M (quotient_cell c))).
Proof.
  intros * System Target Vector Fit Bounds Low High.
  assert (OK : copying (Factory.arg_value [x]) = CopyOk)
    by exact (NativeKernelTrees.trees_copy [x] (conj Fit I)).
  assert (Inside : NativeCxxValue.path (NativeCxxValue.member p F_arguments) <> []).
  { cbn [NativeCxxValue.path NativeCxxValue.member]. destruct (NativeCxxValue.path p); discriminate. }
  destruct put; eexists; split.
  1,3: expose_source; eapply pass_peek; [exact System|reflexivity|];
    expose_source; apply pass_order; intro digit; cbv beta; factory_permutation digit.
  all: issue_factory Vector Target OK Inside.
  all: expose_source; eapply pass_load; [exact Target|reflexivity|reflexivity|].
  - destruct Bounds as [Lo Hi].
    expose_source. eapply pass_load; [exact Lo|reflexivity|reflexivity|].
    expose_source. eapply pass_load; [exact Hi|reflexivity|reflexivity|].
    lazymatch goal with |- passage ?E _ (Running ?cmd ?F ?u) ?last =>
      change cmd with (variable_push a (wrap_fields w s x
        (NativeCxxInteger.convert (KI 128) l) (NativeCxxInteger.convert (KI 128) h)) next_cmd)
    end.
    rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind _) Low)),
      (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind _) High)).
    apply resting.
  - destruct Bounds as [-> ->]. apply resting.
Qed.

Definition with_wrap St w s x expr :=
  Linear.with_var St (Linear.mkV Linear.RWrap w s (wrap_prim w s x) expr).

Lemma wrap_variable : forall M a ds limits G r St w s x expr l h,
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fits_index (List.length (Linear.svars St)) -> Syntax.int_ty_ok w s = true ->
  NativeKernelTrees.term_fits x -> fits_wide l -> fits_wide h ->
  exists xs cons dis cell,
    let N := update a cell M in
    fetch M (NativeCxxValue.member (at_cell a) F_system_) = Some (enc_system xs cons dis) /\
    fetch M (variables_at a) = Some (variables xs) /\
    List.length xs = List.length (Linear.svars St) /\
    assign true M (variables_at a) (appended xs (wrap_fields w s x l h)) = Some N /\
    NativeKernelLinear.builder_at N a ds limits G r (with_wrap St w s x expr).
Proof.
  intros * Model Fit OK Term Low High.
  destruct (NativeKernelLinearValues.builder_at_parts _ _ _ _ _ _ _ Model)
    as (g & pc & pl & lv & hints & vt & xt & dt & rt & At & Parts & Keep).
  set (xs := NativeKernelLinearValues.enc_vars (Linear.svars St) hints).
  set (v := Linear.mkV Linear.RWrap w s (wrap_prim w s x) expr).
  assert (Fits : avar_fits v).
  { pose proof (NativeKernelLinearValues.int_ty_ok_width _ _ OK) as Width.
    split; [exact Width|]. cbn [v Linear.aterm wrap_prim NativeKernelTrees.term_fits every List.length].
    split; [exact Width|]. split; [vm_compute; reflexivity|]. exact (conj Term I). }
  assert (Room : (Z.of_nat (S (List.length (Linear.svars St))) <= 2 ^ 32)%Z)
    by (unfold fits_index in Fit;lia).
  pose proof (NativeKernelLinearValues.parts_var _ _ _ _ _ _ _ v (l,h) Parts Fits OK
    (conj Low High) Room) as Added.
  pose proof (Keep (S g) _ _ _ _ _ _ _ Added) as After.
  rewrite (NativeKernelLinearValues.enc_vars_snoc _ _ _ _ (proj1 Parts)) in After.
  exists xs. do 2 eexists. exists
    (Cell (S g) (enc_builder pc pl lv r (xs ++ [enc_avar v (l,h)]) (Linear.with_var St v) vt xt dt rt)).
  split.
  - unfold fetch. change (root (NativeCxxValue.member (at_cell a) F_system_)) with a.
    rewrite At. reflexivity.
  - split; [unfold fetch; change (root (variables_at a)) with a; rewrite At; reflexivity|].
    split; [exact (NativeKernelLinearValues.enc_vars_length _ _ (proj1 Parts))|].
    split; [unfold assign; change (root (variables_at a)) with a; rewrite At; reflexivity|exact After].
Qed.
