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
From CppL Require NativeKernelLinearStatic LinearCanonical Semantics NativeKernelLinearWrap NativeKernelLinearState Linear Normalize NativeUnrTablePathGuard NativeKernelLinearTranslation NativeKernelCheckRefinement NativeKernelLinearConstraints NativeUnrTablePathRecurse NativeUnrBufferFuel.
From CppL Require Import NativeUnrTableRegistrationInput.
From CppL Require Import NativeUnrTableScaleMultiply NativeUnrTableScaleProduct NativeUnrTableScaleText NativeUnrTableSubtractRange.
From CppL Require Import NativeUnrTableBuildWrapTools NativeUnrTableSubtractLoop.
Import BodySteps NativeUnrRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation charged := NativeUnrTableStack.charged.
Local Abbreviation diagnostic_cost := NativeUnrTablePathRepeat.diagnostic_cost.

Local Abbreviation fuel_place a := (NativeCxxValue.member (at_cell a) F_fuel_).
Local Abbreviation pushed_frame := NativeKernelLinearRanges.scope_object.
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry NativeUnrMarks.given_here.
Local Abbreviation converted x := (NativeCxxInteger.convert (KI 128) x).
Local Abbreviation fits x := (NativeCxxInteger.in_kind (KI 128) x).
Local Abbreviation power w := (2 ^ Z.of_nat w)%Z.

Definition wrap_kind := ByValue (RPair (RInt (KI 128)) (RInt (KI 128))).
Definition wrap_loop := Eval vm_compute in match kernel_function 441 with
  | Some f => match fn_body f with
    | Some (SBlock (SSeq _ (SSeq _ (SSeq (SForRange _ _ _ a) _)))) => a
    | _ => SSkip end
  | None => SSkip end.
Definition wrap_tail := Eval vm_compute in match kernel_function 441 with
  | Some f => match fn_body f with
    | Some (SBlock (SSeq _ (SSeq _ (SSeq _ rest)))) => rest
    | _ => SSkip end
  | None => SSkip end.
Definition wrap_if := Eval vm_compute in match wrap_loop with
  | SBlock (SSeq _ (SSeq _ (SSeq _ body))) => body | _ => SSkip end.
Definition wide_local n := LObj (RInt (KI 128)) (at_cell n).
Definition wrap_env a q ty n :=
  [("greatest",wide_local (S n));("least",wide_local n);
   ("type",LRef (RClass C_IntType) ty);("expression",LRef (RClass C_Expression) q);
   ("this",LRef RAny (at_cell a))].
Definition wrap_body a q ty n donor :=
  NativeUnrSource.declare_names kernel_layout division_scope (TyRef (TyConst TyAuto))
    ["factor";"coefficient"] (RLoc donor) (wrap_env a q ty n)
    (fun scope => run_statement wrap_kind None scope wrap_loop (fun _ => done CNext)).
Definition bounds_env a q ty n donor at_type c :=
  ("high",wide_local (S c))::("low",wide_local c)::
  ("factor_type",LRef (RClass C_IntType) at_type)::
  ("coefficient",LRef RAny (coefficient_field donor))::("factor",LRef RAny (variable_field donor))::
  wrap_env a q ty n.
Definition finished_pair (ret : control -> command) out := Leave (Leave ((match out with CNext => done CNext | _ => done out end) ret)).
Definition bounds_body a q ty n donor at_type c ret :=
  run_statement wrap_kind None (bounds_env a q ty n donor at_type c)
    wrap_if (fun _ => done CNext) (finished_pair ret).
Definition wide_pair (n : nat) x y M := (S n,Cell 0 (V_wide y))::(n,Cell 0 (V_wide x))::M.
Definition pair_stack n K := Automatic (S n) :: Automatic n :: K.
Definition system_at a := NativeCxxValue.member (at_cell a) F_system_.
Definition system_vars a := NativeCxxValue.member (system_at a) F_variables.
Definition factor_at a cl v := extend (generation cl) (system_vars a) (PIdx v).
Definition factor_type a cl v := NativeCxxValue.member (factor_at a cl v) F_type.

Local Opaque index_value.
Lemma bound_setup : forall E M n a q ty donor idx coeff c ret K vars cons disj cl vr hint,
  fetch M donor = Some (VPair (V_index idx) (V_wide coeff)) ->
  fetch M (system_at a) = Some (enc_system vars cons disj) ->
  lookup a M = Some cl -> nth_error vars idx = Some (enc_avar vr hint) ->
  let p := factor_type a cl idx in
  fetch M p = Some (type_value (Linear.aw vr) (Linear.asg vr)) /\
  passage E [] (Running (wrap_body a q ty n donor ret) K (State M c))
    (Running (bounds_body a q ty n donor p c ret) (pair_stack c K) (State (wide_pair c 0 0 M) (S (S c)))).
Proof.
  intros * Row Sys Cell Get p.
  pose proof (NativeCxxLogic.fetch_member _ _ F_variables _
    (VVec (RClass C_ArithmeticVariable) vars) Sys eq_refl) as Vars.
  pose proof (NativeCxxLogic.fetch_member _ _ F_first _ (V_index idx) Row eq_refl) as Factor.
  pose proof (NativeCxxLogic.fetch_extend M (system_vars a) (PIdx idx) _ (enc_avar vr hint)
    cl Cell Vars Get) as Obj.
  pose proof (NativeCxxLogic.fetch_member _ _ F_type _ (type_value (Linear.aw vr) (Linear.asg vr))
    Obj eq_refl) as Ty.
  split; [exact Ty|].
  expose_source. eapply pass_load; [exact Row|reflexivity|reflexivity|]. expose_source.
  eapply pass_peek; [exact Sys|reflexivity|]. expose_source.
  assert (Mark : NativeUnrMarks.table_here kernel_marks division_scope
       (EMember (EId "system_" []) "variables") = false) by (vm_compute; reflexivity).
  rewrite Mark. expose_source.
  eapply pass_inside_load; [exact Vars|reflexivity|discriminate|]. expose_source.
  eapply pass_load; [exact Factor|reflexivity|reflexivity|]. expose_source.
  rewrite NativeKernelLinearStatic.index_of_nat. expose_source.
  eapply pass_inside_load; [exact Vars|reflexivity|discriminate|].
  assert (Range : (idx <? List.length vars) = true)
    by (apply Nat.ltb_lt, nth_error_Some; rewrite Get; discriminate).
  expose_source. rewrite Range. expose_source.
  eapply pass_part; [exact Cell|reflexivity|]. expose_source.
  eapply pass_peek; [exact Ty|reflexivity|]. expose_source.
  rewrite (NativeCxxInteger.convert_in_kind (KI 128) 0 eq_refl).
  apply pass_begin. expose_source.
  rewrite (NativeCxxInteger.convert_in_kind (KI 128) 0 eq_refl).
  apply pass_begin. apply resting.
Qed.

Lemma bound_at_row : forall E M n a q ty donor idx coeff c ret K ds limits G r St,
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M donor = Some (VPair (V_index idx) (V_wide coeff)) ->
  idx < List.length (Linear.svars St) ->
  exists at_type w sign,
    fetch M at_type = Some (type_value w sign) /\ Syntax.int_ty_ok w sign = true /\ root at_type = a /\
    passage E [] (Running (wrap_body a q ty n donor ret) K (State M c))
      (Running (bounds_body a q ty n donor at_type c ret) (pair_stack c K) (State (wide_pair c 0 0 M) (S (S c)))).
Proof.
  intros * B Row Bound.
  destruct B as (g & b & pc & pl & lv & rv & qq & first & t & before & tail & Lk & Bo & _).
  destruct Bo as (hints & vt & xt & dt & rt & Length & -> & _ & _ & _ & _ & Sf & _).
  pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Sf))))))) as Types.
  destruct (nth_error (Linear.svars St) idx) as [v|] eqn:V; [|apply nth_error_None in V; lia].
  destruct (nth_error hints idx) as [h|] eqn:H; [|apply nth_error_None in H; lia].
  pose proof (NativeKernelObjects.every_nth _ _ _ _ _ Types V) as OK.
  set (vars := map (fun p => enc_avar (fst p) (snd p)) (combine (Linear.svars St) hints)).
  assert (Get : nth_error vars idx = Some (enc_avar v h)).
  { unfold vars. rewrite nth_error_map,(NativeKernelLinearStatic.nth_combine _ _ _ _ _ _ _ V H). reflexivity. }
  assert (Sys : fetch M (system_at a) = Some (enc_system vars
    (map LinearCanonical.canonical (Linear.scons St)) (map LinearCanonical.canonical_pair (Linear.sdisj St)))).
  { eapply NativeCxxLogic.fetch_member; [exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Lk)|reflexivity]. }
  destruct (bound_setup E M n a q ty donor idx coeff c ret K vars _ _ _ _ _ Row Sys Lk Get)
    as [Read Steps].
  eexists _, _, _. exact (conj Read (conj OK (conj eq_refl Steps))).
Qed.
