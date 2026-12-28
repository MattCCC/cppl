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
From CppL Require Import NativeUnrTableBuildRead NativeUnrTableStaticTypes.
From CppL Require NativeKernelLinearValueModel.
From CppL Require Import NativeUnrTablePathBorrow NativeUnrTablePathState.
Module P := NativeUnrTablePathValue.
From CppL Require NativeKernelLogic NativeKernelRing Semantics.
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
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry NativeUnrMarks.given_here.
Local Abbreviation frame_heap a M n := (memory (frame_at a M n true)).
Local Abbreviation diagnostic_clock := NativeUnrTablePathRepeat.diagnostic_clock.
Local Abbreviation sleeping a M n := (memory (frame_at a M n false)).


Definition first_tail := Eval vm_compute in match expression_cases with
  | SSeq (SIf _ _ _ _ (SIf _ _ _ (SBlock (SSeq _ tail)) _)) _ => tail
  | _ => SSkip end.
Definition several := Eval vm_compute in match expression_cases with
  | SSeq (SIf _ _ _ _ (SIf _ _ _ _ other)) _ => other
  | _ => SSkip end.
Definition next_value env ret d u :=
  match u with
  | CNext => run_statement subtract_kind None (expression_names env d) value_store (fun _ => done CNext)
  | _ => done u
  end (fun v => Leave (Leave (ret v))).
Definition after_case env ret d u :=
  match u with CNext => done CNext | _ => done u end (next_value env ret d).
Definition start_terms env ret d (choice : option (list Syntax.term)) :=
  let names := expression_names env d in
  match choice with
  | Some _ => P.front_head names subtract_kind None first_tail (after_case env ret d)
  | None => run_statement subtract_kind None names several (fun _ => done CNext) (after_case env ret d)
  end.


Lemma begin_monomials : forall E M n a term ty f key d K w s fs cf ms z c ret,
  let N := expression_cells M d w s ((fs,cf)::ms,z) 0 [] 0 in let env := prepared_env a term ty n f key in
  fits_size (S (List.length ms)) -> fits_wide cf -> fits_wide z ->
  passage E [] (Running (expression_body env ret d) K (State N c))
    (Running (start_terms env ret d (Linear.single ((fs,cf)::ms) z)) K (State N c)).
Proof.
  intros * Size Coeff Wide.
  assert (Read : lookup d N = Some (Cell 0 (P.read_object w s ((fs,cf)::ms,z)))).
  { unfold N,expression_cells. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
  pose proof (NativeCxxHeapLogic.fetch_cell _ _ _ _ Read) as Found.
  pose proof (P.read_items _ _ _ _ _ _ Read) as Items.
  assert (Const : fetch N (constant_at d) = Some (V_wide z)).
  { unfold fetch. change (root _) with d. rewrite Read. reflexivity. }
  assert (Arrow : NativeUnrMarks.iterator_here kernel_marks division_scope (EId "read" []) = false)
    by (vm_compute; reflexivity).
  assert (Mark : NativeUnrMarks.table_here kernel_marks division_scope
       (EArrow (EId "read" []) "monomials") = false) by (vm_compute; reflexivity).
  expose_source. rewrite Arrow. expose_source.
  do 2 (eapply pass_load; [exact Found|reflexivity|reflexivity|expose_source]).
  eapply pass_part; [exact Read|reflexivity|expose_source].
  rewrite Mark. expose_source.
  eapply pass_inside_load; [exact Items|reflexivity|discriminate|expose_source].
  rewrite Arrow. expose_source.
  do 2 (eapply pass_load; [exact Found|reflexivity|reflexivity|expose_source]).
  eapply pass_part; [exact Read|reflexivity|expose_source].
  rewrite Mark. expose_source.
  eapply pass_inside_load; [exact Items|reflexivity|discriminate|expose_source].
  lazymatch goal with |- context [Z.b2z (Z.eqb (NativeCxxInteger.convert ?t (Z.of_nat ?len)) ?one)] =>
    replace (Z.eqb (NativeCxxInteger.convert t (Z.of_nat len)) one)
      with (Z.eqb (Z.of_nat (S (List.length ms))) 1)
      by (change t with (KU 64); change one with 1%Z; rewrite length_map;
          exact (f_equal (fun v => Z.eqb v 1) (eq_sym (NativeUnrTableIndexGuard.size_converted _ Size))))
  end.
  destruct ms as [|m ms].
  - assert (Cf : fetch N (NativeCxxValue.member (P.item_at d 0 0) NativeKernelLinear.F_coefficient)
           = Some (V_wide cf)).
    { unfold fetch. change (root _) with d. rewrite Read. reflexivity. }
    expose_source. rewrite Arrow. expose_source.
    do 2 (eapply pass_load; [exact Found|reflexivity|reflexivity|expose_source]).
    eapply pass_part; [exact Read|reflexivity|expose_source].
    rewrite Mark. expose_source.
    eapply pass_inside_load; [exact Items|reflexivity|discriminate|expose_source].
    eapply pass_part; [exact Read|reflexivity|expose_source].
    eapply pass_load; [exact Cf|reflexivity|reflexivity|expose_source].
    lazymatch goal with |- context [Z.b2z (Z.eqb (NativeCxxInteger.convert ?t cf) ?lit)] =>
      replace (Z.eqb (NativeCxxInteger.convert t cf) lit) with (Z.eqb cf 1)
        by exact (f_equal (fun v => Z.eqb v 1) (eq_sym (NativeCxxInteger.convert_in_kind _ _
          (proj2 (NativeKernelLinear.wide_in_kind _) Coeff))))
    end.
    cbn [Linear.single]. destruct (Z.eqb cf 1) eqn:One; [|apply resting].
    expose_source. rewrite Arrow. expose_source.
    do 2 (eapply pass_load; [exact Found|reflexivity|reflexivity|expose_source]).
    eapply pass_part; [exact Read|reflexivity|expose_source].
    eapply pass_load; [exact Const|reflexivity|reflexivity|expose_source].
    lazymatch goal with |- context [Z.b2z (Z.eqb (NativeCxxInteger.convert ?t z) ?lit)] =>
      replace (Z.eqb (NativeCxxInteger.convert t z) lit) with (Z.eqb z 0)
        by exact (f_equal (fun v => Z.eqb v 0) (eq_sym (NativeCxxInteger.convert_in_kind _ _
          (proj2 (NativeKernelLinear.wide_in_kind _) Wide))))
    end.
    destruct (Z.eqb z 0); apply resting.
  - assert (Many : Z.eqb (Z.of_nat (S (List.length (m :: ms)))) 1 = false)
      by (apply Z.eqb_neq; cbn [List.length]; lia).
    rewrite Many. apply resting.
Qed.

Definition exact_tail := Eval vm_compute in match several with
  | SIf _ _ _ (SBlock (SSeq _ tail)) _ => tail | _ => SSkip end.
Definition exact_step := Eval vm_compute in match several with
  | SIf _ _ _ (SBlock (SSeq (SForRange _ _ _ (SBlock (SSeq _ tail))) _)) _ => tail
  | _ => SSkip end.
Definition finite_step := Eval vm_compute in match several with
  | SIf _ _ _ _ (SBlock (SSeq (SForRange _ _ _ (SBlock (SSeq _ tail))) _)) => tail
  | _ => SSkip end.
Definition term_step (exact : bool) := if exact then exact_step else finite_step.
Definition after_block env ret d u :=
  match u with CNext => done CNext | _ => done u end (after_case env ret d).
Definition after_range env ret d u :=
  match u with CNext => done CNext | _ => done u end (after_block env ret d).
Definition after_terms env ret d (exact : bool) u :=
  match u with
  | CNext => run_statement subtract_kind None (expression_names env d)
              (if exact then exact_tail else finite_tail) (fun _ => done CNext)
  | _ => done u
  end (after_range env ret d).
Definition term_locations d j count := map (P.item_at d 0) (seq j count).
Definition term_loop env ret d exact j count :=
  P.loop_head (expression_names env d) subtract_kind None (term_step exact)
    (P.item_at d 0 j) (term_locations d (S j) count) (after_terms env ret d exact).

Lemma begin_range : forall E M n a term ty f key d K w s mono ms z c ret,
  let N := expression_cells M d w s (mono::ms,z) 0 [] 0 in let env := prepared_env a term ty n f key in
  fetch N ty = Some (type_value w s) -> Syntax.int_ty_ok w s = true ->
  passage E [] (Running (start_terms env ret d None) K (State N c))
    (Running (term_loop env ret d (Nat.eqb w 0) 0 (List.length ms)) K (State N c)).
Proof.
  intros * Get OK.
  assert (Read : lookup d N = Some (Cell 0 (P.read_object w s (mono::ms,z)))).
  { unfold N,expression_cells. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
  pose proof (NativeCxxHeapLogic.fetch_cell _ _ _ _ Read) as Found.
  pose proof (P.read_items _ _ _ _ _ _ Read) as Items.
  assert (Arrow : NativeUnrMarks.iterator_here kernel_marks division_scope (EId "read" []) = false)
    by (vm_compute; reflexivity).
  assert (Mark : NativeUnrMarks.table_here kernel_marks division_scope
       (EArrow (EId "read" []) "monomials") = false) by (vm_compute; reflexivity).
  expose_source.
  eapply (passage_join _ [] _ _ _ _ (unbounded_passage E (State N c) ty w s Get OK _ _)).
  cbn [ends]. destruct (Nat.eqb w 0).
  all: expose_source; rewrite Arrow; expose_source.
  all: do 2 (eapply pass_load; [exact Found|reflexivity|reflexivity|expose_source]).
  all: eapply pass_part; [exact Read|reflexivity|expose_source].
  all: rewrite Mark; expose_source.
  all: eapply pass_inside_load; [exact Items|reflexivity|discriminate|expose_source].
  all: eapply pass_part; [exact Read|reflexivity|].
  all: rewrite length_map; apply resting.
Qed.

(* The result of polynomial fixes the first call of variable. Keep its
   actual branch and continuation, including the control flow that follows
   the two loops when the range is exhausted. *)
Definition factors_entry env ret d w (poly : Normalize.poly) :=
  match Linear.single (fst poly) (snd poly) with
  | Some fs => start_terms env ret d (Some fs)
  | None => term_loop env ret d (Nat.eqb w 0) 0 (pred (List.length (fst poly)))
  end.

Theorem first_monomial : forall E M n a term ty f key d K w s fs cf ms z c ret,
  let poly := ((fs,cf)::ms,z) in let N := expression_cells M d w s poly 0 [] 0 in
  let env := prepared_env a term ty n f key in
  fetch N ty = Some (type_value w s) -> Syntax.int_ty_ok w s = true ->
  NativeKernelLinear.polynomial_fits w s poly ->
  passage E [] (Running (expression_body env ret d) K (State N c))
    (Running (factors_entry env ret d w poly) K (State N c)).
Proof.
  intros * Get OK (Size & Limit & Terms & _).
  destruct Terms as [(_ & _ & Bound & _) _].
  eapply (passage_join _ [] _ _ _ _
    (begin_monomials E M n a term ty f key d K w s fs cf ms z c ret Size
      (NativeKernelLinearSteps.residue_wide _ _ _ OK Bound)
      (NativeKernelLinearSteps.residue_wide _ _ _ OK Limit))).
  unfold factors_entry. unfold poly. cbn [fst snd].
  destruct (Linear.single ((fs,cf)::ms) z).
  - apply resting.
  - exact (begin_range E M n a term ty f key d K w s (fs,cf) ms z c ret Get OK).
Qed.

Definition first_route (poly : Normalize.poly) d :=
  match Linear.single (fst poly) (snd poly) with
  | Some _ => None
  | None => Some (term_locations d 1 (pred (List.length (fst poly))))
  end.
Definition factor_callback env ret d w j (route : option (list place)) :=
  let names := expression_names env d in
  match route with
  | None => P.front_resume names subtract_kind None first_tail (after_case env ret d)
  | Some ps =>
      let exact := Nat.eqb w 0 in
      P.loop_resume names subtract_kind None (term_step exact) (P.item_at d 0 j) ps
        (after_terms env ret d exact)
  end.

Theorem first_factor_call : forall E M n a term ty f key d K w s fs cf ms z c ret fields,
  let poly := ((fs,cf)::ms,z) in let N := expression_cells M d w s poly 0 [] 0 in
  let env := prepared_env a term ty n f key in let route := first_route poly d in
  let k := factor_callback env ret d w 0 route in
  fetch N (at_cell a) = Some (VObj C_Builder fields) ->
  fetch N ty = Some (type_value w s) -> Syntax.int_ty_ok w s = true ->
  NativeKernelLinear.polynomial_fits w s poly ->
  passage E [] (Running (expression_body env ret d) K (State N c))
    (Running (borrow_call a ty (factor_slot (P.item_at d 0 0)) k) K (State N (P.entry_clock route c))).
Proof.
  intros * Builder Get OK Fit.
  assert (Read : lookup d N = Some (Cell 0 (P.read_object w s poly))).
  { unfold N,expression_cells. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
  eapply (passage_join _ [] _ _ _ _
    (first_monomial E M n a term ty f key d K w s fs cf ms z c ret Get OK Fit)).
  unfold k,route,first_route,factors_entry,poly in *. cbn [fst snd].
  destruct (Linear.single ((fs,cf)::ms) z) as [xs|] eqn:One.
  - destruct (NativeKernelLinearValueModel.single_shape _ _ _ One) as [Shape ->].
    rewrite Shape in Read.
    exact (P.front_variable_call E a ty term (at_cell (S n)) (at_cell f) (at_cell key) d (at_cell (S d))
      (RClass 9%positive) (normalized_type (frame_env a term ty n)) (polynomial_type env)
      subtract_kind None first_tail (after_case env ret d) K N c fields _ _ _ _ Builder Read).
  - exact (P.loop_variable_call E a ty term (at_cell (S n)) (at_cell f) (at_cell key) (at_cell d)
      (at_cell (S d)) (RClass 9%positive) (normalized_type (frame_env a term ty n)) (polynomial_type env)
      subtract_kind None (term_step (Nat.eqb w 0)) _ (term_locations d 1 (List.length ms))
      (after_terms env ret d (Nat.eqb w 0)) K N c fs cf fields Builder
      (P.read_item _ _ _ _ _ _ 0 (fs,cf) Read eq_refl)).
Qed.
