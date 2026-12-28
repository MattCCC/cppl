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


Local Abbreviation rvars St := (List.length (Linear.svars St)).
Definition with_wrap St w s v e := Linear.with_var St (Linear.mkV Linear.RWrap w s v e).

Lemma wrap_cell : forall a M w s v l h ds limits G r St e,
  NativeKernelLinear.builder_at M a ds limits G r St ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits v -> fits_wide l -> fits_wide h ->
  exists xs,
    fetch M (variables_at a) = Some (variables xs) /\ List.length xs = rvars St /\
    (Z.of_nat (rvars St) <= difference_max)%Z /\
    (fits_index (rvars St) ->
      exists N, assign true M (variables_at a) (appended xs (wrap_fields w s v l h)) = Some N /\
        NativeKernelLinearMembers.moved a M N /\
        NativeKernelLinear.builder_at N a ds limits G r (with_wrap St w s v e)).
Proof.
  intros * Builder OK Fits L H.
  destruct (NativeKernelLinearValues.builder_at_parts ds limits G M a r St Builder)
     as (g & pc & pl & lv & hints & vt & xt & dt & rt & Get & Parts & Build).
  set (xs := NativeKernelLinearValues.enc_vars (Linear.svars St) hints).
  pose proof Parts as (Len & _ & _ & _ & _ & Size & _).
  exists xs. split.
  { unfold fetch. change (root _) with a. rewrite Get. reflexivity. }
  split; [apply NativeKernelLinearValues.enc_vars_length;exact Len|].
  split.
  { change (Z.of_nat (rvars St) <= 2^63-1)%Z. pose proof (proj1 Size). lia. }
  intros Fit.
  set (item := Linear.mkV Linear.RWrap w s v e).
  assert (Stored : NativeKernelLinearValues.builder_parts r (Linear.with_var St item)
      (hints ++ [(l,h)]) vt xt dt rt).
  { apply NativeKernelLinearValues.parts_var.
    - exact Parts.
    - split; [exact (NativeKernelLinearValues.int_ty_ok_width _ _ OK)|exact Fits].
    - exact OK.
    - split; assumption.
    - unfold fits_index in Fit. lia. }
  pose proof (Build (S g) _ _ _ _ _ _ _ Stored) as Current.
  rewrite (NativeKernelLinearValues.enc_vars_snoc St hints item _ Len) in Current.
  eexists. split; [|split; [eexists; reflexivity|exact Current]].
  unfold assign. change (root _) with a. rewrite Get. reflexivity.
Qed.

Local Abbreviation warning := NativeUnrTablePathMove.full_message.
Definition wrap_index b := S (S b).
Definition registration_cells M b l h ix :=
  (wrap_index b,Cell 0 (V_index ix)) :: range_cells M b l h.
Definition registration_stack b K := Automatic (wrap_index b)::Automatic b::K.
Definition registering env d b ret :=
  in_variable env d b (wrap_index b) (fun u => Leave (Leave (ret u))).
Definition registered_wrap env d b ret :=
  after_variable env d b (wrap_index b) (fun u => Leave (Leave (ret u))).
Definition wrap_answer env d b (ret : control -> command) r :=
  match r with RVal VUnit => registered_wrap env d b ret | _ => ret (CReturn r) end.
Definition wrap_state {A} (written saved : A) (answer : ending rv) :=
  match answer with Normal (RVal VUnit) => written | _ => saved end.
Definition range_error E j :=
  match serve E j 0 [Text (String.length warning)] with
  | Some err => Thrown err
  | None => Normal (diagnostic_value warning)
  end.

Lemma full_index : forall E M n a term ty f key d b l h ret K,
  let env := prepared_env a term ty n f key in let j := wrap_index b in
  passage E (diagnostic_cost j warning)
    (Running (can_register env d b ret true) (Automatic b::K) (State (range_cells M b l h) j))
    (ends (wrap_answer env d b ret) K (State M (diagnostic_clock E j warning)) (range_error E j)).
Proof.
  intros.
  refine (passage_join E _ _ _ [] _
    (NativeUnrTablePathRepeat.report_passage E warning (range_cells M b l h) j (Automatic b::K)
     (fun r => NativeUnrSource.finish kernel_layout subtract_kind r
        (fun x => then_ (done x) (start_variable env d b) (fun u => Leave (ret u))))) _).
  unfold diagnostic_clock,NativeUnrTablePathRepeat.diagnostic_result,range_error.
  destruct (serve E j 0 _); cbn [ends].
  - apply pass_drop. apply resting.
  - expose_source. apply pass_leave. apply resting.
Qed.
Definition append_request (j : nat) xs := [(j,0,variable_cost xs)].
Definition push_answer E j xs : ending rv :=
  match serve E j 0 (variable_cost xs) with
  | Some err => Thrown err
  | None => Normal (RVal VUnit)
  end.

Lemma append_variable : forall E M N a fields xs j K k obj,
  fetch M (variables_at a) = Some (variables xs) ->
  fetch M (at_cell a) = Some (VObj C_Builder obj) ->
  assign true M (variables_at a) (appended xs fields) = Some N ->
  passage E (append_request j xs) (Running (variable_push a fields k) K (State M j))
    (ends k K (State (wrap_state N M (push_answer E j xs)) (S j)) (push_answer E j xs)).
Proof.
  intros * Get Read Store.
  destruct (variable_member a fields k) as (load & Head & Tail). rewrite Head.
  eapply pass_inside_load; [exact Get|reflexivity|discriminate|]. rewrite Tail.
  apply pass_acquire. cbn [next]. unfold push_answer.
  destruct (serve E j 0 _); [apply resting|].
  eapply pass_write; [exact Read|reflexivity|exact Store|apply resting].
Qed.

Definition wrap_outcome a M N ds limits G r St w s v e result :=
  match result with
  | Normal (RVal VUnit) =>
      fits_index (rvars St) /\ NativeKernelLinearMembers.moved a M N /\
      NativeKernelLinear.builder_at N a ds limits G r (with_wrap St w s v e) /\
      (exists vec, assign true M (variables_at a) vec = Some N)
  | Normal x => N = M /\ x = diagnostic_value warning
  | Thrown err => N = M /\ NativeCxxLogic.only_allocation err
  end.
Definition wrap_stack b K answer := wrap_state (registration_stack b K) K answer.
Definition wrap_heap M b l h ix answer := wrap_state (registration_cells M b l h ix) M answer.

Local Ltac serve_charge Failed :=
  let err := fresh "err" in let Bad := fresh "Bad" in
  intros err Bad _; injection Bad as <-; do 3 eexists; split; [|exact Failed].

Lemma variable_stored : forall E M N a term ty n f key d b ret K xs w s v l h fields,
  let env := prepared_env a term ty n f key in let j := wrap_index b in
  let ix := List.length xs in let t := enc_of_term v in
  let c := after t (S j) in
  let P := registration_cells M b l h ix in
  let Q := registration_cells N b l h ix in
  fetch P (variables_at a) = Some (variables xs) ->
  fetch P ty = Some (type_value w s) -> fetch P (at_cell f) = Some (norm_value v) ->
  fetch P (at_cell a) = Some (VObj C_Builder fields) ->
  NativeKernelTrees.term_fits v -> fits_wide l -> fits_wide h ->
  assign true P (variables_at a) (appended xs (wrap_fields w s v l h)) = Some Q ->
  exists price endc result,
    S j <= endc /\ charged E result price /\
    (result = Normal (RVal VUnit) \/ exists err, result = Thrown err /\ NativeCxxLogic.only_allocation err) /\
    passage E price
      (Running (registering env d b ret) (registration_stack b K) (State P (S j)))
      (ends (wrap_answer env d b ret) (wrap_stack b K result)
        (State (wrap_state Q M result) endc) result).
Proof.
  intros E M N a term ty n f key d b ret K xs w s v l h fields env j ix t c P Q Get Ty Norm Obj Fit L H Store.
  assert (Pair : fetch P (at_cell b) = Some (range_value l h)).
  { unfold P,registration_cells. rewrite NativeCxxLogic.fetch_there by (change (b <> S (S b));lia).
    exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
  pose proof (register_hint E P n a term ty f key d b j (fun u => Leave (Leave (ret u)))
     (registration_stack b K) xs (S j) w s v l h Get Ty Norm Pair Fit L H) as Copy.
  assert (Time : S j <= c) by (unfold c,after;destruct (owns_storage _);lia).
  fold t c in Copy.
  destruct (refusal E t (S j)) as [err|] eqn:Failed.
  - exists (copy_request t (S j)),c,(Thrown err). split; [exact Time|].
    unfold refusal in Failed. unfold copy_request. destruct (owns_storage t) eqn:Heap; [|discriminate Failed].
    split; [serve_charge Failed; now left|].
    split; [right;exists err;exact (conj eq_refl (serve_kind _ _ _ _ _ Failed))|].
    unfold copy_request in Copy. rewrite Heap in Copy.
    refine (passage_join E _ _ _ [] _ Copy _). apply pass_drop,pass_drop,resting.
  - pose proof (append_variable E P Q a _ xs c (registration_stack b K)
      (fun _ => registered_wrap env d b ret) fields Get Obj Store) as Push.
    exists (copy_request t (S j) ++ append_request c xs),(S c),(push_answer E c xs).
    split; [lia|].
    unfold push_answer in *. destruct (serve E c 0 (variable_cost xs)) as [err|] eqn:Append.
    + split; [serve_charge Append; apply in_or_app;right;now left|].
      split; [right;exists err;exact (conj eq_refl (serve_kind _ _ _ _ _ Append))|].
      eapply (passage_join _ _ _ _ _ _ Copy). refine (passage_join E _ _ _ [] _ Push _).
      apply pass_drop,pass_drop,resting.
    + split; [intros e Bad;discriminate Bad|]. split; [now left|].
      exact (passage_join E _ _ _ _ _ Copy Push).
Qed.

(* On refusal both locals are unwound. On success the index remains
   live for the following terms.emplace and the builder has one more
   variable with the returned hints. *)
Theorem publish_wrap : forall E M n a term ty f key d b ret K w s v l h ds limits G r St e,
  let env := prepared_env a term ty n f key in let j := wrap_index b in
  let ix := rvars St in
  NativeCxxLogic.below b M -> NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M ty = Some (type_value w s) -> fetch M (at_cell f) = Some (norm_value v) ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits v -> fits_wide l -> fits_wide h ->
  exists price endc result N, j <= endc /\ charged E result price /\
    wrap_outcome a M N ds limits G r St w s v e result /\
    passage E price
      (Running (finite_ready env d b ret) (Automatic b::K) (State (range_cells M b l h) (S b)))
      (ends (wrap_answer env d b ret) (wrap_stack b K result)
        (State (wrap_heap N b l h ix result) endc) result).
Proof.
  intros * Below Builder Ty Norm OK Fit L H.
  destruct (wrap_cell a M w s v l h ds limits G r St e Builder OK Fit L H)
    as (xs & Get & Length & Max & Change).
  assert (Safe : (Z.of_nat (List.length xs) <= difference_max)%Z) by (rewrite Length;exact Max).
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Obj).
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj Below) as Small. change (a < b) in Small.
  assert (Read : fetch (range_cells M b l h) (variables_at a) = Some (variables xs)).
  { unfold range_cells. rewrite NativeCxxLogic.fetch_there by (change (a <> b);lia). exact Get. }
  pose proof (variable_test E _ n a term ty f key d b ret (Automatic b::K) xs (S b) Read Safe) as Decide.
  destruct (2^32 - 1 <? Z.of_nat (List.length xs))%Z eqn:Test.
  - exists (diagnostic_cost j warning),(diagnostic_clock E j warning),(range_error E j),M.
    pose proof (full_index E M n a term ty f key d b l h ret K) as Report.
    fold j in Report. unfold range_error,diagnostic_clock in *.
    destruct (serve E j 0 _) as [err|] eqn:Failed.
    + split; [lia|]. split; [serve_charge Failed;now left|].
      split; [exact (conj eq_refl (serve_kind _ _ _ _ _ Failed))|].
      exact (passage_join E [] _ _ _ _ Decide Report).
    + split; [lia|]. split; [intros err Bad;discriminate Bad|].
      split; [exact (conj eq_refl eq_refl)|].
      exact (passage_join E [] _ _ _ _ Decide Report).
  - apply Z.ltb_ge in Test.
    assert (Index : fits_index (List.length xs)) by (unfold fits_index;lia).
    pose proof (register_index E _ n a term ty f key d b ret (Automatic b::K) xs j Read Index) as Saved.
    rewrite Length in Saved,Index.
    destruct (Change Index) as (N & Store & Moved & After).
    set (P := registration_cells M b l h ix).
    set (Q := registration_cells N b l h ix).
    assert (Ext : NativeCxxLogic.extends M P).
    { unfold P,registration_cells,range_cells,wrap_index.
      do 2 (eapply NativeCxxLogic.extends_cons; [|exact Below|lia]). apply NativeCxxLogic.extends_refl. }
    assert (Put : assign true P (variables_at a) (appended xs (wrap_fields w s v l h)) = Some Q).
    { unfold P,Q,registration_cells,range_cells.
      apply NativeCxxLogic.assign_there; [change (a <> S (S b));lia|].
      apply NativeCxxLogic.assign_there; [change (a <> b);lia|].
      exact Store. }
    assert (Written : P = registration_cells M b l h (List.length xs)) by (rewrite Length;reflexivity).
    assert (Result : Q = registration_cells N b l h (List.length xs)) by (rewrite Length;reflexivity).
    rewrite Written,Result in Put. rewrite Written in Ext.
    destruct (variable_stored E M N a term ty n f key d b ret K xs w s v l h fields
      (NativeCxxLogic.fetch_extends _ _ _ _ Get Ext)
      (NativeCxxLogic.fetch_extends _ _ _ _ Ty Ext)
      (NativeCxxLogic.fetch_extends _ _ _ _ Norm Ext)
      (NativeCxxLogic.fetch_extends _ _ _ _ Obj Ext) Fit L H Put)
       as (price & endc & result & Later & Charge & Outcome & Steps).
    rewrite Length in Steps.
    exists price,endc,result,(wrap_state N M result). split; [lia|]. split; [exact Charge|].
    destruct Outcome as [-> | (err & -> & Kind)].
    + split; [exact (conj Index (conj Moved (conj After (ex_intro _ _ Store))))|].
      exact (passage_join E [] _ _ _ _ Decide (passage_join E [] _ _ _ _ Saved Steps)).
    + split; [exact (conj eq_refl Kind)|].
      exact (passage_join E [] _ _ _ _ Decide (passage_join E [] _ _ _ _ Saved Steps)).
Qed.
