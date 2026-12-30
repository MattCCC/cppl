From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxSemantics
  NativeCxxMachine NativeCxxPlatform NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelLinearState NativeKernelOrderedTable NativeUnrTarget NativeUnrMachine NativeUnrLibrary
  NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers NativeUnrPlatforms
  NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableTree NativeUnrTablePickedHost
  NativeUnrTablePicks NativeUnrTableStored NativeUnrTableOrigin NativeUnrTableOwnership
  NativeUnrTableBufferFrame NativeUnrTableProjection NativeUnrTableStorage NativeUnrTableRouting NativeUnrTableAgreement
  NativeUnrTableClientPath NativeUnrTableAlive NativeUnrTableReceivers NativeUnrTableRowAccess
  NativeUnrTableSumRequest NativeUnrTableRequests NativeUnrTableRevisit.
From CppL Require NativeCxxLogic NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferSource.
From CppL Require Import NativeUnrTableNaturalInsert NativeUnrTableRegistrationInput
  NativeUnrTableRegistrationFlow NativeUnrTableRegistrationHost NativeUnrTableSites
  NativeUnrTableSubtractReference NativeUnrTableSubtractText NativeUnrTableInitialBuilder
  NativeUnrTableConstraintReturn NativeUnrTableArguments NativeUnrTableCacheMiss.
From CppL Require Import NativeUnrTableAddressPath NativeUnrBufferJoin NativeUnrBufferStoreSites
  NativeUnrTableBuilderFrame NativeUnrTableSumCalls NativeUnrTableBirth.
From CppL Require NativeCxxHeapLogic NativeUnrBufferEvidence NativeUnrTableBuilder NativeUnrOpaque
  NativeUnrTableCacheTag NativeUnrTableCombination.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Local Abbreviation runs := (walk NativeUnrTableRouting.point event NativeUnrTableRouting.stepP).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
From CppL Require Import NativeUnrTableExpressionFrame NativeUnrTableSave NativeUnrTableCopiedRows
  NativeUnrTablePickedHost NativeUnrTableSearch NativeUnrTableLogic.
From CppL Require NativeUnrTablePosted.
Local Abbreviation body := (walk segment event segment_step).

From CppL Require Import NativeUnrTableBuildPrefix NativeUnrTableBuildPrefixKey NativeUnrTableBuildPrefixFlow
  NativeUnrTableBuildPoly NativeUnrTableBuilderFrame NativeUnrTableValuesReceipt NativeUnrTableValuesDispatch
  NativeUnrTableCacheRegions NativeUnrTableLimitReturn NativeUnrTableSubtractResult NativeUnrTableAllocation
  NativeUnrTableCache NativeUnrTablePathRecurse NativeUnrTableBuildRead NativeUnrTableRegistrationConstrain.
From CppL Require NativeUnrTableRecorded NativeUnrTableCallbacks NativeUnrTableValuesClient
  NativeKernelLinearMembers NativeUnrBufferAgreement.
Import BodySteps.
Local Opaque NativeUnrMarks.given_here NativeUnrMarks.table_here NativeUnrMarks.table_entry.
From CppL Require Import NativeUnrTableCompared NativeUnrTableValuesPhysical NativeUnrTablePathFind
  NativeUnrTableRegistrationNext NativeUnrTablePathMove NativeUnrTablePathEmplace NativeUnrTableCallbacks.
From CppL Require NativeUnrTableCombination NativeUnrTableCacheTag NativeUnrTablePathCoverage NativeKernelLinearValues.

From CppL Require Import NativeUnrTableLastCache NativeUnrTableSecured NativeUnrTableCacheTag
  NativeUnrTableBuildReturn NativeUnrTableBuildMonomials NativeUnrTableLiteralReturn.
From CppL Require NativeUnrTableVariableState NativeKernelLinear NativeKernelLinearConstraints.
Local Abbreviation host_walk := (walk B.point event non_table_step).
From CppL Require Import NativeUnrTableVariableState NativeUnrTableFactorReturn.
From CppL Require NativeUnrTablePathValue NativeKernelLinearMembers NativeUnrTableVariableLayout
  NativeUnrTableFreshTerms NativeUnrTablePathMove NativeKernelLinearSteps Normalize Linear.
From CppL Require Import NativeUnrTableBuildWrapRange NativeUnrTableBuildWrapTail
  NativeUnrTableBuildBounded NativeUnrTableRangeSteps NativeUnrTableBuildWrapTools NativeUnrTableBuildWrapRow
  NativeUnrTableConstraintRange NativeUnrTableRegistrationTerms NativeUnrTableScaleText
  NativeUnrTableSubtractRange NativeUnrTableBuildWrapProduct NativeUnrTableBuildWrapSums.
From CppL Require NativeUnrSource NativeUnrMarks NativeUnrTableInsert.
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.declared_class.
From CppL Require Import NativeUnrTableBuildWrapEnd NativeUnrTableBuildWrapInsert NativeUnrTableBuildPush
  NativeUnrTableBuildRecord NativeUnrTablePathWrapTerm NativeUnrTableBuildPrefixExit NativeUnrTableFactorSave.
From CppL Require NativeUnrTablePathWrapText NativeKernelTrees.
Local Abbreviation neg_mod := NativeUnrTablePathWrapText.negative_modulus.

Lemma wrap_link : forall R d g ix w b M c x amount env ret,
  let ps := [(0,amount)] in let q := at_cell (wrap_index b) in
  let cmd := wrap_table env d b ret w in
  lookup (S d) M = Some (Cell g (enc_expression ps x)) ->
  fetch M q = Some (V_index ix) -> fits_index ix -> NativeKernelLinear.machine_width w ->
  stored_terms R (S d) ps ->
  linked R M c (memory (space R)) cmd.
Proof.
  intros * Get Key Index Width (slot & tag & t & Addr & Stored & Rows).
  assert (Keyed : keyed_by t [0]).
  { split;[unfold indexed;now rewrite Rows|]. split.
    - constructor;constructor.
    - constructor;[unfold fits_index;cbn;lia|constructor]. }
  pose proof (NativeUnrTablePathWrapText.negative_modulus_fits _ Width) as Wide.
  refine (AtNumericInsert R M c _ T_terms slot tag t [0] g (terms (S d)) q ix 137
    [RVal (V_wide (neg_mod w))] (V_wide (neg_mod w)) (V_wide (neg_mod w)) _
    Addr eq_refl eq_refl Stored Keyed _ _ Key Index (reduced_arguments _ true _ Wide) (wide_coerces _ Wide)).
  - rewrite Rows. exists (enc_expression ps x). split;[exact Get|]. split;[now left|reflexivity].
  - split;[reflexivity|]. constructor;[eexists;reflexivity|constructor].
Qed.

Definition wrap_request i init es z a own M n term ty f key d F w s poly amount :=
  let env := prepared_env a term ty n f key in let K := expression_stack d F in
  let ret := after_range env (prepared_exit n) d in
  let ps := [(0,amount)] in let x := Linear.centered w (snd poly) in
  let P := expression_cells M d w s poly 1 ps x in
  (exists tau b, past_result i init es z tau own (fun v => prepared_exit n (CReturn v)) F (State M b)
     (Normal (diagnostic_value NativeUnrTablePathMove.full_message))) \/
  scalar_raised i init es z own M n F \/
  exists tau b lo hi pre data site e rest h c N ds limits G St v,
    let ix := List.length (Linear.svars St) in
    let cmd := wrap_table env d b ret w in let J := registration_stack b K in
    let L := registration_cells N b lo hi ix in let start := at_host i tau own h cmd J in
    let y := (data,(A.outside false site start,0)) in
    es = pre ++ e :: rest /\ runs (initial i init) pre y /\ runs y (e::rest) z /\
    client_at i start (tau,Running cmd J (State L c)) /\
    S d < b /\ 0 < ix /\ fits_index ix /\ NativeKernelLinear.machine_width w /\
    lookup (S d) L = Some (Cell 1 (enc_expression ps x)) /\
    NativeKernelLinearMembers.moved a P N /\
    NativeKernelLinear.builder_at N a ds limits G (Nat.pred fuel_bound)
      (with_wrap St w s v (Linear.mkE ps x)) /\
    stored_terms (fst data) (S d) ps.

Lemma register_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall a own M n term ty f key d F w s poly amount rho held mem op J,
  calling (snd z) = Some (at_host i rho held mem op J) ->
  a < d -> NativeCxxLogic.below d M -> fetch M ty = Some (type_value w s) -> root ty <> a ->
  Syntax.int_ty_ok w s = true -> w <> 0 -> registered_factor a M ->
  NativeUnrTableFreshTerms.normalized_slot f M ->
  wrap_returned i init es z a own M n term ty f key d F w s poly amount ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  wrap_request i init es z a own M n term ty f key d F w s poly amount.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Low Small Ty Other OK Nonzero
    (ds & limits & G & St & Builder & Index) (v & Fits & Norm)
    (tau & b & lo & hi & pre & data & site & suffix & saved & Cut & Beg & Tail & At & Fresh & Lo & Hi & Table).
  set (env := prepared_env a term ty n f key) in *.
  set (K := expression_stack d F) in *.
  set (ret := after_range env (prepared_exit n) d) in *.
  set (ps := [(0,amount)]) in *.
  set (x := Linear.centered w (snd poly)) in *.
  set (P := expression_cells M d w s poly 1 ps x) in *.
  set (dest := at_host i rho held mem op J) in *.
  set (start := finite_ready env d b ret).
  set (B := range_cells P b lo hi).
  set (L := Automatic b :: K).
  destruct (expression_builder M a d ds limits G _ St ty w s poly 1 ps x Small Builder Ty)
    as [Model Read].
  assert (Below : NativeCxxLogic.below b P).
  { unfold P,expression_cells. do 2 (apply NativeCxxLogic.below_cons;[|lia]).
    exact (NativeCxxLogic.below_later d b M Small ltac:(lia)). }
  assert (Value : fetch P (at_cell f) = Some (norm_value v)).
  { pose proof (NativeCxxLogic.fetch_root _ _ _ _ Norm Small) as EarlierF.
    unfold P,expression_cells. rewrite !NativeCxxLogic.fetch_there by lia. exact Norm. }
  destruct (publish_wrap (actual i) P n a term ty f key d b ret K w s v lo hi ds limits G _ St
    (Linear.mkE ps x) Below Model Read Value OK Fits Lo Hi) as (price & endc & result & N & Time & _ & Outcome & Steps).
  assert (Initial : past_result i init es z tau own (fun _ => start) L (State B (S b)) (Normal (RVal VUnit))).
  { eexists pre,_,suffix,site,saved. split;[exact Cut|]. split;[exact Beg|].
    exact (conj Tail (conj eq_refl At)). }
  destruct result as [answer|err].
  2: { destruct Outcome as [-> Raised]. right. right. left. exists tau,endc,err. split;[exact Raised|].
       refine (advance_result i init es z tau own (fun _ => start) L B (S b) (Normal (RVal VUnit))
         _ _ _ _ price dest End Initial _).
       rewrite <- (app_nil_r price). refine (passage_join _ price _ _ [] _ Steps _). apply pass_drop. apply pass_drop. apply resting. }
  destruct (normal_publication _ _ _ _ _ _ _ _ _ _ _ _ _ Outcome) as [->|[-> ->]].
  2: { right. left. exists tau,endc.
       refine (advance_result i init es z tau own (fun _ => start) L B (S b) (Normal (RVal VUnit))
         _ _ _ _ price dest End Initial _).
       rewrite <- (app_nil_r price). refine (passage_join _ price _ _ [] _ Steps _). apply pass_leave. apply pass_leave. apply resting. }
  destruct Outcome as (Valid & Move & Published & _).
  set (ix := List.length (Linear.svars St)) in *.
  set (U := registration_cells N b lo hi ix).
  set (C := registration_stack b K).
  set (cmd := wrap_table env d b ret w).
  assert (Width : NativeKernelLinear.machine_width w).
  { unfold NativeKernelLinear.machine_width. unfold Syntax.int_ty_ok in OK.
    rewrite (proj2 (Nat.eqb_neq w 0) Nonzero),Bool.andb_false_l,Bool.orb_false_r in OK.
    apply andb_true_iff in OK as [Left Right]. apply Nat.leb_le in Left,Right. lia. }
  assert (TypeAt : fetch U ty = Some (type_value w s)).
  { pose proof (NativeCxxLogic.fetch_root _ _ _ _ Read Below).
    unfold U,registration_cells,range_cells,wrap_index. rewrite !NativeCxxLogic.fetch_there by lia.
    destruct Move as [cl ->]. unfold fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Other. exact Read. }
  assert (Prev : lookup (S d) B = Some (Cell 1 (enc_expression ps x))).
  { unfold B,range_cells. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
  assert (Get : lookup (S d) U = Some (Cell 1 (enc_expression ps x))).
  { unfold U,registration_cells,range_cells,wrap_index. rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia.
    destruct Move as [cl ->]. rewrite NativeCxxHeapLogic.lookup_update_other by lia.
    apply NativeCxxHeapLogic.lookup_cons_eq. }
  destruct (follow_terms _ _ _ _ Ready Ow Fit Earlier Prior pre data site suffix tau own saved L B (S b)
    (S d) 1 _ ps x start cmd C U (S endc) (price ++ []) dest Cut Beg Tail End At Prev Get Table
    (passage_join _ price _ _ [] _ Steps (wrap_operand _ U n a term ty f key d b ret C endc w s TypeAt Width)))
    as (prefix & r & post & live & Split & Before & Keep & Seen & Stored).
  destruct post as [|e rest].
  - set (last := at_host i tau own live cmd C) in *.
    assert (Eq : (r,(A.outside false site last,0)) = z) by now inversion Keep.
    assert (Same : Some dest = Some last) by (rewrite <- End,<- Eq;reflexivity).
    unfold dest,last in Same. injection Same as Rho Op Stack Held Mem. subst rho op J held mem.
    left. left. left. rewrite <- Eq. unfold local_attachment,cmd,wrap_table,reduced_call.
    rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ Seen). intros.
    exact (wrap_link (fst r) d 1 ix w b U (S endc) x amount env ret Get
      (NativeCxxLogic.fetch_here _ _ _ [] _) Valid Width Stored).
  - right. right. right. exists tau,b,lo,hi,prefix,r,site,e,rest,live,(S endc),N,ds,limits,G,St,v.
    split;[exact Split|]. split;[exact Before|]. split;[exact Keep|]. split;[exact Seen|].
    split;[exact Fresh|]. split;[exact Index|]. split;[exact Valid|]. split;[exact Width|].
    exact (conj Get (conj Move (conj Published Stored))).
Qed.

Definition registered_cache i init es z a own U n term ty f key d F w s poly amount :=
  wrapped_cache i init es z a own U n term ty f key d F w s poly amount /\
  wrap_request i init es z a own U n term ty f key d F w s poly amount.

Lemma selection_registered : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall tau own k K ty q n f idx b sf cv result yes no w s parts M T,
  NativeUnrTableFreshTerms.normalized_site i init es a n k K ty w s parts ->
  after_selection i init es z a tau own k K ty q n f idx b sf cv result yes no w s parts M T ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  cache_selection_with i init es z (src held mem) a (registered_cache i init es z a) tau own k K ty w s parts.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Site Selection.
  pose (access := fun d j addr U => save_input a d j U w s /\ registered_factor a U /\
     NativeUnrTableFreshTerms.normalized_slot addr U).
  destruct (selected_from _ _ _ _ Ready Ow Fit Earlier Prior a tau own k K ty q n f idx b sf cv result
    yes no w s parts M T rho held mem op J End (proj1 Site) NativeUnrTableFreshTerms.normalized_slot access
    (or_intror (conj Site (fun _ _ _ _ Saved Reg Norm => conj Saved (conj Reg Norm)))) Selection)
    as [Done|Later];[now left|].
  refine (written_with i init es z a Ready Ow Fit Earlier Prior tau own k K ty w s parts
    rho held mem op J End Path access (registered_cache i init es z a) (fun _ _ _ _ H => proj1 H) _ Later).
  intros U count term addr key d F poly amount (Input & Reg & Norm) Low Other Read Valid Width Wide Item.
  pose proof (proj1 (proj2 Input)) as Small.
  destruct (wrap_in_run i init es z Ready Ow Fit Earlier Prior a own U count term ty addr key d F w s
    poly amount rho held mem op J End Low Small Read Valid Width Wide Reg Item)
    as [Now|After];[now left|].
  destruct (register_in_run i init es z Ready Ow Fit Earlier Prior a own U count term ty addr key d F w s
    poly amount rho held mem op J End Low Small Read Other Valid Width Reg Norm After)
    as [Now|Write];[now left|right;exact (conj (conj Item After) Write)].
Qed.

Definition after_wrap_registration i init es z state a :=
  registration_result (cache_selection_with i init es z state a (registered_cache i init es z a)) i init es z a.
