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
From CppL Require Import NativeUnrTableBuildWrapBound NativeUnrTableRegistrationBound NativeUnrTablePathSingleton
  NativeUnrTableRegionUpdate NativeUnrTableSubtractBridge NativeUnrTableBuildLimitText.
From CppL Require NativeUnrTableStack NativeUnrTableBuildWrapBound.
From CppL Require NativeUnrTablePathRepeat NativeKernelSubtractDiagnostic.
From CppL Require Import NativeUnrTableBuildNegated NativeUnrTableScaleProduct.

Lemma first_key : forall t amount, rows t = enc_terms [(0,amount)] -> keyed_by t [0].
Proof.
  intros * Rows. split;[unfold indexed;now rewrite Rows|]. split.
  - constructor;constructor.
  - constructor;[unfold fits_index;cbn;lia|constructor].
Qed.

Lemma wrap_link : forall R d g ix w b M c x amount env ret,
  let ps := [(0,amount)] in let q := at_cell (wrap_index b) in
  let cmd := wrap_table env d b ret w in
  lookup (S d) M = Some (Cell g (enc_expression ps x)) ->
  fetch M q = Some (V_index ix) -> fits_index ix -> NativeKernelLinear.machine_width w ->
  stored_terms R (S d) ps ->
  linked R M c (memory (space R)) cmd.
Proof.
  intros * Get Key Index Width (slot & tag & t & Addr & Stored & Rows).
  pose proof (first_key _ _ Rows) as Keyed.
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

Lemma appended_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data site e rest tau own h K M c d w s poly g ps x b lo hi ix env ret dest,
  let L := wrap_frame M d w s poly g ps x b lo hi ix in
  let cmd := wrap_table env d b ret w in let k := fun _ : rv => wrap_bound env d b ret in
  let first := at_host i tau own h cmd K in let y := (data,(A.outside false site first,0)) in
  es = prefix ++ e :: rest -> runs (initial i init) prefix y -> runs y (e::rest) z ->
  calling (snd z) = Some dest -> client_at i first (tau,Running cmd K (State L c)) ->
  S d < b -> NativeKernelLinear.machine_width w -> fits_index ix ->
  Forall (fun n => n < ix) (map fst ps) ->
  (forall t, rows t = enc_terms ps -> keyed_by t (map fst ps)) ->
  stored_terms (fst data) (S d) ps ->
  exists fs r post out saved result g',
    let ys := reduced_rows ps ix (neg_mod w) result in
    let N := wrap_frame M d w s poly g' ys x b lo hi ix in
    let back := response_point (actual i) tau own saved k K result 0 in
    e :: rest = fs ++ post /\ runs y fs r /\ runs r post z /\
    snd r = (A.outside false out back,0) /\ client_at i back (tau,ends k K (State N (S c)) result) /\
    stored_terms (fst (fst r)) (S d) ys /\
    NativeUnrTableStack.charged (actual i) result (requests fs) /\
    requests fs = [(c,0,[Row (i_key T_terms) (i_value T_terms)])] /\
    serve (actual i) c 0 [Row (i_key T_terms) (i_value T_terms)] = match result with Thrown err => Some err | Normal _ => None end.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End At Fresh Width Index Below Ordered
    (slot & tag & t & Addr & Stored & Rows).
  set (q := at_cell (wrap_index b)).
  set (p := terms (S d)).
  set (arg := RVal (V_wide (neg_mod w))).
  assert (Call : calling (snd y) = Some first) by reflexivity.
  destruct (prior_link (storage_at_launch launched_cache) _ _ _ Ready Ow Fit Earlier Prior
    prefix data (snd y) tau own h K 137 [RLoc p;RLoc q;arg] k
    ltac:(rewrite Cut,length_app;cbn [List.length];lia) Beg Call) as (pi & Past & View & _).
  rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At) in View.
  assert (Map : map_at T_terms (rows t) g (State L c) p).
  { rewrite Rows. exists (enc_expression ps x). split;[|split;[now left|reflexivity]].
    change (lookup (S d) L = Some (Cell g (enc_expression ps x))). unfold L,wrap_frame,registration_cells,range_cells,wrap_index.
    rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
  destruct (member_until _ _ _ _ _ _ Tail Call End)
    as (from & fs & r & post & out & back & num & Found & Split & Head & Rest & Text & Back & Save & Done & Time).
  specialize (Time (NativeUnrTablePosted.put_mode i tau own h k K L c 137 p [RLoc q;arg]
    T_terms (rows t) View (map_fetch _ _ _ _ _ Map))). subst num.
  pose proof (located_at (fst data) (actual i) tau own h 137 [RLoc p;RLoc q;arg] k K
    p slot from eq_refl Addr Found) as Located.
  pose proof (proj2 (numbered_run _ _ _ _ _ Beg)) as Small.
  rewrite Located in Text.
  destruct (space (fst data)) as [D m] eqn:Heap.
  set (stored := HStore (State [] c) (State L c) (State D m) (calls (fst data)) (claims (fst data))).
  assert (Natural : natural_table T_terms stored slot tag t (map fst ps)).
  { split;[reflexivity|]. split;[reflexivity|]. split;[exact Stored|]. exact (conj (Ordered t Rows) Small). }
  assert (Own : own_object p) by (split;[reflexivity|constructor;[eexists;reflexivity|constructor]]).
  assert (Key : fetch L q = Some (V_index ix)) by exact (NativeCxxLogic.fetch_here _ _ _ [] _).
  pose proof (NativeUnrTablePathWrapText.negative_modulus_fits _ Width) as Wide.
  destruct (insert_segment i (turn (actual i)) (local_store from) T_terms tau own h k K L c D m
    (calls (fst data)) (claims (fst data)) slot tag t (map fst ps) g p q ix 137 [arg]
    (V_wide (neg_mod w)) (V_wide (neg_mod w)) Natural Map Own Key Index
    (reduced_arguments _ true _ Wide) (wide_coerces _ Wide) At)
    as (full & physical & events & steps & ns & saved & N & endc & result & t' & keys & stamp &
      Walk & _ & _ & Alike & _ & _ & _ & _ & Clock & _ & Charge & _ & Seen & New & Field & Written & Body & Put & _).
  destruct (NativeUnrTableRecorded.one_receipt _ _ _ Text eq_refl _ _ Walk eq_refl) as [Length Same].
  injection Same as -> ->.
  destruct (NativeUnrTablePathWrapTerm.reduced_append _ stored _ _ ps _ _ _ _ _ _ _ _
    Stored (proj1 (proj2 (proj2 New))) Rows Below Alike Put) as (Spent & Tick & WrittenRows).
  assert (Cost : endc = S c) by exact (eq_trans (eq_sym Clock) Tick). clear Clock. subst endc.
  pose proof (wrap_replaced M d w s poly g ps x b lo hi ix _ _ _ _ _ _ _ _ Fresh Written Field WrittenRows)
    as Change. subst N.
  pose proof (closed_term _ _ _ _ _ _ Body) as Exit.
  pose proof (truns_questions _ _ _ _ _ _ Exit) as Bill. rewrite Spent in Bill.
  eexists fs,r,post,_,(NativeUnrTableCallbacks.at_clock saved (S c)),result,stamp.
  split;[exact Split|]. split;[exact Head|]. split;[exact Rest|].
  split;[rewrite Back;destruct result;reflexivity|]. split;[exact Seen|]. split.
  - rewrite Save. exists slot,tag,t'. exact (conj Addr (conj (proj1 (proj2 (proj2 New))) WrittenRows)).
  - rewrite Length. split;[exact Charge|]. split;[exact Bill|].
    destruct Put as (_ & _ & _ & _ & j & [(u & _ & _ & Empty & _)|(_ & _ & _ & Result)]).
    + rewrite Spent in Empty. discriminate.
    + cbn [next client] in Result.
      destruct (serve (actual i) c 0 [Row (i_key T_terms) (i_value T_terms)]) as [err|].
      * destruct Result as [-> _]. destruct result;[contradiction|]. now f_equal.
      * destruct Result as [-> _]. destruct result;[reflexivity|contradiction].
Qed.
Definition wrap_continues i b J K ret k :=
  forall N l h' j m, let V := registration_cells N b l h' j in
  passage (actual i) [] (Running (k (accepted VUnit)) J (State V m))
    (Running (ret CNext) K (State N (S m))) /\
  forall msg, msg <> "" ->
  passage (actual i) (NativeUnrTablePathRepeat.diagnostic_cost (S m) msg)
    (Running (k (rejected (NativeKernelSubtractDiagnostic.malformed msg))) J (State V m))
    (step_finish ret K (State N (S (S m))) (wrap_exception (actual i) m msg)).


Definition wrap_received i init es z a own M n term ty f key d F w s poly amount :=
  let env := prepared_env a term ty n f key in let K := expression_stack d F in
  let ret := after_range env (prepared_exit n) d in
  let ps := [(0,amount)] in let x := Linear.centered w (snd poly) in
  (exists tau b, past_result i init es z tau own (fun v => prepared_exit n (CReturn v)) F (State M b)
     (Normal (diagnostic_value NativeUnrTablePathMove.full_message))) \/
  scalar_raised i init es z own M n F \/
  exists cl, let U := update a cl M in
    scalar_raised i init es z own U n F \/
    exists tau b lo hi pre data site rest h c ds limits G St v g k,
      let ix := List.length (Linear.svars St) in
      let ys := ps ++ [(ix,neg_mod w)] in
      let L := wrap_frame U d w s poly g ys x b lo hi ix in
      let J := registration_stack b K in
      let cmd := limit_call a (at_cell (S d)) ty k in
      let start := at_host i tau own h cmd J in
      let y := (data,(A.outside false site start,0)) in
      es = pre ++ rest /\ runs (initial i init) pre y /\ runs y rest z /\
      client_at i start (tau,Running cmd J (State L c)) /\
      S d < b /\ 0 < ix /\ fits_index ix /\ NativeKernelLinear.machine_width w /\
      NativeKernelLinear.builder_at U a ds limits G (Nat.pred fuel_bound)
        (with_wrap St w s v (Linear.mkE ps x)) /\
      stored_terms (fst data) (S d) ys /\
      wrap_continues i b J K ret k.

Lemma wrap_reply : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall a own M n term ty f key d F w s poly amount dest,
  calling (snd z) = Some dest -> a < d ->
  wrap_request i init es z a own M n term ty f key d F w s poly amount ->
  wrap_received i init es z a own M n term ty f key d F w s poly amount.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Low [Full|[Raised|Ask]].
  - now left.
  - right;now left.
  - right;right.
    destruct Ask as (tau & b & lo & hi & pre & data & site & e & rest & h & c & N & ds & limits &
      G & St & v & Cut & Beg & Tail & At & Fresh & Index & Valid & Width & Get & Move & Published & Source).
    set (env := prepared_env a term ty n f key) in *.
    set (K := expression_stack d F) in *.
    set (ret := after_range env (prepared_exit n) d) in *.
    set (ps := [(0,amount)]) in *.
    set (x := Linear.centered w (snd poly)) in *.
    set (J := registration_stack b K) in *.
    set (ix := List.length (Linear.svars St)) in *.
    destruct Move as [cl Change]. exists cl.
    set (U := update a cl M).
    assert (Base : N = expression_cells U d w s poly 1 ps x).
    { rewrite Change. unfold expression_cells. rewrite !NativeCxxHeapLogic.update_cons_ne by lia. reflexivity. }
    rewrite Base in At,Published. unfold expression_cells in Published.
    pose proof (NativeKernelLinearConstraints.builder_at_pop _ _ _ _ _ _ _ _ _
      (NativeKernelLinearConstraints.builder_at_pop _ _ _ _ _ _ _ _ _ Published ltac:(lia)) Low) as Model.
    destruct (appended_in_run _ _ _ _ Ready Ow Fit Earlier Prior pre data site e rest tau own h
      J U c d w s poly 1 ps x b lo hi ix env ret dest Cut Beg Tail End At Fresh Width Valid
      (@Forall_cons nat (fun j => j < ix) 0 [] Index (Forall_nil _)) (fun t => first_key t amount) Source)
      as (fs & r & post & out & saved & result & g & Split & Head & Rest & Back & Seen & Stored & Bill & Cost & Serve).
    assert (Total : es = (pre ++ fs) ++ post) by now rewrite Cut,Split,app_assoc.
    pose proof (routed_join _ _ _ _ _ Beg Head) as Before.
    destruct result as [answer|err].
    2: { left. exists tau,(S c),err. split;[exact (serve_kind _ _ _ _ _ Serve)|].
         refine (advance_result i init es z tau own (fun _ => wrap_bound env d b ret) J _ (S c)
           (Thrown err) _ _ _ _ [] dest End _ _).
         - exists (pre ++ fs),r,post,out,saved. exact (conj Total (conj Before (conj Rest (conj Back Seen)))).
         - do 4 apply pass_drop. apply resting. }
    right. set (ys := ps ++ [(ix,neg_mod w)]).
    set (L := wrap_frame U d w s poly g ys x b lo hi ix).
    destruct (builder_arranged _ _ _ _ _ _ _ Model) as (gen & H & cs & Old).
    assert (Cur : lookup a L = Some (Cell gen (around H cs))).
    { unfold L,wrap_frame,registration_cells,range_cells,expression_cells,wrap_index.
      now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. }
    destruct (NativeUnrTableBuildWrapBound.bound_body (actual i) L n a term ty f key d b ret K (S c)
      H gen cs Cur) as (k & Start & After).
    assert (Field : lookup (S d) L = Some (Cell g (enc_expression ys x))).
    { unfold L,wrap_frame,registration_cells,range_cells,wrap_index.
      rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
    destruct r as [data1 point]. cbn [snd] in Back. subst point.
    destruct (follow_terms _ _ _ _ Ready Ow Fit Earlier Prior (pre ++ fs) data1 out post tau own saved
      J L (S c) (S d) g _ ys x (wrap_bound env d b ret) (limit_call a (at_cell (S d)) ty k)
      J L (S c) [] dest Total Before Rest End Seen Field Field Stored Start)
      as (prefix & data2 & suffix & live & Eq & First & Last & Client & Table).
    exists tau,b,lo,hi,prefix,data2,out,suffix,live,(S c),ds,limits,G,St,v,g,k.
    split;[exact Eq|]. split;[exact First|]. split;[exact Last|]. split;[exact Client|].
    split;[exact Fresh|]. split;[exact Index|]. split;[exact Valid|]. split;[exact Width|].
    exact (conj Model (conj Table After)).
Qed.

Definition negative_stack n a q ty k K :=
  scale_stack n negated_return (Caller (below_entry a q ty) :: Caller k :: K).

Lemma limit_scan : forall E a M c f ty k J ps x g w s,
  let q := at_cell f in let p := terms f in let n := S c in
  let L := working (S n) (factor_memory n (-1) M) 0 [] 0 in
  let F := negative_stack n a q ty k J in
  let first := scan_begin p (List.length (enc_terms ps)) (scale_body (S n) n q) (scale_ret n q) in
  f < c -> lookup f M = Some (Cell g (enc_expression ps x)) ->
  fetch M ty = Some (type_value w s) -> Syntax.int_ty_ok w s = true -> w <> 0 ->
  passage E [] (Running (limit_call a q ty k) J (State M c)) (Running first F (State L (S (S n)))).
Proof.
  intros * Fresh Field Ty Width Nonzero. destruct w as [|w];[contradiction|].
  assert (Get : fetch M q = Some (enc_expression ps x)).
  { unfold q,fetch. cbn [at_cell root]. now rewrite Field. }
  refine (passage_join E [] _ _ [] _ (limit_start E M c a q ty w s ps x k J Get Ty Width) _).
  refine (passage_join E [] _ _ [] _ (negate_entry E M c q ps x (below_entry a q ty) (Caller k::J) Get) _).
  refine (passage_join E [] _ _ [] _ (begin_scale E M n q ps x (RVal (V_wide (-1))) (KI 128) (-1)
    negated_return (Caller (below_entry a q ty)::Caller k::J) Get eq_refl _) _).
  - unfold fits_wide;cbn;lia.
  - assert (Rows : fetch L p = Some (map_value T_terms (enc_terms ps))).
    { unfold L,working,factor_memory. do 2 rewrite NativeCxxLogic.fetch_there by (change (root p) with f;unfold n;lia).
      eapply NativeCxxLogic.fetch_member;[exact Get|reflexivity]. }
    destruct range_marks as (Here & _ & First & Past & Star & Next).
    unfold scale_range,scale_terms,NativeUnrSource.range_from. rewrite Here,First,Past,Star,Next.
    cbn [sequel load]. eapply pass_load;[exact Rows|reflexivity|reflexivity|apply resting].
Qed.

Definition limit_item i init es z a M c f ty k J ps tau own g :=
  let q := at_cell f in let n := S c in
  let L := working (S n) (factor_memory n (-1) M) 0 [] 0 in
  let F := negative_stack n a q ty k J in
  let item := scan_item (terms f) g (Nat.pred (List.length (enc_terms ps)))
    (scale_body (S n) n q) (scale_ret n q) in
  exists pre y suffix out saved, let start := at_host i tau own saved item F in
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    snd y = (A.outside false out start,0) /\
    client_at i start (tau,Running item F (State L (S (S n)))) /\
    stored_terms (fst (fst y)) f ps.

Lemma limit_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data site post tau own h K M c a f ty k g ix v more x w s rho held mem cmd J,
  let ps := (ix,v)::more in
  let call := limit_call a (at_cell f) ty k in
  let first := at_host i tau own h call K in let y := (data,(A.outside false site first,0)) in
  let dest := at_host i rho held mem cmd J in
  es = prefix ++ post -> runs (initial i init) prefix y -> runs y post z ->
  calling (snd z) = Some dest -> client_at i first (tau,Running call K (State M c)) ->
  lookup f M = Some (Cell g (enc_expression ps x)) -> stored_terms (fst data) f ps ->
  fetch M ty = Some (type_value w s) -> Syntax.int_ty_ok w s = true -> w <> 0 ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  limit_item i init es z a M c f ty k K ps tau own g.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End At Field Table Ty Valid Width.
  pose proof (running_below _ _ _ _ _ _ _ _ At _ _ Field) as Fresh.
  pose proof (limit_scan (actual i) a M c f ty k K ps x g w s Fresh Field Ty Valid Width) as Steps.
  set (q := at_cell f). set (n := S c).
  set (L := working (S n) (factor_memory n (-1) M) 0 [] 0).
  set (F := negative_stack n a q ty k K).
  set (op := scan_begin (terms f) (List.length (enc_terms ps)) (scale_body (S n) n q) (scale_ret n q)).
  assert (Kept : lookup f L = Some (Cell g (enc_expression ps x))).
  { unfold L,working,factor_memory,n. now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. }
  destruct (follow_terms _ _ _ _ Ready Ow Fit Earlier Prior prefix data site post tau own h K M c
    f g _ ps x call op F L (S (S n)) [] dest Cut Beg Tail End At Field Kept Table Steps)
    as (pre & r & suffix & saved & Split & Start & Path & Seen & Stored).
  assert (Map : map_at T_terms (enc_terms ps) g (State L (S (S n))) (terms f)).
  { exists (enc_expression ps x). split;[exact Kept|]. split;[now left|reflexivity]. }
  exact (first_in_run i init es z Ready Ow Fit Earlier Prior pre (r,(A.outside false site
    (at_host i tau own saved op F),0)) suffix tau own saved F L (S (S n)) f g ix v more
    (scale_body (S n) n q) (scale_ret n q) rho held mem cmd J Split Start Path eq_refl End
    (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ Seen) Map Stored).
Qed.

Definition wrap_scan i init es z a own M n term ty f key d F w s poly amount :=
  let env := prepared_env a term ty n f key in let K := expression_stack d F in
  let ret := after_range env (prepared_exit n) d in
  let ps := [(0,amount)] in let x := Linear.centered w (snd poly) in
  (exists tau b, past_result i init es z tau own (fun v => prepared_exit n (CReturn v)) F (State M b)
     (Normal (diagnostic_value NativeUnrTablePathMove.full_message))) \/
  scalar_raised i init es z own M n F \/
  exists cl, let U := update a cl M in
    scalar_raised i init es z own U n F \/
    exists tau b lo hi c ds limits G St v g k,
      let ix := List.length (Linear.svars St) in
      let ys := ps ++ [(ix,neg_mod w)] in
      let L := wrap_frame U d w s poly g ys x b lo hi ix in
      let J := registration_stack b K in
      S d < b /\ 0 < ix /\ fits_index ix /\ NativeKernelLinear.machine_width w /\
      NativeKernelLinear.builder_at U a ds limits G (Nat.pred fuel_bound)
        (with_wrap St w s v (Linear.mkE ps x)) /\
      limit_item i init es z a L c (S d) ty k J ys tau own g /\
      wrap_continues i b J K ret k.

Lemma scan_wrap : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall a own M n term ty f key d F w s poly amount rho held mem cmd J,
  calling (snd z) = Some (at_host i rho held mem cmd J) ->
  NativeCxxLogic.below d M -> fetch M ty = Some (type_value w s) -> root ty <> a ->
  Syntax.int_ty_ok w s = true -> w <> 0 ->
  wrap_received i init es z a own M n term ty f key d F w s poly amount ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  wrap_scan i init es z a own M n term ty f key d F w s poly amount.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Below Ty Other OK Nonzero [Full|[Raised|(cl & Reply)]].
  - right;now left.
  - right;right;now left.
  - destruct Reply as [Err|Next].
    { right;right;right. exists cl. now left. }
    destruct Next as (tau & b & lo & hi & pre & data & site & rest & h & c & ds & limits &
      G & St & v & g & k & Cut & Beg & Tail & At & Fresh & Index & Valid & Width & Model & Table & After).
    set (U := update a cl M) in *.
    set (ix := List.length (Linear.svars St)) in *.
    set (x := Linear.centered w (snd poly)) in *.
    set (ys := [(0,amount);(ix,neg_mod w)]).
    set (L := wrap_frame U d w s poly g ys x b lo hi ix).
    set (K := registration_stack b (expression_stack d F)).
    assert (Typed : fetch U ty = Some (type_value w s)).
    { unfold U,fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Other. exact Ty. }
    pose proof (wrap_type_read U d b w s poly g ys x lo hi ix ty
      (NativeCxxHeapLogic.below_update _ _ a cl Below) Fresh Typed) as Read.
    assert (Field : lookup (S d) L = Some (Cell g (enc_expression ys x))).
    { unfold L,wrap_frame,registration_cells,range_cells,wrap_index.
      rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
    destruct (limit_in_run i init es z Ready Ow Fit Earlier Prior pre data site rest tau own h K L c a
      (S d) ty k g 0 amount [(ix,neg_mod w)] x w s rho held mem cmd J Cut Beg Tail End At Field Table
      Read OK Nonzero) as [Done|Item];[now left|].
    right;right;right. exists cl. right. exists tau,b,lo,hi,c,ds,limits,G,St,v,g,k.
    split;[exact Fresh|]. split;[exact Index|]. split;[exact Valid|]. split;[exact Width|].
    exact (conj Model (conj Item After)).
Qed.

Definition registered_cache i init es z a own U n term ty f key d F w s poly amount :=
  wrapped_cache i init es z a own U n term ty f key d F w s poly amount /\
  wrap_request i init es z a own U n term ty f key d F w s poly amount /\
  wrap_received i init es z a own U n term ty f key d F w s poly amount /\
  wrap_scan i init es z a own U n term ty f key d F w s poly amount.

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
    as [Now|Write];[now left|].
  pose proof (wrap_reply i init es z Ready Ow Fit Earlier Prior a own U count term ty addr key d F w s
    poly amount (at_host i rho held mem op J) End Low Write) as Bound.
  destruct (scan_wrap i init es z Ready Ow Fit Earlier Prior a own U count term ty addr key d F w s
    poly amount rho held mem op J End Small Read Other Valid Width Bound) as [Now|Scan];[now left|].
  right. exact (conj (conj Item After) (conj Write (conj Bound Scan))).
Qed.

Definition after_wrap_registration i init es z state a :=
  registration_result (cache_selection_with i init es z state a (registered_cache i init es z a)) i init es z a.
