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
From CppL Require NativeCxxHeapLogic NativeUnrTableCombination.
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
Local Abbreviation body := (walk segment event segment_step).

From CppL Require Import NativeUnrTableBuildPrefix NativeUnrTableBuildPrefixKey NativeUnrTableBuildPrefixFlow
  NativeUnrTableBuildPoly NativeUnrTableBuilderFrame NativeUnrTableValuesReceipt NativeUnrTableValuesDispatch
  NativeUnrTableCacheRegions NativeUnrTableLimitReturn NativeUnrTableSubtractResult NativeUnrTableAllocation
  NativeUnrTableCache NativeUnrTablePathRecurse NativeUnrTableBuildRead NativeUnrTableRegistrationConstrain.
From CppL Require NativeKernelLinearMembers.
Import BodySteps.
Local Opaque NativeUnrMarks.given_here NativeUnrMarks.table_here NativeUnrMarks.table_entry.
From CppL Require Import NativeUnrTableCompared NativeUnrTableValuesPhysical NativeUnrTablePathFind
  NativeUnrTableRegistrationNext NativeUnrTablePathMove NativeUnrTablePathEmplace NativeUnrTableCallbacks.

From CppL Require Import NativeUnrTableLastCache NativeUnrTableSecured NativeUnrTableCacheTag
  NativeUnrTableBuildReturn NativeUnrTableBuildMonomials NativeUnrTableLiteralReturn.
From CppL Require NativeKernelLinear NativeKernelLinearConstraints.
From CppL Require Import NativeUnrTableVariableState NativeUnrTableFactorReturn.
From CppL Require Linear.
From CppL Require Import NativeUnrTableBuildWrapRange NativeUnrTableBuildWrapTail
  NativeUnrTableBuildBounded NativeUnrTableRangeSteps NativeUnrTableBuildWrapTools NativeUnrTableBuildWrapRow
  NativeUnrTableConstraintRange NativeUnrTableRegistrationTerms NativeUnrTableScaleText
  NativeUnrTableSubtractRange NativeUnrTableBuildWrapProduct NativeUnrTableBuildWrapSums.
From CppL Require NativeUnrSource NativeUnrMarks.
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.declared_class.
From CppL Require Import NativeUnrTableBuildWrapEnd NativeUnrTableBuildWrapInsert NativeUnrTableBuildPush
  NativeUnrTableBuildRecord NativeUnrTablePathWrapTerm NativeUnrTableBuildPrefixExit NativeUnrTableFactorSave.
From CppL Require NativeUnrTablePathWrapText.
Local Abbreviation neg_mod := NativeUnrTablePathWrapText.negative_modulus.
From CppL Require Import NativeUnrTableBuildWrapBound NativeUnrTableRegistrationBound NativeUnrTablePathSingleton
  NativeUnrTableRegionUpdate NativeUnrTableSubtractBridge NativeUnrTableBuildLimitText.
From CppL Require NativeUnrTableStack NativeUnrTablePathRepeat NativeKernelSubtractDiagnostic.
From CppL Require Import NativeUnrTableBuildNegated NativeUnrTableScaleProduct NativeUnrTableScaleReturn.
From CppL Require NativeUnrTableSingleReturn NativeUnrTableCopyReceipt.
From CppL Require Import NativeUnrTableFreshTerms.
From CppL Require Import NativeUnrTableCoefficientReturn NativeUnrTableSubtractLoop.
From CppL Require NativeCxxInteger.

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
  intros * Get Key Index Width Source.
  pose proof (NativeUnrTablePathWrapText.negative_modulus_fits _ Width) as Wide.
  exact (append_link R (S d) g ix M c ps x q (RVal (V_wide (neg_mod w))) (neg_mod w)
    (fun _ => wrap_bound env d b ret) Get Key Index Wide (reduced_arguments _ true _ Wide)
    (fun t => first_key t amount) Source).
Qed.

Lemma ordered_keys : forall ps, LinearCanonical.increasing ps -> rows_fit ps ->
  forall t, rows t = enc_terms ps -> keyed_by t (map fst ps).
Proof.
  intros ps Inc Fit t Rows. split;[exact (terms_indexed _ _ Rows)|]. split.
  - exact (proj1 (sorted_mapped _ _ fst (fun a b => fst a < fst b) lt ps (fun _ _ => iff_refl _)) Inc).
  - apply Forall_map. unfold rows_fit in Fit. apply every_forall in Fit.
    eapply Forall_impl;[|exact Fit]. intros r [Key _]. exact Key.
Qed.

Definition wrap_request_rows (keep : Linear.state -> Prop) origin i init es z a own M n term ty f key d F w s poly gen ps :=
  let env := prepared_env a term ty n f key in let K := expression_stack d F in
  let ret := after_range env (prepared_exit n) d in
  let x := Linear.centered w (snd poly) in
  let P := expression_cells M d w s poly gen ps x in
  (exists tau b, past_result i init es z tau own (fun v => prepared_exit n (CReturn v)) F (State M b)
     (Normal (diagnostic_value NativeUnrTablePathMove.full_message))) \/
  scalar_raised i init es z own M n F \/
  exists tau b lo hi pre data site e rest h c N ds limits G St v,
    let ix := List.length (Linear.svars St) in
    let cmd := wrap_table env d b ret w in let J := registration_stack b K in
    let L := registration_cells N b lo hi ix in let start := at_host i tau own h cmd J in
    let y := (data,(A.outside false site start,0)) in
    only_reads i init origin pre /\
    es = pre ++ e :: rest /\ runs (initial i init) pre y /\ runs y (e::rest) z /\
    client_at i start (tau,Running cmd J (State L c)) /\
    S d < b /\ 0 < ix /\ fits_index ix /\ NativeKernelLinear.machine_width w /\
    lookup (S d) L = Some (Cell gen (enc_expression ps x)) /\
    NativeKernelLinearMembers.moved a P N /\
    NativeKernelLinear.builder_at N a ds limits G (Nat.pred fuel_bound)
      (with_wrap St w s v (Linear.mkE ps x)) /\
    stored_terms (fst data) (S d) ps /\ keep St.

Definition wrap_request_by (keep : Linear.state -> Prop) i init es z a own M n term ty f key d F w s poly amount :=
  exists origin, NativeUnrTableSingleReturn.clear_fields i init a origin /\
    wrap_request_rows keep origin i init es z a own M n term ty f key d F w s poly 1 [(0,amount)].

Definition wrap_request := wrap_request_by (fun _ => True).

Lemma register_rows : forall (keep : Linear.state -> Prop) origin i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall a own M n term ty f key d F w s poly gen ps rho held mem op J,
  calling (snd z) = Some (at_host i rho held mem op J) ->
  a < d -> NativeCxxLogic.below d M -> fetch M ty = Some (type_value w s) -> root ty <> a ->
  Syntax.int_ty_ok w s = true -> w <> 0 -> (exists ds limits G St,
    NativeKernelLinear.builder_at M a ds limits G (Nat.pred fuel_bound) St /\
    0 < List.length (Linear.svars St) /\ keep St) ->
  (forall t, rows t = enc_terms ps -> keyed_by t (map fst ps)) ->
  NativeUnrTableFreshTerms.normalized_slot f M ->
  wrap_returned_at origin i init es z a own M n term ty f key d F w s poly gen ps ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  wrap_request_rows keep origin i init es z a own M n term ty f key d F w s poly gen ps.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Low Small Ty Other OK Nonzero
    (ds & limits & G & St & Builder & Index & CarrySt) Ordered (v & Fits & Norm)
    (tau & b & lo & hi & pre & data & site & suffix & saved & From & Cut & Beg & Tail & At & Fresh & Lo & Hi & Table).
  set (env := prepared_env a term ty n f key) in *.
  set (K := expression_stack d F) in *.
  set (ret := after_range env (prepared_exit n) d) in *.
  set (x := Linear.centered w (snd poly)) in *.
  set (P := expression_cells M d w s poly gen ps x) in *.
  set (dest := at_host i rho held mem op J) in *.
  set (start := finite_ready env d b ret).
  set (B := range_cells P b lo hi).
  set (L := Automatic b :: K).
  destruct (expression_builder M a d ds limits G _ St ty w s poly gen ps x Small Builder Ty)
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
  assert (Prev : lookup (S d) B = Some (Cell gen (enc_expression ps x))).
  { unfold B,range_cells. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
  assert (Get : lookup (S d) U = Some (Cell gen (enc_expression ps x))).
  { unfold U,registration_cells,range_cells,wrap_index. rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia.
    destruct Move as [cl ->]. rewrite NativeCxxHeapLogic.lookup_update_other by lia.
    apply NativeCxxHeapLogic.lookup_cons_eq. }
  destruct (follow_terms_from _ _ _ _ Ready Ow Fit Earlier Prior pre data site suffix tau own saved L B (S b)
    (S d) gen _ ps x start cmd C U (S endc) (price ++ []) dest Cut Beg Tail End At Prev Get Table
    (passage_join _ price _ _ [] _ Steps (wrap_operand _ U n a term ty f key d b ret C endc w s TypeAt Width)))
    as (prefix & r & post & live & Flow & Split & Before & Keep & Seen & Stored).
  destruct post as [|e rest].
  - set (last := at_host i tau own live cmd C) in *.
    assert (Eq : (r,(A.outside false site last,0)) = z) by now inversion Keep.
    assert (Same : Some dest = Some last) by (rewrite <- End,<- Eq;reflexivity).
    unfold dest,last in Same. injection Same as Rho Op Stack Held Mem. subst rho op J held mem.
    left. left. left. rewrite <- Eq. unfold local_attachment,cmd,wrap_table,reduced_call.
    rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ Seen). intros.
    pose proof (NativeUnrTablePathWrapText.negative_modulus_fits _ Width) as Wide.
    exact (append_link (fst r) (S d) gen ix U (S endc) ps x (at_cell (wrap_index b))
      (RVal (V_wide (neg_mod w))) (neg_mod w) (fun _ => wrap_bound env d b ret) Get
      (NativeCxxLogic.fetch_here _ _ _ [] _) Valid Wide (reduced_arguments _ true _ Wide) Ordered Stored).
  - right. right. right. exists tau,b,lo,hi,prefix,r,site,e,rest,live,(S endc),N,ds,limits,G,St,v.
    split;[exact (through_join _ _ _ _ _ _ From Flow)|].
    split;[exact Split|]. split;[exact Before|]. split;[exact Keep|]. split;[exact Seen|].
    split;[exact Fresh|]. split;[exact Index|]. split;[exact Valid|]. split;[exact Width|].
    exact (conj Get (conj Move (conj Published (conj Stored CarrySt)))).
Qed.

Lemma register_from : forall (keep : Linear.state -> Prop) i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall a own M n term ty f key d F w s poly amount rho held mem op J,
  calling (snd z) = Some (at_host i rho held mem op J) ->
  a < d -> NativeCxxLogic.below d M -> fetch M ty = Some (type_value w s) -> root ty <> a ->
  Syntax.int_ty_ok w s = true -> w <> 0 -> (exists ds limits G St,
    NativeKernelLinear.builder_at M a ds limits G (Nat.pred fuel_bound) St /\
    0 < List.length (Linear.svars St) /\ keep St) ->
  NativeUnrTableFreshTerms.normalized_slot f M ->
  wrap_returned i init es z a own M n term ty f key d F w s poly amount ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  wrap_request_by keep i init es z a own M n term ty f key d F w s poly amount.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Low Small Ty Other OK Nonzero Builder Norm (origin & Clear & Returned).
  destruct (register_rows keep origin i init es z Ready Ow Fit Earlier Prior a own M n term ty f key d F w s poly
    1 [(0,amount)] rho held mem op J End Low Small Ty Other OK Nonzero Builder
    (fun t => first_key t amount) Norm Returned) as [Done|Ask];[now left|right].
  exists origin. exact (conj Clear Ask).
Qed.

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
  intros * Ready Ow Fit Earlier Prior. intros * End Low Small Ty Other OK Nonzero (ds & limits & G & St & Builder & Index).
  refine (register_from (fun _ => True) _ _ _ _ Ready Ow Fit Earlier Prior a own M n term ty f key d F w s
    poly amount rho held mem op J End Low Small Ty Other OK Nonzero _).
  exists ds,limits,G,St. exact (conj Builder (conj Index I)).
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
    terms_only i init prefix (prefix ++ fs) /\
    e :: rest = fs ++ post /\ runs y fs r /\ runs r post z /\
    snd r = (A.outside false out back,0) /\ client_at i back (tau,ends k K (State N (S c)) result) /\
    stored_terms (fst (fst r)) (S d) ys /\
    NativeUnrTableStack.charged (actual i) result (requests fs) /\
    requests fs = [(c,0,[Row (i_key T_terms) (i_value T_terms)])] /\
    serve (actual i) c 0 [Row (i_key T_terms) (i_value T_terms)] = match result with Thrown err => Some err | Normal _ => None end.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End At Fresh Width Index Below Ordered Source.
  assert (Get : lookup (S d) L = Some (Cell g (enc_expression ps x))).
  { unfold L,wrap_frame,registration_cells,range_cells,wrap_index.
    rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
  pose proof (NativeUnrTablePathWrapText.negative_modulus_fits _ Width) as Wide.
  destruct (appended_rows _ _ _ _ Ready Ow Fit Earlier Prior prefix data site e rest tau own h K L c (S d) g
    ps x (at_cell (wrap_index b)) ix (RVal (V_wide (neg_mod w))) (neg_mod w) k dest Cut Beg Tail End At
    Get (NativeCxxLogic.fetch_here _ _ _ [] _) Wide (reduced_arguments _ true _ Wide) Index Below Ordered)
    as (fs & r & post & out & raw & result & gen & N & t & Appended & Split & Head & Rest & Back & Seen &
      Written & Field & Rows & Saved & _ & Receipt).
  pose proof (wrap_replaced M d w s poly g ps x b lo hi ix _ _ _ _ _ _ _ _ Fresh Written Field Rows)
    as Change. subst N.
  exists fs,r,post,out,(NativeUnrTableCallbacks.at_clock raw (S c)),result,gen.
  split;[exact Appended|].
  split;[exact Split|]. split;[exact Head|]. split;[exact Rest|]. split;[exact Back|].
  exact (conj Seen (conj Saved Receipt)).
Qed.
Definition wrap_continues i b J K ret k :=
  forall N l h' j m, let V := registration_cells N b l h' j in
  passage (actual i) [] (Running (k (accepted VUnit)) J (State V m))
    (Running (ret CNext) K (State N (S m))) /\
  forall msg, msg <> "" ->
  passage (actual i) (NativeUnrTablePathRepeat.diagnostic_cost (S m) msg)
    (Running (k (rejected (NativeKernelSubtractDiagnostic.malformed msg))) J (State V m))
    (step_finish ret K (State N (S (S m))) (wrap_exception (actual i) m msg)).


Definition wrap_received_rows (keep : Linear.state -> Prop) origin i init es z a own M n term ty f key d F w s poly ps :=
  let env := prepared_env a term ty n f key in let K := expression_stack d F in
  let ret := after_range env (prepared_exit n) d in
  let x := Linear.centered w (snd poly) in
  (exists tau b, past_result i init es z tau own (fun v => prepared_exit n (CReturn v)) F (State M b)
     (Normal (diagnostic_value NativeUnrTablePathMove.full_message))) \/
  scalar_raised i init es z own M n F \/
  exists cl, let U := update a cl M in
    (scalar_raised i init es z own U n F /\ NativeKernelLinear.level_at U a (Nat.pred fuel_bound)) \/
    exists tau b lo hi pre data site rest h c ds limits G St v g k,
      let ix := List.length (Linear.svars St) in
      let ys := ps ++ [(ix,neg_mod w)] in
      let L := wrap_frame U d w s poly g ys x b lo hi ix in
      let J := registration_stack b K in
      let cmd := limit_call a (at_cell (S d)) ty k in
      let start := at_host i tau own h cmd J in
      let y := (data,(A.outside false site start,0)) in
    terms_only i init origin pre /\
      es = pre ++ rest /\ runs (initial i init) pre y /\ runs y rest z /\
      client_at i start (tau,Running cmd J (State L c)) /\
      S d < b /\ 0 < ix /\ fits_index ix /\ NativeKernelLinear.machine_width w /\
      NativeKernelLinear.builder_at U a ds limits G (Nat.pred fuel_bound)
        (with_wrap St w s v (Linear.mkE ps x)) /\
      stored_terms (fst data) (S d) ys /\
      wrap_continues i b J K ret k /\ keep St.

Definition wrap_received_by (keep : Linear.state -> Prop) i init es z a own M n term ty f key d F w s poly amount :=
  exists origin, NativeUnrTableSingleReturn.clear_fields i init a origin /\
    wrap_received_rows keep origin i init es z a own M n term ty f key d F w s poly [(0,amount)].

Definition wrap_received := wrap_received_by (fun _ => True).

Lemma wrap_reply_rows : forall (keep : Linear.state -> Prop) origin i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall a own M n term ty f key d F w s poly version ps dest,
  calling (snd z) = Some dest -> a < d ->
  (forall St, keep St -> 0 < List.length (Linear.svars St) ->
    Forall (fun j => j < List.length (Linear.svars St)) (map fst ps)) ->
  (forall t, rows t = enc_terms ps -> keyed_by t (map fst ps)) ->
  wrap_request_rows keep origin i init es z a own M n term ty f key d F w s poly version ps ->
  wrap_received_rows keep origin i init es z a own M n term ty f key d F w s poly ps.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Low Below Ordered [Full|[Raised|Ask]].
  - now left.
  - right;now left.
  - right;right.
    destruct Ask as (tau & b & lo & hi & pre & data & site & e & rest & h & c & N & ds & limits &
      G & St & v & From & Cut & Beg & Tail & At & Fresh & Index & Valid & Width & Get & Move & Published & Source & Held).
    set (env := prepared_env a term ty n f key) in *.
    set (K := expression_stack d F) in *.
    set (ret := after_range env (prepared_exit n) d) in *.
    set (x := Linear.centered w (snd poly)) in *.
    set (J := registration_stack b K) in *.
    set (ix := List.length (Linear.svars St)) in *.
    destruct Move as [cl Change]. exists cl.
    set (U := update a cl M).
    assert (Base : N = expression_cells U d w s poly version ps x).
    { rewrite Change. unfold expression_cells. rewrite !NativeCxxHeapLogic.update_cons_ne by lia. reflexivity. }
    rewrite Base in At,Published. unfold expression_cells in Published.
    pose proof (NativeKernelLinearConstraints.builder_at_pop _ _ _ _ _ _ _ _ _
      (NativeKernelLinearConstraints.builder_at_pop _ _ _ _ _ _ _ _ _ Published ltac:(lia)) Low) as Model.
    destruct (appended_in_run _ _ _ _ Ready Ow Fit Earlier Prior pre data site e rest tau own h
      J U c d w s poly version ps x b lo hi ix env ret dest Cut Beg Tail End At Fresh Width Valid
      (Below St Held Index) Ordered Source)
      as (fs & r & post & out & saved & result & g & Appended & Split & Head & Rest & Back & Seen & Stored & Bill & Cost & Serve).
    assert (Total : es = (pre ++ fs) ++ post) by now rewrite Cut,Split,app_assoc.
    pose proof (routed_join _ _ _ _ _ Beg Head) as Before.
    destruct result as [answer|err].
    2: { left. split;[|exact (NativeKernelLinearConstraints.builder_level _ _ _ _ _ _ _ Model)].
         exists tau,(S c),err. split;[exact (serve_kind _ _ _ _ _ Serve)|].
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
    destruct (follow_terms_from _ _ _ _ Ready Ow Fit Earlier Prior (pre ++ fs) data1 out post tau own saved
      J L (S c) (S d) g _ ys x (wrap_bound env d b ret) (limit_call a (at_cell (S d)) ty k)
      J L (S c) [] dest Total Before Rest End Seen Field Field Stored Start)
      as (prefix & data2 & suffix & live & Leave & Eq & First & Last & Client & Table).
    exists tau,b,lo,hi,prefix,data2,out,suffix,live,(S c),ds,limits,G,St,v,g,k.
    split;[exact (through_join _ _ _ _ _ _ (reads_terms_only _ _ _ _ From) (after_reads _ _ _ _ _ _ Appended Leave))|].
    split;[exact Eq|]. split;[exact First|]. split;[exact Last|]. split;[exact Client|].
    split;[exact Fresh|]. split;[exact Index|]. split;[exact Valid|]. split;[exact Width|].
    exact (conj Model (conj Table (conj After Held))).
Qed.

Lemma wrap_reply_from : forall keep i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall a own M n term ty f key d F w s poly amount dest,
  calling (snd z) = Some dest -> a < d ->
  wrap_request_by keep i init es z a own M n term ty f key d F w s poly amount ->
  wrap_received_by keep i init es z a own M n term ty f key d F w s poly amount.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Low (origin & Clear & Ask).
  exists origin. split;[exact Clear|].
  refine (wrap_reply_rows keep origin i init es z Ready Ow Fit Earlier Prior a own M n term ty f key d F w s poly
    1 [(0,amount)] dest End Low _ (fun t => first_key t amount) Ask).
  intros St _ Bound. constructor;[exact Bound|constructor].
Qed.

Lemma wrap_reply : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall a own M n term ty f key d F w s poly amount dest,
  calling (snd z) = Some dest -> a < d ->
  wrap_request i init es z a own M n term ty f key d F w s poly amount ->
  wrap_received i init es z a own M n term ty f key d F w s poly amount.
Proof. exact (wrap_reply_from (fun _ => True)). Qed.

Lemma declared_at : forall i init es z pre data site tau own h K k M d dest,
  let c := Begin (enc_expression [] 0) k in
  let p := at_host i tau own h c K in let x := (data,(A.outside false site p,0)) in
  forall tail, es = pre ++ tail -> runs (initial i init) pre x -> runs x tail z ->
  calling (snd z) = Some dest -> client_at i p (tau,Running c K (State M (S d))) ->
  forall F, factor_declaration i init es (expression_stack d F).
Proof.
  intros * Cut Beg Rest End At F j G Stack. injection Stack as Eq _ _. subst j.
  destruct tail as [|e tail].
  { assert (Eq : x = z) by now inversion Rest. rewrite <- Eq in End. discriminate. }
  inversion Rest as [|? ev [t w] ? ? Step More];subst ev.
  assert (Clock : next (client h) = S d).
  { rewrite <- (NativeUnrBufferHost.view_next own h).
    change (next (src own h) = S d).
    rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At). reflexivity. }
  set (nextp := at_host i tau own (NativeUnrBufferClient.declared (enc_expression [] 0) h)
    (k (at_cell (next (client h)))) (Automatic (next (client h)) :: K)).
  assert (One : non_table_step p = Some (BeginCell (enc_expression [] 0),nextp)) by reflexivity.
  destruct data as [R pending].
  destruct (NativeUnrTableCopyReceipt.begin_committed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Step) as [-> _].
  pose proof (unarmed_step _ _ _ _ _ _ _ One Step) as ->.
  exists pre,(R,pending),site,tau,own,h,K,k,(t,(A.outside false site nextp,0)),tail.
  split;[exact Cut|]. split;[exact Beg|]. split;[exact Step|]. split;[exact Clock|].
  change (S (next (client h)) + 0 = S (S d)). lia.
Qed.

Definition negative_stack n a q ty k K :=
  scale_stack n negated_return (Caller (below_entry a q ty) :: Caller k :: K).

Lemma no_giving_cost : forall E x y,
  @NativeUnrTableClientPath.following BeforeGive event ask_event write_event E [] x y ->
  passage E [] x y.
Proof.
  intros * Path. refine (recording_cost _ [] _ _ _).
  intro u. destruct (Path u) as (es & Steps & Effects).
  exists es. exact (conj (before_give_client _ _ _ _ Steps) Effects).
Qed.

Lemma negation_at : forall E M c q back T ps x,
  let p := NativeCxxValue.member q F_terms in let n := S c in
  let L := working (S n) (factor_memory n (-1) M) 0 [] 0 in
  let F := scale_stack n negated_return (Caller back :: T) in
  let first := scan_begin p (List.length (enc_terms ps)) (scale_body (S n) n q) (scale_ret n q) in
  root q < c -> fetch M q = Some (enc_expression ps x) ->
  exists start,
    let mid := Running (Begin (enc_expression [] 0) start) (List.tl F) (State (factor_memory n (-1) M) (S n)) in
    @NativeUnrTableClientPath.following BeforeGive event ask_event write_event E []
      (Running (Invoke 461 [RLoc q] back) T (State M c)) mid /\
    passage E [] mid (Running first F (State L (S (S n)))).
Proof.
  intros * Fresh Get.
  destruct (NativeUnrTableSingleReturn.negative_scale_start E M n q ps x
    (Caller back::T) Get) as (start & Head & Tail).
  exists start. split.
  - exact (seen_passage_join ask_event write_event E [] _ _ [] _
      (NativeUnrTableSingleReturn.negation_reads E M c q ps x back T Get) Head).
  - refine (passage_join E [] _ _ [] _ (no_giving_cost _ _ _ Tail) _).
    assert (Rows : fetch L p = Some (map_value T_terms (enc_terms ps))).
    { unfold L,working,factor_memory. do 2 rewrite NativeCxxLogic.fetch_there by (change (root p) with (root q);unfold n;lia).
      eapply NativeCxxLogic.fetch_member;[exact Get|reflexivity]. }
    destruct range_marks as (Here & _ & First & Past & Star & Next).
    unfold scale_range,scale_terms,NativeUnrSource.range_from. rewrite Here,First,Past,Star,Next.
    cbn [sequel load]. eapply pass_load;[exact Rows|reflexivity|reflexivity|apply resting].
Qed.

Lemma negation_parts : forall E M c f back T ps x g,
  let q := at_cell f in let p := terms f in let n := S c in
  let L := working (S n) (factor_memory n (-1) M) 0 [] 0 in
  let F := scale_stack n negated_return (Caller back :: T) in
  let first := scan_begin p (List.length (enc_terms ps)) (scale_body (S n) n q) (scale_ret n q) in
  f < c -> lookup f M = Some (Cell g (enc_expression ps x)) ->
  exists start,
    let mid := Running (Begin (enc_expression [] 0) start) (List.tl F) (State (factor_memory n (-1) M) (S n)) in
    passage E [] (Running (Invoke 461 [RLoc q] back) T (State M c)) mid /\
    passage E [] mid (Running first F (State L (S (S n)))).
Proof.
  intros * Fresh Field.
  destruct (negation_at E M c q back T ps x Fresh (NativeCxxHeapLogic.fetch_cell _ _ _ _ Field))
    as (start & Head & Tail).
  exists start. exact (conj (no_giving_cost _ _ _ Head) Tail).
Qed.

Lemma limit_parts : forall E a M c f ty k J ps x g w s,
  let q := at_cell f in let p := terms f in let n := S c in
  let L := working (S n) (factor_memory n (-1) M) 0 [] 0 in
  let F := negative_stack n a q ty k J in
  let first := scan_begin p (List.length (enc_terms ps)) (scale_body (S n) n q) (scale_ret n q) in
  f < c -> lookup f M = Some (Cell g (enc_expression ps x)) ->
  fetch M ty = Some (type_value w s) -> Syntax.int_ty_ok w s = true -> w <> 0 ->
  exists start,
    let mid := Running (Begin (enc_expression [] 0) start) (List.tl F) (State (factor_memory n (-1) M) (S n)) in
    passage E [] (Running (limit_call a q ty k) J (State M c)) mid /\
    passage E [] mid (Running first F (State L (S (S n)))).
Proof.
  intros * Fresh Field Ty Width Nonzero. destruct w as [|w];[contradiction|].
  assert (Get : fetch M q = Some (enc_expression ps x)).
  { unfold q,fetch. cbn [at_cell root]. now rewrite Field. }
  destruct (negation_parts E M c f (below_entry a q ty) (Caller k::J) ps x g Fresh Field) as (start & Head & Tail).
  exists start. split;[|exact Tail].
  exact (passage_join E [] _ _ [] _ (limit_start E M c a q ty w s ps x k J Get Ty Width) Head).
Qed.

Lemma limit_scan : forall E a M c f ty k J ps x g w s,
  let q := at_cell f in let p := terms f in let n := S c in
  let L := working (S n) (factor_memory n (-1) M) 0 [] 0 in
  let F := negative_stack n a q ty k J in
  let first := scan_begin p (List.length (enc_terms ps)) (scale_body (S n) n q) (scale_ret n q) in
  f < c -> lookup f M = Some (Cell g (enc_expression ps x)) ->
  fetch M ty = Some (type_value w s) -> Syntax.int_ty_ok w s = true -> w <> 0 ->
  passage E [] (Running (limit_call a q ty k) J (State M c)) (Running first F (State L (S (S n)))).
Proof.
  intros * Fresh Field Ty Width Nonzero.
  destruct (limit_parts E a M c f ty k J ps x g w s Fresh Field Ty Width Nonzero)
    as (start & Head & Tail).
  exact (passage_join E [] _ _ [] _ Head Tail).
Qed.

Definition negation_item origin i init es z M c f back T ps tau own g :=
  let q := at_cell f in let n := S c in
  let L := working (S n) (factor_memory n (-1) M) 0 [] 0 in
  let F := scale_stack n negated_return (Caller back :: T) in
  let item := scan_item (terms f) g (Nat.pred (List.length (enc_terms ps)))
    (scale_body (S n) n q) (scale_ret n q) in
  factor_declaration i init es F /\
  f < c /\ (exists x, lookup f M = Some (Cell g (enc_expression ps x))) /\
  exists pre y suffix out saved, let start := at_host i tau own saved item F in
    only_reads i init origin pre /\
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    snd y = (A.outside false out start,0) /\
    client_at i start (tau,Running item F (State L (S (S n)))) /\
    stored_terms (fst (fst y)) f ps.

Definition limit_item origin i init es z a M c f ty k J ps tau own g :=
  negation_item origin i init es z M c f (below_entry a (at_cell f) ty) (Caller k::J) ps tau own g.

Lemma negation_item_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data site post tau own h K M c f call back T g ix v more x rho held mem cmd J,
  let ps := (ix,v)::more in
  let first := at_host i tau own h call K in let y := (data,(A.outside false site first,0)) in
  let dest := at_host i rho held mem cmd J in
  es = prefix ++ post -> runs (initial i init) prefix y -> runs y post z ->
  calling (snd z) = Some dest -> client_at i first (tau,Running call K (State M c)) ->
  lookup f M = Some (Cell g (enc_expression ps x)) -> stored_terms (fst data) f ps ->
  passage (actual i) [] (Running call K (State M c))
    (Running (Invoke 461 [RLoc (at_cell f)] back) T (State M c)) ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  negation_item prefix i init es z M c f back T ps tau own g.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End At Field Table InvokeAt.
  pose proof (running_below _ _ _ _ _ _ _ _ At _ _ Field) as Fresh.
  destruct (negation_parts (actual i) M c f back T ps x g Fresh Field)
    as (start & Negated & Tail').
  pose proof (passage_join (actual i) [] _ _ [] _ InvokeAt Negated) as Head.
  set (q := at_cell f). set (n := S c).
  set (L := working (S n) (factor_memory n (-1) M) 0 [] 0).
  set (F := scale_stack n negated_return (Caller back :: T)).
  set (op := scan_begin (terms f) (List.length (enc_terms ps)) (scale_body (S n) n q) (scale_ret n q)).
  assert (Kept : lookup f L = Some (Cell g (enc_expression ps x))).
  { unfold L,working,factor_memory,n. now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. }
  set (B := factor_memory n (-1) M).
  assert (Saved : lookup f B = Some (Cell g (enc_expression ps x))).
  { unfold B,factor_memory,n. now rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. }
  set (mid := Begin (enc_expression [] 0) start).
  destruct (follow_terms_from _ _ _ _ Ready Ow Fit Earlier Prior prefix data site post tau own h K M c
    f g _ ps x call mid (List.tl F) B (S n) [] dest Cut Beg Tail End At Field Saved Table Head)
    as (front & r0 & post0 & h0 & ToBirth & Parts & First & Rest & Here & KeptTable).
  assert (Birth : factor_declaration i init es F).
  { exact (declared_at i init es z front r0 site tau own h0 (List.tl F) start B n dest
      post0 Parts First Rest End Here (List.tl (List.tl F))). }
  destruct (follow_terms_from _ _ _ _ Ready Ow Fit Earlier Prior front r0 site post0 tau own h0 (List.tl F) B (S n)
    f g _ ps x mid op F L (S (S n)) [] dest Parts First Rest End Here Saved Kept KeptTable Tail')
    as (pre & r & suffix & saved & ToScan & Split & Start & Path & Seen & Stored).
  assert (Map : map_at T_terms (enc_terms ps) g (State L (S (S n))) (terms f)).
  { exists (enc_expression ps x). split;[exact Kept|]. split;[now left|reflexivity]. }
  destruct (first_in_run i init es z Ready Ow Fit Earlier Prior pre (r,(A.outside false site
    (at_host i tau own saved op F),0)) suffix tau own saved F L (S (S n)) f g ix v more
    (scale_body (S n) n q) (scale_ret n q) rho held mem cmd J Split Start Path eq_refl End
    (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ Seen) Map Stored) as [Done|Item];[now left|].
  right. split;[exact Birth|]. split;[exact Fresh|]. split;[now exists x|].
  destruct Item as (before & last & tail & out & mem0 & ToItem & RestItem).
  exists before,last,tail,out,mem0.
  exact (conj (through_join _ _ _ _ _ _ ToBirth (through_join _ _ _ _ _ _ ToScan ToItem)) RestItem).
Qed.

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
  limit_item prefix i init es z a M c f ty k K ps tau own g.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End At Field Table Ty Valid Width.
  refine (negation_item_in_run i init es z Ready Ow Fit Earlier Prior prefix data site post tau own h K M c
    f call (below_entry a (at_cell f) ty) (Caller k::K) g ix v more x rho held mem cmd J
    Cut Beg Tail End At Field Table _).
  destruct w as [|w];[contradiction|].
  exact (limit_start (actual i) M c a (at_cell f) ty w s ps x k K
    (NativeCxxHeapLogic.fetch_cell _ _ _ _ Field) Ty Valid).
Qed.

Lemma coefficient_written : forall E M c f v g t,
  let reply := coefficient_result E (State M c) f 0 v in
  lookup f M = Some (Cell 0 (enc_expression [] 0)) ->
  map_at T_terms (rows t) g (fst reply) (terms f) ->
  rows t = enc_terms (reduced_rows [] 0 v (snd reply)).
Proof.
  intros * Obj Field.
  pose proof (map_fetch _ _ _ _ _ Field) as Read.
  assert (Stored : fetch (memory (fst reply)) (terms f) =
     Some (map_value T_terms (enc_terms (reduced_rows [] 0 v (snd reply))))).
  { unfold reply,coefficient_result. cbn [next memory].
    destruct (serve E c 0 [Row (RInt (KU 32)) (RInt (KI 128))]).
    - eapply NativeCxxLogic.fetch_member;[exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Obj)|reflexivity].
    - cbn [fst snd memory]. unfold fetch. change (root _) with f.
      rewrite (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Obj). reflexivity. }
  rewrite Stored in Read. unfold map_value in Read. now injection Read.
Qed.

Definition first_stored i init es z tau own f n K L c ps v ret :=
  let clock := product_clock c in let M := product_memory L c v in
  let k := drop_product ret in let J := Automatic c :: K in
  let reply := coefficient_result (actual i) (State M clock) (S n) 0 v in
  (prior_tree i init es n /\ previous_write i init es) \/
  exists pre y suffix out saved, let back := response_point (actual i) tau own saved k J (snd reply) 0 in
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    snd y = (A.outside false out back,0) /\ client_at i back (tau,ends k J (fst reply) (snd reply)) /\
    stored_terms (fst (fst y)) f ps /\
    stored_terms (fst (fst y)) (S n) (reduced_rows [] 0 v (snd reply)).

Lemma store_first_product : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data site post tau own h F L c f n ps v ret donor rho held mem cmd J,
  let N := product_memory L c v in let K := expression_stack n F in
  let op := put_product (S n) donor c ret in let stack := Automatic c :: K in
  let p := at_host i tau own h op stack in let y := (data,(A.outside false site p,0)) in
  let dest := at_host i rho held mem cmd J in
  es = prefix ++ post -> runs (initial i init) prefix y -> runs y post z ->
  calling (snd z) = Some dest -> client_at i p (tau,Running op stack (State N (product_clock c))) ->
  f < n -> lookup (S n) N = Some (Cell 0 (enc_expression [] 0)) ->
  fetch N (variable_field donor) = Some (V_index 0) -> fits_wide v ->
  factor_declaration i init es K -> stored_terms (fst data) f ps ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  first_stored i init es z tau own f n K L c ps v ret.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End At Old Empty Key Wide Birth Donor.
  assert (Val : fetch N (at_cell c) = Some (V_wide v)) by exact (NativeCxxLogic.fetch_here _ _ _ [] _).
  destruct post as [|e post].
  - assert (Eq : z = y) by now inversion Tail. subst z.
    rewrite app_nil_r in Cut. subst prefix.
    change (Some p = Some dest) in End. unfold p,dest in End.
    injection End as Rho Op Stack Held Mem. subst rho cmd J held mem.
    destruct (coefficient_now i init es Ready Ow Fit Earlier Prior n F data site tau own h stack
      (drop_product ret) N (product_clock c) (variable_field donor) [RLoc (at_cell c)] v
      Birth Beg At Empty Key Wide (EmplaceLocal T_terms N _ _ Val (simple_wide _ Wide)))
      as [Done|Before];[now left|right;now left].
  - assert (Lt : List.length prefix < List.length es) by (rewrite Cut,length_app;cbn [List.length];lia).
    assert (Arg : coefficient_argument N (RLoc (at_cell c)) v) by (right;exists (at_cell c);now split).
    destruct (coefficient_post i init (List.length es) Ready Ow Fit Earlier Prior prefix data site e post
      z dest tau own h stack (drop_product ret) N (product_clock c) (S n) (variable_field donor)
      (RLoc (at_cell c)) v Lt Beg Tail End (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At)
      Key Empty Arg Wide)
      as (events & r & suffix & out & saved & Split & Head & Rest & Back & Save & Seen & Safe &
        (q & gen & tree & stamp & Address & New & Field) & _).
    right;right. exists (prefix ++ events),r,suffix,out,saved.
    split;[now rewrite Cut,Split,app_assoc|]. split;[exact (routed_join _ _ _ _ _ Beg Head)|].
    split;[exact Rest|]. split;[exact Back|]. split;[exact Seen|]. split.
    + rewrite Save. exact (other_terms _ _ _ _ Address (Safe q Address) f ps ltac:(lia) Donor).
    + exists q,gen,tree. split;[now rewrite Save|]. split;[exact New|].
      exact (coefficient_written (actual i) N (product_clock c) (S n) v stamp tree Empty Field).
Qed.

Definition negative_product i init es z a M c f ty k J v more tau own g :=
  let q := at_cell f in let n := S c in let b := S (S n) in
  let ps := (0,v)::more in let m := List.length (enc_terms more) in
  let L := working (S n) (factor_memory n (-1) M) 0 [] 0 in
  let F := negative_stack n a q ty k J in
  let cont := turn_cont (stamped g (terms f)) 0 (S m) m (scale_body (S n) n q) (scale_ret n q) in
  let y := (v * -1)%Z in let clock := product_clock b in
  if NativeCxxInteger.in_kind (KI 128) y then
    if Z.eqb y 0 then
      exists pre data site post live, let p := at_host i tau own live (cont CNext) F in
        let r := (data,(A.outside false site p,0)) in
        es = pre ++ post /\ runs (initial i init) pre r /\ runs r post z /\
        client_at i p (tau,Running (cont CNext) F (State L clock)) /\
        stored_terms (fst data) f ps
    else first_stored i init es z tau own f n F L b ps y cont
  else past_result i init es z tau own (report_product cont) F
    (State L (NativeUnrTablePathRepeat.diagnostic_clock (actual i) clock overflow_text))
    (NativeUnrTablePathRepeat.diagnostic_result (actual i) clock overflow_text).

Lemma scaled_in_run : forall origin i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall a M c f ty k J v more tau own g rho held mem cmd K,
  calling (snd z) = Some (at_host i rho held mem cmd K) ->
  fits_wide v -> limit_item origin i init es z a M c f ty k J ((0,v)::more) tau own g ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  negative_product i init es z a M c f ty k J v more tau own g.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Wide
    (Birth & Fresh & (x & Field) & pre & [data point] & post & out & h & _ & Cut & Beg & Tail & Back & At & Table).
  cbn [snd] in Back. subst point.
  unfold negative_product.
  set (q := at_cell f) in *. set (n := S c) in *. set (b := S (S n)) in *.
  set (ps := (0,v)::more) in *. set (m := List.length (enc_terms more)).
  set (L := working (S n) (factor_memory n (-1) M) 0 [] 0) in *.
  set (F := negative_stack n a q ty k J) in *.
  set (cont := turn_cont (stamped g (terms f)) 0 (S m) m (scale_body (S n) n q) (scale_ret n q)).
  set (dest := at_host i rho held mem cmd K) in *.
  set (row := NativeUnrSource.row_at (stamped g (terms f)) 0).
  set (op := scale_body (S n) n q row cont).
  set (y := (v * -1)%Z). set (clk := product_clock b).
  assert (Kept : lookup f L = Some (Cell g (enc_expression ps x))).
  { unfold L,working,factor_memory,n. now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. }
  assert (Map : map_at T_terms (enc_terms ps) g (State L b) (terms f)).
  { exists (enc_expression ps x). split;[exact Kept|]. split;[now left|reflexivity]. }
  pose proof (map_row _ _ _ _ _ 0 (V_index 0) (V_wide v) Map eq_refl) as Hit.
  assert (Factor : fetch L (at_cell n) = Some (V_wide (-1))).
  { unfold L,working. rewrite NativeCxxLogic.fetch_there by (change (n <> S n);lia).
    exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
  pose proof (product_step (actual i) L b (S n) n q row 0 v (-1) cont F
    (running_below _ _ _ _ _ _ _ _ At) Hit Factor Wide ltac:(unfold fits_wide;lia)) as Steps.
  fold y clk in Steps. destruct (NativeCxxInteger.in_kind (KI 128) y) eqn:OK.
  2: { right. refine (advance_result i init es z tau own (fun _ => op) F L b (Normal (RVal VUnit)) _ _ _ _
        (NativeUnrTablePathRepeat.diagnostic_cost clk overflow_text) dest End _ Steps).
       exists pre,(data,(A.outside false out (at_host i tau own h op F),0)),post,out,h.
       exact (conj Cut (conj Beg (conj Tail (conj eq_refl At)))). }
  destruct (Z.eqb y 0) eqn:Zero.
  - destruct (follow_terms _ _ _ _ Ready Ow Fit Earlier Prior pre data out post tau own h F L b
      f g _ ps x op (cont CNext) F L clk [] dest Cut Beg Tail End At Kept Kept Table Steps)
      as (prefix & r & suffix & live & Split & Before & Keep & Seen & Stored).
    right. exists prefix,r,out,suffix,live. exact (conj Split (conj Before (conj Keep (conj Seen Stored)))).
  - set (N := product_memory L b y).
    assert (Read : lookup f N = Some (Cell g (enc_expression ps x))).
    { unfold N,product_memory. rewrite NativeCxxHeapLogic.lookup_cons_ne by (unfold b,n;lia). exact Kept. }
    destruct (follow_terms _ _ _ _ Ready Ow Fit Earlier Prior pre data out post tau own h F L b
      f g _ ps x op (put_product (S n) row b cont) (Automatic b::F) N clk [] dest
      Cut Beg Tail End At Kept Read Table Steps)
      as (prefix & r & suffix & live & Split & Before & Keep & Seen & Stored).
    assert (Empty : lookup (S n) N = Some (Cell 0 (enc_expression [] 0))).
    { unfold N,product_memory. rewrite NativeCxxHeapLogic.lookup_cons_ne by (unfold b;lia).
      apply NativeCxxHeapLogic.lookup_cons_eq. }
    assert (Key : fetch N (variable_field row) = Some (V_index 0)).
    { unfold N,product_memory. rewrite NativeCxxLogic.fetch_there by (change (f <> b);unfold b,n;lia).
      exact (NativeCxxLogic.fetch_member _ _ F_first _ (V_index 0) Hit eq_refl). }
    exact (store_first_product i init es z Ready Ow Fit Earlier Prior prefix r out suffix tau own live
      (List.tl (List.tl F)) L b f n ps y cont row rho held mem cmd K Split Before Keep End Seen
      ltac:(unfold n;lia) Empty Key (proj1 (NativeKernelLinear.wide_in_kind y) OK) Birth Stored).
Qed.

Definition second_factor i init es z a M c f ty k J ps tau own g nrow out clock :=
  let q := at_cell f in let n := S c in
  let L := working (S n) (factor_memory n (-1) M) nrow out 0 in
  let F := negative_stack n a q ty k J in
  let count := List.length (enc_terms ps) in
  let op := cursor_body (terms f) g 1 count (Nat.pred (Nat.pred count)) (scale_body (S n) n q) (scale_ret n q) in
  exists pre data site post live, let p := at_host i tau own live op F in
    let r := (data,(A.outside false site p,0)) in
    es = pre ++ post /\ runs (initial i init) pre r /\ runs r post z /\
    client_at i p (tau,Running op F (State L clock)) /\
    stored_terms (fst data) f ps /\
    (nrow = 0 /\ out = [] /\ factor_declaration i init es F \/
     stored_terms (fst data) (S n) out).

Lemma scale_continue : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data site post tau own h a M c f ty k J ps g nrow out clock x rho held mem cmd K,
  let q := at_cell f in let n := S c in
  let L := working (S n) (factor_memory n (-1) M) nrow out 0 in
  let F := negative_stack n a q ty k J in
  let count := List.length (enc_terms ps) in
  let op := turn_cont (stamped g (terms f)) 0 count (S (Nat.pred (Nat.pred count))) (scale_body (S n) n q)
    (scale_ret n q) CNext in
  let first := at_host i tau own h op F in let y := (data,(A.outside false site first,0)) in
  let dest := at_host i rho held mem cmd K in
  es = prefix ++ post -> runs (initial i init) prefix y -> runs y post z ->
  calling (snd z) = Some dest -> client_at i first (tau,Running op F (State L clock)) ->
  f < c -> lookup f M = Some (Cell g (enc_expression ps x)) -> 1 < count ->
  stored_terms (fst data) f ps ->
  (nrow = 0 /\ out = [] /\ factor_declaration i init es F \/ stored_terms (fst data) (S n) out) ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  second_factor i init es z a M c f ty k J ps tau own g nrow out clock.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End At Old Field Length Donor Written.
  assert (Map : map_at T_terms (enc_terms ps) g (State L clock) (terms f)).
  { exists (enc_expression ps x). split;[|split;[now left|reflexivity]].
    change (lookup f L = Some (Cell g (enc_expression ps x))). unfold L,working,factor_memory,n.
    now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. }
  destruct (next_in_run _ _ _ _ Ready Ow Fit Earlier Prior prefix data site post tau own h F L clock
    f g ps 0 (Nat.pred (Nat.pred count)) (scale_body (S n) n q) (scale_ret n q) rho held mem cmd K
    Cut Beg Tail End At Map Donor Length)
    as [Done|(before & r & suffix & last & _ & Split & Before & Keep & Seen & Preserved)];[now left|].
  right. exists before,r,last,suffix,h.
  split;[exact Split|]. split;[exact Before|]. split;[exact Keep|].
  split;[exact Seen|]. split;[exact (Preserved _ _ Donor)|].
  destruct Written as [Birth|Stored];[now left|right;exact (Preserved _ _ Stored)].
Qed.

Definition after_first_with (next : nat -> list (nat * Z) -> nat -> Prop) i init es z a M c f ty k J v ix w more tau own g :=
  let n := S c in let b := S (S n) in
  let L := working (S n) (factor_memory n (-1) M) 0 [] 0 in
  let F := negative_stack n a (at_cell f) ty k J in
  let y := (v * -1)%Z in let clock := product_clock b in
  if NativeCxxInteger.in_kind (KI 128) y then
    if Z.eqb y 0 then next 0 [] clock
    else (prior_tree i init es n /\ previous_write i init es) \/
      match serve (actual i) clock 0 [Row (RInt (KU 32)) (RInt (KI 128))] with
      | Some err => past_result i init es z tau own (fun _ => Return (RVal VUnit)) F
          (State L (S clock)) (Thrown err)
      | None => next 1 [(0,y)] (S clock)
      end
  else negative_product i init es z a M c f ty k J v ((ix,w)::more) tau own g.

Definition after_first_product i init es z a M c f ty k J v ix w more tau own g :=
  after_first_with (second_factor i init es z a M c f ty k J ((0,v)::(ix,w)::more) tau own g)
    i init es z a M c f ty k J v ix w more tau own g.

Lemma product_in_range : forall origin i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall a M c f ty k J v ix w more tau own g rho held mem cmd K,
  let ps := (0,v)::(ix,w)::more in
  let dest := at_host i rho held mem cmd K in
  calling (snd z) = Some dest ->
  limit_item origin i init es z a M c f ty k J ps tau own g ->
  negative_product i init es z a M c f ty k J v ((ix,w)::more) tau own g ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  after_first_product i init es z a M c f ty k J v ix w more tau own g.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End (Birth & Old & (x & Field) & _) Paid.
  unfold after_first_product,after_first_with. set (n := S c) in *.
  set (b := S (S n)). set (y := (v * -1)%Z). set (clk := product_clock b).
  destruct (NativeCxxInteger.in_kind (KI 128) y) eqn:OK;[|right;exact Paid].
  unfold negative_product in Paid. fold n b y clk ps in Paid. rewrite OK in Paid.
  set (q := at_cell f) in *. set (F := negative_stack n a q ty k J) in *.
  set (L := working (S n) (factor_memory n (-1) M) 0 [] 0) in *.
  set (m := List.length (enc_terms ((ix,w)::more))).
  set (cont := turn_cont (stamped g (terms f)) 0 (S m) m (scale_body (S n) n q) (scale_ret n q)) in *.
  assert (Len : 1 < List.length (enc_terms ps)) by (cbn [ps enc_terms List.map List.length];lia).
  destruct (Z.eqb y 0) eqn:Zero.
  - destruct Paid as (pre & r & site & post & live & Split & Before & Keep & Seen & Stored).
    exact (scale_continue _ _ _ _ Ready Ow Fit Earlier Prior pre r site post tau own live a M c f ty k J
      ps g 0 [] clk x rho held mem cmd K Split Before Keep End Seen Old Field Len Stored
      (or_introl (conj eq_refl (conj eq_refl Birth)))).
  - destruct Paid as [Lost|(pre & [r node] & post & site & live & Split & Before & Keep & Back & At & Donor & Result)].
    { right;now left. }
    cbn [snd] in Back. subst node.
    unfold coefficient_result in Before,Keep,At,Result. cbn [next memory] in Before,Keep,At,Result.
    fold clk in Before,Keep,At,Result.
    set (N := product_memory L b y) in *.
    destruct (serve (actual i) clk 0 [Row (RInt (KU 32)) (RInt (KI 128))]) as [err|] eqn:Serve.
    + right;right. refine (advance_result i init es z tau own (drop_product cont) (Automatic b::F)
        N (S clk) (Thrown err) _ _ _ _ [] dest End _ _).
      * exists pre,(r,(A.outside false site (response_point (actual i) tau own live (drop_product cont)
          (Automatic b::F) (Thrown err) 0),0)),post,site,live.
        exact (conj Split (conj Before (conj Keep (conj eq_refl At)))).
      * apply pass_drop. apply resting.
    + set (rs := [(0,y)]).
      set (P := working (S n) (factor_memory n (-1) M) 1 rs 0).
      set (U := product_memory P b y).
      assert (Write : update (S n) (Cell 1 (enc_expression rs 0)) N = U).
      { unfold U,P,N,product_memory,L,working. rewrite NativeCxxHeapLogic.update_cons_ne by (unfold b;lia).
        now rewrite NativeCxxHeapLogic.update_cons_eq. }
      change (client_at i (at_host i tau own live (Leave (cont CNext)) (Automatic b::F))
        (tau,Running (Leave (cont CNext)) (Automatic b::F)
          (State (update (S n) (Cell 1 (enc_expression rs 0)) N) (S clk)))) in At.
      rewrite Write in At.
      destruct (follow_expressions _ _ _ _ Ready Ow Fit Earlier Prior pre r site post tau own live (Automatic b::F)
        U (S clk) (Leave (cont CNext)) (cont CNext) F P (S clk) [] dest Split Before Keep End At
        (pass_leave (actual i) b (Cell 0 (V_wide y)) P (S clk) (cont CNext) F [] _ (resting _ _)))
        as (prefix & data & suffix & saved & Cut & Beg & Tail & Seen & Carry).
      assert (Read : lookup f P = Some (Cell g (enc_expression ps x))).
      { unfold P,working,factor_memory,n. now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. }
      assert (New : lookup (S n) P = Some (Cell 1 (enc_expression rs 0))) by apply NativeCxxHeapLogic.lookup_cons_eq.
      assert (Lift : forall j, j < b -> lookup j U = lookup j P).
      { intros j Low. unfold U,product_memory. now rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. }
      destruct (scale_continue _ _ _ _ Ready Ow Fit Earlier Prior prefix data site suffix tau own saved
        a M c f ty k J ps g 1 rs (S clk) x rho held mem cmd K Cut Beg Tail End Seen Old Field Len
        (Carry f g _ ps x (eq_trans (Lift f ltac:(unfold b,n;lia)) Read) Read Donor)
        (or_intror (Carry (S n) 1 _ rs 0%Z (eq_trans (Lift (S n) ltac:(unfold b;lia)) New) New Result)))
        as [Done|Next];[now left|right;now right].
Qed.

Definition last_product i init es z a M c f ty k J v ix w tau own g (nrow : nat) xs clock :=
  let n := S c in let F := negative_stack n a (at_cell f) ty k J in
  let ps := [(0,v);(ix,neg_mod w)] in
  let cont := turn_cont (stamped g (terms f)) 1 2 0 (scale_body (S n) n (at_cell f)) (scale_ret n (at_cell f)) in
  prior_tree i init es n \/
  exists origin, product_post origin i init es z tau own f (S n) (factor_memory n (-1) M) clock F ps xs
    (neg_mod w * -1)%Z ix cont.

Lemma second_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall a M c f ty k J v ix w tau own g nrow xs clk x rho held mem cmd K,
  let ps := [(0,v);(ix,neg_mod w)] in let dest := at_host i rho held mem cmd K in
  calling (snd z) = Some dest -> f < c -> lookup f M = Some (Cell g (enc_expression ps x)) ->
  NativeKernelLinear.machine_width w -> fits_index ix ->
  Forall (fun n => n < ix) (map fst xs) ->
  (forall t, rows t = enc_terms xs -> keyed_by t (map fst xs)) ->
  second_factor i init es z a M c f ty k J ps tau own g nrow xs clk ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  last_product i init es z a M c f ty k J v ix w tau own g nrow xs clk.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Old Field Width Index Below Ordered
    (pre & r & site & post & live & Split & Before & Keep & Seen & Source & Target).
  set (n := S c) in *. set (q := at_cell f) in *.
  set (F := negative_stack n a q ty k J) in *.
  set (L := working (S n) (factor_memory n (-1) M) nrow xs 0) in *.
  set (row := NativeUnrSource.row_at (stamped g (terms f)) 1).
  set (cont := turn_cont (stamped g (terms f)) 1 2 0 (scale_body (S n) n q) (scale_ret n q)).
  set (op := scale_body (S n) n q row cont).
  set (y := (neg_mod w * -1)%Z).
  pose proof (NativeKernelLinear.machine_powers _ Width) as Powers.
  assert (Wide : fits_wide y) by (unfold fits_wide,y,NativeUnrTablePathWrapText.negative_modulus;lia).
  assert (NZ : Z.eqb y 0 = false) by (apply Z.eqb_neq;unfold y,NativeUnrTablePathWrapText.negative_modulus;lia).
  assert (Get : lookup f L = Some (Cell g (enc_expression ps x))).
  { unfold L,working,factor_memory,n. now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. }
  assert (Map : map_at T_terms (enc_terms ps) g (State L clk) (terms f)).
  { exists (enc_expression ps x). split;[exact Get|]. split;[now left|reflexivity]. }
  pose proof (map_row _ _ _ _ _ 1 (V_index ix) (V_wide (neg_mod w)) Map eq_refl) as Hit.
  assert (Factor : fetch L (at_cell n) = Some (V_wide (-1))).
  { unfold L,working. rewrite NativeCxxLogic.fetch_there by (change (n <> S n);lia).
    exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
  pose proof (running_below _ _ _ _ _ _ _ _ Seen) as Low.
  pose proof (Low _ _ Get) as Early.
  pose proof (Low (S n) _ (NativeCxxHeapLogic.lookup_cons_eq _ _ _)) as Fresh.
  pose proof (product_step (actual i) L clk (S n) n q row ix (neg_mod w) (-1) cont F Low Hit Factor
    (NativeUnrTablePathWrapText.negative_modulus_fits _ Width) ltac:(unfold fits_wide;lia)) as Steps.
  fold y in Steps. rewrite (proj2 (NativeKernelLinear.wide_in_kind _) Wide),NZ in Steps.
  set (N := product_memory L clk y).
  set (put := put_product (S n) row clk cont).
  set (Stack := Automatic clk::F).
  destruct (follow_expressions _ _ _ _ Ready Ow Fit Earlier Prior pre r site post tau own live F L clk
    op put Stack N (product_clock clk) [] dest Split Before Keep End Seen Steps)
    as (prefix & data & suffix & saved & Cut & Beg & Tail & At & Carry).
  assert (Lift : forall j, j < clk -> lookup j N = lookup j L).
  { intros j Limit. unfold N,product_memory. now rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. }
  assert (Key : fetch N (variable_field row) = Some (V_index ix)).
  { unfold N,product_memory. rewrite NativeCxxLogic.fetch_there by (change (f <> clk);lia).
    exact (NativeCxxLogic.fetch_member _ _ F_first _ (V_index ix) Hit eq_refl). }
  destruct suffix as [|e suffix].
  - set (last := at_host i tau own saved put Stack) in *.
    assert (Eq : (data,(A.outside false site last,0)) = z) by now inversion Tail.
    assert (Same : Some dest = Some last) by (rewrite <- End,<- Eq;reflexivity).
    unfold dest,last in Same. injection Same as Rho Op St Held Mem. subst rho cmd K held mem.
    assert (Read : lookup (S n) L = Some (Cell nrow (enc_expression xs 0))) by apply NativeCxxHeapLogic.lookup_cons_eq.
    pose proof (eq_trans (Lift (S n) Fresh) Read) as Now.
    assert (Link : stored_terms (fst data) (S n) xs -> row_origin i init (List.length es)
        (fst (fst z)) put (src own saved)).
    { intro Stored. left;left. rewrite <- Eq. unfold local_attachment,put,put_product.
      rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At). intros.
      exact (append_link (fst data) (S n) nrow ix N (product_clock clk) xs 0%Z (variable_field row)
        (RLoc (at_cell clk)) y (drop_product cont) Now Key Index Wide
        (EmplaceLocal T_terms N _ _ (NativeCxxLogic.fetch_here _ _ _ [] _) (simple_wide _ Wide)) Ordered Stored). }
    destruct Target as [(-> & -> & Birth)|Stored].
    + rewrite app_nil_r in Cut. subst prefix.
      destruct (declared_empty _ _ _ Ready Ow Fit Earlier Prior n (List.tl (List.tl F))
        data site tau own saved put Stack N (product_clock clk) Birth Beg At Now)
        as [Lost|(slot & tag & Addr & Stored)];[right;now left|].
      left. apply Link. exists slot,tag,Leaf. exact (conj Addr (conj Stored eq_refl)).
    + left. apply Link. exact (Carry _ _ _ _ _ Read Now Stored).
  - right;right. exists prefix. exact (posted_product i init es z Ready Ow Fit Earlier Prior prefix data site e suffix tau own saved
      f (S n) (factor_memory n (-1) M) clk F nrow ps xs y ix row cont dest Cut Beg Tail End At ltac:(unfold n;lia)
      ltac:(lia) Key Index Wide Below Ordered (Carry _ _ _ _ _ Get (eq_trans (Lift f Early) Get) Source)).
Qed.

Definition last_in_range i init es z a M c f ty k J v ix w tau own g :=
  after_first_with (last_product i init es z a M c f ty k J v ix w tau own g)
    i init es z a M c f ty k J v ix (neg_mod w) [] tau own g.

Lemma product_at_end : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall a M c f ty k J v ix w tau own g x rho held mem cmd K,
  calling (snd z) = Some (at_host i rho held mem cmd K) ->
  f < c -> lookup f M = Some (Cell g (enc_expression [(0,v);(ix,neg_mod w)] x)) ->
  NativeKernelLinear.machine_width w -> 0 < ix -> fits_index ix ->
  after_first_product i init es z a M c f ty k J v ix (neg_mod w) [] tau own g ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  last_in_range i init es z a M c f ty k J v ix w tau own g.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Old Field Width Positive Index.
  unfold after_first_product,last_in_range,after_first_with.
  pose proof (second_in_run i init es z Ready Ow Fit Earlier Prior a M c f ty k J v ix w tau own g) as Second.
  destruct (NativeCxxInteger.in_kind (KI 128) (v * -1));[|intro;now right].
  destruct (Z.eqb (v * -1) 0).
  - apply (Second 0 [] (product_clock (S (S (S c)))) x rho held mem cmd K End Old Field Width Index (Forall_nil _)).
    intros t Rows. split;[unfold indexed;now rewrite Rows|]. split;constructor.
  - intros [Lost|Done];[right;now left|].
    match type of Done with context [match ?r with _ => _ end] => destruct r as [err|] end.
    + right;now right.
    + destruct (Second 1 [(0,(v * -1)%Z)] _ x rho held mem cmd K End Old Field Width Index
        (@Forall_cons nat (fun j => j < ix) 0 [] Positive (Forall_nil _)) (fun t => first_key t _) Done)
        as [Known|Post];[now left|right;now right].
Qed.
