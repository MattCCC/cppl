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
From CppL Require Import NativeUnrTableAllocation NativeUnrTableSecured NativeUnrTableRegistrationTerms
  NativeUnrTablePathSingleton NativeUnrTableSearch.
From CppL Require NativeUnrTableCacheTag NativeUnrTableRecorded NativeUnrTablePosted NativeCxxHeapLogic
  NativeUnrTableCallbacks NativeUnrMarks NativeUnrRun NativeCxxOperands NativeKernelCells.
From CppL Require Import NativeUnrTableCoefficientReturn NativeUnrTableScaleReturn NativeUnrTableConstraintRange NativeUnrTableExpressionFrame.
From CppL Require NativeKernelLinearConstraints.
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
Local Abbreviation direct_recording := (@following BeforeGive event ask_event write_event).

Lemma single_ready : forall E a index key frame t ty factors kind cur tail cont ret q K M f,
  let c := after_variables a index key frame t ty factors kind cur tail cont ret q in
  let k := with_bound a index key frame t ty factors kind cur tail cont ret q f in
  let s := born (enc_expression [] 0) (State M f) in
  exists resume,
    c = Begin (enc_expression [] 0) resume /\
    direct_recording E [] (Running c K (State M f)) (Running (single_call f index k) (Automatic f :: K) (tick s)).
Proof.
  intros. eexists. split;[reflexivity|].
  apply (seen_pass_begin ask_event write_event).
  lazymatch goal with |- context [Running ?next_cmd _ _] =>
    let reduced := eval hnf in next_cmd in change next_cmd with reduced
  end.
  apply (seen_pass_order ask_event write_event).
  intro choice. cbn [born next].
  assert (Mark : NativeUnrMarks.table_here NativeUnrRun.kernel_marks division_scope
    (EMember (EId "single" []) "terms") = true) by (vm_compute; reflexivity).
  rewrite Mark.
  assert (Order : choice mod 2 = 0 \/ choice mod 2 = 1)
    by (pose proof (Nat.mod_upper_bound choice 2 ltac:(discriminate)); lia).
  lazymatch goal with |- context [in_any_order _ ?us _ _] =>
    let head := eval hnf in us in
    lazymatch head with ?x :: ?tail =>
      let rest := eval hnf in tail in
      lazymatch rest with ?y :: _ => change us with [x;y] end
    end
  end.
  unfold in_any_order.
  cbn [map List.length NativeCxxOperands.indexed NativeCxxOperands.ordered].
  destruct Order as [-> | ->];cbn [NativeCxxOperands.taken_out];
    apply (seen_resting ask_event write_event).
Qed.

Lemma single_leaf : forall R M c D f idx k,
  NativeUnrTableReceivers.linked R M c D (single_call f (at_cell idx) k) ->
  fetch M (terms f) = Some (map_value T_terms []) ->
  exists slot tag, addresses R (terms f) = Some slot /\ table_in D slot tag Leaf.
Proof.
  intros *.
  exact (coefficient_leaf R M c D f (at_cell idx) (RVal (V_wide 1)) (fun _ => k)).
Qed.

Local Abbreviation body := (walk segment event segment_step).
Lemma single_return_place : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall prefix data site e rest z dest tau own h K k L f idx ix,
  let c := S (S f) in let M := (f,Cell 0 (enc_expression [] 0)) :: L in
  let cmd := single_call f idx k in let first := at_host i tau own h cmd K in
  let x := (data,(A.outside false site first,0)) in
  let reply := single_result i L f ix in
  List.length prefix < n -> runs (initial i init) prefix x ->
  runs x (e::rest) z -> calling (snd z) = Some dest ->
  src own h = State M c -> fetch M idx = Some (V_index ix) -> fits_index ix ->
  fetch M (terms f) = Some (map_value T_terms []) ->
  exists events y suffix out saved,
    let target := (tau, ends (fun _ => k) K (fst reply) (snd reply)) in
    let back := response_point (actual i) tau own saved (fun _ => k) K (snd reply) 0 in
    e::rest = events ++ suffix /\ runs x events y /\ runs y suffix z /\
    snd y = (A.outside false out back,0) /\ fst (fst y) = save (fst data) out /\
    client_at i back target /\
    (forall slot, addresses (fst data) (terms f) = Some slot -> NativeUnrTableRegionUpdate.ordinary_update (fst data) out slot) /\
    (exists slot tag t version,
       addresses (fst data) (terms f) = Some slot /\
       table_in (memory (space (fst (fst y)))) slot tag t /\
       map_at T_terms (rows t) version (fst reply) (terms f)) /\
    exists from, locate (fst data) first = Some from /\ body (AtSite from first) events (AtClient out back).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Lt Run Path End Source Index Size Empty.
  assert (Reply : coefficient_result (actual i) (State M c) f ix 1 = reply).
  { unfold reply,single_result,coefficient_result. cbn [next memory]. fold c.
    change [Row (i_key T_terms) (i_value T_terms)] with [Row (RInt (KU 32)) (RInt (KI 128))].
    destruct (serve (actual i) c 0 [Row (RInt (KU 32)) (RInt (KI 128))]); [reflexivity|].
    unfold M. now rewrite NativeUnrTableTree.update_cons_eq. }
  destruct (coefficient_post_at i init n Ready Ow Fit Earlier Prior prefix data site e rest z dest
    tau own h K (fun _ => k) M c f idx (RVal (V_wide 1)) 1 ix Lt Run Path End Source Index Size
    (NativeCxxHeapLogic.lookup_cons_eq _ _ _) (or_introl eq_refl)
    ltac:(unfold NativeKernelObjects.fits_wide;lia))
    as (events & y & suffix & out & saved & Cut & Head & Tail & Back & Save & At & Changed & Store & Found).
  rewrite Reply in Back,At,Store,Found.
  exists events,y,suffix,out,saved. exact (conj Cut (conj Head (conj Tail
    (conj Back (conj Save (conj At (conj Changed (conj Store Found)))))))).
Qed.

Lemma single_return_at : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall prefix data site e rest z dest tau own h K k L f idx ix,
  let c := S (S f) in let M := (f,Cell 0 (enc_expression [] 0)) :: L in
  let cmd := single_call f (at_cell idx) k in let first := at_host i tau own h cmd K in
  let x := (data,(A.outside false site first,0)) in
  let reply := single_result i L f ix in
  List.length prefix < n -> runs (initial i init) prefix x ->
  runs x (e::rest) z -> calling (snd z) = Some dest ->
  src own h = State M c -> fetch M (at_cell idx) = Some (V_index ix) -> fits_index ix ->
  fetch M (terms f) = Some (map_value T_terms []) ->
  exists events y suffix out saved,
    let target := (tau, ends (fun _ => k) K (fst reply) (snd reply)) in
    let back := response_point (actual i) tau own saved (fun _ => k) K (snd reply) 0 in
    e::rest = events ++ suffix /\ runs x events y /\ runs y suffix z /\
    snd y = (A.outside false out back,0) /\ fst (fst y) = save (fst data) out /\
    client_at i back target /\
    (forall slot, addresses (fst data) (terms f) = Some slot -> NativeUnrTableRegionUpdate.ordinary_update (fst data) out slot) /\
    (exists slot tag t version,
       addresses (fst data) (terms f) = Some slot /\
       table_in (memory (space (fst (fst y)))) slot tag t /\
       map_at T_terms (rows t) version (fst reply) (terms f)) /\
    exists from, locate (fst data) first = Some from /\ body (AtSite from first) events (AtClient out back).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros *.
  exact (single_return_place i init n Ready Ow Fit Earlier Prior prefix data site e rest z dest
    tau own h K k L f (at_cell idx) ix).
Qed.

Lemma single_return : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall prefix data site e rest z dest tau own h K k L f idx,
  let c := S (S f) in let M := (f,Cell 0 (enc_expression [] 0)) :: L in
  let cmd := single_call f (at_cell idx) k in let first := at_host i tau own h cmd K in
  let x := (data,(A.outside false site first,0)) in
  let reply := single_result i L f 0 in
  List.length prefix < n -> runs (initial i init) prefix x ->
  runs x (e::rest) z -> calling (snd z) = Some dest ->
  src own h = State M c -> fetch M (at_cell idx) = Some (V_index 0) ->
  fetch M (terms f) = Some (map_value T_terms []) ->
  exists events y suffix out saved,
    let target := (tau, ends (fun _ => k) K (fst reply) (snd reply)) in
    let back := response_point (actual i) tau own saved (fun _ => k) K (snd reply) 0 in
    e::rest = events ++ suffix /\ runs x events y /\ runs y suffix z /\
    snd y = (A.outside false out back,0) /\ fst (fst y) = save (fst data) out /\
    client_at i back target /\
    exists from, locate (fst data) first = Some from /\ body (AtSite from first) events (AtClient out back).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Lt Run Path End Source Index Empty.
  destruct (single_return_at i init n Ready Ow Fit Earlier Prior prefix data site e rest z dest tau own h K k L f idx 0
    Lt Run Path End Source Index ltac:(unfold fits_index;cbn;lia) Empty)
    as (events & y & suffix & out & saved & Cut & Head & Tail & Back & Save & At & _ & _ & Found).
  exists events,y,suffix,out,saved. exact (conj Cut (conj Head (conj Tail
    (conj Back (conj Save (conj At Found)))))).
Qed.

From CppL Require Import NativeUnrTableCopiedRows NativeUnrTableRegionUpdate NativeUnrTableLogic.
From CppL Require NativeUnrTableBuilder NativeUnrBufferEvidence.
From CppL Require Import NativeUnrTableRegistrationConstrain NativeUnrTableBuildLimitText NativeUnrTableBuildNegated
  NativeUnrTableScaleProduct NativeUnrTableScaleText NativeUnrTableSubtractResult NativeUnrTableRangeSteps NativeUnrTableArguments
  NativeUnrTableRegistrationFlow NativeUnrTableRegistrationInput NativeUnrTableClientPath.
From CppL Require NativeCxxInteger NativeKernelLinear NativeUnrSource NativeUnrRun NativeUnrMarks.
Import BodySteps.

Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class
  NativeUnrMarks.table_entry NativeUnrMarks.given_here.

Lemma machine_bound_reads : forall E M n a p ty w s rows x ret K,
  fetch M p = Some (enc_expression rows x) -> fetch M ty = Some (type_value (S w) s) ->
  Syntax.int_ty_ok (S w) s = true ->
  direct_recording E [] (Running (limit_call a p ty ret) K (State M n))
    (Running (Invoke 461 [RLoc p] (below_entry a p ty)) (Caller ret::K) (State M n)).
Proof.
  intros * Get Ty OK. unfold limit_call. nested_call. expose_source.
  eapply (seen_pass_peek ask_event write_event);[exact Get|reflexivity|expose_source].
  eapply (seen_pass_peek ask_event write_event);[exact Ty|reflexivity|expose_source].
  eapply (seen_passage_join ask_event write_event _ [] _ _ [] _
    (machine_observed ask_event write_event E (State M n) ty w s _ _ Ty OK)).
  expose_source. apply (seen_resting ask_event write_event).
Qed.

Lemma negation_reads : forall E M n q rhs x ret K,
  fetch M q = Some (enc_expression rhs x) ->
  direct_recording E [] (Running (Invoke 461 [RLoc q] ret) K (State M n))
    (Running (negate_call q) (Caller ret :: K) (State M (S n))).
Proof.
  intros * Get. nested_call. expose_source.
  eapply (seen_pass_peek ask_event write_event);[exact Get|reflexivity|].
  expose_source. apply (seen_pass_order ask_event write_event).
  intro digit. cbv beta. binary_arguments. expose_source. apply (seen_resting ask_event write_event).
Qed.

Lemma negative_scale_start : forall E M n q rhs x K,
  let N := working (S n) (factor_memory n (-1) M) 0 [] 0 in
  fetch M q = Some (enc_expression rhs x) ->
  exists k,
  let cut := Running (Begin (enc_expression [] 0) k) (Automatic n :: Caller negated_return :: K)
    (State (factor_memory n (-1) M) (S n)) in
  direct_recording E [] (Running (negate_call q) K (State M n)) cut /\ direct_recording E [] cut
    (Running (scale_range n q (scale_ret n q)) (scale_stack n negated_return K) (State N (S (S n)))).
Proof.
  intros * Get. eexists. split.
  unfold negate_call. nested_call. expose_source.
  eapply (seen_pass_peek ask_event write_event);[exact Get|reflexivity|].
  expose_source. apply (seen_pass_begin ask_event write_event).
  expose_source. apply (seen_resting ask_event write_event).
  apply (seen_pass_begin ask_event write_event).
  assert (NoClass : NativeUnrSource.constructed_class NativeUnrRun.kernel_marks (TyName "Expression" []) INone = None)
    by (vm_compute; reflexivity).
  assert (NoDtor : destructor kernel_tables (RClass C_Expression) = None) by (vm_compute; reflexivity).
  rewrite NoClass, NoDtor. expose_source. apply (seen_resting ask_event write_event).
Qed.

Lemma negative_scale_reads : forall E M n q rhs x K,
  let N := working (S n) (factor_memory n (-1) M) 0 [] 0 in
  fetch M q = Some (enc_expression rhs x) ->
  direct_recording E [] (Running (negate_call q) K (State M n))
    (Running (scale_range n q (scale_ret n q)) (scale_stack n negated_return K) (State N (S (S n)))).
Proof.
  intros * Get. destruct (negative_scale_start E M n q rhs x K Get) as (k & Enter & Exit).
  exact (seen_passage_join ask_event write_event E [] _ _ [] _ Enter Exit).
Qed.

Definition bound_first f n :=
  let p := at_cell f in
  Invoke 133 [RLoc (terms f)] (fun first =>
    Invoke 134 [RLoc (terms f)] (fun last =>
      NativeUnrSource.turns_over 123 125 1 first last (scale_body (S n) n p) (scale_ret n p))).

Lemma bound_declaration_at : forall ix E M n a f ty w sign fields K index key frame t factors kind cur tail cont ret q,
  let c := with_bound a index key frame t ty factors kind cur tail cont ret q f in
  let p := at_cell f in let next := S n in
  let N := working (S next) (factor_memory next (-1) M) 0 [] 0 in
  f < n ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M p = Some (enc_expression [(ix,1%Z)] 0) ->
  fetch M ty = Some (type_value (S w) sign) ->
  Syntax.int_ty_ok (S w) sign = true ->
  exists resume k,
    let start := Running c K (State M n) in
    let cmd := bound_first f next in
    let F := scale_stack next negated_return (Caller (below_entry a p ty) :: Caller resume :: K) in
    let G := Automatic next :: Caller negated_return :: Caller (below_entry a p ty) :: Caller resume :: K in
    let cut := Running (Begin (enc_expression [] 0) k) G (State (factor_memory next (-1) M) (S next)) in
    bound_continues a f ty c resume /\
    direct_recording E [] start cut /\ direct_recording E [] cut (Running cmd F (State N (S (S next)))) /\
    fetch N (terms f) = Some (map_value T_terms [(V_index ix,V_wide 1)]).
Proof.
  intros * Fresh Builder Get Typed OK.
  assert (Rows : fetch N (terms f) = Some (map_value T_terms [(V_index ix,V_wide 1)])).
  { unfold N,working,factor_memory. do 2 rewrite NativeCxxLogic.fetch_there by (cbn;lia).
    eapply NativeCxxLogic.fetch_member;[exact Get|reflexivity]. }
  destruct (bound_start BeforeGive E M n a index key frame t ty factors kind cur tail cont ret q f K fields Builder)
    as (resume & Resume & Initial).
  assert (Into : direct_recording E [] (Running c K (State M n))
    (Running (negate_call p) (Caller (below_entry a p ty) :: Caller resume :: K) (State M next))).
  { exact (seen_passage_join ask_event write_event E [] _ _ [] _ Initial
      (seen_passage_join ask_event write_event E [] _ _ [] _
        (machine_bound_reads E M n a p ty w sign _ _ resume K Get Typed OK)
        (negation_reads E M n p _ _ _ _ Get))). }
  destruct (negative_scale_start E M next p _ _ (Caller (below_entry a p ty) :: Caller resume :: K) Get)
    as (k & Start & After).
  exists resume,k. split;[exact Resume|]. split;[exact (seen_passage_join ask_event write_event E [] _ _ [] _ Into Start)|].
  split;[|exact Rows].
  refine (seen_passage_join ask_event write_event E [] _ _ [] _ After _).
  destruct range_marks as (Here & _ & First & Past & Star & Next).
  unfold scale_range,scale_terms,NativeUnrSource.range_from. rewrite Here,First,Past,Star,Next.
  cbn [sequel load]. eapply (seen_pass_load ask_event write_event);
    [exact Rows|reflexivity|reflexivity|apply (seen_resting ask_event write_event)].
Qed.

Lemma bound_declaration : forall E M n a f ty w sign fields K index key frame t factors kind cur tail cont ret q,
  let c := with_bound a index key frame t ty factors kind cur tail cont ret q f in
  let p := at_cell f in let next := S n in
  let N := working (S next) (factor_memory next (-1) M) 0 [] 0 in
  f < n ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M p = Some (enc_expression [(0,1%Z)] 0) ->
  fetch M ty = Some (type_value (S w) sign) ->
  Syntax.int_ty_ok (S w) sign = true ->
  exists resume k,
    let start := Running c K (State M n) in
    let cmd := bound_first f next in
    let F := scale_stack next negated_return (Caller (below_entry a p ty) :: Caller resume :: K) in
    let G := Automatic next :: Caller negated_return :: Caller (below_entry a p ty) :: Caller resume :: K in
    let cut := Running (Begin (enc_expression [] 0) k) G (State (factor_memory next (-1) M) (S next)) in
    bound_continues a f ty c resume /\
    direct_recording E [] start cut /\ direct_recording E [] cut (Running cmd F (State N (S (S next)))) /\
    fetch N (terms f) = Some (map_value T_terms [(V_index 0,V_wide 1)]).
Proof.
  intros * Fresh Builder Get Typed OK.
  exact (bound_declaration_at 0 E M n a f ty w sign fields K index key frame t factors kind cur tail cont ret q
    Fresh Builder Get Typed OK).
Qed.

Lemma bound_scan : forall E M n a f ty w sign fields K index key frame t factors kind cur tail cont ret q,
  let c := with_bound a index key frame t ty factors kind cur tail cont ret q f in
  let p := at_cell f in let next := S n in
  let N := working (S next) (factor_memory next (-1) M) 0 [] 0 in
  f < n ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M p = Some (enc_expression [(0,1%Z)] 0) ->
  fetch M ty = Some (type_value (S w) sign) ->
  Syntax.int_ty_ok (S w) sign = true ->
  exists resume,
    let start := Running c K (State M n) in
    let cmd := bound_first f next in
    let F := scale_stack next negated_return (Caller (below_entry a p ty) :: Caller resume :: K) in
    direct_recording E [] start (Running cmd F (State N (S (S next)))) /\
    fetch N (terms f) = Some (map_value T_terms [(V_index 0,V_wide 1)]).
Proof.
  intros * Fresh Builder Get Typed OK.
  destruct (bound_declaration E M n a f ty w sign fields K index key frame t factors kind cur tail cont ret q
    Fresh Builder Get Typed OK) as (resume & k & _ & Head & Tail & Fetch).
  exists resume. split;[exact (seen_passage_join ask_event write_event E [] _ _ [] _ Head Tail)|exact Fetch].
Qed.

Lemma single_history : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n ->
  forall prefix data site tau own h K k idx f from events y out back gap z
    flag st u rho cmd J held mem last rows,
  let c := single_call f (at_cell idx) k in
  let first := at_host i tau own h c K in
  let x := (data,(A.outside false site first,0)) in
  let dest := at_host i rho held mem cmd J in
  List.length prefix < n -> runs (initial i init) prefix x ->
  fetch (memory (src own h)) (at_cell idx) = Some (V_index 0) ->
  locate (fst data) first = Some from ->
  body (AtSite from first) events (AtClient out back) ->
  runs x events y -> fst (fst y) = save (fst data) out ->
  snd y = (A.outside false out back,0) ->
  List.length (prefix ++ events) + List.length gap <= n ->
  runs y gap z -> walk NativeUnrBufferEndpoint.point event non_table_step back gap last ->
  effects gap = [] -> f < P.clock (snd y) ->
  z = (fst z,(A.Point (flag,AtClient st dest) dest [] u,0)) ->
  fetch (memory (src held mem)) (terms f) = Some (map_value T_terms rows) ->
  indexed_history i init n (fst (fst z)) (src held mem) (terms f) T_terms rows.
Proof.
  intros * Ready Ow Fit Earlier. intros * Lt Run Ix Found Text Head Store Back Bound Tail Walk Safe Old End Get.
  exact (coefficient_history i init n Ready Ow Fit Earlier prefix data site tau own h K
    (fun _ => k) (at_cell idx) (RVal (V_wide 1)) f from events y out back gap z
    flag st u rho cmd J held mem last rows Lt Run Ix Found Text Head Store Back Bound Tail Walk Safe Old End Get).
Qed.

From CppL Require Import NativeUnrTableCopyReceipt NativeUnrTableInput NativeUnrTableOrigin
  NativeUnrTableCopiedRows.
From CppL Require Import NativeUnrTableSumCalls NativeUnrTableBirth NativeUnrTableSubtractRange NativeUnrTableScaleProduct
  NativeUnrTableScaleText NativeUnrTableScaleMultiply NativeUnrTableSubtractLoop.

Definition bound_item f n g :=
  let q := stamped g (terms f) in
  let body := scale_body (S n) n (at_cell f) in let ret := scale_ret n (at_cell f) in
  body (NativeUnrSource.row_at q 0) (turn_cont q 0 1 0 body ret).

Lemma bound_dereference : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data site e rest tau own h K M c f n g dest,
  let p := terms f in let q := stamped g p in
  let code := scale_body (S n) n (at_cell f) in let ret := scale_ret n (at_cell f) in
  let cmd := NativeUnrSource.turns_over 123 125 1 (RVal (VIter q 0)) (RVal (VIter q 1)) code ret in
  let first := at_host i tau own h cmd K in let x := (data,(A.outside false site first,0)) in
  es = prefix ++ e :: rest -> runs (initial i init) prefix x -> runs x (e::rest) z ->
  calling (snd z) = Some dest -> src own h = State M c ->
  map_at T_terms [(V_index 0,V_wide 1)] g (State M c) p ->
  exists pre y suffix out,
    let start := at_host i tau own h (bound_item f n g) K in
    only_reads i init prefix pre /\
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    snd y = (A.outside false out start,0) /\ client_at i start (tau,Running (bound_item f n g) K (State M c)) /\
    headers (fst (fst y)) = headers (fst data) /\ memory (space (fst (fst y))) = memory (space (fst data)).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros *.
  exact (one_dereference i init es z Ready Ow Fit Earlier Prior prefix data site e rest tau own h K
    M c p g T_terms (V_index 0) (V_wide 1) code ret dest).
Qed.

Lemma bound_body : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix entry e rest tau own h K M c f n g rho held mem cmd J,
  let first := at_host i tau own h (bound_first f n) K in
  let dest := at_host i rho held mem cmd J in
  es = prefix ++ e :: rest -> runs (initial i init) prefix entry -> runs entry (e::rest) z ->
  calling (snd entry) = Some first -> calling (snd z) = Some dest -> src own h = State M c ->
  map_at T_terms [(V_index 0,V_wide 1)] g (State M c) (terms f) ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  exists pre y suffix out saved,
    let start := at_host i tau own saved (bound_item f n g) K in
    only_reads i init prefix pre /\
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    snd y = (A.outside false out start,0) /\ client_at i start (tau,Running (bound_item f n g) K (State M c)) /\
    headers (fst (fst y)) = headers (fst (fst entry)) /\
    memory (space (fst (fst y))) = memory (space (fst (fst entry))).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail Here End Source Map.
  exact (one_body i init es z Ready Ow Fit Earlier Prior prefix entry e rest tau own h K
    M c (terms f) g T_terms (V_index 0) (V_wide 1) (scale_body (S n) n (at_cell f))
    (scale_ret n (at_cell f)) rho held mem cmd J Cut Beg Tail Here End Source Map I).
Qed.

Lemma begin_outgoing : forall R a v, outgoing R = None -> outgoing (begin_cell R a v) = None.
Proof.
  intros * Clear. unfold begin_cell. destruct (expression (at_cell a) v) as [[p fresh]|].
  - unfold take_tree. rewrite Clear. destruct fresh;exact Clear.
  - destruct v;try exact Clear.
    + destruct (Pos.eqb _ _);exact Clear.
    + destruct rows;exact Clear.
Qed.

(* Releasing a Builder frame writes its counter, even when a returned
   Expression still owns the ordered table waiting for its caller. *)
Definition scalar_effect (e : event) :=
  match e with ChangeCell _ _ (VInt _ _) => True | _ => False end.

Lemma keeps_outgoing : forall pending first es last, without_gives first es last ->
  forall r site z, runs (r,(A.outside false site first,0)) es z ->
  Forall scalar_effect (effects es) -> (forall v, In (BeginCell v) es -> pending = None) ->
  (snd (snd r) = None \/ exists E tau p k K own h, first = (E,(tau,H.PRunning (Peek p k) K own h))) ->
  outgoing (fst r) = pending -> outgoing (fst (fst z)) = pending.
Proof.
  intros * Path. induction Path as [first|first e mid rest last Plain Tail IH];
    intros r site z Run Safe Born Start Empty.
  - inversion Run. exact Empty.
  - inversion Run as [|? j [t w] fs ? One More];subst j fs.
    change (Forall scalar_effect (observed ask_event write_event e ++ effects rest)) in Safe.
    apply Forall_app in Safe as [Now Later].
    destruct (transfers_excluded _ _ _ Plain) as [Skip Host].
    pose proof (unarmed_step _ _ _ _ _ _ _ Host One) as Eq. subst w.
    assert (Pick : select (fst r) (A.outside false site first,0) = Some (A.outside false site first,0)).
    { unfold select. cbn [calling A.outside]. now rewrite (proj1 (non_table_step_exact _ _ _ Host)). }
    assert (Idle : prepare r (A.outside false site first,0) = Some (fst r)).
    { unfold prepare. destruct (copying _ _) as [[[[[E src] p] x] ds]|] eqn:Copy;[|reflexivity].
      rewrite (proj1 (acquire_prepared _ _ _ _ _ _ _ _ _ _ Copy One)) in Now.
      inversion Now;contradiction. }
    unfold stepP in One. rewrite Pick,Idle in One.
    destruct (P.stepP _) as [[ev v]|];[|discriminate]. injection One as -> <- ->.
    assert (Clear : next_return (snd (snd r)) (A.outside false site first,0) e = None /\
      returning_local (snd (snd r)) (A.outside false site first,0) e = None).
    { unfold next_return,returning_local. cbn [fst snd A.active A.outside]. rewrite Skip.
      destruct Start as [Clear|(E & tau & p & k & K & own & h & ->)].
      - rewrite Clear. destruct e;try (destruct o);try (split;reflexivity).
        all: destruct (snd (snd first));try (split;reflexivity);destruct c;split;reflexivity.
      - pose proof (proj2 (non_table_step_exact _ _ _ Host)) as Act.
        unfold B.stepP,B.advance,H.ppace,H.pstep,H.pperform in Act. cbn [fst snd] in Act.
        destruct (H.whole own p);[injection Act as <- _;split;reflexivity|].
        destruct (resolve _ own h p) as [l|];[destruct (spot_fetch h l)|];
          injection Act as <- _;split;reflexivity. }
    destruct Clear as [Next Done]. unfold finish_event in More |- *. rewrite Done in More.
    refine (IH _ site _ More Later (fun v InV => Born v (or_intror InV)) (or_introl Next) _).
    change (outgoing (client_event (fst r) first e) = pending).
    unfold client_event. destruct (snd (snd first));try exact Empty;destruct e;try exact Empty.
    all: try (rewrite (Born _ (or_introl eq_refl)) in Empty |- *;now apply begin_outgoing).
    all: inversion Now as [|? ? Scalar _];subst.
    all: match type of Scalar with context [ChangeCell ?b _ ?v] =>
      destruct b;[reflexivity|destruct v;reflexivity || contradiction] end.
Qed.

Lemma no_detach : forall first es last, without_gives first es last ->
  forall r site z, runs (r,(A.outside false site first,0)) es z -> effects es = [] ->
  (snd (snd r) = None \/ exists E tau p k K own h, first = (E,(tau,H.PRunning (Peek p k) K own h))) ->
  outgoing (fst r) = None -> outgoing (fst (fst z)) = None.
Proof.
  intros * Walk r site z Run Safe.
  refine (keeps_outgoing None _ _ _ Walk r site z Run _ (fun _ _ => eq_refl)).
  rewrite Safe. constructor.
Qed.

Lemma opened_expression_consumed : forall i tau own h K k r site es z last val p clear,
  let c := Begin val k in
  let first := at_host i tau own h c K in
  let y := (r,(A.outside false site first,0)) in
  runs y es z -> without_gives first es last ->
  effects es = [] -> es <> [] ->
  NativeUnrTableStorage.expression (at_cell (next (client h))) val = Some (p,clear) ->
  outgoing (fst (fst z)) = None.
Proof.
  intros * Tail Path Quiet MoreCells Source.
  destruct es as [|e es];[contradiction|].
  inversion Path as [|? j mid fs ? No Rest];subst j fs.
  destruct (transfers_excluded _ _ _ No) as [_ Head].
  inversion Tail as [|? j [t w] fs ? Step More];subst j fs.
  pose proof (unarmed_step _ _ _ _ _ _ _ Head Step) as Eq. subst w.
  destruct r as [R old].
  assert (Pick : select R (snd y) = Some (snd y)) by reflexivity.
  assert (Idle : prepare (R,old) (snd y) = Some R) by (destruct old as [[[l x]|] mark];reflexivity).
  unfold y,stepP in Step. cbn [fst] in Step. cbn [snd y] in Pick,Idle.
  rewrite Pick,Idle in Step.
  destruct (P.stepP _) as [[ev v]|] eqn:One;[|discriminate].
  injection Step as Ev Data State. subst ev t v.
  assert (Event : e = BeginCell val).
  { unfold non_table_step in Head. cbn [at_table] in Head.
    injection Head as <- _. reflexivity. }
  subst e. refine (no_detach _ _ _ Rest _ site _ More Quiet (or_introl eq_refl) _).
  change (outgoing (begin_cell R (next (client h)) val) = None).
  unfold begin_cell. rewrite Source.
  unfold take_tree. destruct (outgoing R) eqn:Clear;[reflexivity|destruct clear;exact Clear].
Qed.

Lemma expression_consumed : forall i tau own h K k r site es z last,
  let c := Begin (enc_expression [] 0) k in
  let first := at_host i tau own h c K in
  let y := (r,(A.outside false site first,0)) in
  runs y es z -> without_gives first es last ->
  effects es = [] -> at_table last = true -> outgoing (fst (fst z)) = None.
Proof.
  intros * Tail Path Quiet Here.
  refine (opened_expression_consumed i tau own h K k r site es z last (enc_expression [] 0)
    (terms (next (client h))) true Tail Path Quiet _ eq_refl).
  intros ->. inversion Path;subst. discriminate Here.
Qed.

Lemma recorded_parts : forall (mode : path_mode) i tau own h c K M n mid J U d cmd F L f xs ys,
  client_at i (at_host i tau own h c K) (tau,Running c K (State M n)) ->
  @following mode event ask_event write_event (actual i) xs (Running c K (State M n)) (Running mid J (State U d)) ->
  @following mode event ask_event write_event (actual i) ys (Running mid J (State U d)) (Running cmd F (State L f)) ->
  exists pre live post final,
    walk NativeUnrBufferEndpoint.point event
      (match mode with ClientOnly => non_table_step | BeforeGive => non_giving_step
       | _ => NativeUnrBufferEndpoint.stepP end)
      (at_host i tau own h c K) pre (at_host i tau own live mid J) /\
    effects pre = xs /\ src own live = State U d /\
    walk NativeUnrBufferEndpoint.point event
      (match mode with ClientOnly => non_table_step | BeforeGive => non_giving_step
       | _ => NativeUnrBufferEndpoint.stepP end)
      (at_host i tau own live mid J) post (at_host i tau own final cmd F) /\
    effects post = ys /\ src own final = State L f.
Proof.
  intros * ((_ & Seen) & (_ & _ & _ & Tags) & _) First Second.
  destruct (First (turn (actual i))) as (pre & Head & Take).
  destruct (Second (turn (actual i))) as (post & Tail & Give).
  replace (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) with (actual i) in Head,Tail
    by (generalize (actual i); intros []; reflexivity).
  destruct (replayed _ _ _ _ Head I tau own h Seen Tags)
    as (live & Start & _ & Now & Track).
  destruct (replayed _ _ _ _ Tail I tau own live Now Track)
    as (final & Stop & _ & End & _).
  exists pre,live,post,final. split;[exact Start|]. split;[exact Take|]. split;[inversion Now;reflexivity|].
  split;[exact Stop|]. split;[exact Give|]. inversion End. reflexivity.
Qed.

Lemma scaled_item : forall E f n M K,
  let c := S (S n) in let state := State M c in
  NativeCxxLogic.below c M ->
  map_at T_terms [(V_index 0,V_wide 1)] 1 state (terms f) ->
  fetch M (at_cell n) = Some (V_wide (-1)) ->
  recording E [ChangeCell false (at_cell c) (V_wide (-1))]
    (Running (bound_item f n 1) K state)
    (Running (scaled_put f n) (Automatic c :: K) (State (product_memory M c (-1)) (product_clock c))).
Proof.
  intros * Below Map Factor.
  pose proof (map_row _ _ _ _ _ 0 (V_index 0) (V_wide 1) Map eq_refl) as Hit.
  destruct (product_evaluation E M c (S n) n (at_cell f) (coefficient_at f) 0 1 (-1)
    (bound_loop f n) K Below Hit Factor ltac:(unfold NativeKernelObjects.fits_wide;lia)
    ltac:(unfold NativeKernelObjects.fits_wide;lia)) as (next & Head & Tail).
  change (NativeCxxInteger.in_kind (KI 128) (1 * -1)) with true in Tail.
  change ((1 * -1 =? 0)%Z) with false in Tail.
  change (NativeCxxInteger.convert (KI 128) (1 * -1)) with (-1)%Z in Head.
  exact (seen_passage_join ask_event write_event E [ChangeCell false (at_cell c) (V_wide (-1))] _ _ [] _ Head Tail).
Qed.

Lemma scaled_key : forall f n M,
  let c := S (S n) in let N := product_memory M c (-1) in
  f < n -> map_at T_terms [(V_index 0,V_wide 1)] 1 (State M c) (terms f) ->
  fetch N (variable_field (coefficient_at f)) = Some (V_index 0).
Proof.
  intros * Older Map.
  pose proof (map_row _ _ _ _ _ 0 (V_index 0) (V_wide 1) Map eq_refl) as Pair.
  pose proof (NativeCxxLogic.fetch_member _ _ F_first _ (V_index 0) Pair eq_refl) as Key.
  unfold N,product_memory. rewrite NativeCxxLogic.fetch_there by (change (f <> c);unfold c;lia). exact Key.
Qed.

Lemma scaled_receiver : forall i R f n M slot tag,
  let c := S (S n) in let N := product_memory M c (-1) in
  let st := State N (product_clock c) in
  f < n ->
  addresses R (terms (S n)) = Some slot -> table_in (memory (space R)) slot tag Leaf ->
  fetch M (at_cell (S n)) = Some (enc_expression [] 0) ->
  map_at T_terms [(V_index 0,V_wide 1)] 1 (State M c) (terms f) ->
  local_attachment i R (scaled_put f n) st.
Proof.
  intros * Older Addr Table Empty Map.
  pose proof (scaled_key f n M Older Map) as Ix.
  assert (Get : fetch N (terms (S n)) = Some (map_value T_terms [])).
  { unfold N,product_memory. rewrite NativeCxxLogic.fetch_there by (change (S n <> c);unfold c;lia).
    eapply NativeCxxLogic.fetch_member;[exact Empty|reflexivity]. }
  destruct (fetched_rows st (terms (S n)) _ _ _ [] Get) as (g & At).
  assert (Wide : NativeKernelObjects.fits_wide (-1)) by (unfold NativeKernelObjects.fits_wide;lia).
  intros _ _ _ _. refine (AtNumericInsert _ _ _ _ T_terms slot tag Leaf [] g (terms (S n))
    (variable_field (coefficient_at f)) 0 137 [RLoc (at_cell c)] (V_wide (-1)) (V_wide (-1))
    (drop_product (bound_loop f n)) Addr eq_refl eq_refl Table _ At _ Ix _ _ (wide_coerces _ Wide)).
  - split;[reflexivity|]. split;constructor.
  - split;[reflexivity|]. constructor;[eexists;reflexivity|constructor].
  - unfold fits_index;cbn;lia.
  - apply EmplaceLocal;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|exact (simple_wide _ Wide)].
Qed.

Definition clear_fields i init a (prefix : list event) :=
  (forall f, f <> F_terms -> f <> F_variables_ ->
    calls_before (reads_field (NativeCxxValue.member (at_cell a) f)) i init a (List.length prefix)) /\
  (forall lo, ~ calls_before (reads_field (NativeCxxValue.member (at_cell a) F_variables_)) i init a lo ->
    field_since i init a F_variables_ lo (List.length prefix)).

Lemma clear_through_terms : forall i init a pre post,
  clear_fields i init a pre -> terms_only i init pre post -> clear_fields i init a post.
Proof.
  intros * [Before Registered] Steps. split.
  - intros f Terms Vars. exact (other_fields _ _ _ _ Steps a f Terms (Before f Terms Vars)).
  - intros lo Known. exact (other_fields_selected _ _ _ _ Steps _ a F_variables_ ltac:(discriminate)
      (Registered lo Known)).
Qed.

Lemma clear_through_reads : forall i init a pre post,
  clear_fields i init a pre -> only_reads i init pre post -> clear_fields i init a post.
Proof.
  intros * Before Steps. exact (clear_through_terms _ _ _ _ _ Before (reads_terms_only _ _ _ _ Steps)).
Qed.

Lemma product_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix entry suffix site tau own h K M f n slot tag donor version tree r b st u rho cmd J held mem,
  let c := S (S n) in let item := bound_item f n 1 in let first := at_host i tau own h item K in
  let dest := at_host i rho held mem cmd J in
  es = prefix ++ suffix -> runs (initial i init) prefix entry -> runs entry suffix z ->
  snd entry = (A.outside false site first,0) -> client_at i first (tau,Running item K (State M c)) ->
  f < n -> fetch M (at_cell n) = Some (V_wide (-1)) ->
  lookup (S n) M = Some (Cell 0 (enc_expression [] 0)) ->
  map_at T_terms [(V_index 0,V_wide 1)] 1 (State M c) (terms f) ->
  addresses (fst (fst entry)) (terms (S n)) = Some slot ->
  table_in (memory (space (fst (fst entry)))) slot tag Leaf ->
  addresses (fst (fst entry)) (terms f) = Some donor ->
  table_in (memory (space (fst (fst entry)))) donor version tree -> rows tree = [(V_index 0,V_wide 1)] ->
  z = (r,(A.Point (b,AtClient st dest) dest [] u,0)) -> calling (snd z) = Some dest ->
  row_origin i init (List.length es) (fst r) cmd (src held mem) \/ product_request prefix i init es z f n M tau own K.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Len Start Tail Here At Old Factor Init Map Addr Table Location Reading Rows End Call.
  set (N := product_memory M c (-1)). set (F := Automatic c :: K).
  set (put := scaled_put f n). set (writes := [ChangeCell false (at_cell c) (V_wide (-1))]).
  pose proof (scaled_item (actual i) f n M K (running_below _ _ _ _ _ _ _ _ At) Map Factor) as Execute.
  destruct (recorded_parts ClientOnly i tau own h item K M c put F N (product_clock c) put F N (product_clock c)
    writes [] At Execute (seen_resting ask_event write_event _ _))
    as (gap & live & _ & _ & Path & Cost & StateAt & _).
  assert (New : S n < clock entry).
  { unfold NativeUnrTableRouting.clock. rewrite Here. change (S n < next (client h) + 0).
    destruct At as ([_ Base] & _). cbn [snd] in Base. inversion Base. unfold c. lia. }
  destruct entry as [data state]. cbn [snd] in Here. subst state.
  destruct (client_prefix _ _ _ Path data site suffix z dest Tail Call)
    as (now & rest & Parts & More & Remaining).
  set (prior := at_host i tau own live put F). set (pt := (now,(A.outside false site prior,0))).
  assert (Length : es = (prefix ++ gap) ++ rest) by now rewrite Len,Parts,app_assoc.
  assert (Short : List.length prefix + List.length gap <= List.length es)
    by (rewrite Length,!length_app;lia).
  assert (Preserve : forall a q g t value, a < c -> fetch M (at_cell a) = Some value ->
    addresses (fst data) (terms a) = Some q -> table_in (memory (space (fst data))) q g t ->
    addresses (fst now) (terms a) = Some q /\ table_in (memory (space (fst now))) q g t).
  { intros a q g t value Early Get Address Physical.
    assert (Live : a < clock (data,(A.outside false site first,0))) by (apply (Nat.le_lt_trans a (S n));[unfold c in Early;lia|exact New]).
    assert (Obj : fetch (memory (src own live)) (at_cell a) = Some value).
    { rewrite StateAt. unfold N,product_memory. cbn [memory].
      rewrite NativeCxxLogic.fetch_there by (change (a <> c);lia). exact Get. }
    pose proof (live_terms _ _ _ Ready Ow Fit Earlier prefix _ gap pt site first a false site
      (turn (actual i)) tau own live put F _ 0 Start More Short eq_refl Path eq_refl Live Obj) as Frame.
    assert (Quiet : client_suffix (terms a) (data,(A.outside false site first,0)) gap).
    { exists site,first,prior. split;[reflexivity|]. split;[exact Path|].
      refine (unchanged_field _ _ _ (terms a) Path _ (data,(A.outside false site first,0)) site pt eq_refl More Frame).
      rewrite Cost. change ((a =? c)%nat && true || false = false).
      rewrite (proj2 (Nat.eqb_neq a c) ltac:(lia)). reflexivity. }
    destruct (table_path_frame NativeUnrTableCacheTag.launched_cache
      _ _ _ Ready Ow Fit Earlier Prior _ _ pt More prefix (terms a) q g t Short Start
      (client_table_frame _ _ _ Ready Ow Fit Earlier _ _ _ More _ (terms a) q Start Short Live Quiet)
      Address Physical) as (Found & Stored & _). exact (conj Found Stored). }
  pose proof (NativeCxxHeapLogic.fetch_cell _ _ _ _ Init) as Empty.
  destruct (Preserve (S n) slot tag Leaf _ ltac:(unfold c;lia) Empty Addr Table) as [Found Stored].
  pose proof Map as [object [CellAt _]].
  destruct (Preserve f donor version tree _ ltac:(unfold c;lia)
    (NativeCxxHeapLogic.fetch_cell _ _ _ _ CellAt) Location Reading) as [Ref Present].
  assert (Link : local_attachment i (fst now) put (src own live)).
  { rewrite StateAt. exact (scaled_receiver i (fst now) f n M slot tag Old Found Stored Empty Map). }
  destruct rest as [|e rest].
  - assert (Same : Some dest = Some prior).
    { rewrite <- Call. inversion Remaining;subst;reflexivity. }
    unfold dest,prior in Same. injection Same as Rho Op Stack Held Mem. subst rho cmd J held mem.
    assert (Heap : fst r = fst now).
    { assert (Eq : pt = z) by (inversion Remaining;reflexivity).
      rewrite End in Eq. inversion Eq. reflexivity. }
    rewrite Heap. left. left. now left.
  - right. exists (prefix ++ gap),now,e,rest,site,live,slot,tag.
    split;[exact Length|]. split;[exact (routed_join _ _ _ _ _ Start More)|].
    split;[exact Remaining|]. split;[exact StateAt|]. split;[exact Found|]. split;[exact Stored|]. split;[exact Link|].
    assert (Lt : List.length (prefix ++ gap) < List.length es)
      by (rewrite Length,!length_app;cbn [List.length];lia).
    assert (Born : lookup (S n) N = Some (Cell 0 (enc_expression [] 0))).
    { unfold N,product_memory. rewrite NativeCxxHeapLogic.lookup_cons_ne by (unfold c;lia). exact Init. }
    assert (Val : coefficient_argument N (RLoc (at_cell c)) (-1)).
    { right. exists (at_cell c). exact (conj eq_refl (NativeCxxLogic.fetch_here _ _ _ [] _)). }
    destruct (coefficient_return i init (List.length es) Ready Ow Fit Earlier Prior
      (prefix ++ gap) now site e rest z dest tau own live F (drop_product (bound_loop f n)) N (product_clock c)
      (S n) (variable_field (coefficient_at f)) (RLoc (at_cell c)) (-1) Lt
      (routed_join _ _ _ _ _ Start More) Remaining Call StateAt (scaled_key _ _ _ Old Map) Born Val
      ltac:(unfold NativeKernelObjects.fits_wide;lia))
      as (events & y & suffix0 & out & saved & Cut & Head & Tail0 & Back & Save & AtBack & Safe & from & FoundAt & Text).
    specialize (Safe slot Found). destruct Safe as [Spared _].
    assert (Different : donor <> slot).
    { intro Same. rewrite Same in Ref.
      pose proof (slot_unique (save (fst now) out) (terms (S n)) (terms f) slot
        (directory_owned _ (proj1 Spared)) Found Ref) as Equal.
      change ((f =? S n)%nat && true = true) in Equal.
      rewrite (proj2 (Nat.eqb_neq f (S n)) ltac:(lia)) in Equal. discriminate. }
    exists events,y,suffix0,out,saved,donor,version,tree.
    split.
    { refine (through_join _ _ _ (prefix ++ gap) _ _ _ _).
      - exact (through_client _ _ _ _ _ _ _ _ Start (ex_intro _ site eq_refl) Path).
      - refine (through_member i init (prefix ++ gap) pt prior from events out _ tau own live F 137
          [RLoc (terms (S n));RLoc (variable_field (coefficient_at f));RLoc (at_cell c)]
          (drop_product (bound_loop f n)) terms_receiver (routed_join _ _ _ _ _ Start More)
          eq_refl eq_refl _ FoundAt Text).
        right. exists (S n). eexists. reflexivity. }
    split;[exact Cut|]. split;[exact Head|]. split;[exact Tail0|]. split;[exact Back|].
    split;[exact Save|]. split;[exact AtBack|]. split;[now rewrite Save|]. split.
    { rewrite Save. exact (saved_table _ _ _ _ _ _ _ Spared Ref Different Present). }
    split;[exact Rows|]. exists from. split;[exact FoundAt|]. split;[exact Text|].
    rewrite StateAt. exact (scaled_key _ _ _ Old Map).
Qed.

Definition bound_request i init es z a tau own K f M w ty k :=
  exists prefix data e rest site h F,
    let start := at_host i tau own h (bound_first f (S (S (S (S f))))) F in
    let x := (data,(A.outside false site start,0)) in
    es = prefix ++ e :: rest /\ runs (initial i init) prefix x /\ runs x (e::rest) z /\
    indexed_history i init (List.length es) (fst data) (src own h) (terms f) T_terms [(V_index 0,V_wide 1)] /\
    exists pre y suffix out saved,
      let n := S (S (S (S f))) in let item := bound_item f n 1 in
      let L := (f,Cell 1 (enc_expression [(0,1%Z)] 0)) :: M in
      let N := working (S n) (factor_memory n (-1) L) 0 [] 0 in
      let point := at_host i tau own saved item F in
      es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
      snd y = (A.outside false out point,0) /\ client_at i point (tau,Running item F (State N (S (S n)))) /\
      clear_fields i init a pre /\ product_request pre i init es z f n N tau own F /\
      exists resume sign fields,
        let ret := below_entry a (at_cell f) ty in let J := Caller resume :: K in
        bound_continues a f ty k resume /\
        F = scale_stack n negated_return (Caller ret :: J) /\
        fetch L (at_cell a) = Some (VObj C_Builder fields) /\ fetch L ty = Some (type_value w sign) /\
        NativeKernelLinear.machine_width w /\ negation_reached pre i init es z f n L tau own ret J /\
        read_negation pre i init es z n L tau own a (at_cell f) ty w sign resume K.

Lemma bound_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data site tau own h K idx f from events y suffix out saved
    a key frame t ty factors kind cur tail cont ret q M w sign fields r b st u rho cmd J held mem,
  let k := with_bound a (at_cell idx) key frame t ty factors kind cur tail cont ret q f in
  let c := single_call f (at_cell idx) k in
  let first := at_host i tau own h c K in
  let x := (data,(A.outside false site first,0)) in
  let back := at_host i tau own saved k K in
  let dest := at_host i rho held mem cmd J in
  let n := S (S (S f)) in
  let L := (f,Cell 1 (enc_expression [(0,1%Z)] 0)) :: M in
  es = (prefix ++ events) ++ suffix -> List.length prefix < List.length es ->
  runs (initial i init) prefix x ->
  fetch (memory (src own h)) (at_cell idx) = Some (V_index 0) ->
  outgoing (fst data) = None -> locate (fst data) first = Some from ->
  body (AtSite from first) events (AtClient out back) ->
  runs x events y -> fst (fst y) = save (fst data) out ->
  snd y = (A.outside false out back,0) -> runs y suffix z ->
  client_at i back (tau,Running k K (State L n)) ->
  NativeCxxLogic.below f M -> a < f ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M ty = Some (type_value (S w) sign) ->
  Syntax.int_ty_ok (S w) sign = true ->
  z = (r,(A.Point (b,AtClient st dest) dest [] u,0)) -> calling (snd z) = Some dest ->
  clear_fields i init a (prefix ++ events) ->
  row_origin i init (List.length es) (fst r) cmd (src held mem) \/ bound_request i init es z a tau own K f M (S w) ty k.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Len Lt Run Ix Cleared Found Text Head Store Back Tail Client
    Below Low Builder Typed Width End Call Clean.
  assert (Build : fetch L (at_cell a) = Some (VObj C_Builder fields)).
  { unfold L. rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Low). exact Builder. }
  assert (Ty : fetch L ty = Some (type_value (S w) sign)).
  { unfold L. rewrite NativeCxxLogic.fetch_there by exact
      (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Typed Below)). exact Typed. }
  destruct (bound_declaration (actual i) L n a f ty w sign fields K (at_cell idx) key frame t factors
    kind cur tail cont ret q ltac:(unfold n;lia) Build (NativeCxxLogic.fetch_here _ _ _ [] _) Ty Width)
    as (resume & build & Resume & Enter & Read & Get).
  set (F := scale_stack (S n) negated_return (Caller (below_entry a (at_cell f) ty)::Caller resume::K)).
  set (N := working (S (S n)) (factor_memory (S n) (-1) L) 0 [] 0).
  set (G := Automatic (S n) :: Caller negated_return :: Caller (below_entry a (at_cell f) ty)::Caller resume::K).
  set (mid := Begin (enc_expression [] 0) build).
  destruct (recorded_parts BeforeGive i tau own saved k K L n mid G (factor_memory (S n) (-1) L) (S (S n))
    (bound_first f (S n)) F N (S (S (S n))) [] [] Client Enter Read)
    as (left0 & middle & right0 & final & InitialPart & Quiet & Mid & FinalPart & Passive & StateAt).
  pose proof (ordinary_walk _ _ _ InitialPart) as StartGap.
  pose proof (ordinary_walk _ _ _ FinalPart) as FinishGap.
  set (gap := left0 ++ right0).
  pose proof (walks_together _ _ _ StartGap _ _ FinishGap) as Walk.
  assert (Safe : effects gap = []) by (unfold gap;unfold effects in Quiet,Passive|-*;now rewrite flat_map_app,Quiet,Passive).
  assert (Old : f < P.clock (snd y)).
  { rewrite Back. change (f < next (client saved) + 0).
    destruct Client as ([_ Base] & _). cbn [snd] in Base. inversion Base.
    unfold n. lia. }
  destruct y as [before state]. cbn [snd] in Back. subst state.
  destruct (client_prefix _ _ _ StartGap before out suffix z dest Tail Call)
    as (data0 & tail0 & Parts0 & ToMid & Suffix).
  destruct (client_prefix _ _ _ FinishGap data0 out tail0 z dest Suffix Call)
    as (now & rest & Parts1 & FromMid & Remaining).
  pose proof (routed_join _ _ _ _ _ ToMid FromMid) as More.
  assert (Parts : suffix = gap ++ rest) by (unfold gap;now rewrite Parts0,Parts1,app_assoc).
  set (prior := at_host i tau own final (bound_first f (S n)) F).
  set (pt := (now,(A.outside false out prior,0))).
  assert (Length : es = ((prefix ++ events) ++ gap) ++ rest) by now rewrite Len,Parts,app_assoc.
  assert (History : indexed_history i init (List.length es) (fst now) (src own final) (terms f)
      T_terms [(V_index 0,V_wide 1)]).
  { refine (single_history _ _ _ Ready Ow Fit Earlier prefix data site tau own h K k idx f from events
      _ out back gap pt false out (turn (actual i)) tau (bound_first f (S n)) F own final prior _
      Lt Run Ix Found Text Head Store eq_refl _ More Walk Safe Old eq_refl _).
    - rewrite Length,!length_app. lia.
    - rewrite StateAt. exact Get. }
  destruct rest as [|e rest].
  - assert (Same : Some dest = Some prior).
    { rewrite <- Call. inversion Remaining;subst;reflexivity. }
    unfold dest,prior in Same. injection Same as Rho Op Stack Held Mem. subst rho cmd J held mem.
    assert (Heap : fst r = fst now).
    { assert (Here : pt = z) by (inversion Remaining;reflexivity).
      rewrite End in Here. inversion Here. reflexivity. }
    rewrite Heap. left. do 6 right. exists (terms f). split;[reflexivity|]. right.
    exists (terms f),T_terms,[(V_index 0,V_wide 1)].
    split;[apply NativeKernelCells.same_place_refl|]. now left.
  - pose proof (routed_join _ _ _ _ _ (routed_join _ _ _ _ _ Run Head) More) as Start.
    assert (Map : map_at T_terms [(V_index 0,V_wide 1)] 1 (State N (S (S (S n)))) (terms f)).
    { exists (enc_expression [(0,1%Z)] 0). split.
      - unfold N,working,factor_memory,L. cbn [memory].
        do 2 rewrite NativeCxxHeapLogic.lookup_cons_ne by (change (root (terms f)) with f;unfold n;lia).
        apply NativeCxxHeapLogic.lookup_cons_eq.
      - split;[now left|reflexivity]. }
    destruct (bound_body i init es z Ready Ow Fit Earlier Prior ((prefix ++ events) ++ gap) pt e rest
      tau own final F N (S (S (S n))) f (S n) 1 rho held mem cmd J Length Start Remaining eq_refl Call
      StateAt Map) as [Done|(beforeItem & atItem & later & where_ & current & Scanned & Split & Before & Keep &
        Here & Seen & Headers & Blocks)].
    { left. now rewrite End in Done. }
    assert (Empty : outgoing (fst data0) = None).
    { refine (no_detach _ _ _ InitialPart _ out _ ToMid Quiet _ _).
      - right. exists (actual i),tau. let cmd := (eval hnf in k) in change k with cmd.
        do 5 eexists. reflexivity.
      - cbn [fst] in Store |- *. rewrite Store. exact Cleared. }
    assert (Address : S (S n) = next (client middle)).
    { rewrite <- (NativeUnrBufferHost.view_next own middle),Mid. reflexivity. }
    assert (Obj : fetch N (at_cell (S (S n))) = Some (enc_expression [] 0))
      by exact (NativeCxxLogic.fetch_here _ _ _ [] _).
    assert (FreshMap : indexed_history i init (List.length es) (fst now) (src own final)
      (terms (S (S n))) T_terms []).
    { unfold terms. rewrite Address.
      refine (kept_expression_at _ _ _ Ready Ow Fit Earlier ((prefix ++ events) ++ left0) data0 out tau own
        middle build G right0 pt false out (turn (actual i)) tau (bound_first f (S n)) F own final prior
        _ (routed_join _ _ _ _ _ (routed_join _ _ _ _ _ Run Head) ToMid) FromMid FinishGap Passive
        eq_refl eq_refl _ _).
      - rewrite Length. unfold gap. rewrite !length_app. lia.
      - unfold detached. now rewrite Empty.
      - rewrite StateAt,<- Address. eapply NativeCxxLogic.fetch_member;[exact Obj|reflexivity]. }
    destruct (indexed_table NativeUnrTableCacheTag.launched_cache _ _ _ Ready Ow Fit Earlier Prior
        _ _ _ _ _ FreshMap) as (slot & tag & tree & keys & version & Addr & Stored & _ & _ & Rows).
    assert (LeafOnly : tree = Leaf).
    { destruct tree;[reflexivity|]. cbn [rows] in Rows. destruct (rows tree1);discriminate. }
    subst tree.
    assert (Factor : fetch N (at_cell (S n)) = Some (V_wide (-1))).
    { unfold N,working. rewrite NativeCxxLogic.fetch_there by (change (S n <> S (S n));lia).
      exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
    destruct (indexed_table NativeUnrTableCacheTag.launched_cache _ _ _ Ready Ow Fit Earlier Prior
        _ _ _ _ _ History) as (donor & version0 & source & _ & _ & Ref & TableAt & _ & _ & Content).
    destruct (product_in_run i init es z Ready Ow Fit Earlier Prior beforeItem atItem later where_
      tau own current F N f (S n) slot tag donor version0 source r b st u rho cmd J held mem Split Before Keep Here Seen
      ltac:(unfold n;lia) Factor (NativeCxxHeapLogic.lookup_cons_eq _ _ _) Map ltac:(unfold addresses;rewrite Headers;exact Addr)
      ltac:(rewrite Blocks;exact Stored) ltac:(unfold addresses;rewrite Headers;exact Ref)
      ltac:(rewrite Blocks;exact TableAt) Content End Call) as [Done|Posted];[now left|].
    destruct (product_resumed i init es z Ready Ow Fit Earlier Prior beforeItem tau own (Caller resume :: K)
      f (S n) L (below_entry a (at_cell f) ty) r b st u rho cmd J held mem ltac:(unfold n;lia)
      (NativeCxxHeapLogic.lookup_cons_eq _ _ _) Posted End Call) as [Done|Resumed];[now left|].
    pose proof (NativeKernelLinearConstraints.type_machine _ _ Width (Nat.neq_succ_0 _)) as Machine.
    destruct (negative_in_run i init es z Ready Ow Fit Earlier Prior beforeItem (S n) L tau own a (at_cell f) ty
      (S w) sign fields resume K rho held mem cmd J Call Build Ty Machine Resumed) as [Done|ReadBack].
    { left. now rewrite End in Done. }
    right. exists ((prefix ++ events) ++ gap),now,e,rest,out,final,F.
    split;[exact Length|]. split;[exact Start|]. split;[exact Remaining|]. split;[exact History|].
    exists beforeItem,atItem,later,where_,current.
    split;[exact Split|]. split;[exact Before|]. split;[exact Keep|]. split;[exact Here|].
    split;[exact Seen|]. split.
    { refine (clear_through_reads _ _ _ _ _ Clean (through_join _ _ _ _ _ _ _ Scanned)).
      exact (through_client _ _ _ _ _ _ _ _ (routed_join _ _ _ _ _ Run Head) (ex_intro _ out eq_refl) Walk). }
    split;[exact Posted|]. exists resume,sign,fields. split;[exact Resume|].
    exact (conj eq_refl (conj Build (conj Ty
      (conj Machine (conj Resumed ReadBack))))).
Qed.

Definition past_single i init es z a idx tau own K k L f (w : nat) ty :=
  exists prefix data site e rest h,
    let cmd := single_call f (at_cell idx) k in
    let first := at_host i tau own h cmd (Automatic f :: K) in
    let M := (f,Cell 0 (enc_expression [] 0)) :: L in
    let entry := (data,(A.outside false site first,0)) in
    es = prefix ++ e :: rest /\ runs (initial i init) prefix entry /\
    runs entry (e::rest) z /\
    src own h = State M (S (S f)) /\ a < idx /\ idx < f /\
    fetch M (at_cell idx) = Some (V_index 0) /\ fetch M (terms f) = Some (map_value T_terms []) /\
    exists events y suffix out saved,
      let r := single_result i L f 0 in
      let F := Automatic f :: K in
      let target := (tau, ends (fun _ => k) F (fst r) (snd r)) in
      let back := response_point (actual i) tau own saved (fun _ => k) F (snd r) 0 in
      e::rest = events ++ suffix /\ runs entry events y /\ runs y suffix z /\
      snd y = (A.outside false out back,0) /\ fst (fst y) = save (fst data) out /\
      client_at i back target /\ clear_fields i init a (prefix ++ events) /\
      match snd r with
      | Normal _ => (w = 0 /\ zero_bound (prefix ++ events) i init es z a tau own F L f ty k) \/
          bound_request i init es z a tau own F f L w ty k
      | Thrown _ => True
      end.

Lemma single_to_insert : forall i init es z a idx ix,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data post site tau own h K M f key frame t ty factors kind cur tail cont ret q
    rho cmd J held mem,
  let c := after_variables a (at_cell idx) key frame t ty factors kind cur tail cont ret q in
  let first := at_host i tau own h c K in let dest := at_host i rho held mem cmd J in
  let x := (data,(A.outside false site first,0)) in
  es = prefix ++ post -> runs (initial i init) prefix x -> runs x post z ->
  client_at i first (tau,Running c K (State M f)) ->
  idx < f -> fetch M (at_cell idx) = Some (V_index ix) -> fits_index ix ->
  calling (snd z) = Some dest ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  pending_expression i init es z \/
  exists events final x' e suffix,
    let k := with_bound a (at_cell idx) key frame t ty factors kind cur tail cont ret q f in
    let member := single_call f (at_cell idx) k in
    let F := Automatic f :: K in let L := (f,Cell 0 (enc_expression [] 0)) :: M in
    let request := at_host i tau own final member F in
    let y := (x',(A.outside false site request,0)) in
    es = (prefix ++ events) ++ e :: suffix /\ runs x events y /\ runs y (e :: suffix) z /\
    walk NativeUnrBufferEndpoint.point event non_table_step first events request /\ effects events = [] /\
    src own final = State L (S (S f)) /\
    fetch L (at_cell idx) = Some (V_index ix) /\ fetch L (terms f) = Some (map_value T_terms []) /\
    outgoing (fst x') = None.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Split Start Tail At Fresh Index Size Call.
  destruct (single_ready (actual i) a (at_cell idx) key frame t ty factors kind cur tail cont ret q K M f)
    as (resume & BeginAt & Read).
  set (k := with_bound a (at_cell idx) key frame t ty factors kind cur tail cont ret q f).
  set (member := single_call f (at_cell idx) k).
  set (F := Automatic f :: K).
  set (L := (f,Cell 0 (enc_expression [] 0)) :: M).
  destruct (recorded_parts BeforeGive i tau own h c K M f member F L (S (S f)) member F L (S (S f))
    [] [] At Read (seen_resting ask_event write_event _ _))
    as (events & final & _ & _ & NoGive & Safe & StateAt & _).
  pose proof (ordinary_walk _ _ _ NoGive) as Move.
  assert (Addr : f = next (client h)).
  { destruct At as ([_ Base] & _). cbn [snd] in Base. inversion Base. reflexivity. }
  assert (Get : fetch L (terms f) = Some (map_value T_terms [])).
  { unfold L,terms. eapply NativeCxxLogic.fetch_member;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity]. }
  assert (Ix : fetch L (at_cell idx) = Some (V_index ix)).
  { unfold L. rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Fresh). exact Index. }
  unfold x in Start,Tail |- *. clear x.
  destruct (client_prefix _ _ _ Move data site post z dest Tail Call)
    as (x & suffix & Cut & Prefix & Rest).
  set (request := at_host i tau own final member F).
  assert (Length : es = (prefix ++ events) ++ suffix) by now rewrite Split,Cut,app_assoc.
  destruct suffix as [|e suffix].
  2: { right. right. exists events,final,x,e,suffix.
       split;[exact Length|]. split;[exact Prefix|]. split;[exact Rest|]. split;[exact Move|].
       split;[exact Safe|]. split;[exact StateAt|]. split;[exact Ix|]. split;[exact Get|].
       change (c = Begin (enc_expression [] 0) resume) in BeginAt.
       unfold first in Prefix. rewrite BeginAt in Prefix,NoGive.
       exact (expression_consumed i tau own h K resume data site events _ request Prefix NoGive Safe eq_refl). }
  assert (End : z = (x,(A.outside false site request,0))) by now inversion Rest.
  rewrite app_nil_r in Cut,Length. subst post.
  assert (Same : Some dest = Some request).
  { rewrite <- Call. inversion Rest;subst. reflexivity. }
  unfold dest,request in Same. injection Same as Rho Op Stack Held Mem. subst rho cmd J held mem.
  assert (Done : runs (data,(A.outside false site first,0)) events z) by exact Tail.
  change (c = Begin (enc_expression [] 0) resume) in BeginAt.
  unfold first in Start,Done. rewrite BeginAt in Start,Done,Move.
  assert (Short : List.length prefix <= List.length es) by (rewrite Length,length_app;lia).
  destruct (detached (fst data)) as [|left0 pos key0 val height right0] eqn:Clean.
  2: { right. left. eexists prefix,_,events,tau,own,h,K,resume,(at_host i tau own final member F).
       split;[exact Length|]. split;[exact Start|]. split;[exact Done|].
       split;[now exists site|]. split;[exact Move|]. split;[exact Call|]. split;[exact Safe|]. split.
       - destruct (reads_from_launch _ _ _ Ready Ow Fit Earlier Prior _ _ _ Start Short
           (ex_intro _ site eq_refl)) as [Write|[[_ Empty] _]];[exact Write|].
         change (detached (fst data) = Leaf) in Empty. congruence.
       - change (detached (fst data) <> Leaf). congruence. }
  left.
  assert (History : indexed_history i init (List.length es) (fst (fst z)) (src own final) (terms f) T_terms []).
  { unfold terms. rewrite Addr.
    refine (kept_expression_at _ _ _ Ready Ow Fit Earlier prefix data site tau own h resume K events z
      false site (turn (actual i)) tau member F own final _ _ Start Done Move Safe eq_refl _ Clean _).
    - now rewrite Length,length_app.
    - now rewrite End.
    - rewrite <- Addr,StateAt. exact Get. }
  right. left. exists (terms f),T_terms,[]. split;[exact History|]. left. left.
  split;[reflexivity|]. split;[reflexivity|]. exists (at_cell idx),ix.
  split;[rewrite StateAt;exact Ix|]. split;[exact Size|]. right.
  split.
  - split;[reflexivity|]. constructor;[eexists;reflexivity|constructor].
  - exists 137%positive,[RVal (V_wide 1)],(fun _ => k),(V_wide 1),(V_wide 1).
    split;[reflexivity|]. split.
    + apply EmplaceValue. exact (simple_wide 1 ltac:(unfold NativeKernelObjects.fits_wide;lia)).
    + exact (wide_coerces 1 ltac:(unfold NativeKernelObjects.fits_wide;lia)).
Qed.

Lemma single_in_run : forall i init es z a idx,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix x post site tau own h K M f key frame t ty factors kind cur tail cont ret q
    r b st u rho cmd J held mem w sign fields,
  let c := after_variables a (at_cell idx) key frame t ty factors kind cur tail cont ret q in
  let first := at_host i tau own h c K in let dest := at_host i rho held mem cmd J in
  es = prefix ++ post -> runs (initial i init) prefix x ->
  snd x = (A.outside false site first,0) -> runs x post z ->
  client_at i first (tau,Running c K (State M f)) ->
  a < idx -> idx < f -> fetch M (at_cell idx) = Some (V_index 0) ->
  NativeCxxLogic.below f M -> fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M ty = Some (type_value w sign) -> Syntax.int_ty_ok w sign = true ->
  z = (r,(A.Point (b,AtClient st dest) dest [] u,0)) -> calling (snd z) = Some dest ->
  clear_fields i init a prefix ->
  row_origin i init (List.length es) (fst r) cmd (src held mem) \/
  pending_expression i init es z \/ past_single i init es z a idx tau own K
    (with_bound a (at_cell idx) key frame t ty factors kind cur tail cont ret q f) M f w ty.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Split Start Place Tail At Older Fresh Index Below Builder Typed Width End Call Clean.
  destruct x as [data state]. cbn [snd] in Place. subst state.
  destruct (single_to_insert i init es z a idx 0 Ready Ow Fit Earlier Prior prefix data post site tau own h K M f
    key frame t ty factors kind cur tail cont ret q rho cmd J held mem Split Start Tail At Fresh Index
    ltac:(unfold fits_index;cbn;lia) Call)
    as [Done|[Pending|(events & final & x & e & suffix & Length & Prefix & Rest & Move & Safe & StateAt & Ix & Get & Clear)]].
  - left. now rewrite End in Done.
  - right. now left.
  - set (k := with_bound a (at_cell idx) key frame t ty factors kind cur tail cont ret q f).
    set (F := Automatic f :: K).
    pose proof (routed_join _ _ _ _ _ Start Prefix) as Reach.
    assert (Lt : List.length (prefix ++ events) < List.length es)
      by (rewrite Length,!length_app;cbn [List.length];lia).
    destruct (single_return i init (List.length es) Ready Ow Fit Earlier Prior
      (prefix ++ events) x site e suffix z dest tau own final F k M f idx
      Lt Reach Rest Call StateAt Ix Get)
      as (fs & y & afterPut & out & saved & Back & Head & Tail' & ReturnAt & Save & EndAt & from & Found & Text).
    assert (Written : clear_fields i init a ((prefix ++ events) ++ fs)).
    { refine (clear_through_terms _ _ _ _ _ Clean (through_join _ _ _ (prefix ++ events) _ _ _ _)).
      - exact (through_client _ _ _ _ _ _ _ _ Start (ex_intro _ site eq_refl) Move).
      - refine (through_member i init (prefix ++ events) _ _ from fs out _ tau own final F 137
          [RLoc (terms f);RLoc (at_cell idx);RVal (V_wide 1)] (fun _ => k)
          terms_receiver Reach eq_refl eq_refl _ Found Text).
        right. exists f. eexists. reflexivity. }
    assert (Next : row_origin i init (List.length es) (fst r) cmd (src held mem) \/
      match snd (single_result i M f 0) with
      | Normal _ => (w = 0 /\ zero_bound ((prefix ++ events) ++ fs) i init es z a tau own F M f ty k) \/
          bound_request i init es z a tau own F f M w ty k
      | Thrown _ => True
      end).
    { unfold single_result in ReturnAt, EndAt, Text |- *.
      destruct (serve (actual i) (S (S f)) 0 [Row (i_key T_terms) (i_value T_terms)]) as [err|];[now right|].
      destruct w as [|w].
      { right. left. split;[reflexivity|].
        exact (zero_in_run i init es z a tau own F M f ty sign (at_cell idx) key frame t factors
          kind cur tail cont ret q ((prefix ++ events) ++ fs) y afterPut out saved fields dest
          ltac:(now rewrite Length,Back,app_assoc) (routed_join _ _ _ _ _ Reach Head) Tail'
          ReturnAt Call EndAt Below ltac:(lia) Builder Typed Width). }
      destruct (bound_in_run i init es z Ready Ow Fit Earlier Prior
        (prefix ++ events) x site tau own final F idx f from fs y afterPut out saved
        a key frame t ty factors kind cur tail cont ret q M w sign fields r b st u rho cmd J held mem
        ltac:(now rewrite Length,Back,app_assoc) Lt Reach ltac:(rewrite StateAt;exact Ix) Clear Found Text
        Head Save ReturnAt Tail' EndAt Below ltac:(lia) Builder Typed Width End Call Written)
        as [Done|Later];[now left|right;now right]. }
    destruct Next as [Done|Later];[now left|].
    right. right. exists (prefix ++ events),x,site,e,suffix,final.
    split;[exact Length|]. split;[exact Reach|]. split;[exact Rest|]. split;[exact StateAt|].
    split;[exact Older|]. split;[exact Fresh|]. split;[exact Ix|]. split;[exact Get|].
    exists fs,y,afterPut,out,saved. split;[exact Back|]. split;[exact Head|]. split;[exact Tail'|].
    split;[exact ReturnAt|]. split;[exact Save|]. exact (conj EndAt (conj Written Later)).
Qed.

From CppL Require Import NativeUnrTablePathMove NativeUnrTableDepth NativeUnrTableRegistrationPhysical.

Lemma registered_type : forall M N T a addr c b cl v ty w sign key fields,
  let L := (b,cl) :: N in
  NativeCxxLogic.below c M -> S c < b ->
  fetch M ty = Some (type_value w sign) -> root ty <> a -> root ty <> addr ->
  assign true (new_local M (S c) []) (variables_at a) v = Some N ->
  NativeUnrTableRegistrationFlow.recorded a addr Leaf (enc_typed w sign key) 0 L T ->
  NativeCxxLogic.below (S b) L ->
  fetch L (at_cell a) = Some (VObj C_Builder fields) ->
  fetch L (at_cell addr) = Some (enc_typed w sign key) ->
  NativeCxxLogic.below (S b) T /\ (exists fs, fetch T (at_cell a) = Some (VObj C_Builder fs)) /\
  fetch T ty = Some (type_value w sign).
Proof.
  intros * Below Older Typed Apart Other Put Update Bound Builder Get.
  destruct (recording_frame _ _ _ _ _ _ _ _ _ Update Bound Builder Get) as (Low & Kept & _).
  split;[exact Low|]. split;[exact Kept|].
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Typed Below) as Fresh.
  assert (Read : fetch L ty = Some (type_value w sign)).
  { unfold L. rewrite NativeCxxLogic.fetch_there by lia.
    rewrite (proj2 (registered_variables _ _ _ _ Put) ty Apart).
    unfold new_local. now rewrite NativeCxxLogic.fetch_there by lia. }
  destruct Update as [->|(P & j & Move & SetAt)];[exact Read|].
  unfold fetch. rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ (root ty) SetAt Apart).
  rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ (root ty) Move Other). exact Read.
Qed.

Lemma kept_index : forall M N a addr idx w sign key fields c,
  NativeUnrTableRegistrationFlow.recorded a addr Leaf (enc_typed w sign key) 0 M N ->
  NativeCxxLogic.below c M ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M (at_cell addr) = Some (enc_typed w sign key) ->
  fetch M (at_cell idx) = Some (V_index 0) ->
  a < addr -> addr < idx -> fetch N (at_cell idx) = Some (V_index 0).
Proof.
  intros * Update Below Builder Key Index Older Newer.
  destruct (recording_frame _ _ _ _ _ _ _ _ _ Update Below Builder Key) as (_ & _ & Keep & _).
  rewrite Keep by lia. exact Index.
Qed.

From CppL Require Import NativeUnrTablePathStep NativeUnrTableRegistrationBound NativeUnrTableBuildText.
From CppL Require NativeUnrTablePathEqualityCall Semantics.

Lemma registered_layout : forall M N T a addr idx b cl v ty key ds limits G r U,
  a < addr -> addr < idx -> idx < b ->
  NativeKernelLinear.builder_at M a ds limits G r U ->
  assign true (new_local M idx []) (variables_at a) v = Some N ->
  NativeCxxLogic.below (S b) ((b,cl)::N) ->
  fetch ((b,cl)::N) (at_cell addr) = Some (VObj C_TypedTerm ty) ->
  NativeUnrTableRegistrationFlow.recorded a addr Leaf (VObj C_TypedTerm ty) key ((b,cl)::N) T ->
  arranged a T.
Proof.
  intros * Early Key Index Model Put Low Read Update.
  assert (Base : arranged a ((b,cl)::N)).
  { apply arranged_fresh;[lia|]. eapply arranged_append;[exact Put|].
    apply arranged_fresh;[lia|]. exact (NativeUnrTablePathEqualityCall.builder_arranged _ _ _ _ _ _ _ Model). }
  destruct Base as (g & H & cs & Old).
  destruct (recorded_view _ _ _ _ _ _ _ _ _ _ _ Low Old Read Update) as (_ & (tag & live & Seen) & _).
  now exists tag,live,cs.
Qed.

Definition registered_limit i init es z a tau own K M f w ty k :=
  let n := S (S (S (S f))) in let d := after_negation n in
  let L := (f,Cell 1 (enc_expression [(0,1%Z)] 0)) :: M in
  match snd (single_result i M f 0) with
  | Thrown _ => True
  | Normal _ => (w = 0 /\ exists start, clear_fields i init a start /\
      zero_bound start i init es z a tau own (Automatic f :: K) M f ty k) \/
    match serve (actual i) (product_clock (S (S n))) 0 [Row (RInt (KU 32)) (RInt (KI 128))] with
    | Some _ => exists resume start, negation_reached start i init es z f n L tau own
        (below_entry a (at_cell f) ty) (Caller resume :: Automatic f :: K)
    | None => exists resume sign R start, clear_fields i init a start /\
         bound_continues a f ty k resume /\
        NativeCxxLogic.below d L /\ stored_terms R f [(0,1%Z)] /\
        fetch L ty = Some (type_value w sign) /\ NativeKernelLinear.machine_width w /\
        constraint_response start i init es z a (S (S d)) (held_sub d negative_terms 0 L) negative_terms
          (Semantics.min_int w sign) tau own (lower_entry a (at_cell f) ty d)
          (result_stack d resume (Automatic f :: K)) L R
    end
  end.

Lemma registered_in_run : forall i init es z a idx tau own K k M f w ty dest,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  calling (snd z) = Some dest -> arranged a M ->
  past_single i init es z a idx tau own K k M f w ty ->
  registered_limit i init es z a tau own K M f w ty k.
Proof.
  intros * Ready Ow Fit Earlier Prior End Layout (prefix & data & site & e & rest & h & _ & _ & _ & _ & Early & Old & _ & _ &
    events & y & suffix & out & saved & _ & _ & _ & _ & _ & _ & Cleared & Later).
  unfold registered_limit. cbv zeta.
  destruct (snd (single_result i M f 0));[|exact I].
  destruct Later as [Zero|Bound];[left;split;[exact (proj1 Zero)|exists (prefix ++ events);exact (conj Cleared (proj2 Zero))]|]. right.
  destruct Bound as (before & entry & j & tail & st & live & F & _ & _ & _ & _ &
    pre & u & post & ret & actual_h & _ & _ & _ & _ & _ & Init & _ & resume & sign & fields &
    Resume & _ & _ & TypeAt & Width & Neg & Read).
  unfold read_negation in Read.
  set (n := S (S (S (S f)))) in *.
  destruct (serve (actual i) (product_clock (S (S n))) 0 [Row (RInt (KU 32)) (RInt (KI 128))]);
    [now exists resume,pre|].
  destruct Read as (t & keys & R & start & Flow & Below & Donor & _ & _ & _ & Finish).
  exists resume,sign,R,start. split;[exact (clear_through_terms _ _ _ _ _ Init Flow)|]. split;[exact Resume|].
  split;[exact Below|]. split;[exact Donor|]. split;[exact TypeAt|]. split;[exact Width|].
  assert (EarlyAt : a < after_negation n) by (unfold after_negation,after_product,product_clock,n;lia).
  refine (constraint_in_run _ _ _ _ start a _ _ _ _ negative_terms 0 tau own _ _ _ R dest Ready Ow Fit Earlier Prior End _ _ Finish).
  - lia.
  - apply arranged_fresh;[lia|]. apply arranged_fresh;[lia|exact Layout].
Qed.
