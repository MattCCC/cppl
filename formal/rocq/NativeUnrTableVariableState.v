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
From CppL Require Import NativeUnrTableDepth NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableRegistrationPhysical NativeUnrTableBirth NativeUnrTableRegistrationNext NativeUnrTablePathMove
  NativeUnrTablePathRecurse NativeUnrTablePathStep NativeUnrTableRegistrationBound NativeUnrTableBuildLimitRun
  NativeUnrTablePathFind NativeUnrTablePathConversion NativeUnrTablePathBound NativeUnrTablePathBorrow NativeUnrTablePathProduct
  NativeUnrTableScaleProduct NativeUnrTableScaleReturn NativeUnrTableVariableFailure NativeUnrTableCompared NativeUnrTableSingleReturn NativeUnrTableLimitReturn.
From CppL Require NativeUnrTableRegistrationClient NativeUnrTableVariableSelect NativeUnrTableVariableLayout
  NativeKernelTrees NativeKernelLinearMembers NativeKernelLinearRanges NativeKernelLinearConstraints
  NativeKernelLinear NativeKernelLinearValues NativeKernelSubtractDiagnostic NativeUnrMarks NativeCxxHeapLogic
  Normalize Linear.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation runs := (walk NativeUnrTableRouting.point event NativeUnrTableRouting.stepP).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation frame_heap a M n := (memory (frame_at a M n true)).
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class
  NativeUnrMarks.table_entry NativeUnrMarks.given_here.
From CppL Require Import NativeUnrTableBuilderFrame NativeUnrTableLastCache NativeUnrTableFreshTerms
  NativeUnrTableRegistrationTerms NativeUnrTablePathReturn NativeUnrTableBuildMonomials
  NativeUnrTableBuildPoly NativeUnrTableBuildPrefix NativeUnrTableBuildPrefixFlow
  NativeUnrTableBuildPrefixExit NativeUnrTableBuildPrefixKey NativeUnrTablePathState NativeUnrTableLimitReturn.
From CppL Require NativeUnrTableStack NativeUnrTableCacheOrigin NativeUnrTablePathValue NativeUnrTableStable NativeKernelOrderedTableInsert
  NativeKernelLinearLevels NativeKernelLinearSteps NativeKernelLinearValueModel NativeKernelCheckRefinement NativeUnrBufferJoin
  NativeUnrBufferClosures NativeUnrBufferAgreement NativeUnrTableVariableLayout NativeUnrTablePathCoverage.
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation bare_return := NativeUnrTableStack.returned.

Lemma ordered_clients : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n ->
  forall pre x post y armed site first st last d u,
  runs (initial i init) pre x -> runs (initial i init) post y ->
  List.length pre <= n -> List.length post <= n ->
  snd x = (A.outside armed site first,0) -> snd y = (A.outside false st last,0) ->
  NativeUnrBufferHost.outside NativeUnrBufferJoin.join (snd (snd first)) = true ->
  NativeUnrBufferHost.outside NativeUnrBufferJoin.join (snd (snd last)) = true ->
  B.observes i first d -> B.observes i last u -> count d < count u ->
  exists pi events, source i pi d events u.
Proof.
  intros * Ready Ow Fit Earlier. intros * Start Final Small Bound Begin End Out Back From To Time.
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Start [] (reply_at (actual i)) (begun i init)
    (Stay _ _ _ _) ltac:(cbn [List.length];lia) (Reached _ _ _ _ _ _ _)
    (P.first _ _ _ Ow Fit)) as (pi & v & Past & View & _).
  assert (First : v = d).
  { rewrite Begin in View. exact (single_view i (A.outside armed site first,0) _ _ eq_refl Out View From). }
  subst v.
  assert (Before : exists events, runs x events y /\ post = pre ++ events).
  { destruct (routed_order _ _ _ _ _ Start Final) as [Eq|[(e & z & rest & Step & Run & Eq)|
      (e & z & rest & Step & Run & Eq)]].
    - subst y. rewrite End in View.
      pose proof (single_view i (A.outside false st last,0) _ _ eq_refl Back View To). subst u. lia.
    - exists (e::rest). split;[econstructor;eassumption|exact Eq].
    - exfalso.
      destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Final [] (reply_at (actual i)) (begun i init)
        (Stay _ _ _ _) ltac:(cbn [List.length];lia) (Reached _ _ _ _ _ _ _)
        (P.first _ _ _ Ow Fit)) as (theta & w & _ & Here & _).
      assert (Last : w = u).
      { rewrite End in Here. exact (single_view i (A.outside false st last,0) _ _ eq_refl Back Here To). }
      subst w. rewrite (P.on_time _ _ _ View),(P.on_time _ _ _ Here) in Time.
      assert (Tail : runs y (e::rest) x) by (econstructor;eassumption).
      exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ Time
        (routed_clocks _ _ _ Ready Ow Fit Earlier _ _ _ Tail _ Final ltac:(now rewrite <- length_app,<- Eq)))). }
  destruct Before as (events & Run & Eq).
  destruct (NativeUnrTableCacheOrigin.source_interval _ _ _ Ready Earlier _ _ _ Run _ _ _
    Start ltac:(now rewrite <- length_app,<- Eq) Past View) as (theta & fs & w & _ & Path & Here).
  rewrite End in Here.
  pose proof (single_view i (A.outside false st last,0) _ _ eq_refl Back Here To) as Same. subst w. now exists theta,fs.
Qed.

(* A live automatic prevents the caller from having resumed already.
   Compare the two standalone body suffixes before erasing the returned value. *)
Lemma scoped_exit : forall i pi sigma j args k K s prefix rho x n G full picks u answer
    suffix theta t result,
  let start := (sigma,Running (Invoke j args k) K s) in
  let body := (sigma,Running (NativeUnrRun.kernel_enter j args) [] s) in
  let checkpoint := under_caller k K (rho,x) in
  let finish := (picks,ends k K u answer) in
  owed i -> NativeUnrBufferJoin.led i G start ->
  source i pi start prefix checkpoint -> scope_on n (snd checkpoint) ->
  source i pi body full (picks,Stopped (bare_return u answer)) ->
  NativeUnrTableStable.retired (S n) (snd finish) ->
  source i pi (rho,x) suffix (theta,Stopped (bare_return t result)) ->
  finish = (theta,ends k K t result).
Proof.
  intros * Ow Lead Pre Scope Body Retired Tail.
  assert (Safe : forall tau t r, ~ lost (tau,Stopped (bare_return t r))).
  { intros tau t' [v|e] [Bad|Bad];discriminate. }
  assert (Live : ~ lost checkpoint).
  { destruct x as [c J st|e J st|o];try (intros [Bad|Bad];discriminate).
    destruct o;try (intros [Bad|Bad];discriminate);exact (False_rect _ Scope). }
  assert (Done : ~ lost finish) by (destruct answer;intros [Bad|Bad];discriminate).
  assert (Run : source i pi start (Action Control :: full) finish).
  { pose proof (proj1 (suspend_course _ _ _ _ _ Body (Safe _ _ _) k K)) as InCall.
    eapply NativeUnrAdaptive.Go;[|destruct answer;exact InCall].
    unfold stepping. rewrite pace_on, NativeUnrCalls.same_entered, NativeUnrCalls.same_opened. reflexivity. }
  destruct (finish_prefix _ _ _ _ _ _ _ _ _ Ow Lead (keep_course _ _ _ _ _ Pre Live) Scope
    (keep_course _ _ _ _ _ Run Done) Retired Done) as (rest & Cut & After).
  destruct (before_return _ _ _ _ _ Tail (Safe _ _ _) k K rest picks u answer (proj1 After))
    as (extra & -> & End).
  pose proof (proj1 (suspend_course _ _ _ _ _ Tail (Safe _ _ _) k K)) as Last.
  unfold under_caller in Last,End. cbn [fst snd] in Last,End.
  rewrite NativeUnrTableStack.suspended_end in Last,End.
  destruct (invocation_prefix i pi sigma j args k K s _ theta t result full _
    (course_app _ _ _ _ _ _ _ _ _ _ _ Pre Last) Body (Safe _ _ _)) as (more & Reverse & _).
  assert (Len : List.length extra = 0).
  { apply (f_equal (@List.length event)) in Cut,Reverse.
    rewrite !length_app in Cut. rewrite length_app in Reverse.
    cbn [List.length] in Cut,Reverse. rewrite length_app in Reverse. lia. }
  apply length_zero_iff_nil in Len. subst extra. inversion End. unfold finish. congruence.
Qed.

Lemma indexed_endpoint : forall index i pi sigma own h k K M n a ty q ds L G budget St w s fs
    rho x N b prefix depth u r,
  let cmd := borrow_call a ty q k in let site := (sigma,Running cmd K (State M n)) in
  let here := under_caller k K (rho,x) in let E := replying (environment i) pi in
  owed i -> client_at i (at_host i sigma own h cmd K) site ->
  NativeKernelLinear.builder_at M a ds L G budget St ->
  fetch M ty = Some (type_value w s) -> fetch M q = Some (factor_vector fs) ->
  source i pi site prefix here -> scope_on n (snd here) ->
  passage E [] x (Stopped (Returned (State N b) (as_index index))) ->
  kernel (NativeUnrRun.choosing_as E) 443
    [RLoc (at_cell a);RLoc ty;RLoc q] depth (State M n) = Some (bare_return u r) ->
  (exists cell, memory u = update a cell M) ->
  exists v, r = Normal v /\ k v = k (as_index index) /\ u = State N b.
Proof.
  intros * Ow At Model Ty Arg Pre Scope Exit Full Changed.
  destruct (entering _ _ _ _ _ _ _ _ _ _ At) as (_ & _ & _ & g & Led & _).
  destruct (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Model) as (Value & _ & Bound).
  assert (Small : (Z.of_nat budget < 4294967296)%Z) by (change (budget <= 4096) in Bound;lia).
  destruct (invocation_body i pi 443 [RLoc (at_cell a);RLoc ty;RLoc q] (State M n) _ u r
    (evaluated_report E _ _ depth _ _ _ Full) sigma k K)
    as (body & picks & _ & _ & Run & Resume & _).
  pose proof (variable_clock i pi sigma a ty q k K M n w s fs budget _ picks u r
    (running_below _ _ _ _ _ _ _ _ At) Ty Arg Value Small (proj1 Run)) as Time.
  assert (Gone : NativeUnrTableStable.retired (S n) (snd (picks,ends k K u r))).
  { assert (Old : NativeUnrTableStable.past (S n) u).
    { split;[exact Time|].
      destruct (NativeUnrBufferClosures.frames_along _ _ _ Ow Led) as (ghost & (_ & _ & Below & _) & _).
      destruct Changed as [cell Put]. rewrite Put,NativeUnrBufferAgreement.keys_update.
      intro InUse. specialize (Below (S n) InUse). change (S n < n) in Below. lia. }
    destruct r;exact Old. }
  destruct (leads_course i pi _ _ _ (passage_source E _ _ _ Exit) rho) as (trail & theta & Done & _).
  pose proof (scoped_exit i pi sigma 443 [RLoc (at_cell a);RLoc ty;RLoc q] k K (State M n)
    prefix rho x n g body picks u r trail theta (State N b) (Normal (as_index index))
    Ow Led Pre Scope Resume Gone Done) as Same.
  destruct r as [v|e];[exists v|discriminate].
  injection Same as _ Call Eq. exact (conj eq_refl (conj Call Eq)).
Qed.

Lemma variable_endpoint : forall i pi sigma own h k K M n a ty q ds L G budget St w s fs
    rho x N b prefix depth u r,
  let cmd := borrow_call a ty q k in let site := (sigma,Running cmd K (State M n)) in
  let here := under_caller k K (rho,x) in let E := replying (environment i) pi in
  owed i -> client_at i (at_host i sigma own h cmd K) site ->
  NativeKernelLinear.builder_at M a ds L G budget St ->
  fetch M ty = Some (type_value w s) -> fetch M q = Some (factor_vector fs) ->
  source i pi site prefix here -> scope_on n (snd here) ->
  passage E [] x (Stopped (Returned (State N b) (as_index 0))) ->
  kernel (NativeUnrRun.choosing_as E) 443
    [RLoc (at_cell a);RLoc ty;RLoc q] depth (State M n) = Some (bare_return u r) ->
  (exists cell, memory u = update a cell M) ->
  exists v, r = Normal v /\ k v = k (as_index 0) /\ u = State N b.
Proof. exact (indexed_endpoint 0). Qed.

Lemma indexed_factor_injective : forall index, fits_index index -> forall env ret d w j route t b v,
  let k := factor_callback env ret d w j route in
  k (RVal (VExp t (RClass C_CoreError) b v)) = k (as_index index) ->
  b = true /\ v = V_index index.
Proof.
  intros index Size. intros * Eq.
  unfold as_index in Eq. rewrite (NativeKernelLinearMembers.convert_index _ Size) in Eq.
  apply (f_equal (fun c => match c with Begin val _ => val | _ => VUnit end)) in Eq.
  destruct route;change (VExp t (RClass C_CoreError) b v =
    VExp (RInt (KU 32)) (RClass C_CoreError) true (V_index index)) in Eq;
    injection Eq as _ -> ->;split;reflexivity.
Qed.

Lemma factor_injective : forall env ret d w j route t b v,
  let k := factor_callback env ret d w j route in
  k (RVal (VExp t (RClass C_CoreError) b v)) = k (as_index 0) ->
  b = true /\ v = V_index 0.
Proof. exact (indexed_factor_injective 0 ltac:(unfold fits_index;cbn;lia)). Qed.

Definition variable_state_at index a ds L G budget St w s fs N :=
  exists U, NativeKernelLinear.builder_at N a ds L G budget U /\
    NativeKernelLinear.eventually (fun n =>
      Linear.variable (NativeKernelInterface.signature_of ds) (NativeKernelInterface.body_of ds) G (S (max_term_depth L)) n St w s fs) (U,index).

Definition variable_state a ds L G budget St w s fs N := variable_state_at 0 a ds L G budget St w s fs N.

Lemma at_index_exit : forall index i pi sigma own h k K M n a ty q ds L G budget St w s fs
    rho x N b prefix,
  let cmd := borrow_call a ty q k in let site := (sigma,Running cmd K (State M n)) in
  let here := under_caller k K (rho,x) in let E := replying (environment i) pi in
  owed i -> client_at i (at_host i sigma own h cmd K) site ->
  NativeKernelLinear.builder_at M a ds L G budget St ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> Syntax.int_ty_ok w s = true ->
  fetch M q = Some (factor_vector fs) -> root q <> a -> fs <> [] ->
  fits_size (List.length fs) -> every NativeKernelTrees.term_fits fs ->
  (forall t ok v, k (RVal (VExp t (RClass C_CoreError) ok v)) = k (as_index index) ->
     ok = true /\ v = V_index index) ->
  source i pi site prefix here -> scope_on n (snd here) ->
  passage E [] x (Stopped (Returned (State N b) (as_index index))) ->
  NativeKernelLinearMembers.moved a M N /\ variable_state_at index a ds L G budget St w s fs N.
Proof.
  intros * Ow At Model Ty Away Valid Arg Other Nonempty Size Good Inject Pre Scope Exit.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as [fields Obj].
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj Low) as Earlier.
  pose proof (NativeKernelLinearLevels.variable_at ds L G (NativeUnrRun.choosing_as E)
    NativeKernelCheckRefinement.type_of_ok NativeKernelCheckRefinement.normalizer budget
    M n a St (RLoc ty) (RLoc q) w s fs Low Earlier Model Ty Away Valid
    (or_introl Arg) Other Nonempty Size Good) as Method.
  pose proof (indexed_endpoint index i pi sigma own h k K M n a ty q ds L G budget St w s fs
    rho x N b prefix) as Endpoint.
  destruct Method as ([[P f] v|[P f] e| |] & (depth & Stop) & Post);try contradiction.
  - destruct Post as (cell & Changed & _ & Result).
    destruct (Endpoint depth (State P f) (Normal v) Ow At Model Ty Arg Pre Scope Exit
      (Stop depth (le_n depth)) (ex_intro _ cell Changed)) as (actualV & Eq & Equal & Same).
    injection Eq as <-. injection Same as -> ->.
    destruct Result as [(val & U & -> & After & ix & -> & Compute)|(err & -> & _)].
    + destruct (Inject _ _ _ Equal) as [_ Index].
      injection Index as Eq. apply (Nat2Z.inj ix index) in Eq. subst ix.
      split;[now exists cell|]. exists U. exact (conj After Compute).
    + discriminate (proj1 (Inject _ _ _ Equal)).
  - destruct Post as (cell & Changed & _).
    destruct (Endpoint depth (State P f) (Thrown e) Ow At Model Ty Arg Pre Scope Exit
      (Stop depth (le_n depth)) (ex_intro _ cell Changed)) as (v & Bad & _). discriminate.
Qed.

Lemma at_variable_exit : forall i pi sigma own h k K M n a ty q ds L G budget St w s fs
    rho x N b prefix,
  let cmd := borrow_call a ty q k in let site := (sigma,Running cmd K (State M n)) in
  let here := under_caller k K (rho,x) in let E := replying (environment i) pi in
  owed i -> client_at i (at_host i sigma own h cmd K) site ->
  NativeKernelLinear.builder_at M a ds L G budget St ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> Syntax.int_ty_ok w s = true ->
  fetch M q = Some (factor_vector fs) -> root q <> a -> fs <> [] ->
  fits_size (List.length fs) -> every NativeKernelTrees.term_fits fs ->
  (forall t ok v, k (RVal (VExp t (RClass C_CoreError) ok v)) = k (as_index 0) ->
     ok = true /\ v = V_index 0) ->
  source i pi site prefix here -> scope_on n (snd here) ->
  passage E [] x (Stopped (Returned (State N b) (as_index 0))) ->
  NativeKernelLinearMembers.moved a M N /\ variable_state a ds L G budget St w s fs N.
Proof. exact (at_index_exit 0). Qed.

Definition live_index_at index i init (es : list event) k K n N b :=
  exists prefix entry out tau own h op J P,
    let X := Running op J (State P b) in
    let A0 := J ++ Caller k :: K in let p := at_host i tau own h op A0 in
    List.length prefix <= List.length es /\ runs (initial i init) prefix entry /\
    snd entry = (A.outside false out p,0) /\
    client_at i p (tau,Running op A0 (State P b)) /\
    NativeUnrBufferHost.outside NativeUnrBufferJoin.join (snd (snd p)) = true /\
    S n < b /\ scope_on n (Running op A0 (State P b)) /\
    (forall E, passage E [] X (Stopped (Returned (State N b) (as_index index)))).

Definition live_index i init es k K n N b := live_index_at 0 i init es k K n N b.

Lemma record_index_at : forall index i init es z a tau own k K n f idx b sf x y t cell R r V d,
  let N := (sf,cell) :: (b,x) :: (idx,y) :: (f,t) :: frame_heap a R n in
  let F := Automatic sf :: Automatic b :: Automatic idx :: Automatic f :: division_stack n k K in
  let ret := fun v => Leave (Leave (index_exit Return n (CReturn v))) in
  a < n -> NativeKernelLinear.level_at R a r ->
  assign false R (NativeKernelLinearRanges.fuel_place a) (raised_fuel r) = Some V ->
  past_result i init es z tau own ret F (State N d) (Normal (as_index index)) ->
  live_index_at index i init es k K n V d.
Proof.
  intros * Low Level Put (pre & entry & suffix & out & saved & Cut & Start & Rem & Here & At).
  set (J := Automatic sf :: Automatic b :: Automatic idx :: Automatic f :: short_stack n []).
  exists pre,entry,out,tau,own,saved,(ret (as_index index)),J,N.
  split;[rewrite Cut,length_app;lia|]. split;[exact Start|]. split;[exact Here|]. split;[exact At|].
  split;[reflexivity|]. split.
  - pose proof (running_below i tau own saved (ret (as_index index)) F N d At) as Small.
    unfold N in Small. do 4 apply NativeKernelOrderedTableInsert.below_tail in Small.
    exact (Small (S n) _ (NativeCxxHeapLogic.lookup_cons_eq _ _ _)).
  - split;[do 4 right;now left|]. intro E.
    exact (NativeUnrTableVariableLayout.returned_locals E a R n r V f t idx y b x sf cell d (as_index index)
      Low Level Put).
Qed.

Lemma record_index : forall i init es z a tau own k K n f idx b sf x y t cell R r V d,
  let N := (sf,cell) :: (b,x) :: (idx,y) :: (f,t) :: frame_heap a R n in
  let F := Automatic sf :: Automatic b :: Automatic idx :: Automatic f :: division_stack n k K in
  let ret := fun v => Leave (Leave (index_exit Return n (CReturn v))) in
  a < n -> NativeKernelLinear.level_at R a r ->
  assign false R (NativeKernelLinearRanges.fuel_place a) (raised_fuel r) = Some V ->
  past_result i init es z tau own ret F (State N d) (Normal (as_index 0)) ->
  live_index i init es k K n V d.
Proof. exact (record_index_at 0). Qed.

Lemma indexed_in_run : forall index i init es,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall pre x armed site sigma own h k K M n a ty q ds L G budget St w s fs N b,
  let cmd := borrow_call a ty q k in let first := at_host i sigma own h cmd K in
  List.length pre <= List.length es -> runs (initial i init) pre x ->
  snd x = (A.outside armed site first,0) ->
  client_at i first (sigma,Running cmd K (State M n)) ->
  NativeKernelLinear.builder_at M a ds L G budget St ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> Syntax.int_ty_ok w s = true ->
  fetch M q = Some (factor_vector fs) -> root q <> a -> fs <> [] ->
  fits_size (List.length fs) -> every NativeKernelTrees.term_fits fs ->
  (forall t ok v, k (RVal (VExp t (RClass C_CoreError) ok v)) = k (as_index index) ->
     ok = true /\ v = V_index index) ->
  live_index_at index i init es k K n N b ->
  NativeKernelLinearMembers.moved a M N /\ variable_state_at index a ds L G budget St w s fs N.
Proof.
  intros * Ready Ow Fit Earlier. intros * Small Start Here At Model Ty Away Valid Arg Other Nonempty Size Good Inject
    (post & y & out & rho & held & mem & op & J & P & Bound & Last & End & Now & Out & Time & Scope & Passage).
  set (F := J ++ Caller k :: K) in *.
  set (final := at_host i rho held mem op F) in *.
  assert (View : B.observes i first (sigma,Running cmd K (State M n))).
  { exact (conj eq_refl (conj Ow (conj Fit (conj (proj1 At) (proj1 (proj2 At)))))). }
  assert (Next : B.observes i final (rho,Running op F (State P b))).
  { exact (conj eq_refl (conj Ow (conj Fit (conj (proj1 Now) (proj1 (proj2 Now)))))). }
  destruct (ordered_clients _ _ _ Ready Ow Fit Earlier pre x post y armed site first out final _ _
    Start Last Small Bound Here End eq_refl Out View Next ltac:(change (n < b);lia)) as (pi & events & Path).
  exact (at_index_exit index i pi sigma own h k K M n a ty q ds L G budget St w s fs rho
    (Running op J (State P b)) N b events Ow At Model Ty Away Valid Arg Other Nonempty Size Good Inject
    Path Scope (Passage _)).
Qed.

Lemma variable_in_run : forall i init es,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall pre x armed site sigma own h k K M n a ty q ds L G budget St w s fs N b,
  let cmd := borrow_call a ty q k in let first := at_host i sigma own h cmd K in
  List.length pre <= List.length es -> runs (initial i init) pre x ->
  snd x = (A.outside armed site first,0) ->
  client_at i first (sigma,Running cmd K (State M n)) ->
  NativeKernelLinear.builder_at M a ds L G budget St ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> Syntax.int_ty_ok w s = true ->
  fetch M q = Some (factor_vector fs) -> root q <> a -> fs <> [] ->
  fits_size (List.length fs) -> every NativeKernelTrees.term_fits fs ->
  (forall t ok v, k (RVal (VExp t (RClass C_CoreError) ok v)) = k (as_index 0) ->
     ok = true /\ v = V_index 0) ->
  live_index i init es k K n N b ->
  NativeKernelLinearMembers.moved a M N /\ variable_state a ds L G budget St w s fs N.
Proof. exact (indexed_in_run 0). Qed.

From CppL Require Import NativeUnrTablePathCoverage NativeUnrTableBuildReturn.

Definition save_input a d key M w s :=
  key < d /\ NativeCxxLogic.below d M /\
  exists ds limits G U t,
    NativeKernelLinear.builder_at M a ds limits G (Nat.pred fuel_bound) U /\
    cache_room 0 U /\ NativeKernelLinearValues.key_fits (w,s,t) /\
    fetch M (at_cell key) = Some (enc_typed w s t).

From CppL Require LinearConsistency.

Definition registered_factor a M :=
  exists ds limits G U,
    NativeKernelLinear.builder_at M a ds limits G (Nat.pred fuel_bound) U /\
    0 < List.length (Linear.svars U).

Definition gathered_at prefix_rows a M w s (poly : Normalize.poly) j rows :=
  exists ds limits G U ts,
    NativeKernelLinear.builder_at M a ds limits G (Nat.pred fuel_bound) U /\
    accounted U /\ cache_room 0 U /\
    NativeKernelLinearValueModel.gathered (NativeKernelInterface.signature_of ds)
      (NativeKernelInterface.body_of ds) G (S (max_term_depth limits)) (NativeUnrTableFreshTerms.constraints_only prefix_rows) w s (fst poly)
      j U ts rows.

Lemma gathered_state : forall prefix_rows i init es,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall a tick k K ty w s parts N b carry,
  factor_site_by prefix_rows carry i init es a tick k K ty w s parts ->
  live_index i init es k K tick N b ->
  exists term n f key d M cf ms v F U,
    let poly := ((parts,cf)::ms,v) in let env := prepared_env a term ty n f key in
    K = expression_stack d F /\ k = factor_callback env (prepared_exit n) d w 0 (first_route poly d) /\
    a < d /\ root ty <> a /\ fetch M ty = Some (type_value w s) /\
    Syntax.int_ty_ok w s = true /\ NativeKernelLinear.polynomial_fits w s poly /\
    N = expression_cells U d w s poly 0 [] 0 /\ NativeKernelLinearMembers.moved a M U /\
    save_input a d key U w s /\ registered_factor a U /\ carry key poly n F f U /\
    gathered_at prefix_rows a U w s poly 1 [(0,Linear.centered w cf)].
Proof.
  intros prefix_rows. intros * Ready Ow Fit Earlier. intros *
    [_ (pre & x & armed & site & sigma & own & h & M & d & term & n & f & key & F & cf & ms & v &
        ds & limits & G & t & Small & Run & Here & At & Model & Ty & Away & Valid & Nonempty & Poly & Stack &
        Call & Low & KeyLow & Below & Good & Key & Typed & Carried)] Live.
  set (poly := ((parts,cf)::ms,v)) in *.
  set (L := expression_cells M d w s poly 0 [] 0) in *.
  set (p := NativeUnrTablePathValue.item_at d 0 0).
  assert (Read : lookup d L = Some (Cell 0 (NativeUnrTablePathValue.read_object w s poly))).
  { unfold L,expression_cells. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
    apply NativeCxxHeapLogic.lookup_cons_eq. }
  assert (Arg : fetch L (factor_slot p) = Some (factor_vector parts)).
  { pose proof (NativeUnrTablePathValue.read_item L d 0 w s poly 0 (parts,cf) Read eq_refl) as Fetch.
    eapply NativeCxxLogic.fetch_member;[exact Fetch|reflexivity]. }
  destruct (every_nth _ _ _ _ _ (proj1 (proj2 (proj2 Poly)))
    (eq_refl : nth_error (fst poly) 0 = Some (parts,cf))) as (Size & Terms & _).
  destruct (variable_in_run _ _ _ Ready Ow Fit Earlier pre x armed site sigma own h k K L tick a ty
    (factor_slot p) ds limits G _ (NativeUnrTableFreshTerms.constraints_only prefix_rows) w s parts N b Small Run Here At Model Ty Away Valid Arg
    ltac:(change (d <> a);lia) Nonempty Size Terms
    ltac:(rewrite Call;apply factor_injective) Live) as [(cl & Change) (B & State & r & Steps)].
  set (U := update a cl M).
  assert (Eq : N = expression_cells U d w s poly 0 [] 0).
  { rewrite Change. unfold L,expression_cells. rewrite !NativeCxxHeapLogic.update_cons_ne by lia. reflexivity. }
  exists term,n,f,key,d,M,cf,ms,v,F,U.
  split;[exact Stack|]. split;[exact Call|]. split;[exact Low|]. split;[exact Away|].
  split;[exact Typed|]. split;[exact Valid|]. split;[exact Poly|]. split;[exact Eq|]. split;[now exists cl|].
  rewrite Eq in State. unfold expression_cells in State.
  pose proof (NativeKernelLinearConstraints.builder_at_pop _ _ _ _ _ _ _ _ _
    (NativeKernelLinearConstraints.builder_at_pop _ _ _ _ _ _ _ _ _ State ltac:(lia)) Low) as After.
  pose proof (proj2 (proj1 (proj2 (translation_accounts _ _ _ _ r)) _ _ _ _ _ _
    (Steps r (le_n r)) (proj1 accounted_empty))) as Growth.
  pose proof (cache_after 0 0 (NativeUnrTableFreshTerms.constraints_only prefix_rows) B (Nat.le_refl 0) Growth) as Room.
  split.
  2: { split.
       2: { split;[exact (Carried cl)|].
            exists ds,limits,G,B,[(0,Linear.centered w cf)].
            split;[exact After|]. split.
            { exact (accounted_variable _ _ _ _ _ _ _ _ _ _ _ (Steps r (le_n r)) accounted_empty). }
            split;[exact Room|].
            destruct (every_nth _ _ _ _ _ (proj1 (proj2 (proj2 Poly)))
              (eq_refl : nth_error (fst poly) 0 = Some (parts,cf))) as (_ & _ & SmallCf & _).
            exact (proj2 (NativeKernelLinearValueModel.gathered_next _ _ _ _
              (NativeUnrTableFreshTerms.constraints_only prefix_rows) _ _ _
              (proj1 accounted_empty) (proj2 (proj2 (proj2 Poly))) 0 _ _ _ parts cf B 0
              (NativeKernelLinearValueModel.gathered_none _ _ _ _
              (NativeUnrTableFreshTerms.constraints_only prefix_rows) _ _ _) eq_refl (ex_intro _ r Steps)
              ltac:(unfold fits_index;lia) (NativeKernelLinearSteps.centered_wide _ _ _ Valid
                (NativeKernelLinearSteps.residue_wide _ _ _ Valid SmallCf)))). }
       exists ds,limits,G,B. split;[exact After|].
       destruct (proj1 (proj2 (LinearConsistency.translation_keeps
         (NativeKernelInterface.signature_of ds) (NativeKernelInterface.body_of ds) G
         (S (max_term_depth limits)) r)) (NativeUnrTableFreshTerms.constraints_only prefix_rows) w s parts B 0 (Steps r (le_n r)) (proj1 accounted_empty))
         as (OK & _ & Found).
       exact (LinearConsistency.variable_bound _ _ _ _ _ OK Found). }
  split;[exact KeyLow|]. split;[exact (NativeCxxHeapLogic.below_update _ _ _ _ Below)|].
  exists ds,limits,G,B,t. split;[exact After|]. split.
  - exact Room.
  - split;[exact Good|].
    assert (Other : key <> a).
    { intros ->. destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as [fields Get].
      unfold L,expression_cells in Get.
      rewrite !NativeCxxLogic.fetch_there in Get by (change (root (at_cell a)) with a;lia).
      rewrite Key in Get. discriminate. }
    unfold U,fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Other. exact Key.
Qed.

Lemma registered_state : forall prefix_rows i init es,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall a tick k K ty w s parts N b carry,
  factor_site_with prefix_rows carry i init es a tick k K ty w s parts ->
  live_index i init es k K tick N b ->
  exists term n f key d M cf ms v F U,
    let poly := ((parts,cf)::ms,v) in let env := prepared_env a term ty n f key in
    K = expression_stack d F /\ k = factor_callback env (prepared_exit n) d w 0 (first_route poly d) /\
    a < d /\ root ty <> a /\ fetch M ty = Some (type_value w s) /\
    Syntax.int_ty_ok w s = true /\ NativeKernelLinear.polynomial_fits w s poly /\
    N = expression_cells U d w s poly 0 [] 0 /\ NativeKernelLinearMembers.moved a M U /\
    save_input a d key U w s /\ registered_factor a U /\ carry n F f U.
Proof.
  intros prefix_rows. intros * Ready Ow Fit Earlier. intros * Site Live.
  destruct (gathered_state prefix_rows _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ _ _ _ (fun _ _ => carry) Site Live)
    as (term & n & f & key & d & M & cf & ms & v & F & U &
      Stack & Call & Low & Apart & Read & Valid & Poly & Eq & Move & Saved & Reg & Local & _).
  exists term,n,f,key,d,M,cf,ms,v,F,U.
  exact (conj Stack (conj Call (conj Low (conj Apart (conj Read (conj Valid (conj Poly
    (conj Eq (conj Move (conj Saved (conj Reg Local))))))))))).
Qed.
