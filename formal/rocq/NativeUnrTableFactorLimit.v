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
From CppL Require Import NativeUnrTableWrapRegistration NativeUnrTableFactorBound
  NativeUnrTableSingleReturn NativeUnrTableExpressionFrame NativeUnrTableLogic
  NativeUnrTableCopiedRows NativeUnrTableSubtractResult.
From CppL Require NativeCxxOrderBridge NativeUnrTablePathValue NativeUnrTablePathState.
From CppL Require Import NativeUnrTableBuildLimitRun NativeUnrTablePathStep NativeUnrTableBuildOutside.
From CppL Require Semantics NativeKernelLinearSteps NativeKernelLinearValueModel.
From CppL Require Import NativeUnrTableBuildText NativeUnrTableBuildFactorResult NativeUnrTableFactorMiss
  NativeUnrTablePathBorrow NativeUnrTableVariableFailure NativeUnrTableDepth NativeUnrTablePathRank.
From CppL Require NativeUnrTableVariableLayout NativeKernelInterface NativeKernelLinearRanges.
From CppL Require Import NativeUnrTableBuildBoundary NativeUnrTablePathBound
  NativeUnrTablePathConversion NativeUnrTablePathCoverage NativeUnrTablePathProduct.

Lemma indexed_scan : forall origin i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall tau own K M f ix p gen ps a index key frame t ty factors kind cur tail cont ret q w s fields dest,
  let c := S (S (S f)) in let n := S c in let b := S (S n) in
  let k := with_bound a index key frame t ty factors kind cur tail cont ret q f in
  let xs := [(ix,1%Z)] in let L := (f,Cell 1 (enc_expression xs 0)) :: M in
  let T := Automatic f :: K in let N := working (S n) (factor_memory n (-1) L) 0 [] 0 in
  calling (snd z) = Some dest -> p < f -> lookup p M = Some (Cell gen (enc_expression ps 0)) ->
  fetch L (at_cell a) = Some (VObj C_Builder fields) -> fetch L ty = Some (type_value (S w) s) ->
  Syntax.int_ty_ok (S w) s = true ->
  bound_started origin i init es z tau own k K M f ix p ps ->
  exists resume pre data post site saved,
    let F := negative_stack n a (at_cell f) ty resume T in
    let cmd := bound_first f n in let first := at_host i tau own saved cmd F in
    let x := (data,(A.outside false site first,0)) in
    terms_only i init origin pre /\
    bound_continues a f ty k resume /\
    es = pre ++ post /\ runs (initial i init) pre x /\ runs x post z /\
    client_at i first (tau,Running cmd F (State N b)) /\
    stored_terms (fst data) p ps /\ stored_terms (fst data) f xs /\ stored_terms (fst data) (S n) [].
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Old CellP Model TypeAt Width
    (prefix & r & suffix & site & h & BeginFlow & Cut & Beg & Rem & At & Terms & Single & Clear).
  destruct (bound_declaration_at ix (actual i) L c a f ty w s fields T index key frame t factors
    kind cur tail cont ret q ltac:(unfold c;lia) Model (NativeCxxLogic.fetch_here _ _ _ [] _) TypeAt Width)
    as (resume & build & Resume & Head & Tail & Get).
  set (F := negative_stack n a (at_cell f) ty resume T).
  set (G := Automatic n :: Caller negated_return :: Caller (below_entry a (at_cell f) ty)::Caller resume::T).
  set (B := factor_memory n (-1) L).
  set (mid := Begin (enc_expression [] 0) build).
  set (cmd := bound_first f n).
  destruct (Head (turn (actual i))) as (front & Enter & Quiet).
  destruct (Tail (turn (actual i))) as (gap & Read & Passive).
  replace (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) with (actual i) in Enter,Read
    by (generalize (actual i);intros [];reflexivity).
  pose proof (before_give_client _ _ _ _ Enter) as Entered.
  pose proof (before_give_client _ _ _ _ Read) as Scanned.
  destruct (traced_client i tau own h k T L c front mid G B (S n) At Entered) as (live & Start & Seen).
  destruct (traced_client i tau own live mid G B (S n) gap cmd F N b Seen Scanned) as (saved & Walk & Last).
  destruct (client_prefix _ _ _ Start r site suffix z dest Rem End) as (r0 & tail0 & Split & ToMid & Suffix).
  destruct (client_prefix _ _ _ Walk r0 site tail0 z dest Suffix End) as (data & post & Parts & FromMid & Rest).
  set (y := (r0,(A.outside false site (at_host i tau own live mid G),0))).
  set (last := at_host i tau own saved cmd F).
  set (pt := (data,(A.outside false site last,0))).
  assert (Len : es = ((prefix ++ front) ++ gap) ++ post) by now rewrite Cut,Split,Parts,!app_assoc.
  pose proof (routed_join _ _ _ _ _ Beg ToMid) as Middle.
  exists resume,((prefix ++ front) ++ gap),data,post,site,saved.
  split.
  { refine (through_join _ _ _ _ _ _ BeginFlow (reads_terms_only _ _ _ _ _)).
    refine (through_join _ _ _ (prefix ++ front) _ _ _ _).
    - exact (through_client _ _ _ _ _ _ _ _ Beg (ex_intro _ site eq_refl) Start).
    - exact (through_client _ _ _ _ _ _ _ _ Middle (ex_intro _ site eq_refl) Walk). }
  split;[exact Resume|]. split;[exact Len|]. split;[exact (routed_join _ _ _ _ _ Middle FromMid)|].
  split;[exact Rest|]. split;[exact Last|].
  assert (Keep : keeps_terms L (fst r) (fst data)).
  { intros u g ys v CellU (slot & tag & t0 & Addr & Stored & Rows).
    pose proof (running_below _ _ _ _ _ _ _ _ At _ _ CellU) as Low.
    assert (InB : lookup u B = Some (Cell g (enc_expression ys v))).
    { unfold B,factor_memory. now rewrite NativeCxxHeapLogic.lookup_cons_ne by (unfold n;lia). }
    assert (InN : lookup u N = Some (Cell g (enc_expression ys v))).
    { unfold N,working. rewrite NativeCxxHeapLogic.lookup_cons_ne by (unfold n;lia). exact InB. }
    destruct (expression_frame i init (List.length es) Ready Ow Fit Earlier Prior
      prefix r site front y tau own h k T L c live mid G B (S n) Beg ToMid ltac:(rewrite Len,!length_app;lia)
      eq_refl At Seen Entered Start u g _ ys v slot tag t0 CellU InB Addr Stored) as [Ref Present].
    destruct (expression_frame i init (List.length es) Ready Ow Fit Earlier Prior
      (prefix ++ front) r0 site gap pt tau own live mid G B (S n) saved cmd F N b Middle FromMid
      ltac:(rewrite Len,!length_app;lia) eq_refl Seen Last Scanned Walk u g _ ys v slot tag t0 InB InN Ref Present)
      as [Location Table].
    exists slot,tag,t0. exact (conj Location (conj Table Rows)). }
  split;[refine (Keep p gen ps 0%Z _ Terms);unfold L;now rewrite NativeCxxHeapLogic.lookup_cons_ne by lia|].
  split;[exact (Keep _ _ _ _ (NativeCxxHeapLogic.lookup_cons_eq _ _ _) Single)|].
  assert (Empty : outgoing (fst r0) = None).
  { destruct At as ((_ & Visible) & (_ & _ & _ & Tags) & _).
    destruct (replayed _ _ _ _ Enter I tau own h Visible Tags) as (raw & Flow & _).
    refine (no_detach _ _ _ Flow r site y ToMid Quiet _ Clear).
    change (snd (snd r) = None \/ exists E sigma p k0 K0 own0 h0,
      at_host i tau own h k T = (E,(sigma,NativeUnrBufferHost.PRunning (Peek p k0) K0 own0 h0))).
    right. exists (actual i),tau. let code := (eval hnf in k) in change k with code.
    do 5 eexists. reflexivity. }
  assert (Address : S n = next (client live)).
  { rewrite <- (NativeUnrBufferHost.view_next own live).
    change (S n = next (src own live)). rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ Seen).
    reflexivity. }
  assert (FreshMap : indexed_history i init (List.length es) (fst data) (src own saved) (terms (S n)) T_terms []).
  { unfold terms. rewrite Address.
    refine (kept_expression_at _ _ _ Ready Ow Fit Earlier (prefix ++ front) r0 site tau own
      live build G gap pt false site (turn (actual i)) tau cmd F own saved last _ Middle FromMid Walk Passive
      eq_refl eq_refl _ _).
    - rewrite Len,!length_app. lia.
    - unfold detached. now rewrite Empty.
    - rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ Last),<- Address.
      eapply NativeCxxLogic.fetch_member;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity]. }
  destruct (indexed_table NativeUnrTableCacheTag.launched_cache _ _ _ Ready Ow Fit Earlier Prior
    _ _ _ _ _ FreshMap) as (slot & tag & tree & keys & version & Addr & Stored & _ & _ & Rows).
  exists slot,tag,tree. exact (conj Addr (conj Stored Rows)).
Qed.

Lemma indexed_negation : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall pre data site post tau own h F L f n ix p gen ps rho held mem cmd J,
  let xs := [(ix,1%Z)] in let b := S (S n) in
  let N := working (S n) (factor_memory n (-1) L) 0 [] 0 in
  let start := bound_first f n in let first := at_host i tau own h start F in
  let pt := (data,(A.outside false site first,0)) in
  let dest := at_host i rho held mem cmd J in
  let op := scaled_put f n in let B := product_memory N b (-1) in
  es = pre ++ post -> runs (initial i init) pre pt -> runs pt post z ->
  calling (snd z) = Some dest -> client_at i first (tau,Running start F (State N b)) ->
  p < f -> f < n -> lookup p L = Some (Cell gen (enc_expression ps 0)) ->
  lookup f L = Some (Cell 1 (enc_expression xs 0)) ->
  stored_terms (fst data) p ps -> stored_terms (fst data) f xs -> stored_terms (fst data) (S n) [] ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  exists prefix entry out suffix live,
    let target := at_host i tau own live op (Automatic b::F) in
    let x := (entry,(A.outside false out target,0)) in
    only_reads i init pre prefix /\
    es = prefix ++ suffix /\ runs (initial i init) prefix x /\ runs x suffix z /\
    client_at i target (tau,Running op (Automatic b::F) (State B (product_clock b))) /\
    fetch B (variable_field (coefficient_at f)) = Some (V_index ix) /\
    stored_terms (fst entry) p ps /\ stored_terms (fst entry) f xs /\ stored_terms (fst entry) (S n) [].
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End At Old Fresh CellP CellF Terms Donor Empty.
  assert (Kept : lookup f N = Some (Cell 1 (enc_expression xs 0))).
  { unfold N,working,factor_memory. now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. }
  assert (Map : map_at T_terms (enc_terms xs) 1 (State N b) (terms f)).
  { exists (enc_expression xs 0). exact (conj Kept (conj (or_introl eq_refl) eq_refl)). }
  pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At) as View.
  destruct post as [|e rest].
  { assert (Eq : pt = z) by now inversion Tail.
    assert (Same : Some dest = Some first) by (rewrite <- End,<- Eq;reflexivity).
    unfold dest,first in Same. injection Same as Rho Op Stack Held Mem. subst rho cmd J held mem.
    destruct Donor as (slot & tag & t & Addr & Stored & Rows).
    left. left. left. rewrite <- Eq. intros _ _ _ _. rewrite View.
    refine (AtQuery _ _ _ _ T_terms (enc_terms xs) 1 (terms f) 133 t slot tag _
      Addr (or_intror (or_introl eq_refl)) _ Map Stored).
    rewrite <- Rows. apply NativeUnrTableInsert.rows_cells. }
  set (q := at_cell f).
  set (code := scale_body (S n) n q).
  set (leave := scale_ret n q).
  destruct (first_body i init es z Ready Ow Fit Earlier Prior pre pt e rest tau own h F N b (terms f) 1
    T_terms (V_index ix) (V_wide 1) [] code leave rho held mem cmd J Cut Beg Tail eq_refl End View Map I)
    as [Done|(before & [r state] & rem & out & saved & Flow & Split & Before & Keep & Place & Live & _ & Headers & Blocks)].
  { now left. }
  cbn [snd] in Place. subst state. cbn [fst] in Headers,Blocks.
  set (row := coefficient_at f).
  set (cont := bound_loop f n).
  pose proof (map_row _ _ _ _ _ 0 (V_index ix) (V_wide 1) Map eq_refl) as Hit.
  assert (Factor : fetch N (at_cell n) = Some (V_wide (-1))).
  { unfold N,working. rewrite NativeCxxLogic.fetch_there by (change (n <> S n);lia).
    exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
  pose proof (product_step (actual i) N b (S n) n q row ix 1 (-1) cont F
    (running_below _ _ _ _ _ _ _ _ Live) Hit Factor ltac:(unfold fits_wide;lia) ltac:(unfold fits_wide;lia)) as Steps.
  destruct (follow_expressions_from _ _ _ _ Ready Ow Fit Earlier Prior before r out rem tau own saved F N b
    (code row cont) op (Automatic b::F) B (product_clock b) [] dest Split Before Keep End Live Steps)
    as (prefix & entry & suffix & live & Close & Eq & Start & Path & Seen & Carry).
  right. exists prefix,entry,out,suffix,live. split;[exact (through_join _ _ _ _ _ _ Flow Close)|].
  split;[exact Eq|]. split;[exact Start|]. split;[exact Path|].
  split;[exact Seen|]. split.
  { unfold B,product_memory. rewrite NativeCxxLogic.fetch_there by (change (f <> b);unfold b;lia).
    exact (NativeCxxLogic.fetch_member _ _ F_first _ (V_index ix) Hit eq_refl). }
  assert (Moved : forall addr g ys, addr < b -> lookup addr N = Some (Cell g (enc_expression ys 0)) ->
    stored_terms (fst data) addr ys -> stored_terms (fst entry) addr ys).
  { intros addr g ys Low Get (slot & tag & t & Addr & Stored & Rows).
    refine (Carry addr g _ ys 0%Z Get _ _).
    - unfold B,product_memory. now rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
    - exists slot,tag,t. split;[unfold addresses;now rewrite Headers|]. split;[now rewrite Blocks|exact Rows]. }
  split.
  - refine (Moved p gen ps ltac:(unfold b;lia) _ Terms).
    unfold N,working,factor_memory. now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia.
  - split;[exact (Moved f 1 xs ltac:(unfold b;lia) Kept Donor)|].
    exact (Moved (S n) 0 [] ltac:(unfold b;lia) (NativeCxxHeapLogic.lookup_cons_eq _ _ _) Empty).
Qed.

Lemma indexed_product : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data site post tau own h K L f n ix p gen ps a ty resume rho held mem cmd J,
  let xs := [(ix,1%Z)] in let rs := [(ix,(-1)%Z)] in let b := S (S n) in
  let M := factor_memory n (-1) L in let N := working (S n) M 0 [] 0 in
  let F := negative_stack n a (at_cell f) ty resume K in
  let op := scaled_put f n in let B := product_memory N b (-1) in
  let first := at_host i tau own h op (Automatic b::F) in let y := (data,(A.outside false site first,0)) in
  let dest := at_host i rho held mem cmd J in let ret := below_entry a (at_cell f) ty in
  es = prefix ++ post -> runs (initial i init) prefix y -> runs y post z ->
  calling (snd z) = Some dest -> client_at i first (tau,Running op (Automatic b::F) (State B (product_clock b))) ->
  p < f -> f < n -> lookup p L = Some (Cell gen (enc_expression ps 0)) ->
  lookup f L = Some (Cell 1 (enc_expression xs 0)) ->
  fetch B (variable_field (coefficient_at f)) = Some (V_index ix) -> fits_index ix ->
  stored_terms (fst data) p ps -> stored_terms (fst data) f xs -> stored_terms (fst data) (S n) [] ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  exists pre D pending out suffix saved t,
    let start := at_host i tau own saved (ret (successful rs 0)) (Caller resume::K) in
    let x := ((D,pending),(A.outside false out start,0)) in
    terms_only i init prefix pre /\
    es = pre ++ suffix /\ runs (initial i init) pre x /\ runs x suffix z /\
    client_at i start (tau,Running (ret (successful rs 0)) (Caller resume::K) (State L (after_negation n))) /\
    stored_terms D p ps /\ stored_terms D f xs /\ outgoing D = Some t /\ rows t = enc_terms rs.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End At Old Fresh CellP CellF Key Index
    Terms Donor Empty.
  set (row := coefficient_at f) in *.
  set (cont := bound_loop f n).
  set (d := after_product n).
  assert (Get : lookup (S n) B = Some (Cell 0 (enc_expression [] 0))).
  { unfold B,product_memory. rewrite NativeCxxHeapLogic.lookup_cons_ne by (unfold b;lia).
    apply NativeCxxHeapLogic.lookup_cons_eq. }
  assert (Wide : fits_wide (-1)) by (unfold fits_wide;lia).
  pose proof (EmplaceLocal T_terms B (at_cell b) (V_wide (-1))
    (NativeCxxLogic.fetch_here _ _ _ [] _) (simple_wide _ Wide)) as Args.
  assert (Keys : forall t, rows t = enc_terms [] -> keyed_by t (map fst ([] : list (nat * Z)))).
  { intros [|l k r] View.
    - repeat split;constructor.
    - cbn [rows] in View. destruct (rows l);discriminate. }
  destruct post as [|e post].
  { assert (Eq : z = y) by now inversion Tail. subst z.
    change (Some first = Some dest) in End. unfold first,dest in End.
    injection End as Rho Op Stack Held Mem. subst rho cmd J held mem.
    left. left. left. intros _ _ _ _. rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At).
    exact (append_link (fst data) (S n) 0 ix B (product_clock b) [] 0%Z (variable_field row)
      (RLoc (at_cell b)) (-1)%Z (drop_product cont) Get Key Index Wide Args Keys Empty). }
  destruct (appended_rows _ _ _ _ Ready Ow Fit Earlier Prior prefix data site e post tau own h
    (Automatic b::F) B (product_clock b) (S n) 0 [] 0%Z (variable_field row) ix (RLoc (at_cell b))
    (-1)%Z (drop_product cont) dest Cut Beg Tail End At Get Key Wide Args Index (Forall_nil _) Keys)
    as (gap & [r state] & rem & out & raw & result & g & U & tree & PutFlow & Split & Head & Rest & Back & Seen &
      Written & Field & Rows & Target & Frame & _ & _ & Served).
  pose proof (product_saved b (-1)%Z (S n) M 0 [] 0%Z own h raw U g tree _ _
    ltac:(change (S n <> b);unfold b;lia) Written Field Rows) as Update.
  subst U. cbn [snd] in Back. subst state.
  assert (Len : es = (prefix ++ gap) ++ rem) by now rewrite Cut,Split,app_assoc.
  pose proof (routed_join _ _ _ _ _ Beg Head) as Early.
  set (raw0 := NativeUnrTableCallbacks.at_clock raw d).
  destruct result as [answer|err].
  2: { exfalso. refine (no_thrown_result _ _ _ _ Ready Ow Fit Earlier tau own (drop_product cont)
         (Automatic b::F) (State (product_memory (working (S n) M g [] 0) b (-1)) d) err _ End
         (serve_kind _ _ _ _ _ Served) _).
       eexists (prefix ++ gap),_,rem,out,raw0.
       exact (conj Len (conj Early (conj Rest (conj eq_refl Seen)))). }
  set (P := working (S n) M g rs 0).
  set (V := product_memory P b (-1)).
  destruct (follow_expressions_from _ _ _ _ Ready Ow Fit Earlier Prior (prefix ++ gap) r out rem tau own raw0
    (Automatic b::F) V d (Leave (cont CNext)) (cont CNext) F P d [] dest Len Early Rest End Seen
    (pass_leave (actual i) b (Cell 0 (V_wide (-1))) P d (cont CNext) F [] _ (resting _ _)))
    as (front & data0 & suffix & saved & Pull & Eq & Before & Keep & Live & Carry).
  assert (Lift : forall j, j < n -> lookup j P = lookup j L).
  { intros j Low. unfold P,working,M,factor_memory. now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. }
  pose proof (eq_trans (Lift f Fresh) CellF) as Read.
  pose proof (eq_trans (Lift p ltac:(lia)) CellP) as Input.
  assert (New : lookup (S n) P = Some (Cell g (enc_expression rs 0))) by apply NativeCxxHeapLogic.lookup_cons_eq.
  assert (Top : forall j, j < b -> lookup j V = lookup j P).
  { intros j Low. unfold V,product_memory. now rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. }
  pose proof (Carry p gen _ ps 0%Z (eq_trans (Top p ltac:(unfold b;lia)) Input) Input
    (Frame p ps ltac:(lia) Terms)) as Previous.
  pose proof (Carry f 1 _ xs 0%Z (eq_trans (Top f ltac:(unfold b;lia)) Read) Read
    (Frame f xs ltac:(lia) Donor)) as Stored.
  pose proof (Carry (S n) g _ rs 0%Z (eq_trans (Top (S n) ltac:(unfold b;lia)) New) New Target) as Product.
  assert (Map : map_at T_terms (enc_terms xs) 1 (State P d) (terms f)).
  { exists (enc_expression xs 0). exact (conj Read (conj (or_introl eq_refl) eq_refl)). }
  set (code := scale_body (S n) n (at_cell f)).
  set (leave := scale_ret n (at_cell f)).
  destruct (terms_cursor_from _ _ _ _ Ready Ow Fit Earlier Prior front data0 out suffix tau own saved F P d f 1 xs 0 125
    (fun it => NativeUnrSource.turns_over 123 125 0 it (RVal (VIter (stamped 1 (terms f)) 1)) code leave)
    rho held mem cmd J Eq Before Keep End Live Map Stored (Nat.lt_0_succ _) (or_intror eq_refl))
    as [Done|(before & rr & suffix0 & out0 & MoveFlow & Split0 & Before0 & Keep0 & Seen0 & Saved)];[now left|].
  destruct (scale_given_frame _ _ _ _ Ready Ow Fit Earlier Prior before rr out0 suffix0 tau own saved (Caller resume::K)
    f n L ret dest 1 xs 0%Z g rs d Split0 Before0 Keep0 End Seen0
    Fresh CellF ltac:(unfold fits_wide;lia) ltac:(unfold fits_wide;lia))
    as (start & [[D pending] v] & tail & final & GiveFlow & Cut1 & Beg1 & Tail1 & Back1 & At1 & Kept & Given).
  cbn [snd] in Back1. subst v.
  destruct (Saved _ _ Product) as (slot & tag & t & Found & Table & Values).
  right. exists start,D,pending,out0,tail,final,t.
  split;[exact (through_join _ _ _ _ _ _ PutFlow (reads_terms_only _ _ _ _
    (through_join _ _ _ _ _ _ Pull (through_join _ _ _ _ _ _ MoveFlow GiveFlow))))|].
  split;[exact Cut1|]. split;[exact Beg1|]. split;[exact Tail1|]. split;[exact At1|].
  split;[exact (Kept p gen ps 0%Z ltac:(lia) CellP (Saved _ _ Previous))|].
  exact (conj (Kept _ _ _ _ Fresh CellF (Saved _ _ Stored)) (conj (Given slot tag t Found Table) Values)).
Qed.

Definition indexed_along origin i init es z a M tau own ret K H P keep :=
  exists N c r pre w suffix out saved, terms_only i init origin pre /\
    kept_at i init es z a M tau own ret K H P keep N c r pre w suffix out saved.

Lemma indexed_limits : forall origin i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall tau own K M f ix p gen ps a index key frame t ty factors kind cur tail cont ret q w s fields
    rho held mem cmd J,
  let k := with_bound a index key frame t ty factors kind cur tail cont ret q f in
  let xs := [(ix,1%Z)] in let rs := [(ix,(-1)%Z)] in let L := (f,Cell 1 (enc_expression xs 0)) :: M in
  let T := Automatic f :: K in let dest := at_host i rho held mem cmd J in
  calling (snd z) = Some dest -> a < p -> p < f -> lookup p M = Some (Cell gen (enc_expression ps 0)) ->
  arranged a L -> fetch L (at_cell a) = Some (VObj C_Builder fields) -> fetch L ty = Some (type_value (S w) s) ->
  root ty <> a -> Syntax.int_ty_ok (S w) s = true -> fits_index ix ->
  bound_started origin i init es z tau own k K M f ix p ps ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  exists resume stamp H cs,
    bound_continues a f ty k resume /\ lookup a L = Some (Cell stamp (around H cs)) /\
    indexed_along origin i init es z a L tau own resume T H (bounds_written stamp cs xs 0 (S w) s rs 0)
      (fun last => stored_terms last p ps).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Early Old CellP Layout Model TypeAt Away Valid Index Entry.
  destruct (indexed_scan origin i init es z Ready Ow Fit Earlier Prior tau own K M f ix p gen ps a index key frame t
    ty factors kind cur tail cont ret q w s fields dest End Old CellP Model TypeAt Valid Entry)
    as (resume & pre & data & post & site & h & Initial & Resume & Cut & Beg & Rest & At & Terms & Single & Clear).
  set (c := S (S (S f))). set (n := S c). set (d := after_negation n).
  set (F := negative_stack n a (at_cell f) ty resume T) in *.
  assert (Fresh : f < n) by (unfold n,c;lia).
  assert (Source : lookup p L = Some (Cell gen (enc_expression ps 0))).
  { unfold L. now rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. }
  assert (Field : lookup f L = Some (Cell 1 (enc_expression xs 0))) by apply NativeCxxHeapLogic.lookup_cons_eq.
  destruct (indexed_negation i init es z Ready Ow Fit Earlier Prior pre data site post tau own h F L f n ix p gen ps
    rho held mem cmd J Cut Beg Rest End At Old Fresh Source Field Terms Single Clear)
    as [Done|(prefix & entry & out & suffix & live & NegFlow & Split & Start & Path & Seen & Key & Saved & Donor & Empty)].
  { now left. }
  destruct (indexed_product i init es z Ready Ow Fit Earlier Prior prefix entry out suffix tau own live T L f n
    ix p gen ps a ty resume rho held mem cmd J Split Start Path End Seen Old Fresh Source Field Key Index
    Saved Donor Empty)
    as [Done|(front & D & pending & where_ & rem & final & tree & DoneFlow &
      Len & Before & Keep & Now & Framed & Stored & Moved & Rows)].
  - now left.
  - pose proof (NativeKernelLinearConstraints.type_machine _ _ Valid (Nat.neq_succ_0 _)) as Width.
    pose proof (running_below _ _ _ _ _ _ _ _ Now) as Low.
    assert (FitNeg : rows_fit rs).
    { split;[split;[exact Index|cbn [snd];unfold fits_wide;lia]|exact I]. }
    assert (FitPos : rows_fit xs).
    { split;[split;[exact Index|cbn [snd];unfold fits_wide;lia]|exact I]. }
    assert (Zero : fits_wide 0) by (unfold fits_wide;lia).
    destruct (lower_rows_in_run i init es z Ready Ow Fit Earlier Prior front D pending where_ rem tau own final
      L d a (at_cell f) ty (S w) s ix (-1)%Z [] 0%Z resume T tree rho held mem cmd J
      Len Before Keep End Now Moved Rows (ex_intro _ _ Model) TypeAt Width) as [Done|Lower];[now left|].
    destruct (lower_finish_rows i init es z Ready Ow Fit Earlier Prior front L d tau own a (at_cell f) ty (S w) s
      resume T tree D ix (-1)%Z [] 0%Z rho held mem cmd J End Low Width Rows FitNeg Zero Lower)
      as [Done|Finished];[now left|].
    pose proof (Low _ _ Field) as Bound.
    pose proof (constraint_in_run True _ _ _ _ front a (difference_at d) (S (S d)) (Semantics.min_int (S w) s)
      (held_sub d rs 0 L) rs 0%Z tau own (lower_entry a (at_cell f) ty d) (result_stack d resume T) L D dest
      Ready Ow Fit Earlier Prior End ltac:(lia) (arranged_fresh a L d _ ltac:(lia) Layout) Finished) as Result.
    destruct (bounds_framed i init es z Ready Ow Fit Earlier Prior front a L f ty (S w) s d tau own resume T D
      1 ix 1%Z [] 0%Z rs 0%Z rho held mem cmd J End Low ltac:(lia) Away Field TypeAt Width Stored FitPos Zero FitNeg
      ltac:(constructor;constructor) Result) as [Done|(stamp & H & cs & Read & Both)];[now left|right].
    exists resume,stamp,H,cs. split;[exact Resume|]. split;[exact Read|].
    destruct Both as (N' & c' & r' & at1 & pt & suffix1 & out1 & live1 & Flow' & Kept').
    exists N',c',r',at1,pt,suffix1,out1,live1. split.
    { exact (through_join _ _ _ _ _ _ Initial (through_join _ _ _ _ _ _
        (reads_terms_only _ _ _ _ NegFlow) (through_join _ _ _ _ _ _ DoneFlow
          (reads_terms_only _ _ _ _ Flow')))). }
    destruct Kept' as (Cut' & Beg' & Rest' & At' & View' & OK & Retained & Written).
    split;[exact Cut'|]. split;[exact Beg'|]. split;[exact Rest'|]. split;[exact At'|].
    split;[exact View'|]. split;[exact OK|]. split;[|exact Written].
    intro Passed. exact (Retained Passed p gen ps 0%Z Early Source Framed).
Qed.

Definition index_limits ix w s stamp cs :=
  match w with
  | 0 => fun gen ys => gen = stamp /\ ys = cs
  | S _ => bounds_written stamp cs [(ix,1%Z)] 0 w s [(ix,(-1)%Z)] 0
  end.

Lemma index_limits_in_run : forall origin i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall tau own K M f ix p gen ps a index key frame t ty factors kind cur tail cont ret q w s fields
    rho held mem cmd J,
  let k := with_bound a index key frame t ty factors kind cur tail cont ret q f in
  let xs := [(ix,1%Z)] in let L := (f,Cell 1 (enc_expression xs 0)) :: M in
  let T := Automatic f :: K in let dest := at_host i rho held mem cmd J in
  calling (snd z) = Some dest -> a < p -> p < f -> lookup p M = Some (Cell gen (enc_expression ps 0)) ->
  arranged a L -> fetch L (at_cell a) = Some (VObj C_Builder fields) -> fetch L ty = Some (type_value w s) ->
  root ty <> a -> Syntax.int_ty_ok w s = true -> fits_index ix ->
  bound_started origin i init es z tau own k K M f ix p ps ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  exists resume stamp H cs,
    bound_continues a f ty k resume /\ lookup a L = Some (Cell stamp (around H cs)) /\
    indexed_along origin i init es z a L tau own resume T H (index_limits ix w s stamp cs)
      (fun last => stored_terms last p ps).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Early Old CellP Layout Model TypeAt Away Valid Index Entry.
  destruct w as [|w].
  2: { exact (indexed_limits origin i init es z Ready Ow Fit Earlier Prior tau own K M f ix p gen ps a index
         key frame t ty factors kind cur tail cont ret q w s fields rho held mem cmd J
         End Early Old CellP Layout Model TypeAt Away Valid Index Entry). }
  destruct s;[|discriminate].
  destruct Entry as (pre & data & post & out & live & Flow & Cut & Beg & Rem & At & Terms & _).
  set (d := S (S (S f))) in *.
  destruct (bound_start ClientOnly (actual i) L d a index key frame t ty factors kind cur tail cont ret q f T
    fields Model) as (resume & Resume & Initial).
  assert (Text : passage (actual i) [] (Running k T (State L d)) (Running (resume (accepted VUnit)) T (State L d))).
  { refine (passage_join _ [] _ _ [] _ (recording_cost _ _ _ _ Initial) _).
    exact (zero_limit (actual i) L d a (at_cell f) ty xs 0 resume T (NativeCxxLogic.fetch_here _ _ _ [] _) TypeAt). }
  assert (Here : lookup p L = Some (Cell gen (enc_expression ps 0))).
  { unfold L. now rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. }
  destruct (follow_expressions_from i init es z Ready Ow Fit Earlier Prior pre data out post tau own live T L d
    k _ T L d [] dest Cut Beg Rem End At Text)
    as (before & D & after & saved & Close & Split & Start & Tail & Seen & Retain).
  pose proof (Retain p gen _ ps 0%Z Here Here Terms) as Kept.
  destruct Layout as (stamp & H & cs & Get).
  right. exists resume,stamp,H,cs. split;[exact Resume|]. split;[exact Get|].
  exists L,d,(accepted VUnit),before,(D,(A.outside false out
    (at_host i tau own saved (resume (accepted VUnit)) T),0)),after,out,saved.
  split;[exact (through_join _ _ _ _ _ _ Flow (reads_terms_only _ _ _ _ Close))|].
  split;[exact Split|]. split;[exact Start|]. split;[exact Tail|]. split;[reflexivity|].
  split;[exact Seen|]. split;[now left|]. split;[intros;exact Kept|].
  exists stamp,cs. split;[symmetry;exact (NativeUnrTableSites.update_same _ _ _ Get)|].
  intros. now split.
Qed.

Definition bound_report i init es z a own n F M :=
  exists tau N clock msg,
    (msg = constant_message \/ msg = overflow_text) /\
    value_released i init es z a own n F M tau N (after (NativeKernelSubtractDiagnostic.malformed msg) (S clock))
      (rejected_answer (actual i) clock (NativeKernelSubtractDiagnostic.malformed msg)).

Definition bound_failure i init es z a own n F M :=
  registration_failure i init es z a own n F M \/ bound_report i init es z a own n F M.

Lemma release_limit_case : forall i init es z a own M n F w s poly g rows term ty f key d j tail tau
    c b idx clock tick x y h cell R m res dest,
  let env := prepared_env a term ty n f key in let K := expression_stack d F in
  let k := factor_callback env (prepared_exit n) d w j (Some tail) in
  let L := expression_cells M d w s poly g rows 0 in
  let U := (tick,cell)::(clock,x)::(idx,y)::(b,h)::memory (frame_at a R c true) in
  let B := Automatic tick :: Automatic clock :: Automatic idx :: Automatic b :: division_stack c k K in
  let ret := fun v => Leave (Leave (index_exit Return c (CReturn v))) in
  calling (snd z) = Some dest -> value_frame a n F M -> a < d -> d < c ->
  NativeKernelLinearMembers.moved a L R -> NativeKernelLinear.level_at R a (Nat.pred (Nat.pred fuel_bound)) ->
  ((exists err, res = Thrown err) \/ exists msg, (msg = constant_message \/ msg = overflow_text) /\
     res = Normal (factor_error (NativeKernelSubtractDiagnostic.malformed msg))) ->
  past_result i init es z tau own ret B (State U m) res ->
  match res with
  | Thrown _ => registration_failure i init es z a own n F M
  | Normal _ => bound_report i init es z a own n F M
  end.
Proof.
  intros * End Frame Low Old Move Level Kind Start.
  destruct (level_raise _ _ _ Level) as [W Put].
  set (r := Nat.pred (Nat.pred fuel_bound)) in *.
  assert (Exit : past_result i init es z tau own k K (State W m) res).
  { refine (advance_result i init es z tau own ret B U m res k K (State W m) res [] dest End Start _).
    destruct res as [v|err].
    - exact (passage_stack (actual i) [] _ _ k K (NativeUnrTableVariableLayout.returned_locals
        (actual i) a R c r W b h idx y clock x tick cell m v ltac:(lia) Level Put)).
    - unfold U. cbn [ends]. do 4 apply pass_drop.
      exact (release_raised (actual i) a R c W r m k K err ltac:(lia) Level Put). }
  rewrite fuel_restored in Put by (vm_compute;reflexivity).
  destruct (NativeKernelLinearMembers.level_assigned _ _ _ _ Put) as [[saved SetW] Full].
  assert (Moved : NativeKernelLinearMembers.moved a L W).
  { rewrite SetW. now apply NativeKernelLinearMembers.moved_step. }
  destruct Kind as [(err & ->)|(msg & Known & ->)].
  { exact (failed_factor i init es z a own M n F w s poly g rows term ty f key d j tail tau
      m err W dest End Frame Low Moved Full Exit). }
  clear SetW. destruct Moved as [cl Eq].
  unfold L,expression_cells in Eq. rewrite !NativeCxxHeapLogic.update_cons_ne in Eq by lia. subst W.
  set (err := NativeKernelSubtractDiagnostic.malformed msg) in *.
  exists tau,(update a cl M),m,msg. split;[exact Known|].
  refine (prepared_to_caller _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Frame (ex_intro _ cl eq_refl) _ _).
  - unfold NativeKernelLinear.level_at in Full.
    rewrite !NativeCxxLogic.fetch_there in Full by (cbn;lia). exact Full.
  - refine (advance_result i init es z tau own k K _ m (Normal (factor_error err))
      (fun v => prepared_exit n (CReturn v)) F (State (update a cl M) (after err (S m)))
      (rejected_answer (actual i) m err) _ dest End Exit _).
    refine (passage_join _ _ _ _ [] _ (factor_rejected (actual i) _ n a term ty f key d K
      w j (Some tail) m err (prepared_exit n) _) _).
    + exists 6%Z,msg. split;[lia|reflexivity].
    + unfold rejected_answer. destruct (refusal (actual i) err (S m)).
      * apply pass_drop. apply pass_drop. apply resting.
      * apply pass_leave. apply pass_leave. apply resting.
Qed.

Lemma release_limit : forall i init es z a own M n F w s poly g rows term ty f key d j tail tau
    c b idx clock tick x y h cell R m res dest,
  let env := prepared_env a term ty n f key in let K := expression_stack d F in
  let k := factor_callback env (prepared_exit n) d w j (Some tail) in
  let L := expression_cells M d w s poly g rows 0 in
  let U := (tick,cell)::(clock,x)::(idx,y)::(b,h)::memory (frame_at a R c true) in
  let B := Automatic tick :: Automatic clock :: Automatic idx :: Automatic b :: division_stack c k K in
  let ret := fun v => Leave (Leave (index_exit Return c (CReturn v))) in
  calling (snd z) = Some dest -> value_frame a n F M -> a < d -> d < c ->
  NativeKernelLinearMembers.moved a L R -> NativeKernelLinear.level_at R a (Nat.pred (Nat.pred fuel_bound)) ->
  ((exists err, res = Thrown err) \/ exists msg, (msg = constant_message \/ msg = overflow_text) /\
     res = Normal (factor_error (NativeKernelSubtractDiagnostic.malformed msg))) ->
  past_result i init es z tau own ret B (State U m) res ->
  bound_failure i init es z a own n F M.
Proof.
  intros * End Frame Low Old Move Level Kind Start.
  pose proof (release_limit_case i init es z a own M n F w s poly g rows term ty f key d j tail tau
    c b idx clock tick x y h cell R m res dest End Frame Low Old Move Level Kind Start) as Result.
  destruct res;[now right|now left].
Qed.

Definition selection_stop_by (stop : Prop -> Prop) i init es z a own n F M w s (poly : Normalize.poly) j :=
  selection_required w s poly j /\
  ((exists fs cf, nth_error (fst poly) j = Some (fs,cf) /\ branch w s fs <> Direct) \/
    stop (bound_report i init es z a own n F M)).

Definition selection_stop := selection_stop_by (fun P => P).

From CppL Require Import NativeUnrTableFactorLookup.

Lemma resume_registered : forall (open_case : Prop) prefix_rows i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem cmd stack a own M n F w s poly j g rows term ty f key d tail c,
  let dest := at_host i rho held mem cmd stack in
  calling (snd z) = Some dest -> value_frame a n F M -> save_input a d key M w s -> a < d -> root ty <> a ->
  Syntax.int_ty_ok w s = true -> NativeKernelLinear.polynomial_fits w s poly ->
  next_factor prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c ->
  registered_bound open_case prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  selection_stop i init es z a own n F M w s poly j \/
  factor_resumed open_case prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c.
Proof.
  intros open_case prefix_rows. intros * Ready Ow Fit Earlier Prior. intros * End Frame Input Low Away OK Poly Entry Registered.
  destruct w as [|w].
  { right. destruct (resume_unbounded open_case prefix_rows i init es z Ready Ow Fit Earlier Prior dest a own M n F 0 s poly
      j g rows term ty f key d tail c End Input Low Away OK Poly Entry Registered) as [Need|Found];[left|now right].
    split;[exact Need|left]. destruct Need as [Bad|Need];[contradiction|exact Need]. }
  destruct Registered as
    (fs & cf & b & ds & limits & G & St & ts & idx & cv & result & yes & no & clock & T & tau & tick & V & x & y & h &
     Pos & Nonempty & Before & Later & Old & Fresh & Active & Fits & Missing & Builder & Paid & Room & Gather &
     Layout & Move & Level & Model & Bound & Index & Term & origin & Known & Started).
  set (env := prepared_env a term ty n f key) in *.
  set (K := expression_stack d F) in *.
  set (k := factor_callback env (prepared_exit n) d (S w) j (Some tail)) in *.
  set (p := NativeUnrTablePathValue.item_at d 0 j) in *.
  set (q := NativeUnrTablePathState.factor_slot p) in *.
  set (arg := borrowed ty q) in *.
  set (L := expression_cells M d (S w) s poly g rows 0) in *.
  set (ix := List.length (Linear.svars St)) in *.
  set (J := Automatic clock :: Automatic idx :: Automatic b :: division_stack c k K) in *.
  set (cont := after_selected a arg c b final_index idx) in *.
  set (ret := index_exit Return c) in *.
  set (body0 := SSeq (division_selection cv result yes no) SSkip) in *.
  set (boundOp := with_bound a (at_cell idx) (at_cell b) (at_cell (S c)) (RClass 9%positive)
    ty q variable_kind None body0 cont ret (at_cell clock) tick) in *.
  set (op := select_code a (at_cell idx) (at_cell b) (at_cell (S c)) (RClass 9%positive) ty q
    (at_cell clock) (at_cell tick) variable_kind None cv result yes no
    (fun env => run_statement variable_kind None env SSkip cont) (fun v => Leave (Leave (ret v)))).
  set (cell := Cell 1 (enc_expression [(ix,1%Z)] 0)) in *.
  set (U := (tick,cell) :: T) in *.
  set (B := Automatic tick :: J) in *.
  pose proof Entry as (prefix & original & site & sigma & h0 & suffix & parts & coef & _ & _ & _ & Launch &
    _ & Found & _ & Mono & Ty & _).
  rewrite Pos in Found. injection Found as <- <-.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Ty (running_below _ _ _ _ _ _ _ _ Launch)) as Young.
  assert (Arg : fetch L q = Some (factor_vector fs))
    by (eapply NativeCxxLogic.fetch_member;[exact Mono|reflexivity]).
  destruct (every_nth _ _ _ _ _ (proj1 (proj2 (proj2 Poly))) Pos) as (Size & Good & _).
  pose proof Move as [cl Put].
  assert (Retain : forall l val, root l <> a -> root l < c ->
    fetch L l = Some val -> fetch U l = Some val).
  { intros l val Apart Recent Get.
    unfold U. rewrite Layout. unfold frame_at. cbn [born memory next].
    rewrite !NativeCxxLogic.fetch_there by lia.
    unfold fetch. rewrite Put,NativeCxxHeapLogic.lookup_update_other by exact Apart. exact Get. }
  assert (Kept : lookup (S d) V = Some (Cell g (enc_expression rows 0))).
  { rewrite Put,NativeCxxHeapLogic.lookup_update_other by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
  assert (Held : lookup (S d) U = Some (Cell g (enc_expression rows 0))).
  { unfold U. rewrite Layout. unfold frame_at. cbn [born memory next].
    rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. exact Kept. }
  pose proof (Retain _ _ Away Young Ty) as Typed.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as [fields Build].
  assert (Has : fetch U (at_cell a) = Some (VObj C_Builder fields)).
  { unfold U. rewrite NativeCxxLogic.fetch_there by (change (a <> tick);lia). exact Build. }
  assert (KeptT : lookup (S d) T = Some (Cell g (enc_expression rows 0))).
  { unfold U in Held. now rewrite NativeCxxHeapLogic.lookup_cons_ne in Held by lia. }
  assert (ReadyU : arranged a U).
  { apply arranged_fresh;[lia|]. exact (builder_arranged _ _ _ _ _ _ _ Model). }
  destruct (indexed_limits origin i init es z Ready Ow Fit Earlier Prior tau own J T tick ix (S d) g rows a
    (at_cell idx) (at_cell b) (at_cell (S c)) (RClass 9%positive) ty q variable_kind None body0
    cont ret (at_cell clock) w s fields rho held mem cmd stack End ltac:(lia) ltac:(lia) KeptT ReadyU Has Typed
    Away OK Fits Started)
    as [Done|(resume & stamp & H & cs & Resume & Get & N & m & res & pre & [data point] & post & out & live &
      Flow & Cut & Beg & Rem & Place & At & Reply & Retained & tag & list & Change & Written)].
  { now left. }
  right. cbn [snd] in Place. subst point.
  set (cl' := Cell tag (around H list)).
  set (R := update a cl' V).
  assert (GetV : lookup a V = Some (Cell stamp (around H cs))).
  { unfold U in Get. rewrite Layout in Get. unfold frame_at in Get. cbn [born memory next] in Get.
    now rewrite !NativeCxxHeapLogic.lookup_cons_ne in Get by lia. }
  assert (New : N = (tick,cell)::(clock,x)::(idx,y)::(b,h)::memory (frame_at a R c true)).
  { rewrite Change. unfold U. rewrite Layout. unfold frame_at. cbn [born memory next].
    now rewrite !NativeCxxHeapLogic.update_cons_ne by lia. }
  assert (More : NativeKernelLinearMembers.moved a L R) by (apply NativeKernelLinearMembers.moved_step;exact Move).
  assert (Fuel : NativeKernelLinear.level_at R a (Nat.pred (Nat.pred fuel_bound))).
  { destruct (completed_view a H stamp cs V 0 (State R 0) GetV
      (ex_intro _ tag (ex_intro _ list (conj eq_refl (le_n 0))))) as (_ & _ & _ & Same & _).
    exact (level_field _ _ _ _ Same Level). }
  assert (Past : past_result i init es z tau own resume B (State N m) (Normal res)).
  { eexists pre,_,post,out,live. exact (conj Cut (conj Beg (conj Rem (conj eq_refl At)))). }
  set (done := fun v => Leave (Leave (ret (CReturn v)))).
  assert (Refused : forall num answer,
    ((exists err, answer = Thrown err /\ NativeCxxLogic.only_allocation err) \/ exists msg, (msg = constant_message \/ msg = overflow_text) /\
      answer = Normal (factor_error (NativeKernelSubtractDiagnostic.malformed msg))) ->
    past_result i init es z tau own done B (State N num) answer ->
    selection_stop i init es z a own n F M (S w) s poly j).
  { intros num answer Bad Result. split;[left;discriminate|right].
    rewrite New in Result.
    destruct Bad as [(err & -> & Kind)|(msg & KnownMsg & ->)].
    - exfalso. exact (no_thrown_result _ _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ End Kind Result).
    - exact (release_limit_case i init es z a own M n F (S w) s poly g rows term ty f key d j tail tau
        c b idx clock tick x y h cell R num (Normal _) dest End Frame Low ltac:(lia) More Fuel
        (or_intror (ex_intro _ msg (conj KnownMsg eq_refl))) Result). }

  destruct (resume_after_bound a (at_cell idx) (at_cell b) (at_cell (S c)) (RClass 9%positive)
    ty q cv result yes no SSkip cont ret clock tick resume Resume (actual i) B N m) as [Next Fail].
  destruct Reply as [->|(msg & -> & Kind)].
  2: { left. set (err := NativeKernelSubtractDiagnostic.malformed msg) in *.
       assert (Error : NativeKernelInterface.core_error err) by (exists 6%Z,msg;split;[lia|reflexivity]).
       refine (Refused (after err (S m)) (refused_index (actual i) m err) _
         (advance_result i init es z tau own resume B N m _ done B _ _ _ dest End Past (Fail err Error))).
       unfold refused_index. destruct (refusal (actual i) err (S m)) as [ex|] eqn:Cost.
       - left. exists ex. exact (conj eq_refl (refusal_allocation _ _ _ _ Cost)).
       - right. exists msg. now split. }
  destruct (branch (S w) s fs) eqn:DirectCase.
  2,3: left;split;[left;discriminate|left;exists fs,cf;split;[exact Pos|rewrite DirectCase;discriminate]].
  right.
  assert (Unchanged : forall l, root l <> a -> fetch N l = fetch U l).
  { intros l Other. unfold fetch. rewrite Change. now rewrite NativeCxxHeapLogic.lookup_update_other by exact Other. }
  assert (Have : forall l val, root l <> a -> fetch T l = Some val -> fetch N l = Some val).
  { intros l val Other Read. rewrite Unchanged by exact Other. unfold U.
    rewrite NativeCxxLogic.fetch_there;[exact Read|].
    exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Read Bound)). }
  assert (AtP : lookup (S d) N = Some (Cell g (enc_expression rows 0))).
  { rewrite Change,NativeCxxHeapLogic.lookup_update_other by lia. exact Held. }
  assert (InR : lookup (S d) R = Some (Cell g (enc_expression rows 0))).
  { unfold R. now rewrite NativeCxxHeapLogic.lookup_update_other by lia. }
  pose proof (Have (at_cell clock) _ ltac:(change (clock <> a);lia) Term) as ReturnedTerm.
  pose proof (Have (at_cell idx) _ ltac:(change (idx <> a);lia) Index) as ReturnedIx.
  assert (ReturnedArg : fetch N q = Some (factor_vector fs)).
  { rewrite Unchanged by (change (d <> a);lia).
    exact (Retain q _ ltac:(change (d <> a);lia) ltac:(change (d < c);lia) Arg). }
  assert (ReturnedTy : fetch N ty = Some (type_value (S w) s)) by (now rewrite Unchanged by exact Away).
  destruct (follow_terms_from i init es z Ready Ow Fit Earlier Prior pre data out post tau own live
    B N m (S d) g _ rows 0 (resume (accepted VUnit)) op B N (S m) [] dest Cut Beg Rem End At
    AtP AtP (Retained eq_refl) Next) as (before & D & after0 & saved & ReadFlow & Now).
  rewrite New in ReturnedTerm,ReturnedIx,ReturnedArg,ReturnedTy,Now.
  assert (KeptVars : current_variables open_case i init es z a R origin).
  { refine (current_layout _ _ _ _ _ _ _ _ _ Known _ _ _).
    all: unfold fetch,R; change (root _) with a;
      rewrite (NativeCxxHeapLogic.lookup_update_same _ cl' _ _ GetV),GetV;reflexivity. }
  destruct Now as (Split & Beg2 & Rest & Seen & Saved).
  destruct (return_indexed open_case i init es z Ready Ow Fit Earlier Prior tau own k K a ty q c b idx clock tick
    cv result yes no (S w) s fs ix R _ x y h cell (S m) (S d) g rows dest ltac:(lia) ltac:(lia)
    Old Fresh Active Fuel ltac:(lia) Before InR ltac:(discriminate) ReturnedTerm ReturnedArg ReturnedIx
    Fits ReturnedTy Nonempty Size Good DirectCase End
    ltac:(exists before,D,after0,out,saved; exact (conj Split (conj Beg2 (conj Rest (conj Seen (conj Saved
      (current_reads open_case _ _ _ _ _ _ _ _ (current_through open_case _ _ _ _ _ _ _ _ KeptVars Flow) ReadFlow))))))))
    as (V' & time & Elapsed & Live & Done).
  exact (rejoin_factor open_case prefix_rows i init es z Ready Ow Fit Earlier a own M n F (S w) s poly j g rows term ty f key d
    tail c tau V' time ix Input Low Away OK Poly Entry Fits Elapsed Live Done).
Qed.

From CppL Require Import NativeUnrTableScaleInvocation.
From CppL Require NativeOrderedTable NativeUnrTableIterators.
Local Abbreviation scale_loop := (NativeUnrSource.turns_over 123 125).
Local Abbreviation row_iter q j := (RVal (VIter q j)).

Lemma scaled_rows_fit : forall ps y, rows_fit ps ->
  every (fun r => fits_wide (snd r * y)) ps -> rows_fit (scaled_rows ps y).
Proof.
  intros ps y Safe Fit. apply NativeKernelLinear.every_filter.
  unfold rows_fit in Safe. apply every_forall in Safe,Fit. apply every_forall.
  rewrite Forall_forall in *. intros r InRows.
  apply in_map_iff in InRows as [q [<- InQ]]. exact (conj (proj1 (Safe q InQ)) (Fit q InQ)).
Qed.

Lemma product_iteration_for : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall M c f callback frames ps tau own g nrow xs clk x ix amount j remaining pre r site post live rho held mem cmd K,
  let n := S c in let q := at_cell f in let cursor := stamped g (terms f) in
  let F := scale_stack n negated_return (Caller callback :: frames) in let code := scale_body (S n) n q in let leave := scale_ret n q in
  let L := working (S n) (factor_memory n (-1) M) nrow xs 0 in
  let count := List.length (enc_terms ps) in let cont := turn_cont cursor j count remaining code leave in
  let row := NativeUnrSource.row_at cursor j in let op := code row cont in
  let first := at_host i tau own live op F in let y := (r,(A.outside false site first,0)) in
  let dest := at_host i rho held mem cmd K in let v := (amount * -1)%Z in
  calling (snd z) = Some dest -> f < c -> lookup f M = Some (Cell g (enc_expression ps x)) ->
  nth_error ps j = Some (ix,amount) -> fits_index ix -> fits_wide amount -> fits_wide v ->
  Forall (fun t => t < ix) (map fst xs) ->
  (forall t, rows t = enc_terms xs -> keyed_by t (map fst xs)) ->
  es = pre ++ post -> runs (initial i init) pre y -> runs y post z ->
  client_at i first (tau,Running op F (State L clk)) -> stored_terms (fst r) f ps ->
  ((nrow = 0 /\ xs = [] /\ factor_declaration i init es F) \/ stored_terms (fst r) (S n) xs) ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  prior_tree i init es n \/

  exists prefix entry out suffix h gen d,
    let rs := if Z.eqb v 0 then xs else xs ++ [(ix,v)] in
    let P := working (S n) (factor_memory n (-1) M) gen rs 0 in
    let start := at_host i tau own h (cont CNext) F in let target := (entry,(A.outside false out start,0)) in
    terms_only i init pre prefix /\
    es = prefix ++ suffix /\ runs (initial i init) prefix target /\ runs target suffix z /\
    client_at i start (tau,Running (cont CNext) F (State P d)) /\ stored_terms (fst entry) f ps /\
    ((gen = 0 /\ rs = [] /\ factor_declaration i init es F) \/ stored_terms (fst entry) (S n) rs).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Old Field Pos Index Safe Wide Below Ordered
    Split Before Keep Seen Source Target.
  assert (Get : lookup f L = Some (Cell g (enc_expression ps x))).
  { unfold L,working,factor_memory,n. now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. }
  assert (Map : map_at T_terms (enc_terms ps) g (State L clk) (terms f)).
  { exists (enc_expression ps x). split;[exact Get|]. split;[now left|reflexivity]. }
  pose proof (map_row _ _ _ _ _ j _ _ Map (NativeKernelLinear.nth_terms _ _ _ Pos)) as Hit.
  assert (Factor : fetch L (at_cell n) = Some (V_wide (-1))).
  { unfold L,working. rewrite NativeCxxLogic.fetch_there by (change (n <> S n);lia).
    exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
  pose proof (running_below _ _ _ _ _ _ _ _ Seen) as Low.
  pose proof (Low _ _ Get) as Early.
  pose proof (Low (S n) _ (NativeCxxHeapLogic.lookup_cons_eq _ _ _)) as Fresh.
  pose proof (product_step (actual i) L clk (S n) n q row ix amount (-1) cont F Low Hit Factor
    Safe ltac:(unfold fits_wide;lia)) as Steps.
  fold v in Steps. rewrite (proj2 (NativeKernelLinear.wide_in_kind _) Wide) in Steps.
  destruct (Z.eqb v 0) eqn:Zero.
  { destruct (follow_expressions_from _ _ _ _ Ready Ow Fit Earlier Prior pre r site post tau own live F L clk
      op (cont CNext) F L (product_clock clk) [] dest Split Before Keep End Seen Steps)
      as (prefix & data & suffix & saved & Pass & Cut & Beg & Tail & At & Carry).
    right;right. exists prefix,data,site,suffix,saved,nrow,(product_clock clk).
    split;[exact (reads_terms_only _ _ _ _ Pass)|].
    split;[exact Cut|]. split;[exact Beg|]. split;[exact Tail|]. split;[exact At|].
    split;[exact (Carry _ _ _ _ _ Get Get Source)|].
    destruct Target as [Birth|Stored];[now left|right].
    assert (Read : lookup (S n) L = Some (Cell nrow (enc_expression xs 0)))
      by apply NativeCxxHeapLogic.lookup_cons_eq.
    exact (Carry _ _ _ _ _ Read Read Stored). }
  set (N := product_memory L clk v).
  set (put := put_product (S n) row clk cont).
  set (Stack := Automatic clk::F).
  destruct (follow_expressions_from _ _ _ _ Ready Ow Fit Earlier Prior pre r site post tau own live F L clk
    op put Stack N (product_clock clk) [] dest Split Before Keep End Seen Steps)
    as (prefix & data & suffix & saved & Pass & Cut & Beg & Tail & At & Carry).
  assert (Lift : forall t, t < clk -> lookup t N = lookup t L).
  { intros t Limit. unfold N,product_memory. now rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. }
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
        (RLoc (at_cell clk)) v (drop_product cont) Now Key Index Wide
        (EmplaceLocal T_terms N _ _ (NativeCxxLogic.fetch_here _ _ _ [] _) (simple_wide _ Wide)) Ordered Stored). }
    destruct Target as [(-> & -> & Birth)|Stored].
    + rewrite app_nil_r in Cut. subst prefix.
      destruct (declared_empty _ _ _ Ready Ow Fit Earlier Prior n (List.tl (List.tl F))
        data site tau own saved put Stack N (product_clock clk) Birth Beg At Now)
        as [Lost|(slot & tag & Addr & Stored)];[right;now left|].
      left. apply Link. exists slot,tag,Leaf. exact (conj Addr (conj Stored eq_refl)).
    + left. apply Link. exact (Carry _ _ _ _ _ Read Now Stored).
  - destruct (posted_product i init es z Ready Ow Fit Earlier Prior prefix data site e suffix tau own saved
      f (S n) (factor_memory n (-1) M) clk F nrow ps xs v ix row cont dest Cut Beg Tail End At ltac:(unfold n;lia)
      ltac:(lia) Key Index Wide Below Ordered (Carry _ _ _ _ _ Get (eq_trans (Lift f Early) Get) Source))
      as (front & [r1 node] & rest & out & raw & result & gen & Put & Len & Head & Rem & Back & Here &
        Donor & Written & Served).
    cbn [snd] in Back. subst node.
    set (d := S (product_clock clk)).
    destruct result as [answer|err].
    2: { exfalso. refine (no_thrown_result _ _ _ _ Ready Ow Fit Earlier tau own (drop_product cont)
           (Automatic clk::F) (State (product_memory (working (S n) (factor_memory n (-1) M) gen xs 0) clk v) d)
           err dest End (serve_kind _ _ _ _ _ Served) _).
         eexists front,_,rest,out,raw. exact (conj Len (conj Head (conj Rem (conj eq_refl Here)))). }
    set (rs := xs ++ [(ix,v)]).
    set (P := working (S n) (factor_memory n (-1) M) gen rs 0).
    set (U := product_memory P clk v).
    destruct (follow_expressions_from _ _ _ _ Ready Ow Fit Earlier Prior front r1 out rest tau own raw (Automatic clk::F)
      U d (Leave (cont CNext)) (cont CNext) F P d [] dest Len Head Rem End Here
      (pass_leave (actual i) clk (Cell 0 (V_wide v)) P d (cont CNext) F [] _ (resting _ _)))
      as (back & entry & tail & final & Drop & Eq & Start & Path & Now & Framed).
    assert (Read : lookup f P = Some (Cell g (enc_expression ps x))).
    { unfold P,working,factor_memory,n. now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. }
    assert (New : lookup (S n) P = Some (Cell gen (enc_expression rs 0)))
      by apply NativeCxxHeapLogic.lookup_cons_eq.
    assert (Top : forall t, t < clk -> lookup t U = lookup t P).
    { intros t Bound. unfold U,product_memory. now rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. }
    right;right. exists back,entry,out,tail,final,gen,d.
    split;[exact (through_join _ _ _ _ _ _ (reads_terms_only _ _ _ _ Pass) (after_reads _ _ _ _ _ _ Put Drop))|].
    split;[exact Eq|]. split;[exact Start|]. split;[exact Path|]. split;[exact Now|].
    split;[exact (Framed _ _ _ _ _ (eq_trans (Top f Early) Read) Read Donor)|].
    right. exact (Framed _ _ _ _ _ (eq_trans (Top (S n) Fresh) New) New Written).
Qed.

Lemma product_iteration : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall a M c f ty k J ps tau own g nrow xs clk x ix amount j remaining pre r site post live rho held mem cmd K,
  let n := S c in let q := at_cell f in let cursor := stamped g (terms f) in
  let F := negative_stack n a q ty k J in let code := scale_body (S n) n q in let leave := scale_ret n q in
  let L := working (S n) (factor_memory n (-1) M) nrow xs 0 in
  let count := List.length (enc_terms ps) in let cont := turn_cont cursor j count remaining code leave in
  let row := NativeUnrSource.row_at cursor j in let op := code row cont in
  let first := at_host i tau own live op F in let y := (r,(A.outside false site first,0)) in
  let dest := at_host i rho held mem cmd K in let v := (amount * -1)%Z in
  calling (snd z) = Some dest -> f < c -> lookup f M = Some (Cell g (enc_expression ps x)) ->
  nth_error ps j = Some (ix,amount) -> fits_index ix -> fits_wide amount -> fits_wide v ->
  Forall (fun t => t < ix) (map fst xs) ->
  (forall t, rows t = enc_terms xs -> keyed_by t (map fst xs)) ->
  es = pre ++ post -> runs (initial i init) pre y -> runs y post z ->
  client_at i first (tau,Running op F (State L clk)) -> stored_terms (fst r) f ps ->
  ((nrow = 0 /\ xs = [] /\ factor_declaration i init es F) \/ stored_terms (fst r) (S n) xs) ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  prior_tree i init es n \/

  exists prefix entry out suffix h gen d,
    let rs := if Z.eqb v 0 then xs else xs ++ [(ix,v)] in
    let P := working (S n) (factor_memory n (-1) M) gen rs 0 in
    let start := at_host i tau own h (cont CNext) F in let target := (entry,(A.outside false out start,0)) in
    terms_only i init pre prefix /\
    es = prefix ++ suffix /\ runs (initial i init) prefix target /\ runs target suffix z /\
    client_at i start (tau,Running (cont CNext) F (State P d)) /\ stored_terms (fst entry) f ps /\
    ((gen = 0 /\ rs = [] /\ factor_declaration i init es F) \/ stored_terms (fst entry) (S n) rs).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros a M c f ty k J.
  exact (product_iteration_for i init es z Ready Ow Fit Earlier Prior M c f (below_entry a (at_cell f) ty) (Caller k::J)).
Qed.

Lemma scale_rows_in_run_for : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall M c f callback frames ps tau own g x rho held mem cmd K,
  let n := S c in let q := at_cell f in let p := terms f in let slot := stamped g p in
  let F := scale_stack n negated_return (Caller callback :: frames) in let code := scale_body (S n) n q in let leave := scale_ret n q in
  let count := List.length (enc_terms ps) in let dest := at_host i rho held mem cmd K in
  let rs := scaled_rows ps (-1) in let amount := (x * -1)%Z in
  calling (snd z) = Some dest -> f < c -> lookup f M = Some (Cell g (enc_expression ps x)) ->
  fits_wide x -> fits_wide amount -> LinearCanonical.increasing ps -> rows_fit ps ->
  every (fun r => fits_wide (snd r * -1)) ps -> rs <> [] ->
  forall remaining index nrow xs clk pre data site post live,
  let L := working (S n) (factor_memory n (-1) M) nrow xs 0 in
  let op := cursor_body p g index count remaining code leave in
  let first := at_host i tau own live op F in let y := (data,(A.outside false site first,0)) in
  S index + remaining = count -> scaled_prefix ps (-1) index xs ->
  es = pre ++ post -> runs (initial i init) pre y -> runs y post z ->
  client_at i first (tau,Running op F (State L clk)) -> stored_terms (fst data) f ps ->
  ((nrow = 0 /\ xs = [] /\ factor_declaration i init es F) \/ stored_terms (fst data) (S n) xs) ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  prior_tree i init es n \/

  exists front D pending out suffix h t d,
    let start := at_host i tau own h (callback (successful rs amount)) frames in
    let pt := ((D,pending),(A.outside false out start,0)) in
    terms_only i init pre front /\
    es = front ++ suffix /\ runs (initial i init) front pt /\ runs pt suffix z /\
    client_at i start (tau,Running (callback (successful rs amount)) frames (State M d)) /\
    stored_terms D f ps /\ outgoing D = Some t /\ rows t = enc_terms rs.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * slot F code leave count dest rs amount End Old Field Wide Safe Inc Fits Neg Nonempty.
  assert (Len : count = List.length ps) by apply NativeKernelLinear.length_terms.
  induction remaining as [remaining IH] using lt_wf_ind.
  intros index nrow xs clk pre data site post live L op first y Size Prefix Cut Beg Tail Seen Source Target.
  destruct (nth_error ps index) as [[ix val]|] eqn:Pos.
  2: { apply nth_error_None in Pos. lia. }
  destruct (every_nth _ _ _ _ _ Fits Pos) as [Index Bound].
  assert (Below : Forall (fun t => t < ix) (map fst xs)).
  { rewrite Prefix. apply Forall_map. apply every_forall.
    apply NativeKernelLinear.every_filter, NativeKernelLinear.every_map_key.
    exact (NativeKernelLinear.increasing_before _ _ _ _ Inc Pos). }
  assert (Ordered : forall t, rows t = enc_terms xs -> keyed_by t (map fst xs)).
  { rewrite Prefix. apply ordered_keys.
    - apply NativeKernelLinear.increasing_scale.
      unfold LinearCanonical.increasing in Inc. rewrite <- (firstn_skipn index ps) in Inc.
      exact (proj1 (NativeOrderedTable.strong_sorted_append_parts _ _ _ _ Inc)).
    - apply scaled_rows_fit;apply NativeKernelLinear.every_firstn;assumption. }
  destruct (product_iteration_for _ _ _ _ Ready Ow Fit Earlier Prior M c f callback frames ps tau own g nrow xs clk x
    ix val index remaining pre data site post live rho held mem cmd K End Old Field Pos Index Bound
    (every_nth _ _ _ _ _ Neg Pos) Below Ordered Cut Beg Tail Seen Source Target)
    as [Done|[Lost|(prefix & r & out & suffix & h & gen & d & BodyFlow & Split & Before & Keep &
      At & Donor & Written)]].
  - now left.
  - right;now left.
  - set (ys := if Z.eqb (val * -1) 0 then xs else xs ++ [(ix,(val * -1)%Z)]) in *.
    set (P := working (S n) (factor_memory n (-1) M) gen ys 0).
    assert (Next : scaled_prefix ps (-1) (S index) ys).
    { unfold scaled_prefix in Prefix |- *. unfold ys. rewrite Prefix. unfold scaled_rows.
      rewrite (NativeKernelLinear.firstn_snoc _ _ _ _ Pos),map_app,filter_app. cbn [map filter fst snd].
      destruct (Z.eqb (val * -1) 0);cbn [negb];[now rewrite app_nil_r|reflexivity]. }
    assert (Get : lookup f P = Some (Cell g (enc_expression ps x))).
    { unfold P,working,factor_memory,n. now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. }
    assert (Map : map_at T_terms (enc_terms ps) g (State P d) p).
    { exists (enc_expression ps x). exact (conj Get (conj (or_introl eq_refl) eq_refl)). }
    destruct remaining as [|m].
    + set (last := fun it => scale_loop 0 it (row_iter slot count) code leave).
      destruct (terms_cursor_from _ _ _ _ Ready Ow Fit Earlier Prior prefix r out suffix tau own h F P d
        f g ps index 125 last rho held mem cmd K Split Before Keep End At Map Donor
        ltac:(lia) (or_intror eq_refl))
        as [Done|(before & u & rest & final & StepFlow & Eq & Head & Run & Back & Stored)];[now left|].
      assert (Finish : last (NativeUnrTableIterators.iterator_reply 125 slot index) = leave CNext).
      { change (scale_loop 0 (row_iter slot (S index)) (row_iter slot count) code leave = leave CNext).
        replace count with (S index) by lia.
        cbn [NativeUnrSource.turns_over NativeUnrSource.same_spot]. now rewrite Nat.eqb_refl. }
      unfold slot,p in Finish. rewrite Finish in Head,Run,Back.
      unfold scaled_prefix in Next. replace (S index) with (List.length ps) in Next by lia.
      rewrite firstn_all in Next. change (ys = rs) in Next.
      destruct Written as [(_ & Empty & _)|Written];[exfalso;apply Nonempty;now rewrite <- Next|].
      destruct (scale_given_frame _ _ _ _ Ready Ow Fit Earlier Prior before u final rest tau own h frames
        f n M callback dest g ps x gen ys d Eq Head Run End Back
        ltac:(unfold n;lia) Field Wide Safe)
        as (front & [[D pending] v] & tail & saved & GiveFlow & Cut1 & Beg1 & Tail1 & Back1 & At1 & Kept & Given).
      cbn [snd] in Back1. subst v.
      destruct (Stored _ _ Written) as (addr & tag & t & Found & Table & Values).
      right;right. exists front,D,pending,final,tail,saved,t,(S (S (S (S d)))).
      split;[exact (after_reads _ _ _ _ _ _ BodyFlow (through_join _ _ _ _ _ _ StepFlow GiveFlow))|].
      rewrite <- Next.
      split;[exact Cut1|]. split;[exact Beg1|]. split;[exact Tail1|]. split;[exact At1|].
      exact (conj (Kept f g ps x ltac:(unfold n;lia) Field (Stored _ _ Donor))
        (conj (Given addr tag t Found Table) Values)).
    + destruct (next_in_run _ _ _ _ Ready Ow Fit Earlier Prior prefix r out suffix tau own h F P d
        f g ps index m code leave rho held mem cmd K Split Before Keep End At Map Donor ltac:(lia))
        as [Done|(before & u & rest & final & StepFlow & Eq & Head & Run & Back & Stored)];[now left|].
      destruct (IH m (Nat.lt_succ_diag_r _) (S index) gen ys d before u final rest h ltac:(lia)
        Next Eq Head Run Back (Stored _ _ Donor) ltac:(destruct Written as [Birth|Written];[now left|right;exact (Stored _ _ Written)]))
        as [Done|[Lost|(front & D & pending & where_ & rem & final' & tree & tick & RestFlow & Final)]].
      * now left.
      * right;now left.
      * right;right. exists front,D,pending,where_,rem,final',tree,tick.
        exact (conj (through_join _ _ _ _ _ _ (after_reads _ _ _ _ _ _ BodyFlow StepFlow) RestFlow) Final).
Qed.

Lemma scale_rows_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall a M c f ty k J ps tau own g x rho held mem cmd K,
  let n := S c in let q := at_cell f in let p := terms f in let slot := stamped g p in
  let F := negative_stack n a q ty k J in let code := scale_body (S n) n q in let leave := scale_ret n q in
  let count := List.length (enc_terms ps) in let dest := at_host i rho held mem cmd K in
  let rs := scaled_rows ps (-1) in let amount := (x * -1)%Z in
  calling (snd z) = Some dest -> f < c -> lookup f M = Some (Cell g (enc_expression ps x)) ->
  fits_wide x -> fits_wide amount -> LinearCanonical.increasing ps -> rows_fit ps ->
  every (fun r => fits_wide (snd r * -1)) ps -> rs <> [] ->
  forall remaining index nrow xs clk pre data site post live,
  let L := working (S n) (factor_memory n (-1) M) nrow xs 0 in
  let op := cursor_body p g index count remaining code leave in
  let first := at_host i tau own live op F in let y := (data,(A.outside false site first,0)) in
  S index + remaining = count -> scaled_prefix ps (-1) index xs ->
  es = pre ++ post -> runs (initial i init) pre y -> runs y post z ->
  client_at i first (tau,Running op F (State L clk)) -> stored_terms (fst data) f ps ->
  ((nrow = 0 /\ xs = [] /\ factor_declaration i init es F) \/ stored_terms (fst data) (S n) xs) ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  prior_tree i init es n \/

  exists front D pending out suffix h t d,
    let start := at_host i tau own h (below_entry a q ty (successful rs amount)) (Caller k::J) in
    let pt := ((D,pending),(A.outside false out start,0)) in
    terms_only i init pre front /\
    es = front ++ suffix /\ runs (initial i init) front pt /\ runs pt suffix z /\
    client_at i start (tau,Running (below_entry a q ty (successful rs amount)) (Caller k::J) (State M d)) /\
    stored_terms D f ps /\ outgoing D = Some t /\ rows t = enc_terms rs.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros a M c f ty k J.
  exact (scale_rows_in_run_for i init es z Ready Ow Fit Earlier Prior M c f (below_entry a (at_cell f) ty) (Caller k::J)).
Qed.

Lemma scaled_limits : forall origin i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall a M c f ty k J ps tau own g x w s rho held mem cmd K,
  let q := at_cell f in let rs := scaled_rows ps (-1) in let u := (x * -1)%Z in
  let dest := at_host i rho held mem cmd K in
  calling (snd z) = Some dest -> a < f -> root ty <> a -> arranged a M ->
  lookup f M = Some (Cell g (enc_expression ps x)) -> fetch M ty = Some (type_value w s) ->
  NativeKernelLinear.machine_width w -> fits_wide x -> fits_wide u ->
  LinearCanonical.increasing ps -> rows_fit ps ->
  every (fun r => fits_wide (snd r * -1)) ps -> rs <> [] ->
  limit_item origin i init es z a M c f ty k J ps tau own g ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  prior_tree i init es (S c) \/

  exists tag H cs, lookup a M = Some (Cell tag (around H cs)) /\
    indexed_along origin i init es z a M tau own k J H (bounds_written tag cs ps x w s rs u)
      (fun last => stored_terms last f ps).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * q rs u dest End Early Away Layout Field Ty Width Wide Safe
    Inc Fits Neg Nonempty (Birth & Old & _ & pre & [data point] & post & out & live &
      EnterFlow & Cut & Beg & Tail & Back & At & Terms).
  cbn [snd] in Back. subst point.
  assert (Len : 0 < List.length (enc_terms ps)).
  { rewrite NativeKernelLinear.length_terms. destruct ps;[exfalso;apply Nonempty;reflexivity|cbn;lia]. }
  set (size := List.length (enc_terms ps)) in *.
  replace (Nat.pred size) with (size - 1) in Beg,Tail,At by lia.
  unfold scan_item in Beg,Tail,At.
  replace (S (size - 1)) with size in Beg,Tail,At by lia.
  destruct (scale_rows_in_run _ _ _ _ Ready Ow Fit Earlier Prior a M c f ty k J ps tau own g x
    rho held mem cmd K End Old Field Wide Safe Inc Fits Neg Nonempty (size - 1) 0 0 [] (S (S (S c)))
    pre data out post live ltac:(fold size;lia) eq_refl Cut Beg Tail At Terms
    (or_introl (conj eq_refl (conj eq_refl Birth))))
    as [Done|[Lost|(front & D & pending & where_ & rem & final & tree & d &
      LoopFlow & Split & Before & Keep & Now & Stored & Moved & Rows)]].
  - now left.
  - right;now left.
  - pose proof (running_below _ _ _ _ _ _ _ _ Now) as Low.
    pose proof (scaled_rows_fit ps (-1) Fits Neg) as FitNeg.
    assert (Order : LinearCanonical.increasing rs) by (apply NativeKernelLinear.increasing_scale;exact Inc).
    fold q rs u in Before,Keep,Now,Rows,FitNeg.
    assert (Get : exists fields, fetch M (at_cell a) = Some (VObj C_Builder fields)).
    { destruct Layout as (stamp & H & cs & Lookup).
      unfold fetch. cbn [root at_cell]. rewrite Lookup. eexists. reflexivity. }
    destruct rs as [|[ix val] more];[contradiction|].
    destruct (lower_rows_in_run i init es z Ready Ow Fit Earlier Prior front D pending where_ rem tau own final
      M d a q ty w s ix val more u k J tree rho held mem cmd K
      Split Before Keep End Now Moved Rows Get Ty Width) as [Done|Lower];[now left|].
    destruct (lower_finish_rows i init es z Ready Ow Fit Earlier Prior front M d tau own a q ty w s
      k J tree D ix val more u rho held mem cmd K End Low Width Rows FitNeg Safe Lower)
      as [Done|Finished];[now left|].
    pose proof (Low _ _ Field) as Bound.
    pose proof (constraint_in_run True _ _ _ _ front a (difference_at d) (S (S d)) (Semantics.min_int w s)
      (held_sub d ((ix,val)::more) u M) ((ix,val)::more) u tau own (lower_entry a q ty d)
      (result_stack d k J) M D dest Ready Ow Fit Earlier Prior End ltac:(lia)
      (arranged_fresh a M d _ ltac:(lia) Layout) Finished) as Result.
    destruct ps as [|[j v] rest];[cbn in Len;lia|].
    destruct (bounds_rows _ _ _ _ Ready Ow Fit Earlier Prior front a M f ty w s d tau own k J D g j v rest x
      ((ix,val)::more) u rho held mem cmd K End Low Early Away Field Ty Width Stored Fits Wide FitNeg Order Result)
      as [Done|(tag & H & cs & Entry & Both)];[now left|right;right].
    exists tag,H,cs. split;[exact Entry|].
    destruct Both as (N & clk & result & prefix & last & tail & lastOut & lastSaved & ExitFlow & Post).
    exists N,clk,result,prefix,last,tail,lastOut,lastSaved.
    exact (conj (through_join _ _ _ _ _ _ (reads_terms_only _ _ _ _ EnterFlow)
      (after_reads _ _ _ _ _ _ LoopFlow ExitFlow)) Post).
Qed.
