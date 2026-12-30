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

Lemma direct_in_run : forall i init es z tau own a ty q n f idx b sf cv result yes no M d K w s parts dest,
  let arg := borrowed ty q in
  let cont := after_selected a arg n f final_index idx in
  let ret := index_exit Return n in
  let cmd := select_code a (at_cell idx) (at_cell f) (at_cell (S n)) (RClass 9%positive) ty q
    (at_cell b) (at_cell sf) variable_kind None cv result yes no
    (fun env => run_statement variable_kind None env SSkip cont) (fun v => Leave (Leave (ret v))) in
  let done := fun v => Leave (Leave (ret (CReturn v))) in
  calling (snd z) = Some dest ->
  NativeCxxValue.path q <> [] ->
  fetch M (at_cell b) = Some (enc_of_term (Normalize.rfactors w s parts)) ->
  fetch M q = Some (factor_vector parts) -> fetch M (at_cell idx) = Some (V_index 0) ->
  fetch M ty = Some (type_value w s) ->
  parts <> [] -> fits_size (List.length parts) -> every NativeKernelTrees.term_fits parts ->
  branch w s parts = Direct ->
  past_result i init es z tau own (fun _ => cmd) K (State M d) (Normal (accepted VUnit)) ->
  exists h, past_result i init es z tau own done K (State M h) (Normal (as_index 0)).
Proof.
  intros * End Path Term Facts Index TypeAt Nonempty Size Good DirectCase
    (pre & [data point] & post & out & held & Cut & Beg & Tail & Here & At).
  cbn [snd] in Here. subst point.
  assert (Open : NativeUnrBufferHost.whole own q = false).
  { unfold NativeUnrBufferHost.whole. destruct (NativeCxxValue.path q);[contradiction|now rewrite andb_false_r]. }
  destruct (NativeUnrTableVariableSelect.direct_selection a ty q n f idx b sf Return cv result yes no
    M d K w s parts 0 (running_below _ _ _ _ _ _ _ _ At) Term Facts Index TypeAt
    ltac:(unfold fits_index;lia) Nonempty Size Good DirectCase) as (h & Read).
  destruct (NativeUnrTableRegistrationClient.read_factors _ _ _ _ _ _ _ Read i tau own held At)
    as (events & saved & _ & Last & _ & Walk & _).
  unfold NativeUnrTableRegistrationClient.physical in Walk. rewrite Open in Walk.
  destruct (client_prefix _ _ _ Walk data out post z dest Tail End)
    as (final & suffix & Parts & Steps & Rest).
  eexists h,(pre ++ events),_,suffix,out,saved.
  split;[now rewrite Cut,Parts,app_assoc|].
  split;[exact (routed_join _ _ _ _ _ Beg Steps)|].
  exact (conj Rest (conj eq_refl Last)).
Qed.

Definition variable_return i init es z a tau own k K r base :=
  exists R N d res,
    NativeKernelLinearMembers.moved a base R /\
    NativeKernelLinear.level_at R a r /\
    assign false R (NativeKernelLinearRanges.fuel_place a) (raised_fuel r) = Some N /\
    past_result i init es z tau own k K (State N d) res /\
    (res = Normal (as_index 0) \/ (exists err, res = Normal (RVal (VExp (RInt (KU 32)) (RClass C_CoreError) false err))) \/
       exists e, res = Thrown e).

Lemma index_exit_in_run : forall i init es z a tau own k K r base n f idx b sf x y t cell R d res dest,
  let N := (sf,cell) :: (b,x) :: (idx,y) :: (f,t) :: frame_heap a R n in
  let F := Automatic sf :: Automatic b :: Automatic idx :: Automatic f :: division_stack n k K in
  let ret := fun v => Leave (Leave (index_exit Return n (CReturn v))) in
  calling (snd z) = Some dest -> a < n ->
  NativeKernelLinearMembers.moved a base R -> NativeKernelLinear.level_at R a r ->
  (res = Normal (as_index 0) \/ (exists err, res = Normal (RVal (VExp (RInt (KU 32)) (RClass C_CoreError) false err))) \/
     exists e, res = Thrown e) ->
  past_result i init es z tau own ret F (State N d) res ->
  variable_return i init es z a tau own k K r base.
Proof.
  intros * End Low Moved Level Kind Past.
  destruct (level_raise _ _ _ Level) as [V Put]. exists R,V,d,res.
  split;[exact Moved|]. split;[exact Level|]. split;[exact Put|]. split;[|exact Kind].
  refine (advance_result i init es z tau own ret F N d res k K (State V d) res [] dest End Past _).
  destruct res as [v|err].
  - exact (passage_stack (actual i) [] _ _ k K (NativeUnrTableVariableLayout.returned_locals
      (actual i) a R n r V f t idx y b x sf cell d v Low Level Put)).
  - unfold N. cbn [ends]. do 4 apply pass_drop.
    exact (release_raised (actual i) a R n V r d k K err Low Level Put).
Qed.

Definition factor_return i init es z a tau own k K r base ty q n f idx b sf cv result yes no w s parts :=
  variable_return i init es z a tau own k K r base \/
  (branch w s parts <> Direct /\
   exists R x y t cell d,
     let M := (sf,cell) :: (b,x) :: (idx,y) :: (f,t) :: frame_heap a R n in
     let F := Automatic sf :: Automatic b :: Automatic idx :: Automatic f :: division_stack n k K in
     let cont := after_selected a (borrowed ty q) n f final_index idx in
     let ret := index_exit Return n in
     let cmd := select_code a (at_cell idx) (at_cell f) (at_cell (S n)) (RClass 9%positive) ty q
       (at_cell b) (at_cell sf) variable_kind None cv result yes no
       (fun env => run_statement variable_kind None env SSkip cont) (fun v => Leave (Leave (ret v))) in
     NativeKernelLinearMembers.moved a base R /\ NativeKernelLinear.level_at R a r /\
     fetch M (at_cell b) = Some (enc_of_term (Normalize.rfactors w s parts)) /\
     fetch M q = Some (factor_vector parts) /\ fetch M (at_cell idx) = Some (V_index 0) /\
     fetch M ty = Some (type_value w s) /\
     past_result i init es z tau own (fun _ => cmd) F (State M d) (Normal (accepted VUnit))).

Lemma factor_selected : forall i init es z a tau own k K r base ty q n f idx b sf cv result yes no w s parts
    M R x y t cell d res dest,
  let F := Automatic sf :: Automatic b :: Automatic idx :: Automatic f :: division_stack n k K in
  let cont := after_selected a (borrowed ty q) n f final_index idx in
  let ret := index_exit Return n in
  let cmd := select_code a (at_cell idx) (at_cell f) (at_cell (S n)) (RClass 9%positive) ty q
    (at_cell b) (at_cell sf) variable_kind None cv result yes no
    (fun env => run_statement variable_kind None env SSkip cont) (fun v => Leave (Leave (ret v))) in
  calling (snd z) = Some dest -> a < n ->
  M = (sf,cell) :: (b,x) :: (idx,y) :: (f,t) :: frame_heap a R n ->
  NativeKernelLinearMembers.moved a base R -> NativeKernelLinear.level_at R a r ->
  NativeCxxValue.path q <> [] ->
  fetch M (at_cell b) = Some (enc_of_term (Normalize.rfactors w s parts)) ->
  fetch M q = Some (factor_vector parts) -> fetch M (at_cell idx) = Some (V_index 0) ->
  fetch M ty = Some (type_value w s) ->
  parts <> [] -> fits_size (List.length parts) -> every NativeKernelTrees.term_fits parts ->
  limit_reply res ->
  selected_response i init es z tau own F cmd ret M d res ->
  factor_return i init es z a tau own k K r base ty q n f idx b sf cv result yes no w s parts.
Proof.
  intros * End Low -> Moved Level Path Term Facts Index TypeAt Nonempty Size Good Reply Past.
  pose proof (index_exit_in_run i init es z a tau own k K r base n f idx b sf x y t cell R) as Exit.
  destruct res as [v|e].
  2: { left. exact (Exit d (Thrown e) dest End Low Moved Level (or_intror (or_intror (ex_intro _ e eq_refl))) Past). }
  destruct Reply as [->|(msg & -> & _)].
  - assert (Which : branch w s parts = Direct \/ branch w s parts <> Direct)
      by (destruct (branch w s parts);[now left|right;discriminate|right;discriminate]).
    destruct Which as [DirectCase|Nested].
    + destruct (direct_in_run i init es z tau own a ty q n f idx b sf cv result yes no _ (S d) F w s parts
        dest End Path Term Facts Index TypeAt Nonempty Size Good DirectCase Past) as [h Last].
      left. exact (Exit h _ dest End Low Moved Level (or_introl eq_refl) Last).
    + right. split;[exact Nested|]. exists R,x,y,t,cell,(S d).
      exact (conj Moved (conj Level (conj Term (conj Facts (conj Index (conj TypeAt Past)))))).
  - left. set (err := NativeKernelSubtractDiagnostic.malformed msg) in *.
    refine (Exit (after err (S d)) (refused_index (actual i) d err) dest End Low Moved Level _ Past).
    right. unfold refused_index. destruct (refusal (actual i) err (S d)).
    + right. eexists. reflexivity.
    + left. exists err. reflexivity.
Qed.

Lemma level_field : forall M N a r,
  let p := NativeCxxValue.member (at_cell a) F_fuel_ in
  fetch N p = fetch M p -> NativeKernelLinear.level_at M a r -> NativeKernelLinear.level_at N a r.
Proof.
  intros * Equal Level.
  assert (Field : forall L, fetch L (NativeKernelLinearRanges.fuel_place a) =
      match fetch L p with Some v => step_get (PField F_remaining_) v | None => None end).
  { intro L. unfold fetch. change (root p) with a. change (root (NativeKernelLinearRanges.fuel_place a)) with a.
    destruct (lookup a L) as [cl|];[|reflexivity].
    change (path_get [PField F_fuel_;PField F_remaining_] (contents cl) =
      match path_get [PField F_fuel_] (contents cl) with Some v => step_get (PField F_remaining_) v | None => None end).
    cbn [path_get]. destruct (step_get (PField F_fuel_) (contents cl)) as [v|];[|reflexivity].
    now destruct (step_get (PField F_remaining_) v). }
  change (fetch N (NativeKernelLinearRanges.fuel_place a) = Some (V_index r)).
  rewrite Field,Equal,<- Field. exact Level.
Qed.
Lemma selection_return : forall i init es z a tau own k K r base ty q n f idx b sf cv result yes no w s parts
    M Z x y t dest,
  let J := Automatic b :: Automatic idx :: Automatic f :: division_stack n k K in
  let cont := after_selected a (borrowed ty q) n f final_index idx in
  let ret := index_exit Return n in
  calling (snd z) = Some dest -> a < n -> n < f -> f < idx -> idx < b -> b < sf ->
  M = (b,x) :: (idx,y) :: (f,t) :: frame_heap a Z n ->
  NativeKernelLinearMembers.moved a base Z -> NativeKernelLinear.level_at M a r ->
  NativeCxxLogic.below sf M -> root ty <> a -> root q <> a -> NativeCxxValue.path q <> [] ->
  fetch M (at_cell b) = Some (enc_of_term (Normalize.rfactors w s parts)) ->
  fetch M q = Some (factor_vector parts) -> fetch M (at_cell idx) = Some (V_index 0) ->
  fetch M ty = Some (type_value w s) ->
  parts <> [] -> fits_size (List.length parts) -> every NativeKernelTrees.term_fits parts ->
  selection_reached i init es z a tau own J M sf w ty (at_cell idx) (at_cell f) (at_cell (S n))
    (RClass 9%positive) q cv result yes no SSkip cont ret b ->
  factor_return i init es z a tau own k K r base ty q n f idx b sf cv result yes no w s parts.
Proof.
  intros * End Low Key Ix Before Fresh Layout Moved Level Small Apart Other Path Term Facts Index TypeAt
    Nonempty Size Good [_ Past].
  assert (Strip : forall R H cell, H = (sf,cell) :: (b,x) :: (idx,y) :: (f,t) :: frame_heap a R n ->
      NativeKernelLinear.level_at H a r -> NativeKernelLinear.level_at R a r).
  { intros R H cell -> Lvl. unfold NativeKernelLinear.level_at,frame_at in Lvl. cbn [born memory next] in Lvl.
    rewrite !NativeCxxLogic.fetch_there in Lvl by (cbn [root];lia). exact Lvl. }
  assert (Old : NativeKernelLinear.level_at Z a r).
  { apply (Strip Z ((sf,Cell 1 (enc_expression [(0,1%Z)] 0)) :: M) _ ltac:(now rewrite Layout)).
    unfold NativeKernelLinear.level_at. rewrite NativeCxxLogic.fetch_there by (cbn [root];lia). exact Level. }
  set (item := Cell 1 (enc_expression [(0,1%Z)] 0)).
  set (L := (sf,item) :: M).
  assert (Read : forall p val, fetch M p = Some val -> fetch L p = Some val).
  { intros p v Get. unfold L. rewrite NativeCxxLogic.fetch_there;[exact Get|].
    exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Get Small)). }
  cbv zeta in Past. fold item L in Past.
  unfold single_result in Past.
  destruct (serve (actual i) (S (S sf)) 0 [Row (i_key T_terms) (i_value T_terms)]) as [err|].
  { left. rewrite Layout in Past.
    exact (index_exit_in_run i init es z a tau own k K r base n f idx b sf x y t
      (Cell 0 (enc_expression [] 0)) Z (S (S (S sf))) (Thrown err) dest End Low Moved Old
      (or_intror (or_intror (ex_intro _ err eq_refl))) Past). }
  destruct Past as [[_ Zero]|Positive].
  - exact (factor_selected i init es z a tau own k K r base ty q n f idx b sf cv result yes no w s parts
      L Z x y t item (S (S (S sf))) (Normal (accepted VUnit)) dest End Low
      ltac:(unfold L;now rewrite Layout) Moved Old Path (Read _ _ Term) (Read _ _ Facts) (Read _ _ Index)
      (Read _ _ TypeAt) Nonempty Size Good (or_introl eq_refl) Zero).
  - set (j := S (S (S (S sf)))) in *.
    destruct (serve (actual i) (product_clock (S (S j))) 0 [Row (RInt (KU 32)) (RInt (KI 128))]) as [err|].
    { left. unfold L in Positive. rewrite Layout in Positive.
      exact (index_exit_in_run i init es z a tau own k K r base n f idx b sf x y t item Z
        (after_product j) (Thrown err) dest End Low Moved Old
        (or_intror (or_intror (ex_intro _ err eq_refl))) Positive). }
    destruct Positive as (sign & g & h & cs & N & d & res & _ & _ & Here & Reply & Change & Run).
    assert (Done : completed a h L d (State N d)).
    { destruct Change as (g' & cs' & Eq & _). exists g',cs'. exact (conj Eq (Nat.le_refl d)). }
    destruct (completed_view _ _ _ _ _ _ _ Here Done) as (Keep & _ & _ & Fuel & _).
    assert (Entry : lookup a M = Some (Cell g (around h cs))).
    { unfold L in Here. rewrite NativeCxxHeapLogic.lookup_cons_ne in Here by lia. exact Here. }
    rewrite Layout in Entry.
    assert (Fin : completed a h ((sf,item)::(b,x)::(idx,y)::(f,t)::frame_heap a Z n) d (State N d))
      by (rewrite <- Layout;exact Done).
    destruct (NativeUnrTableVariableLayout.completed_layout a Z n f idx b sf x y t item N d h g cs d
      Low Key Ix ltac:(lia) ltac:(lia) Entry Fin) as (R & Shape & _ & _ & Extend).
    cbn [memory] in Keep,Fuel.
    refine (factor_selected i init es z a tau own k K r base ty q n f idx b sf cv result yes no w s parts
      N R x y t item d res dest End Low Shape (Extend base Moved) _ Path _ _ _ _ Nonempty Size Good Reply Run).
    + refine (Strip _ _ _ Shape _).
      refine (level_field _ _ _ _ Fuel _). unfold L.
      apply (proj2 (NativeKernelLinearConstraints.level_there sf item M a r ltac:(lia))). exact Level.
    + rewrite (Keep (at_cell b) ltac:(change (b <> a);lia)). exact (Read _ _ Term).
    + rewrite (Keep q Other). exact (Read _ _ Facts).
    + rewrite (Keep (at_cell idx) ltac:(change (idx <> a);lia)). exact (Read _ _ Index).
    + rewrite (Keep ty Apart). exact (Read _ _ TypeAt).
Qed.

Definition after_selection i init es z a tau own k K ty q n f idx b sf cv result yes no w s parts M T :=
  let cont := after_selected a (borrowed ty q) n f final_index idx in
  let J := Automatic b :: Automatic idx :: Automatic f :: division_stack n k K in
  selection_reached i init es z a tau own J T sf w ty (at_cell idx) (at_cell f) (at_cell (S n))
    (RClass 9%positive) q cv result yes no SSkip cont (index_exit Return n) b /\
  exists r base L,
    M = (f,Cell 0 (enc_typed w s (Normalize.rfactors w s parts))) :: frame_heap a L n /\
    a < n /\ S (S n) <= f /\ took_level a base (S r) L /\ Nat.pred fuel_bound = S r /\
    factor_return i init es z a tau own k K r base ty q n f idx b sf cv result yes no w s parts.

Lemma selected_in_run : forall i init es z a tau own k K ty q n f c b sf cv result yes no w s parts
    M T N ds limits G r v dest,
  let key := Normalize.rfactors w s parts in let idx := S c in
  let J := Automatic b :: Automatic idx :: Automatic f :: division_stack n k K in
  let cont := after_selected a (borrowed ty q) n f final_index idx in
  let tail := SSeq (division_selection cv result yes no) SSkip in
  let next := with_bound a (at_cell idx) (at_cell f) (at_cell (S n)) (RClass 9%positive) ty q
          variable_kind None tail cont (index_exit Return n) (at_cell b) sf in
  let P := (b,Cell 0 (enc_of_term key)) :: N in
  calling (snd z) = Some dest ->
  factor_frame a M n f w s parts r -> f < idx -> idx < b -> b < sf ->
  NativeKernelLinear.builder_at M a ds limits G r Linear.empty ->
  NativeCxxLogic.below c M -> NativeCxxLogic.below (S b) P -> NativeCxxLogic.below sf T ->
  root ty <> a -> root q <> a -> root q <> f -> NativeCxxValue.path q <> [] ->
  fetch M q = Some (factor_vector parts) -> fetch T ty = Some (type_value w s) ->
  fetch P (at_cell f) = Some (enc_typed w s key) -> fetch P (at_cell idx) = Some (V_index 0) ->
  assign true (new_local M idx []) (variables_at a) v = Some N ->
  NativeUnrTableRegistrationFlow.recorded a f Leaf (enc_typed w s key) 0 P T ->
  registered_bounds i init es z a tau own J T sf w ty next ->
  after_selection i init es z a tau own k K ty q n f idx b sf cv result yes no w s parts M T.
Proof.
  intros * End (Nonempty & Size & Good & base & L & Layout & Low & Before & Debit & _ & Budget)
    Ix Fresh New Model Small Limit Below Apart Other FKey Path Facts Typed Get Index Put Update Bounds.
  pose proof (selection_in_run i init es z a tau own J T sf w ty (at_cell idx) (at_cell f)
    (at_cell (S n)) (RClass 9%positive) q cv result yes no SSkip cont (index_exit Return n) b dest End Bounds)
    as Reached.
  split;[exact Reached|]. exists r,base,L.
  split;[exact Layout|]. split;[exact Low|]. split;[exact Before|]. split;[exact Debit|]. split;[exact Budget|].
  pose proof Put as Push. rewrite Layout in Push.
  destruct (NativeUnrTableVariableLayout.recorded_layout a base n r L f idx (Cell 0 (enc_typed w s key))
    (Cell 0 (V_index 0)) N v b (Cell 0 (enc_of_term key)) Leaf (enc_typed w s key) 0 T
    Low ltac:(lia) Ix ltac:(lia) Debit Push Update) as (Z & x & y & t & Shape & _ & _ & Moved).
  assert (Extended : NativeKernelLinear.builder_at (new_local M idx []) a ds limits G r Linear.empty).
  { refine (NativeKernelLinearConstraints.builder_at_extends _ _ _ _ _ _ _ _ Model _).
    exact (NativeCxxLogic.extends_cons _ _ _ _ _ (NativeCxxLogic.extends_refl M) Small (Nat.le_succ_diag_r _)). }
  destruct (NativeUnrTableRegistrationBound.registered_layout _ _ _ _ _ _ _ _ _ Extended Put)
    as ((g & h & cs & Entry) & Fuel & _).
  assert (Old : lookup a P = Some (Cell g (around h cs))).
  { unfold P. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact Entry. }
  destruct (recorded_view _ _ _ _ _ _ _ _ _ _ _ Limit Old Get Update) as (_ & _ & Held & Keep).
  refine (selection_return i init es z a tau own k K r base ty q n f idx b sf cv result yes no w s parts
    T Z x y t dest End Low ltac:(lia) Ix Fresh New Shape Moved _ Below Apart Other Path _ _ _ Typed
    Nonempty Size Good Reached).
  - refine (level_field _ _ _ _ Held _). unfold P.
    apply (proj2 (NativeKernelLinearConstraints.level_there b _ N a r ltac:(lia))).
    exact (NativeCxxLogic.fetch_member _ _ F_remaining_ _ (V_index r) Fuel eq_refl).
  - rewrite (Keep (at_cell b) ltac:(change (b <> a);lia) ltac:(change (b <> f);lia)).
    exact (NativeCxxLogic.fetch_here b 0 (enc_of_term key) [] N).
  - rewrite (Keep q Other FKey). unfold P.
    pose proof (NativeCxxLogic.fetch_root _ _ _ _ Facts Small).
    rewrite NativeCxxLogic.fetch_there by (unfold idx in Fresh;lia).
    rewrite (proj2 (registered_variables _ _ _ _ Put) q Other).
    unfold new_local. now rewrite NativeCxxLogic.fetch_there by (unfold idx;lia).
  - rewrite (Keep (at_cell idx) ltac:(change (idx <> a);lia) ltac:(change (idx <> f);lia)). exact Index.
Qed.
