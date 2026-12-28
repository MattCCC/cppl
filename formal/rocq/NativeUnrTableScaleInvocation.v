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
From CppL Require Import NativeUnrTableSubtractLoop NativeUnrTableSubtractResult NativeUnrTableRangeSteps.
From CppL Require NativeUnrTablePathRepeat NativeKernelSubtractDiagnostic.
From CppL Require Import NativeUnrTableSubtractText NativeUnrTableSubtractRange.
From CppL Require Import NativeUnrTableNaturalInsert NativeUnrTableScaleMultiply NativeUnrTableScaleProduct NativeUnrTableScaleTurn.
From CppL Require Import NativeUnrTableScaleText NativeUnrTableSubtractCopy NativeUnrTableSubtractInvocation.
From CppL Require NativeUnrTableRegistrationRange.
Import BodySteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation kernel_marks := NativeUnrRun.kernel_marks.
Local Abbreviation fits z := (NativeCxxInteger.in_kind (KI 128) z).
Local Abbreviation diagnostic_cost := NativeUnrTablePathRepeat.diagnostic_cost.
Local Abbreviation diagnostic_result := NativeUnrTablePathRepeat.diagnostic_result.
Local Abbreviation diagnostic_clock := NativeUnrTablePathRepeat.diagnostic_clock.
Local Opaque NativeUnrMarks.table_here.

(* The read-only input header and the new local header occupy two
   consecutive fresh slots. The output starts empty. *)
Definition with_donor D donor := placed (table_object donor) D.
Definition initial_product D donor := placed (table_object Leaf) (with_donor D donor).
Definition product_slot D := S (next (blocks D)).

Lemma product_headers : forall D donor rhs,
  holds_terms (memory (blocks D)) donor rhs ->
  NativeCxxLogic.below (next (blocks D)) (memory (blocks D)) ->
  let init := initial_product D donor in
  natural_table T_terms init (next (blocks D)) 0 donor (map fst rhs) /\
  natural_table T_terms init (product_slot D) 0 Leaf [].
Proof.
  intros * Held Bound.
  pose proof (local_header _ _ _ Held (unique_terms _ _ _ Held) Bound) as Donor.
  split; [exact (NativeUnrTableRegistrationRange.place_terms _ _ _ _ _ Donor)|].
  exact (NativeUnrTableRegistrationRange.empty_terms (with_donor D donor)
    (proj2 (proj2 (proj2 (proj2 Donor))))).
Qed.

Definition scaled_rows (rhs : list (nat * Z)) y :=
  filter (fun r => negb (Z.eqb (snd r) 0)) (map (fun r => (fst r,(snd r * y)%Z)) rhs).

Definition scaled_prefix rhs y j rows := rows = scaled_rows (firstn j rhs) y.

Lemma scale_rows_spec : forall i u sigma own h K M p q rhs x y D donor,
  let N := factor_memory p y M in let L := working (S p) N 0 [] 0 in
  let ret := scale_ret p q in let cmd := scale_range p q ret in
  let initial := at_host i sigma own h cmd K in
  let origin := (sigma,Running cmd K (State L (S (S p)))) in
  NativeCxxLogic.below p M -> fetch M q = Some (enc_expression rhs x) -> fits_wide y ->
  holds_terms (memory (blocks D)) donor rhs ->
  NativeCxxLogic.below (next (blocks D)) (memory (blocks D)) ->
  client_at i initial origin ->
  result_for (rows_on_next (scaled_prefix rhs y (List.length rhs))) i u sigma own K (S p) N 0 (product_slot D) 0 ret origin initial.
Proof.
  intros * Low Right Y Held Bound At.
  set (init := initial_product D donor).
  destruct (product_headers _ _ _ Held Bound) as [(_ & _ & Input & _ & Bl) Table].
  pose proof Held as (_ & _ & _ & Rows & Fit & Inc).
  assert (LowN : NativeCxxLogic.below (S p) N).
  { apply NativeCxxLogic.below_cons.
    - exact (NativeCxxLogic.below_later _ _ _ Low (Nat.le_succ_diag_r _)).
    - apply Nat.lt_succ_diag_r. }
  assert (Read : fetch N q = Some (enc_expression rhs x)).
  { unfold N,factor_memory. rewrite NativeCxxLogic.fetch_there; [exact Right|].
    exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Right Low)). }
  destruct (receiver_terms _ _ _ _ (S p) Read) as (g & Map).
  pose proof (lifted_terms _ _ _ _ _ 0 [] 0 (S (S p)) LowN Map) as Loaded.
  assert (Len : List.length (enc_terms rhs) = List.length (cells donor))
    by (rewrite <- Rows; apply NativeUnrTableInsert.rows_cells).
  set (B := memory (blocks init)). set (m := next (blocks init)).
  destruct (range_begin i u (State L (S (S p))) sigma own h K L (S (S p)) T_terms (enc_terms rhs) g
      (terms_member q) B m (operation init) (asked init) (next (blocks D)) 0 donor division_scope scale_terms
      (scale_body (S p) p q) ret (proj1 range_marks) Len Loaded Input At) as
    (fs & es & Walk & Safe & No & Free & Through & Begin & Detail).
  eapply prepend_for; [exact Walk|exact (eq_trans No (eq_sym Free))|exact Through|].
  refine (terms_rest_for i u sigma own K N (S p) 0 q (product_slot D) 0 B (operation init) (asked init)
    (next (blocks D)) 0 donor rhs g (scale_body (S p) p q) ret (scaled_prefix rhs y) _ LowN Map Input Rows Fit
    (List.length (enc_terms rhs)) 0 h (S (S p)) init Leaf [] 0 [] m eq_refl Bl Table eq_refl I eq_refl Begin).
  intros h' c full t keys v rs elt cont ix z j W body start point Next Enc Valid Prior Row Other Pair V Zok Linked.
  assert (Factor : fetch W (at_cell p) = Some (V_wide y)).
  { unfold W,working. rewrite NativeCxxLogic.fetch_there by (change (p <> S p); lia).
    exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
  eapply result_weaken; [|exact (scale_turn_rows i u sigma own h' K N c full (product_slot D) 0 t keys v rs (S p) p q elt
    cont ix z y 0 Next Enc Valid Pair Factor V Zok Y Linked)].
  intros ys r [Done NextRow]. split; [exact Done|]. intro More. specialize (NextRow More).
  unfold scaled_prefix in Prior |- *. subst rs.
  unfold scaled_rows in NextRow |- *.
  rewrite (NativeKernelLinear.firstn_snoc _ _ _ _ Row),map_app,filter_app.
  cbn [map filter fst snd]. unfold next_product in NextRow.
  destruct (Z.eqb (z*y) 0); cbn [negb].
  - now rewrite app_nil_r.
  - apply NextRow; [reflexivity|]. apply NativeKernelLinear.every_filter, NativeKernelLinear.every_map_key.
    exact (NativeKernelLinear.increasing_before _ _ _ _ Inc Row).
Qed.

Lemma scale_rows : forall i u sigma own h K M p q rhs x y D donor,
  let N := factor_memory p y M in let L := working (S p) N 0 [] 0 in
  let ret := scale_ret p q in let cmd := scale_range p q ret in
  let initial := at_host i sigma own h cmd K in
  let origin := (sigma,Running cmd K (State L (S (S p)))) in
  NativeCxxLogic.below p M -> fetch M q = Some (enc_expression rhs x) -> fits_wide y ->
  holds_terms (memory (blocks D)) donor rhs ->
  NativeCxxLogic.below (next (blocks D)) (memory (blocks D)) ->
  client_at i initial origin ->
  result_ready i u sigma own K (S p) N 0 (product_slot D) 0 ret origin initial.
Proof.
  intros * Low Right Y Held Bound At.
  apply (result_plain (scaled_prefix rhs y (List.length rhs))).
  exact (scale_rows_spec i u sigma own h K M p q rhs x y D donor Low Right Y Held Bound At).
Qed.

Definition scaled_outcome rs z (result : ending rv) :=
  match result with
  | Thrown _ => True
  | Normal v =>
      (fits_wide z /\ v = successful rs z) \/ v = diagnostic_value overflow_text \/
      (fits z = false /\ v = diagnostic_value constant_message)
  end.

(* Both argument forms used by the caller are supported. The physical
   walk and source course share an allocation history through the named
   return, early diagnostics, and storage exceptions. *)
Theorem scaled_invoked_rows : forall i u sigma own h K M p q rhs x arg kind y ret D donor,
  let cmd := Invoke 454 [RLoc q;arg] ret in
  let origin := (sigma,Running cmd K (State M p)) in
  let initial := at_host i sigma own h cmd K in
  fetch M q = Some (enc_expression rhs x) -> NativeCxxLogic.gives M arg (VInt kind y) ->
  holds_terms (memory (blocks D)) donor rhs ->
  NativeCxxLogic.below (next (blocks D)) (memory (blocks D)) ->
  fits_wide x -> fits_wide y -> client_at i initial origin ->
  exists es events final f result full t keys rs,
    let target := (sigma,ends ret K (State M f) result) in
    let finish := response_point (actual i) sigma own final ret K result 0 in
    physical_path initial events finish /\ requests events = requests es /\
    through_call i origin (table_reply i u) es target /\ client_at i finish target /\
    NativeUnrTableStack.charged (actual i) result (requests es) /\
    natural_table T_terms full (product_slot D) 0 t keys /\
    holds_terms (memory (blocks full)) t rs /\
    scaled_outcome rs (x*y) result /\ physical_leave (actual i) full (product_slot D) t rs result /\
    (result = Normal (successful rs (x*y)) -> rs = scaled_rows rhs y).
Proof.
  intros * Get Arg Held Bound X Y At.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  assert (Before : through_call i origin (table_reply i u) [] origin)
    by (apply keep_course; [constructor|intros [Bad|Bad]; discriminate]).
  set (N := factor_memory p y M). set (L := working (S p) N 0 [] 0).
  set (F := scale_stack p ret K). set (turns := scale_range p q (scale_ret p q)).
  destruct (client_progress i origin [] u sigma own h cmd K M p (fun _ => turns) F
    (State L (S (S p))) (Normal (RVal VUnit)) [] Before At
    (begin_scale (actual i) M p q rhs x arg kind y ret K Get Arg Y))
    as (prefix & first & h' & Free & FFree & Walk & Pre & Next).
  pose proof (scale_rows_spec i u sigma own h' F M p q rhs x y D donor Low Get Y Held Bound Next) as Loop.
  destruct (prepend_for _ i u sigma own F _ _ _ _ _ _ origin initial _ _ _ _
    (physical_client _ _ _ Walk) (eq_trans FFree (eq_sym Free)) Pre Loop)
    as (es & events & after & n & full & t & keys & g & rs & r &
        Table & Written & Values & (End & NextRow) & Charged & Path & Same & Through & Back).
  assert (Read : fetch (working (S p) N g rs 0) (constant_field q) = Some (V_wide x)).
  { pose proof (NativeCxxLogic.fetch_member _ _ F_constant _ (V_wide x) Get eq_refl) as Const.
    pose proof (NativeCxxLogic.fetch_root _ _ _ _ Const Low) as Early.
    change (root (constant_field q) < p) in Early.
    unfold working,N,factor_memory. rewrite !NativeCxxLogic.fetch_there by lia. exact Const. }
  destruct (after_scaling i u sigma own after M p g rs n x y q ret K origin es r
    End Read X Y Through Back) as (more & tail & final & Cost & Bill & Last & Trace & Linked).
  set (d := closing_clock n r).
  destruct (last_charge _ d rs (x*y) 0 _ _ _ End Charged Cost) as (Charge & Out).
  pose proof (held_table _ _ _ _ _ _ Table Written Values) as Kept.
  pose proof (final_storage (actual i) _ _ _ _ _ _ _ _ Table Kept Out) as Leave.
  exists (es ++ more),(events ++ tail),final,(last_clock (actual i) d (x*y) 0 r),
     (last_result (actual i) d rs (x*y) 0 r),full,t,keys,rs.
  split; [exact (physical_join _ _ _ _ _ Path (physical_client _ _ _ Last))|].
  split; [exact (charges_app _ _ _ _ Same (eq_trans Bill (eq_sym Cost)))|].
  split; [exact Trace|]. split; [exact Linked|]. split; [exact Charge|].
  split; [exact Table|]. split; [exact Kept|]. split; [|split; [exact Leave|]].
  - unfold outcome_for in Out. rewrite Z.sub_0_r in Out. exact Out.
  - intros Return. assert (Valid : r = Normal CNext).
    { destruct r as [ctl|err]; [destruct ctl|]; try reflexivity; discriminate Return. }
    specialize (NextRow Valid). unfold scaled_prefix in NextRow. now rewrite firstn_all in NextRow.
Qed.

Theorem scaled_invoked : forall i u sigma own h K M p q rhs x arg kind y ret D donor,
  let cmd := Invoke 454 [RLoc q;arg] ret in
  let origin := (sigma,Running cmd K (State M p)) in
  let initial := at_host i sigma own h cmd K in
  fetch M q = Some (enc_expression rhs x) -> NativeCxxLogic.gives M arg (VInt kind y) ->
  holds_terms (memory (blocks D)) donor rhs ->
  NativeCxxLogic.below (next (blocks D)) (memory (blocks D)) ->
  fits_wide x -> fits_wide y -> client_at i initial origin ->
  exists es events final f result full t keys rs,
    let target := (sigma,ends ret K (State M f) result) in
    let finish := response_point (actual i) sigma own final ret K result 0 in
    physical_path initial events finish /\ requests events = requests es /\
    through_call i origin (table_reply i u) es target /\ client_at i finish target /\
    NativeUnrTableStack.charged (actual i) result (requests es) /\
    natural_table T_terms full (product_slot D) 0 t keys /\
    holds_terms (memory (blocks full)) t rs /\
    scaled_outcome rs (x*y) result /\ physical_leave (actual i) full (product_slot D) t rs result.
Proof.
  intros * Get Arg Held Bound X Y At.
  destruct (scaled_invoked_rows i u sigma own h K M p q rhs x arg kind y ret D donor
    Get Arg Held Bound X Y At)
    as (es & events & final & f & result & full & t & keys & rs & Path & Same &
        Through & Back & Charge & Table & Rows & Answer & End & _).
  exists es,events,final,f,result,full,t,keys,rs.
  exact (conj Path (conj Same (conj Through (conj Back
    (conj Charge (conj Table (conj Rows (conj Answer End)))))))).
Qed.
