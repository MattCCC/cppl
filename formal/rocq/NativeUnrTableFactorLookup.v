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

From CppL Require Import NativeUnrTableFactorSave NativeUnrTableVariableState
  NativeUnrTableBuildPrefix NativeUnrTableBuildPrefixKey NativeUnrTableBuildPrefixExit
  NativeUnrTableBuildPoly NativeUnrTableBuildMonomials NativeUnrTableBuildReturn
  NativeUnrTableFactorReturn NativeUnrTableLimitReturn NativeUnrTableBuildBoundary
  NativeUnrTablePathBorrow NativeUnrTablePathRecurse NativeUnrTablePathFind NativeUnrTableCompared
  NativeUnrTableLastCache NativeUnrTableQueries
  NativeUnrTableSecured NativeUnrTableRecorded NativeUnrTableRegistrationNext NativeUnrTablePickedPolicy.
From CppL Require NativeUnrTablePathValue NativeUnrTablePathState
  NativeKernelLinearValues NativeKernelLinearMembers NativeKernelLinear NativeUnrTablePathStep
  NativeUnrTablePathCoverage NativeUnrTableRegistrationPhysical NativeKernelInterface.
Local Opaque NativeUnrMarks.given_here NativeUnrMarks.table_here NativeUnrMarks.table_entry.

From CppL Require NativeUnrTableBuildCacheModel NativeUnrTablePathProduct NativeUnrTableVariableMonomial.
From CppL Require Import NativeUnrTableIterators.

From Stdlib Require Import Sorting.Sorted.

Lemma variable_order_unique : forall (left right : list (nat * bool * Syntax.term * nat)),
  keys_increasing left -> keys_increasing right ->
  (forall v, In v left <-> In v right) -> left = right.
Proof.
  induction left as [|x xs IH]; intros [|y ys] Left Right Same.
  - reflexivity.
  - exfalso. exact (proj2 (Same y) (or_introl eq_refl)).
  - exfalso. exact (proj1 (Same x) (or_introl eq_refl)).
  - inversion Left as [|? ? SX X];subst. inversion Right as [|? ? SY Y];subst.
    rewrite Forall_forall in X,Y.
    assert (Heads : y = x).
    { destruct (proj1 (Same x) (or_introl eq_refl)) as [E|InY];[exact E|].
      destruct (proj2 (Same y) (or_introl eq_refl)) as [E|InX];[symmetry;exact E|].
      exfalso. exact (NativeKernelLinearValues.key_lt_asym (key_of x) (key_of y) (X _ InX) (Y _ InY)). }
    subst y. f_equal. apply IH;[exact SX|exact SY|].
    intro v. split; intro Present.
    + destruct (proj1 (Same v) (or_intror Present)) as [->|Hit];[|exact Hit].
      exfalso. exact (NativeKernelLinearValues.key_lt_irrefl (key_of v) (X v Present)).
    + destruct (proj2 (Same v) (or_intror Present)) as [->|Hit];[|exact Hit].
      exfalso. exact (NativeKernelLinearValues.key_lt_irrefl (key_of v) (Y v Present)).
Qed.

Definition variables_recorded i init es z a M pre :=
  forall rs, fetch M (vars a) = Some (map_value T_variables rs) ->
    recorded_field i init es z a F_variables_ T_variables rs pre.

Definition variable_guard i init es z a keys pre :=
  forall St vt, Linear.svarmap St = keys -> var_table vt St ->
    recorded_field i init es z a F_variables_ T_variables (map var_row vt) pre.

Lemma variable_guard_from : forall i init es z a M pre ds limits G r St,
  NativeKernelLinear.builder_at M a ds limits G r St ->
  variables_recorded i init es z a M pre ->
  variable_guard i init es z a (Linear.svarmap St) pre.
Proof.
  intros * Model Known state table Keys [Order Entries].
  destruct Model as (g & b & pc & pl & lv & rev & q & first & t0 & before & after & Old & Of & _).
  destruct Of as (hints & vt & xt & dt & rt & _ & -> & [Sorted Map] & _).
  assert (Same : table = vt).
  { apply variable_order_unique;[exact Order|exact Sorted|].
    intros [[[w s] t] j]. now rewrite Entries,Map,Keys. }
  subst table. apply Known. unfold fetch. change (root (vars a)) with a. rewrite Old. reflexivity.
Qed.

Lemma variable_guard_at : forall i init es z a M pre ds limits G r St,
  NativeKernelLinear.builder_at M a ds limits G r St ->
  variable_guard i init es z a (Linear.svarmap St) pre ->
  variables_recorded i init es z a M pre.
Proof.
  intros * Model Known rs Get.
  destruct Model as (g & b & pc & pl & lv & rev & q & first & t0 & before & after & Old & Of & _).
  destruct Of as (hints & vt & xt & dt & rt & _ & -> & Table & _).
  assert (Here : fetch M (vars a) = Some (map_value T_variables (map var_row vt))).
  { unfold fetch. change (root (vars a)) with a. rewrite Old. reflexivity. }
  rewrite Here in Get. injection Get as <-. exact (Known St vt eq_refl Table).
Qed.

Lemma carry_variables : forall i init es z a keys pre later,
  variable_guard i init es z a keys pre ->
  field_since i init a F_variables_ (List.length pre) (List.length later) ->
  variable_guard i init es z a keys later.
Proof.
  intros * Before Flow St vt Same Table state Life Rest.
  exact (Before St vt Same Table state Life (field_since_join _ _ _ _ _ _ _ Flow Rest)).
Qed.

Lemma empty_division_model : forall M a ds limits G r St,
  NativeKernelLinear.builder_at M a ds limits G r St ->
  (fetch M (NativeCxxValue.member (at_cell a) F_divisions_) = Some (map_value T_divisions []) <->
   Linear.sdivs St = []).
Proof.
  intros * Model.
  destruct (NativeUnrTableBuilder.builder_divisions _ _ _ _ _ _ _ 0 Model)
    as (g & dt & [_ Has] & _ & Map).
  pose proof (map_fetch _ _ _ _ _ Map) as Get.
  change (fetch M (NativeCxxValue.member (at_cell a) F_divisions_) =
    Some (map_value T_divisions (map division_row dt))) in Get.
  rewrite Get. split.
  - destruct dt as [|p dt];[intros _|discriminate].
    destruct (Linear.sdivs St) as [|[[w s] t] rest];[reflexivity|].
    exfalso. apply (proj2 (Has w s t)). cbn [Linear.mem_div].
    change (Linear.key_eqb w s t w s t) with (NativeKernelLinearValues.same_key (w,s,t) (w,s,t)).
    now rewrite NativeKernelLinearValues.same_key_refl.
  - intros Empty. destruct dt as [|[[w s] t] dt];[reflexivity|].
    pose proof (proj1 (Has w s t) (or_introl eq_refl)) as Bad. rewrite Empty in Bad. discriminate.
Qed.

Definition values_clear i init a M (pre : list event) :=
  calls_before (reads_field (NativeCxxValue.member (at_cell a) F_values_)) i init a (List.length pre) /\
  fetch M (NativeCxxValue.member (at_cell a) F_values_) = Some (map_value T_values []) /\
  calls_before (reads_field (NativeCxxValue.member (at_cell a) F_divisions_)) i init a (List.length pre) /\
  fetch M (NativeCxxValue.member (at_cell a) F_divisions_) = Some (map_value T_divisions []).

(* The open case is used only by the unguarded progress lemma.  At the
   actual registration site it is False, including after another insert. *)
Definition current_variables (open_case : Prop) i init es z a M pre :=
  open_case \/ (variables_recorded i init es z a M pre /\ values_clear i init a M pre).

Lemma variable_interval : forall i init pre later a,
  terms_only i init pre later ->
  field_since i init a F_variables_ (List.length pre) (List.length later).
Proof.
  intros * Flow. refine (other_fields_selected _ _ _ _ Flow _ a F_variables_ ltac:(discriminate) _).
  intros prefix x tau own h K id args k Beg Short After. lia.
Qed.

Lemma current_through : forall open_case i init es z a M pre later,
  current_variables open_case i init es z a M pre -> terms_only i init pre later ->
  current_variables open_case i init es z a M later.
Proof.
  intros * [Gone|[Known (Reads & Empty & Divs & NoDiv)]] Flow;[now left|right]. split.
  2: { exact (conj (other_fields _ _ _ _ Flow a F_values_ ltac:(discriminate) Reads)
         (conj Empty (conj (other_fields _ _ _ _ Flow a F_divisions_ ltac:(discriminate) Divs) NoDiv))). }
  intros rs Get state Life Rest. refine (Known rs Get state Life (field_since_join _ _ _ _ _ _ _ _ Rest)).
  exact (variable_interval _ _ _ _ _ Flow).
Qed.

Lemma current_reads : forall open_case i init es z a M pre later,
  current_variables open_case i init es z a M pre -> only_reads i init pre later ->
  current_variables open_case i init es z a M later.
Proof.
  intros * Before Flow. exact (current_through _ _ _ _ _ _ _ _ _ Before (reads_terms_only _ _ _ _ Flow)).
Qed.

Lemma current_layout : forall open_case i init es z a M N pre,
  current_variables open_case i init es z a M pre ->
  fetch N (vars a) = fetch M (vars a) ->
  fetch N (NativeCxxValue.member (at_cell a) F_values_) = fetch M (NativeCxxValue.member (at_cell a) F_values_) ->
  fetch N (NativeCxxValue.member (at_cell a) F_divisions_) = fetch M (NativeCxxValue.member (at_cell a) F_divisions_) ->
  current_variables open_case i init es z a N pre.
Proof.
  intros * [Gone|[Known (Reads & Empty & Divs & NoDiv)]] Vars Values Division;[now left|right].
  split;[intros rs Get;apply Known;now rewrite <- Vars|].
  exact (conj Reads (conj (eq_trans Values Empty) (conj Divs (eq_trans Division NoDiv)))).
Qed.

Lemma current_move : forall open_case i init es z a M N pre ds limits G r St t U,
  NativeKernelLinear.builder_at M a ds limits G r St ->
  NativeKernelLinear.builder_at N a ds limits G t U ->
  Linear.svarmap U = Linear.svarmap St -> Linear.svalues U = Linear.svalues St ->
  Linear.sdivs U = Linear.sdivs St ->
  current_variables open_case i init es z a M pre ->
  current_variables open_case i init es z a N pre.
Proof.
  intros * Old New Keys Values Division [Gone|[Known (Reads & Empty & Divs & NoDiv)]];[now left|right]. split.
  2: { split;[exact Reads|]. split.
       - refine (no_saved_values _ _ _ _ _ _ _ New _).
         rewrite Values. exact (empty_cache_model _ _ _ _ _ _ _ Old Empty).
       - split;[exact Divs|]. apply (proj2 (empty_division_model _ _ _ _ _ _ _ New)).
         rewrite Division. exact (proj1 (empty_division_model _ _ _ _ _ _ _ Old) NoDiv). }
  refine (variable_guard_at _ _ _ _ _ _ _ _ _ _ _ _ New _). rewrite Keys.
  exact (variable_guard_from _ _ _ _ _ _ _ _ _ _ _ _ Old Known).
Qed.

Lemma held_variables : forall i init es z a M pre clock ix gen,
  a < clock -> variables_recorded i init es z a M pre ->
  variables_recorded i init es z a (holding M clock ix gen a) pre.
Proof.
  intros * Low Known rs Get. unfold holding in Get.
  rewrite NativeCxxLogic.fetch_there in Get by exact (Nat.lt_neq _ _ Low). exact (Known rs Get).
Qed.

Lemma variable_rows_at : forall i init es z a state rs,
  builder_lifetime i init es z state a ->
  fetch (memory state) (vars a) = Some (map_value T_variables rs) ->
  variables_recorded i init es z a (memory state) es ->
  exists T rows, field_rows i init (List.length es) (fst (fst z)) state (vars a) T rows.
Proof.
  intros * Life Get Known. exists T_variables,rs. right. split;[discriminate|].
  refine (Known rs Get state Life _ Get).
  intros pre x tau own h K id args k Run Lt Lower. lia.
Qed.

Lemma bounded_variables : forall M a ds limits G r St,
  NativeKernelLinear.builder_at M a ds limits G r St ->
  exists vt, fetch M (vars a) = Some (map_value T_variables (map var_row vt)) /\
    every NativeKernelLinearValues.key_fits (map key_of vt) /\
    (Z.of_nat (List.length (map var_row vt)) <= 2^32)%Z.
Proof.
  intros * (g & b & pc & pl & lv & rev & q & first & t0 & before & after & Old & Of & _).
  destruct Of as (hints & vt & xt & dt & rt & _ & -> & Table & _ & _ & _ & Fits & Tables & _).
  exists vt. split.
  - unfold fetch. change (root (vars a)) with a. rewrite Old. reflexivity.
  - split;[exact (NativeKernelLinearValues.var_keys_fit _ _ _ _ Tables)|].
    destruct Fits as (Small & _ & _ & _ & _ & _ & _ & Good & _).
    pose proof (NativeUnrTableRegistrationPhysical.variable_rows_bound _ _ Table Good) as Narrow.
    rewrite map_length. lia.
Qed.

Lemma variable_contents : forall M a ds limits G r St,
  NativeKernelLinear.builder_at M a ds limits G r St ->
  exists vt, fetch M (vars a) = Some (map_value T_variables (map var_row vt)) /\
    every NativeKernelLinearValues.key_fits (map key_of vt).
Proof.
  intros. destruct (bounded_variables _ _ _ _ _ _ _ H) as (vt & Vars & Keys & _).
  exists vt. exact (conj Vars Keys).
Qed.

Lemma variable_request : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall s cmd b w sign v ds limits G r St,
  declaration_path i init es z s a ->
  NativeKernelLinear.builder_at (memory s) a ds limits G r St ->
  ((exists k, cmd = find_call a b k) \/ exists idx ix k, cmd = vars_call a (at_cell idx) (at_cell b) k /\
     fetch (memory s) (at_cell idx) = Some (V_index ix) /\ fits_index ix) ->
  fetch (memory s) (at_cell b) = Some (enc_typed w sign v) ->
  NativeKernelLinearValues.key_fits (w,sign,v) ->
  row_origin i init (List.length es) (fst (fst z)) cmd s \/
  (field_write i init (List.length es) z a F_variables_ /\
   (variables_recorded i init es z a (memory s) es ->
    row_origin i init (List.length es) (fst (fst z)) cmd s)).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Path Model Which Key Valid.
  destruct (bounded_variables _ _ _ _ _ _ _ Model) as (vt & Vars & Keys & Small).
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as [fields Get].
  assert (Life : builder_lifetime i init es z s a).
  { apply (lifetime_at_call _ _ _ _ _ _ Ready Ow Fit Earlier). split;[exact Path|].
    unfold fetch in Get. change (root (at_cell a)) with a in Get.
    destruct (lookup a (memory s)) as [cell|] eqn:Here;[|discriminate].
    exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Here)). }
  assert (Origin : (exists T rows, field_rows i init (List.length es) (fst (fst z)) s (vars a) T rows) ->
      row_origin i init (List.length es) (fst (fst z)) cmd s).
  { intros (T & rows & View). left. left.
  refine (use_typed_rows NativeUnrTableCacheTag.launched_cache _ _ _ Ready Ow Fit Earlier Prior _ _ (vars a) T rows _ _ _).
  { destruct View as [A|[_ B]];[now left|now right]. }
  assert (Read : fetch (memory s) (vars a) = Some (map_value T rows)).
  { destruct View as [A|[_ B]];[exact (proj1 A)|exact (proj1 B)]. }
  rewrite Vars in Read. destruct T as [kt vt' ord].
  unfold map_value,T_variables in Read. cbn [i_order i_key i_value] in Read.
  injection Read as <- <- <- <-.
  right. split;[reflexivity|]. exists vt,b,w,sign,v.
  split;[reflexivity|]. split;[exact Keys|]. split;[exact Key|]. split;[exact Valid|].
  destruct Which as [(k & ->)|(idx & ix & k & -> & Ix & Size)].
  - left. now exists k.
  - right. exists a,idx,ix,fields,(fun _ => k). split;[reflexivity|]. split;[reflexivity|].
    split;[exact Get|]. split;[exact Ix|]. split;[exact Size|lia]. }
  destruct (proj1 (builder_rows NativeUnrTableCacheTag.launched_cache _ _ Ready Ow Fit _ _ _ _ F_variables_ Earlier Prior
    Life (or_intror (or_introl eq_refl)))) as [Known|Bad];[left;exact (Origin Known)|].
  right. split;[exact Bad|]. intro Seen. exact (Origin (variable_rows_at _ _ _ _ _ _ _ Life Vars Seen)).
Qed.

Lemma variable_at_request : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall s cmd b k w sign v ds limits G r St,
  declaration_path i init es z s a ->
  NativeKernelLinear.builder_at (memory s) a ds limits G r St ->
  cmd = find_call a b k -> fetch (memory s) (at_cell b) = Some (enc_typed w sign v) ->
  NativeKernelLinearValues.key_fits (w,sign,v) ->
  row_origin i init (List.length es) (fst (fst z)) cmd s \/
  (field_write i init (List.length es) z a F_variables_ /\
   (variables_recorded i init es z a (memory s) es ->
    row_origin i init (List.length es) (fst (fst z)) cmd s)).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Path Model Site Key Valid.
  exact (variable_request _ _ _ _ _ Ready Ow Fit Earlier Prior s cmd b w sign v ds limits G r St
    Path Model (or_introl (ex_intro _ k Site)) Key Valid).
Qed.

Lemma typed_linked : forall spec R M c D p n k rs,
  i_order spec = Some C_TypedTermOrder ->
  linked R M c D (Invoke 135 [RLoc p;RLoc (at_cell n)] k) ->
  fetch M p = Some (map_value spec rs) ->
  exists same slot tag t g,
    addresses R p = Some slot /\ table_in D slot tag t /\
    NativeUnrTableCompared.shown same D t rs /\
    (exists keys, map fst rs = map NativeKernelLinearValues.enc_key keys /\ every NativeKernelLinearValues.key_fits keys) /\
    map_at spec rs g (State M c) p.
Proof.
  intros * Ordered Link Vars. inversion Link;subst.
  all: try match goal with A : insert_arguments _ _ _ _ _ _ |- _ => inversion A end.
  all: match goal with H : map_at _ _ _ _ _ |- _ =>
      pose proof (map_fetch _ _ _ _ _ H) as Read end.
  all: cbn [memory] in Read;rewrite Vars in Read.
  all: unfold map_value in Read;cbn [i_order i_key i_value] in Read.
  - match goal with H : i_order _ = None |- _ => rewrite H,Ordered in Read;discriminate end.
  - destruct T as [kt vt ord],spec as [kt1 vt1 ord1]. cbn [i_order i_key i_value] in Read.
    injection Read as <- <- <- <-.
    eexists _,_,_,_,_. repeat match goal with |- _ /\ _ => split end; eassumption.
Qed.

Lemma variable_linked : forall R M c D p n k rs,
  linked R M c D (Invoke 135 [RLoc p;RLoc (at_cell n)] k) ->
  fetch M p = Some (map_value T_variables rs) ->
  exists same slot tag t g,
    addresses R p = Some slot /\ table_in D slot tag t /\
    NativeUnrTableCompared.shown same D t rs /\
    (exists keys, map fst rs = map NativeKernelLinearValues.enc_key keys /\ every NativeKernelLinearValues.key_fits keys) /\
    map_at T_variables rs g (State M c) p.
Proof. intros *. exact (typed_linked T_variables _ _ _ _ _ _ _ _ eq_refl). Qed.

From CppL Require NativeUnrTableVariableSearch.

Lemma typed_back_at : forall spec i R tau own h K p b k M n w sign v rs s fs returned back,
  let cmd := Invoke 135 [RLoc p;RLoc (at_cell b)] k in let y := at_host i tau own h cmd K in
  i_order spec = Some C_TypedTermOrder -> i_key spec = RClass C_TypedTerm ->
  client_at i y (tau,Running cmd K (State M n)) ->
  linked R M n (memory (space R)) cmd ->
  fetch M p = Some (map_value spec rs) ->
  fetch M (at_cell b) = Some (enc_typed w sign v) -> NativeKernelLinearValues.key_fits (w,sign,v) ->
  locate R y = Some s -> body (AtSite s y) fs (AtClient returned back) ->
  exists picks out d r g,
    n <= d /\ map_at spec rs g (State M n) p /\
    back = response_point (actual i) picks own out k K r 0 /\
    client_at i back (picks,ends k K (State M d) r) /\
    ((exists ix, ix <= List.length rs /\ r = Normal (RVal (VIter (stamped g p) ix)) /\
       exists t ms res,
         map fst (rows t) = map fst rs /\ List.length rs = List.length (cells t) /\
         search_result (Auto (at_cell b)) (eq (Some (enc_typed w sign v))) t ms res /\
         location t res = Normal ix /\ Forall typed_mark ms) \/
     exists e, NativeCxxLogic.only_allocation e /\ r = Thrown e).
Proof.
  intros * Order TypeKey At Link Get Key Valid Found Text.
  destruct (typed_linked spec _ _ _ _ _ _ _ _ Order Link Get) as (same & slot & tag & t & g & Addr & Stored & Shown & Keys & Map).
  pose proof (located_at R (actual i) tau own h 135 [RLoc p;RLoc (at_cell b)] k K
    p slot s eq_refl Addr Found) as Site. rewrite Site in Text.
  destruct (space R) as [D m] eqn:Space. cbn [memory] in Stored,Shown.
  pose proof (shown_length _ _ _ _ Shown) as Length.
  destruct (borrowed_find i spec same rs [] M n D m (calls R) (claims R)
    slot tag t w sign v p b g TReturn [] tau own h k K (turn (actual i)) Order TypeKey Stored
    Shown Keys Valid Key Map At)
    as (ms & full & physical & res & policy & qs & last & es & raw & picks & tick & _ & Pick &
        Blocks & _ & Search & Same & _ & Time & _ & _ & _ & _ & Seen & Run & _).
  pose proof (lookup_segment i spec rs D m (calls R) (claims R) slot tag t p b g M n
    tau own h k K full physical res raw picks tick Order TypeKey Length Map Stored At Blocks
    Same Run (local_store s)) as Step.
  destruct (one_receipt _ _ _ Text eq_refl _ _ Step eq_refl) as [_ Eq].
  injection Eq as E1 E2. subst back.
  eexists picks,_,(next (client full)),(found_at t g p res),g.
  split;[exact Time|]. split;[exact Map|]. split;[reflexivity|]. split;[exact Seen|].
  assert (Result : forall ix, location t res = Normal ix ->
    exists tree ms' res', map fst (rows tree) = map fst rs /\ List.length rs = List.length (cells tree) /\
      search_result (Auto (at_cell b)) (eq (Some (enc_typed w sign v))) tree ms' res' /\
      location tree res' = Normal ix /\ Forall typed_mark ms').
  { intros ix Pos. exists t,ms,res. split;[exact (NativeUnrTableBuildCacheModel.shown_order _ _ _ _ Shown)|].
    exact (conj Length (conj Search (conj Pos (walk_marks _ _ _ _ _ _ _ _ _ _ _ Pick)))). }
  destruct res as [[ix [|]]|e];cbn [search_result] in Search.
  - destruct Search as [b0 Path]. left. exists ix. split;[|exact (conj eq_refl (Result _ eq_refl))].
    rewrite Length. apply Nat.lt_le_incl. apply (proj1 (nth_error_Some _ _)).
    rewrite (descent_here _ _ _ _ _ _ Path). discriminate.
  - left. exists (List.length (cells t)). split;[now rewrite Length|exact (conj eq_refl (Result _ eq_refl))].
  - right. exists e. split;[|reflexivity].
    exact (NativeUnrTableVariableSearch.variable_refusal _ _ _ _ _ _ _ _ _ _ _ _ _ Pick Search).
Qed.

Lemma variable_back_at : forall i R tau own h K p b k M n w sign v rs s fs returned back,
  let cmd := Invoke 135 [RLoc p;RLoc (at_cell b)] k in let y := at_host i tau own h cmd K in
  client_at i y (tau,Running cmd K (State M n)) ->
  linked R M n (memory (space R)) cmd ->
  fetch M p = Some (map_value T_variables rs) ->
  fetch M (at_cell b) = Some (enc_typed w sign v) -> NativeKernelLinearValues.key_fits (w,sign,v) ->
  locate R y = Some s -> body (AtSite s y) fs (AtClient returned back) ->
  exists picks out d r g,
    n <= d /\ map_at T_variables rs g (State M n) p /\
    back = response_point (actual i) picks own out k K r 0 /\
    client_at i back (picks,ends k K (State M d) r) /\
    ((exists ix, ix <= List.length rs /\ r = Normal (RVal (VIter (stamped g p) ix)) /\
       forall a ds limits G budget St, p = vars a ->
       NativeKernelLinear.builder_at M a ds limits G budget St ->
       if Nat.eqb ix (List.length rs)
       then Linear.find_var (Linear.svarmap St) w sign v = None
       else exists j, Linear.find_var (Linear.svarmap St) w sign v = Some j /\
         nth_error rs ix = Some (enc_typed w sign v,V_index j)) \/
     exists e, NativeCxxLogic.only_allocation e /\ r = Thrown e).
Proof.
  intros * At Link Get Key Valid Found Text.
  destruct (typed_back_at T_variables i R tau own h K p b k M n w sign v rs s fs returned back
    eq_refl eq_refl At Link Get Key Valid Found Text)
    as (picks & out & d & r & g & Time & Map & Back & Seen & [(ix & Bound & Ans & t & ms & res &
       Keys & Length & Search & Pos & Typed)|Raised]).
  2: { exists picks,out,d,r,g. do 4 (split;[assumption|]). now right. }
  exists picks,out,d,r,g. do 4 (split;[assumption|]). left. exists ix.
  split;[exact Bound|]. split;[exact Ans|]. intros a ds limits G budget St EqP Model. subst p.
  pose proof (NativeUnrTablePathProduct.variable_position_by_keys _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Model Get Keys Valid Search Pos Typed) as Result.
  destruct (Nat.eqb ix (List.length rs));[exact Result|].
  destruct Result as (j & node & Known & Row & _). now exists j.
Qed.

Lemma variable_back : forall i R tau own h K p b k M n w sign v rs s fs returned back,
  let cmd := Invoke 135 [RLoc p;RLoc (at_cell b)] k in let y := at_host i tau own h cmd K in
  client_at i y (tau,Running cmd K (State M n)) ->
  linked R M n (memory (space R)) cmd ->
  fetch M p = Some (map_value T_variables rs) ->
  fetch M (at_cell b) = Some (enc_typed w sign v) -> NativeKernelLinearValues.key_fits (w,sign,v) ->
  locate R y = Some s -> body (AtSite s y) fs (AtClient returned back) ->
  exists picks out d r g,
    n <= d /\ map_at T_variables rs g (State M n) p /\
    back = response_point (actual i) picks own out k K r 0 /\
    client_at i back (picks,ends k K (State M d) r) /\
    ((exists ix, ix <= List.length rs /\ r = Normal (RVal (VIter (stamped g p) ix))) \/
     exists e, NativeCxxLogic.only_allocation e /\ r = Thrown e).
Proof.
  intros * At Link Get Key Valid Found Text.
  destruct (variable_back_at i R tau own h K p b k M n w sign v rs s fs returned back At Link Get Key Valid Found Text)
    as (picks & out & d & r & g & Time & Map & Back & Seen & [(ix & Bound & Eq & _)|Raised]).
  - exists picks,out,d,r,g. do 4 (split;[assumption|]). left. now exists ix.
  - exists picks,out,d,r,g. do 4 (split;[assumption|]). now right.
Qed.

Lemma saved_terms : forall R p rows out,
  stored_terms R p rows -> memory (node_store out) = memory (space R) ->
  stored_terms (save R out) p rows.
Proof.
  intros * (q & tag & t & Address & Store & Rows) Same.
  exists q,tag,t. split;[exact Address|]. split;[|exact Rows].
  change (table_in (memory (node_store out)) q tag t). now rewrite Same.
Qed.


Definition current_terms open_case i init es z a M p rows pre R :=
  stored_terms R p rows /\ current_variables open_case i init es z a M pre.

Lemma current_saved : forall open_case i init es z a M p rows pre next R out,
  current_terms open_case i init es z a M p rows pre R -> only_reads i init pre next ->
  memory (node_store out) = memory (space R) ->
  current_terms open_case i init es z a M p rows next (save R out).
Proof.
  intros * [Terms Known] Flow Same.
  exact (conj (saved_terms _ _ _ _ Terms Same) (current_reads _ _ _ _ _ _ _ _ _ Known Flow)).
Qed.

Lemma variable_observed : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall s cmd rs g,
  declaration_path i init es z s a -> map_at T_variables rs g s (vars a) ->
  observed_receiver s cmd = Some (vars a) ->
  row_origin i init (List.length es) (fst (fst z)) cmd s \/
  (field_write i init (List.length es) z a F_variables_ /\
   (variables_recorded i init es z a (memory s) es ->
    row_origin i init (List.length es) (fst (fst z)) cmd s)).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Path Map Here.
  pose proof (map_fetch _ _ _ _ _ Map) as Vars. destruct Map as (val & Get & _).
  assert (Life : builder_lifetime i init es z s a).
  { apply (lifetime_at_call _ _ _ _ _ _ Ready Ow Fit Earlier). split;[exact Path|].
    exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Get)). }
  assert (Origin : (exists T rows, field_rows i init (List.length es) (fst (fst z)) s (vars a) T rows) ->
      row_origin i init (List.length es) (fst (fst z)) cmd s).
  { intros (T & rows & View). do 6 right. exists (vars a). split;[exact Here|].
  right. exists (vars a),T,rows. split;[apply NativeKernelCells.same_place_refl|].
  destruct View as [A|[_ B]];[now left|now right]. }
  destruct (proj1 (builder_rows NativeUnrTableCacheTag.launched_cache _ _ Ready Ow Fit _ _ _ _ F_variables_ Earlier Prior
    Life (or_intror (or_introl eq_refl)))) as [Known|Bad];[left;exact (Origin Known)|].
  right. split;[exact Bad|]. intro Seen. exact (Origin (variable_rows_at _ _ _ _ _ _ _ Life Vars Seen)).
Qed.

Lemma paired_terms : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall pre data site suffix tau own h cmd K M c op J N d dest a g rows,
  let start := at_host i tau own h cmd K in let y := (data,(A.outside false site start,0)) in
  es = pre ++ suffix -> runs (initial i init) pre y -> runs y suffix z ->
  calling (snd z) = Some dest -> client_at i start (tau,Running cmd K (State M c)) ->
  paired cmd K (State M c) op J (State N d) ->
  lookup a M = Some (Cell g (enc_expression rows 0)) ->
  lookup a N = Some (Cell g (enc_expression rows 0)) ->
  stored_terms (fst data) a rows ->
  exists before D post live,
    let target := at_host i tau own live op J in let x := (D,(A.outside false site target,0)) in
    only_reads i init pre before /\
    es = before ++ post /\ runs (initial i init) before x /\ runs x post z /\
    client_at i target (tau,Running op J (State N d)) /\ stored_terms (fst D) a rows.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End At Steps Old New Terms.
  destruct (Steps i tau own h At) as (gap & live & _ & Walk & Course & Seen).
  destruct (client_prefix _ _ _ Walk data site suffix z dest Tail End) as (R & after & Split & Go & Rest).
  exists (pre ++ gap),R,after,live.
  split;[exact (through_client _ _ _ _ _ _ _ _ Beg (ex_intro _ site eq_refl) Walk)|].
  split;[now rewrite Cut,Split,app_assoc|]. split;[exact (routed_join _ _ _ _ _ Beg Go)|].
  split;[exact Rest|]. split;[exact Seen|].
  exact (carried_terms _ _ _ Ready Ow Fit Earlier Prior pre data site gap _ tau own h cmd K M c
    tau live op J N d Beg Go ltac:(rewrite Cut,Split,!length_app;lia) eq_refl At Seen (Course _) Walk
    a g _ rows 0 Old New Terms).
Qed.

Definition read_at i init es z tau own cmd K M c (keep : list event -> NativeUnrTableStorage.heap -> Prop) :=
  exists prefix data post site h,
    let first := at_host i tau own h cmd K in let y := (data,(A.outside false site first,0)) in
    es = prefix ++ post /\ runs (initial i init) prefix y /\ runs y post z /\
    client_at i first (tau,Running cmd K (State M c)) /\ keep prefix (fst data).

Definition routed_term i init es z tau own cmd K M c a rows :=
  read_at i init es z tau own cmd K M c (fun _ R => stored_terms R a rows).

Definition tracked_term open_case i init es z a M tau own cmd K N c p rows :=
  read_at i init es z tau own cmd K N c (current_terms open_case i init es z a M p rows).

Lemma end_before_client : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall dest, at_client z dest ->
  forall (keep : list event -> NativeUnrTableStorage.heap -> Prop),
  (forall pre next R out, keep pre R -> only_reads i init pre next ->
    memory (node_store out) = memory (space R) -> keep next (save R out)) ->
  forall tau own M c K spec p rs gen resume,
  map_at spec rs gen (State M c) p ->
  read_at i init es z tau own (Invoke 134 [RLoc p] resume) K M c keep ->
  (exists data site h, let start := at_host i tau own h (Invoke 134 [RLoc p] resume) K in
     z = (data,(A.outside false site start,0)) /\ src own h = State M c /\ keep es (fst data)) \/
  read_at i init es z tau own
    (resume (RVal (VIter (stamped gen p) (List.length rs)))) K M c keep.
Proof.
  intros * Ready Ow Fit Earlier Prior dest End keep Save. intros * Map
    (pre & data & suffix & site & h & Cut & Beg & Rem & At & Terms).
  set (cmd := Invoke 134 [RLoc p] resume) in *.
  set (start := at_host i tau own h cmd K) in *.
  pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At) as Mem.
  destruct suffix as [|e events].
  { assert (Eq : (data,(A.outside false site start,0)) = z) by now inversion Rem.
    left. exists data,site,h. split;[exact (eq_sym Eq)|]. split;[exact Mem|].
    rewrite app_nil_r in Cut. now subst pre. }
  right.
  destruct (read_rows_at _ _ _ Ready Ow Fit Earlier Prior pre data (A.outside false site start,0)
    e events z dest tau own h K 134 [RLoc p] resume M c p spec rs
    ltac:(rewrite Cut,length_app;cbn [List.length];lia) Beg eq_refl Rem End Mem eq_refl eq_refl
    (map_fetch _ _ _ _ _ Map))
    as (_ & atSite & slot & tag & trace & x & post & out & back & tree &
        Split & Head & Tail & Found & Text & Back & Saved & Done & Addr & Stored & Count & _ & Unchanged).
  assert (Flow : only_reads i init pre (pre ++ trace)).
  { exact (through_member i init pre (data,(A.outside false site start,0)) start atSite trace out back
      tau own h K 134 [RLoc p] resume _ Beg eq_refl eq_refl (or_introl eq_refl) Found Text). }
  destruct (NativeUnrTableCacheMiss.query_back i (fst data) tau own h K p spec 134 resume M c gen
    slot tag atSite trace out back rs tree (or_intror (or_intror eq_refl))
    At Addr Stored Found Text Count Map) as (live & Eq & Seen).
  change (query_result 134 tree gen p) with
    (RVal (VIter (stamped gen p) (List.length (cells tree)))) in Eq,Seen.
  rewrite <- Count in Eq,Seen. subst back.
  destruct x as [D X]. cbn [snd] in Back. subst X.
  exists (pre ++ trace),D,post,out,live.
  split;[now rewrite Cut,Split,app_assoc|]. split;[exact (routed_join _ _ _ _ _ Beg Head)|].
  split;[exact Tail|]. split;[exact Seen|].
  cbn [fst] in Saved. rewrite Saved. exact (Save _ _ _ _ Terms Flow Unchanged).
Qed.

Lemma end_with : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall dest, calling (snd z) = Some dest ->
  forall (keep : list event -> NativeUnrTableStorage.heap -> Prop),
  (forall pre next R out, keep pre R -> only_reads i init pre next ->
    memory (node_store out) = memory (space R) -> keep next (save R out)) ->
  forall tau own M c K spec p rs gen resume,
  map_at spec rs gen (State M c) p ->
  read_at i init es z tau own (Invoke 134 [RLoc p] resume) K M c keep ->
  (exists data site h, let start := at_host i tau own h (Invoke 134 [RLoc p] resume) K in
     z = (data,(A.outside false site start,0)) /\ src own h = State M c /\ keep es (fst data)) \/
  read_at i init es z tau own
    (resume (RVal (VIter (stamped gen p) (List.length rs)))) K M c keep.
Proof.
  intros * Ready Ow Fit Earlier Prior dest End.
  exact (end_before_client _ _ _ _ Ready Ow Fit Earlier Prior dest (calling_client _ _ End)).
Qed.

Lemma query_with : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall (keep : list event -> NativeUnrTableStorage.heap -> Prop),
  (forall pre next R out, keep pre R -> only_reads i init pre next ->
    memory (node_store out) = memory (space R) -> keep next (save R out)) ->
  forall tau own M c K rs gen resume,
  map_at T_variables rs gen (State M c) (vars a) ->
  read_at i init es z tau own (end_call a resume) K M c keep ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  (field_write i init (List.length es) z a F_variables_ /\ keep es (fst (fst z)) /\
   (variables_recorded i init es z a M es ->
    row_origin i init (List.length es) (fst (fst z)) op (src held mem))) \/
  read_at i init es z tau own
    (resume (RVal (VIter (stamped gen (vars a)) (List.length rs)))) K M c keep.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path keep Save. intros * Map Call.
  destruct (end_with i init es z Ready Ow Fit Earlier Prior _ End keep Save tau own M c K T_variables
    (vars a) rs gen resume Map Call) as [(data & site & h & Eq & Mem & Terms)|Done];[|right;now right].
  rewrite Eq in End. change (Some (at_host i tau own h (end_call a resume) K) =
    Some (at_host i rho held mem op J)) in End.
  injection End as E1 E2 E3 E4 E5. subst rho op J held mem.
  destruct (variable_observed _ _ _ _ _ Ready Ow Fit Earlier Prior (src own h) (end_call a resume)
    rs gen Path ltac:(rewrite Mem;exact Map) eq_refl) as [Done|[Write Recover]];[now left|right;left].
  split;[exact Write|]. split;[now rewrite Eq|]. intros Known. apply Recover. now rewrite Mem.
Qed.

Lemma query_in_run : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall tau own M c K rs gen p rows resume,
  map_at T_variables rs gen (State M c) (vars a) ->
  routed_term i init es z tau own (end_call a resume) K M c p rows ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  field_write i init (List.length es) z a F_variables_ \/
  routed_term i init es z tau own
    (resume (RVal (VIter (stamped gen (vars a)) (List.length rs)))) K M c p rows.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Map Read.
  destruct (query_with _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End Path
    (fun _ R => stored_terms R p rows) (fun _ _ R out Old _ => saved_terms R p rows out Old)
    tau own M c K rs gen resume Map Read) as [Done|[[Bad _]|Later]];[now left|right;now left|right;now right].
Qed.

Definition searched_term open_case i init es z tau own a arg c rest b M clock frames gen (rs : list (value * value)) ix p rows :=
  let U := holding M clock ix gen a in let top := Automatic clock :: frames in let tick := S (S clock) in
  if Nat.eqb ix (List.length rs)
  then tracked_term open_case i init es z a M tau own (on_miss a arg c b rest) frames M tick p rows
  else exists next, hit_index Return c next /\
    tracked_term open_case i init es z a M tau own (NativeUnrTablePathFind.found_key clock next) top U tick p rows.

Lemma through_end : forall (open_case : Prop) i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall tau own ty q c rest b M clock frames gen rs ix p g rows w sign u,
  let arg := borrowed ty q in let it := stamped gen (vars a) in
  let cmd := found_after a arg c rest w sign u b (RVal (VIter it ix)) in
  a < clock -> p < clock -> map_at T_variables rs gen (State M clock) (vars a) ->
  lookup p M = Some (Cell g (enc_expression rows 0)) ->
  tracked_term open_case i init es z a M tau own cmd frames M clock p rows ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  (field_write i init (List.length es) z a F_variables_ /\ open_case) \/
  searched_term open_case i init es z tau own a arg c rest b M clock frames gen rs ix p rows.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Low Away Map Get
    (pre & data & suffix & site & h & Cut & Beg & Rem & At & [Terms Known]).
  destruct (branch_at a arg c rest w sign u b ix gen M clock frames rs Map Low)
    as (resume & Into & Back).
  set (U := holding M clock ix gen a).
  set (top := Automatic clock :: frames).
  set (target := end_call a resume).
  set (d := S (S clock)).
  assert (Kept : lookup p U = Some (Cell g (enc_expression rows 0))).
  { unfold U,holding. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact Get. }
  destruct (paired_terms i init es z Ready Ow Fit Earlier Prior pre data site suffix tau own h cmd frames
    M clock target top U d _ p g rows Cut Beg Rem End At Into Get Kept Terms)
    as (before & D & post & live & Flow & Split & Start & Tail & Seen & Stored).
  pose proof (fresh_map _ _ _ _ _ (vars a) clock (Cell 0 (VIter it ix)) d
    (Nat.lt_neq _ _ Low) Map) as Fresh.
  destruct (query_with i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path
    (current_terms open_case i init es z a M p rows) (current_saved _ _ _ _ _ _ _ _ _)
    tau own U d top rs gen resume Fresh
    (ex_intro _ before (ex_intro _ D (ex_intro _ post (ex_intro _ site (ex_intro _ live
      (conj Split (conj Start (conj Tail (conj Seen (conj Stored (current_reads _ _ _ _ _ _ _ _ _ Known Flow))))))))))))
    as [Done|[(Bad & [_ Lost] & Recover)|(prefix & R & later & out & saved & Size & Begin & Rest & Here & [Saved Now])]];
    [now left| |right;right].
  { destruct Lost as [Gone|[Active _]];[right;left;now split|left].
    apply Recover. exact (held_variables _ _ _ _ _ _ _ _ _ _ Low Active). }
  set (next := resume (RVal (VIter it (List.length rs)))) in *.
  unfold searched_term. destruct (Nat.eqb ix (List.length rs)).
  - destruct (paired_terms i init es z Ready Ow Fit Earlier Prior prefix R out later tau own saved next top
      U d (on_miss a arg c b rest) frames M d _ p g rows Size Begin Rest End Here Back Kept Get Saved)
      as (first & L & remain & last & Flow2 & Cut2 & Beg2 & Rem2 & At2 & Held2).
    exists first,L,remain,out,last.
    exact (conj Cut2 (conj Beg2 (conj Rem2 (conj At2 (conj Held2
      (current_reads _ _ _ _ _ _ _ _ _ Now Flow2)))))).
  - destruct Back as (read & IntoHit & Hit).
    destruct (paired_terms i init es z Ready Ow Fit Earlier Prior prefix R out later tau own saved next top
      U d (NativeUnrTablePathFind.found_key clock read) top U d _ p g rows Size Begin Rest End Here IntoHit Kept Kept Saved)
      as (first & L & remain & last & Flow2 & Cut2 & Beg2 & Rem2 & At2 & Held2).
    exists read. split;[exact Hit|]. exists first,L,remain,out,last.
    exact (conj Cut2 (conj Beg2 (conj Rem2 (conj At2 (conj Held2
      (current_reads _ _ _ _ _ _ _ _ _ Now Flow2)))))).
Qed.

From CppL Require NativeUnrTableAllocation NativeUnrTableRangeSteps NativeKernelObjectMatch.

Lemma follow_before_client : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, at_client z (at_host i rho held mem op J) ->
  forall (keep : list event -> NativeUnrTableStorage.heap -> Prop),
  (forall pre next R out, keep pre R -> only_reads i init pre next ->
    memory (node_store out) = memory (space R) -> keep next (save R out)) ->
  forall tau own M clock frames gen rs ix field spec k,
  let p := NativeCxxValue.member (at_cell a) field in
  let U := (clock,Cell 0 (VIter (stamped gen p) ix)) :: M in
  let top := Automatic clock :: frames in let d := S (S clock) in
  let selected := NativeUnrSource.row_at (stamped gen p) ix in
  a < clock -> map_at spec rs gen (State M clock) p -> ix < List.length rs ->
  (forall l, exists load, k (RLoc l) = Load (NativeCxxValue.member l F_second) load) ->
  read_at i init es z tau own (NativeUnrTablePathFind.found_key clock k) top U d keep ->
  (src held mem = State U d /\ observed_receiver (src held mem) op = Some p /\ keep es (fst (fst z))) \/
  read_at i init es z tau own (k (RLoc selected)) top U d keep.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End keep Save. intros * Low Map Bound Hit
    (pre & data & suffix & site & h & Cut & Beg & Rem & At & Terms).
  set (cmd := NativeUnrTablePathFind.found_key clock k) in *.
  set (start := at_host i tau own h cmd top) in *.
  set (dest := at_host i rho held mem op J) in *.
  pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At) as Mem.
  assert (Get : fetch U (at_cell clock) = Some (VIter (stamped gen p) ix))
    by exact (NativeCxxLogic.fetch_here _ _ _ [] _).
  assert (Fresh : map_at spec rs gen (State U d) p).
  { unfold U. eapply fresh_map;[exact (Nat.lt_neq _ _ Low)|exact Map]. }
  destruct suffix as [|e events].
  { assert (Eq : (data,(A.outside false site start,0)) = z) by now inversion Rem.
    destruct End as [label End]. rewrite <- Eq in End.
    change (AtClient site start = AtClient label dest) in End. unfold start,dest in End.
    injection End as _ E1 E2 E3 E4 E5. subst rho op J held mem.
    assert (Read : observed_receiver (src own h) cmd = Some p).
    { destruct (Hit selected) as (load & Select).
      rewrite Mem. change (arrow_receiver (State U d) (at_cell clock) k = Some p).
      unfold arrow_receiver. cbn [memory]. rewrite Get.
      change (match k (RLoc selected) with
        | Load l _ => if NativeKernelObjectMatch.place_dec l (NativeCxxValue.member selected F_second)
                      then Some p else None
        | _ => None end = Some p).
      rewrite Select. destruct NativeKernelObjectMatch.place_dec;[reflexivity|contradiction]. }
    left. split;[exact Mem|]. split;[exact Read|]. rewrite <- Eq. rewrite app_nil_r in Cut. now subst pre. }
  right.
  assert (Target : target U 124 [RLoc (at_cell clock)] = Some p).
  { change (owner_at (fetch U (at_cell clock)) = Some p). now rewrite Get. }
  destruct (read_rows_at _ _ _ Ready Ow Fit Earlier Prior pre data (A.outside false site start,0)
    e events z dest tau own h top 124 [RLoc (at_cell clock)] k U d p spec rs
    ltac:(rewrite Cut,length_app;cbn [List.length];lia) Beg eq_refl Rem End Mem eq_refl Target
    (map_fetch _ _ _ _ _ Fresh))
    as (_ & atSite & slot & tag & trace & x & post & out & back & tree &
        Split & Head & Tail & Found & Text & Back & Saved & Done & Addr & Stored & Count & _ & Unchanged).
  assert (Flow : only_reads i init pre (pre ++ trace)).
  { exact (through_member i init pre (data,(A.outside false site start,0)) start atSite trace out back
      tau own h top 124 [RLoc (at_cell clock)] k _ Beg eq_refl eq_refl (or_introl eq_refl) Found Text). }
  pose proof (located_at (fst data) (actual i) tau own h 124 [RLoc (at_cell clock)] k top
    p slot atSite ltac:(rewrite Mem;exact Target) Addr Found) as Located.
  pose proof (proj2 (NativeUnrTableAllocation.numbered_run _ _ _ _ _ Beg)) as Below.
  rewrite Located in Text. destruct (space (fst data)) as [D m] eqn:Heap.
  destruct (nth_error (cells tree) ix) as [node|] eqn:Here.
  2: { apply nth_error_None in Here. lia. }
  destruct (iterator_segment i (turn (actual i)) tau spec rs gen p U d 124 tree slot tag
    (local_store atSite) D m (calls (fst data)) (claims (fst data)) k top own h (at_cell clock) ix node
    (or_intror (or_introl eq_refl)) Count Fresh Below Stored Here (fun _ => Get) At)
    as (events0 & ns & Receipt & _ & _ & _ & _ & Seen).
  rewrite (NativeUnrTableRangeSteps.caller_clock _ _ _ _ _ _ _ _ At) in Receipt,Seen.
  destruct (one_receipt _ _ _ Text eq_refl _ _ Receipt eq_refl) as [_ Eq].
  injection Eq as Site Result. subst back.
  destruct x as [R X]. cbn [snd] in Back. subst X.
  exists (pre ++ trace),R,post,out,h.
  split;[now rewrite Cut,Split,app_assoc|]. split;[exact (routed_join _ _ _ _ _ Beg Head)|].
  split;[exact Tail|]. split;[exact Seen|].
  cbn [fst] in Saved. rewrite Saved. refine (Save _ _ _ _ Terms Flow _). now rewrite Heap.
Qed.

Lemma follow_with : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall (keep : list event -> NativeUnrTableStorage.heap -> Prop),
  (forall pre next R out, keep pre R -> only_reads i init pre next ->
    memory (node_store out) = memory (space R) -> keep next (save R out)) ->
  forall tau own M clock frames gen rs ix field spec k,
  let p := NativeCxxValue.member (at_cell a) field in
  let U := (clock,Cell 0 (VIter (stamped gen p) ix)) :: M in
  let top := Automatic clock :: frames in let d := S (S clock) in
  let selected := NativeUnrSource.row_at (stamped gen p) ix in
  a < clock -> map_at spec rs gen (State M clock) p -> ix < List.length rs ->
  (forall l, exists load, k (RLoc l) = Load (NativeCxxValue.member l F_second) load) ->
  read_at i init es z tau own (NativeUnrTablePathFind.found_key clock k) top U d keep ->
  (src held mem = State U d /\ observed_receiver (src held mem) op = Some p /\ keep es (fst (fst z))) \/
  read_at i init es z tau own (k (RLoc selected)) top U d keep.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End.
  exact (follow_before_client _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J (calling_client _ _ End)).
Qed.

Lemma arrow_with : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall (keep : list event -> NativeUnrTableStorage.heap -> Prop),
  (forall pre next R out, keep pre R -> only_reads i init pre next ->
    memory (node_store out) = memory (space R) -> keep next (save R out)) ->
  forall tau own M clock frames gen rs ix finish k c,
  let U := holding M clock ix gen a in let top := Automatic clock :: frames in let d := S (S clock) in
  let selected := NativeUnrSource.row_at (stamped gen (vars a)) ix in
  a < clock -> map_at T_variables rs gen (State M clock) (vars a) -> ix < List.length rs ->
  hit_index finish c k ->
  read_at i init es z tau own (NativeUnrTablePathFind.found_key clock k) top U d keep ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  (field_write i init (List.length es) z a F_variables_ /\ keep es (fst (fst z)) /\
   (variables_recorded i init es z a U es ->
    row_origin i init (List.length es) (fst (fst z)) op (src held mem))) \/
  read_at i init es z tau own (k (RLoc selected)) top U d keep.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path keep Save. intros * Low Map Bound Hit Current.
  assert (Member : forall l, exists load, k (RLoc l) = Load (NativeCxxValue.member l F_second) load).
  { intros l. destruct (Hit l) as (load & Select & _). now exists load. }
  destruct (follow_with i init es z a Ready Ow Fit Earlier Prior rho held mem op J End
    keep Save tau own M clock frames gen rs ix F_variables_ T_variables k Low Map Bound Member Current)
    as [(Mem & Read & Terms)|Done];[|right;now right].
  assert (Fresh : map_at T_variables rs gen (State U d) (vars a)).
  { unfold U,holding. eapply fresh_map;[exact (Nat.lt_neq _ _ Low)|exact Map]. }
  destruct (variable_observed _ _ _ _ _ Ready Ow Fit Earlier Prior (src held mem) op
    rs gen Path ltac:(rewrite Mem;exact Fresh) Read) as [Done|[Write Recover]];[now left|right;left].
  split;[exact Write|]. split;[exact Terms|]. intros Known. apply Recover. now rewrite Mem.
Qed.

Lemma arrow_in_run : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall tau own M clock frames gen rs ix p rows k c,
  let U := holding M clock ix gen a in let top := Automatic clock :: frames in let d := S (S clock) in
  let selected := NativeUnrSource.row_at (stamped gen (vars a)) ix in
  a < clock -> map_at T_variables rs gen (State M clock) (vars a) -> ix < List.length rs ->
  hit_index Return c k ->
  routed_term i init es z tau own (NativeUnrTablePathFind.found_key clock k) top U d p rows ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  field_write i init (List.length es) z a F_variables_ \/
  routed_term i init es z tau own (k (RLoc selected)) top U d p rows.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Low Map Bound Hit Read.
  destruct (arrow_with _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End Path
    (fun _ R => stored_terms R p rows) (fun _ _ R out Old _ => saved_terms R p rows out Old)
    tau own M clock frames gen rs ix Return k c Low Map Bound Hit Read) as [Done|[[Bad _]|Later]];
    [now left|right;now left|right;now right].
Qed.

Lemma reference_in_run : forall (open_case : Prop) i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall tau own L c P b clock k K key rs gen ix resume p g rows idx ds limits G r St,
  let N := (b,Cell 0 key) :: memory (frame_at a P c true) in
  let frames := Automatic b :: division_stack c k K in
  let top := Automatic clock :: frames in let U := holding N clock ix gen a in
  let d := S (S clock) in
  a < c -> a < clock -> p < clock ->
  NativeKernelLinear.builder_at L a ds limits G (S r) St ->
  took_level a L (S r) P ->
  map_at T_variables rs gen (State N clock) (vars a) ->
  nth_error rs ix = Some (key,V_index idx) ->
  lookup p N = Some (Cell g (enc_expression rows 0)) ->
  lookup p L = Some (Cell g (enc_expression rows 0)) ->
  hit_index Return c resume ->
  tracked_term open_case i init es z a N tau own (NativeUnrTablePathFind.found_key clock resume) top U d p rows ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  (field_write i init (List.length es) z a F_variables_ /\ open_case) \/
  tracked_term open_case i init es z a N tau own (k (as_index idx)) K L d p rows.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Low Fresh Away Builder Debit Map
    Row Kept Orig Hit Next.
  assert (Bound : ix < List.length rs).
  { apply nth_error_Some. rewrite Row. discriminate. }
  destruct (arrow_with i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path
    (current_terms open_case i init es z a N p rows) (current_saved _ _ _ _ _ _ _ _ _)
    tau own N clock frames gen rs ix Return resume c Fresh Map Bound Hit Next)
    as [Done|[(Bad & [_ Lost] & Recover)|(prefix & R & suffix & site & h & Cut & Beg & Rem & At & [Terms Known])]];
    [now left| |right;right].
  { destruct Lost as [Gone|[Active _]];[right;left;now split|left].
    apply Recover. exact (held_variables _ _ _ _ _ _ _ _ _ _ Fresh Active). }
  set (selected := NativeUnrSource.row_at (stamped gen (vars a)) ix) in *.
  assert (Source : fetch U (NativeCxxValue.member selected F_second) = Some (V_index idx)).
  { unfold U,holding,selected. rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Fresh).
    exact (NativeCxxLogic.fetch_member _ _ F_second _ (V_index idx) (map_row _ _ _ _ _ _ _ _ Map Row) eq_refl). }
  pose proof (return_reference (actual i) a c P r L b key clock ix gen k K resume selected idx
    Low (proj2 (NativeKernelLinearMembers.level_assigned _ _ r _ Debit))
    (undo_level _ _ _ _ _ _ r _ Builder Debit) Hit Source ltac:(discriminate)) as Leave.
  assert (Old : lookup p U = Some (Cell g (enc_expression rows 0))).
  { unfold U,holding. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact Kept. }
  destruct (follow_terms_from i init es z Ready Ow Fit Earlier Prior prefix R site suffix tau own h
    top U d p g _ rows 0 (resume (RLoc selected)) (k (as_index idx)) K L d [] _
    Cut Beg Rem End At Old Orig Terms Leave) as (pre & data & post & live & Flow & Split & Start & Tail & Seen & Stored).
  exists pre,data,post,site,live. exact (conj Split (conj Start (conj Tail (conj Seen
    (conj Stored (current_reads _ _ _ _ _ _ _ _ _ Known Flow)))))).
Qed.

Definition factor_index open_case prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c :=
  let env := prepared_env a term ty n f key in let K := expression_stack d F in
  let k := factor_callback env (prepared_exit n) d w j (Some tail) in
  let L := expression_cells M d w s poly g rows 0 in
  exists tau clock idx fs cf,
    let amount := Linear.centered w cf in
    nth_error (fst poly) j = Some (fs,cf) /\ S (S c) <= clock /\
    fits_index idx /\ NativeKernelLinear.has_key idx rows = false /\
    gathered_at prefix_rows a L w s poly (S j)
      (insert_at (NativeKernelLinear.below_count idx rows) (idx,amount) rows) /\
    tracked_term open_case i init es z a M tau own (k (as_index idx)) K L clock (S d) rows.

Definition missing_variable open_case prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c :=
  let env := prepared_env a term ty n f key in let K := expression_stack d F in
  let k := factor_callback env (prepared_exit n) d w j (Some tail) in
  let p := NativeUnrTablePathValue.item_at d 0 j in let arg := borrowed ty (NativeUnrTablePathState.factor_slot p) in
  let L := expression_cells M d w s poly g rows 0 in
  exists tau fs cf P b rest ds limits G St ts clock,
    let u := Normalize.rfactors w s fs in
    let frames := Automatic b :: division_stack c k K in
    let N := (b,Cell 0 (enc_typed w s u)) :: memory (frame_at a P c true) in
    nth_error (fst poly) j = Some (fs,cf) /\ fs <> [] /\
    kernel_function 443 = Some (variable_method (SSeq find_stmt rest)) /\
    a < c /\ S (S c) <= b /\ took_level a L (Nat.pred fuel_bound) P /\
    NativeKernelLinearValues.key_fits (w,s,u) /\
    NativeKernelLinear.builder_at N a ds limits G (Nat.pred (Nat.pred fuel_bound)) St /\
    NativeKernelLinear.builder_at L a ds limits G (Nat.pred fuel_bound) St /\
    NativeUnrTablePathCoverage.accounted St /\ NativeUnrTablePathCoverage.cache_room 0 St /\
    NativeKernelLinearValueModel.gathered (NativeKernelInterface.signature_of ds)
      (NativeKernelInterface.body_of ds) G (S (max_term_depth limits)) (NativeUnrTableFreshTerms.constraints_only prefix_rows) w s (fst poly)
      j St ts rows /\
    S b <= clock /\ Linear.find_var (Linear.svarmap St) w s u = None /\
    tracked_term open_case i init es z a N tau own (on_miss a arg c b rest) frames N (S (S clock)) (S d) rows.

Definition found_variable open_case prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c :=
  factor_index open_case prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c \/
  missing_variable open_case prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c.

Lemma find_with : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall (keep : list event -> NativeUnrTableStorage.heap -> Prop),
  (forall pre next R out, keep pre R -> only_reads i init pre next ->
    memory (node_store out) = memory (space R) -> keep next (save R out)) ->
  forall tau own N c frames b after ds limits G r St w s u,
  NativeKernelLinear.builder_at N a ds limits G r St ->
  fetch N (at_cell b) = Some (enc_typed w s u) ->
  NativeKernelLinearValues.key_fits (w,s,u) ->
  read_at i init es z tau own (find_call a b after) frames N c keep ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  (field_write i init (List.length es) z a F_variables_ /\ keep es (fst (fst z)) /\
   (variables_recorded i init es z a N es ->
    row_origin i init (List.length es) (fst (fst z)) op (src held mem))) \/
  exists picks clock, c <= clock /\
    ((exists rs gen ix,
      map_at T_variables rs gen (State N clock) (vars a) /\ ix <= List.length rs /\
      (if Nat.eqb ix (List.length rs)
       then Linear.find_var (Linear.svarmap St) w s u = None
       else exists j, Linear.find_var (Linear.svarmap St) w s u = Some j /\
         nth_error rs ix = Some (enc_typed w s u,V_index j)) /\
      read_at i init es z picks own (after (RVal (VIter (stamped gen (vars a)) ix))) frames N clock keep) \/
     exists err, NativeCxxLogic.only_allocation err /\
       past_result i init es z picks own after frames (State N clock) (Thrown err)).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path keep Save. intros * Model Get Key
    (pre & data & suffix & site & h & Cut & Beg & Rem & At & Terms).
  set (cmd := find_call a b after) in *.
  set (start := at_host i tau own h cmd frames) in *.
  set (dest := at_host i rho held mem op J) in *.
  pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At) as Mem.
  destruct suffix as [|e events].
  { assert (Eq : (data,(A.outside false site start,0)) = z) by now inversion Rem.
    rewrite <- Eq in End. change (Some start = Some dest) in End. unfold start,dest in End.
    injection End as E1 E2 E3 E4 E5. subst rho op J held mem.
    destruct (variable_at_request _ _ _ _ _ Ready Ow Fit Earlier Prior (src own h) cmd
      b after w s u ds limits G r St Path ltac:(rewrite Mem;exact Model) eq_refl
      ltac:(rewrite Mem;exact Get) Key) as [Done|[Write Recover]];[now left|right;left].
    split;[exact Write|]. split.
    - rewrite <- Eq. rewrite app_nil_r in Cut. now subst pre.
    - intros Known. apply Recover. now rewrite Mem. }
  destruct (variable_contents _ _ _ _ _ _ _ Model) as (vt & Vars & Keys).
  assert (Lt : List.length pre < List.length es) by (rewrite Cut,length_app;cbn [List.length];lia).
  destruct (read_rows _ _ _ Ready Ow Fit Earlier Prior pre data (A.outside false site start,0)
    e events z dest tau own h frames 135 [RLoc (vars a);RLoc (at_cell b)] after N c
    (vars a) T_variables (map var_row vt) Lt Beg eq_refl Rem End Mem eq_refl eq_refl Vars)
    as (_ & atSite & slot & tag & trace & x & post & out & back & tree &
        Split & Head & Tail & Found & Text & Back & Saved & Done & Addr & Stored & Count & _ & Unchanged).
  assert (Flow : only_reads i init pre (pre ++ trace)).
  { exact (through_member i init pre (data,(A.outside false site start,0)) start atSite trace out back
      tau own h frames 135 [RLoc (vars a);RLoc (at_cell b)] after _ Beg eq_refl eq_refl (or_introl eq_refl) Found Text). }
  destruct (prior_link (storage_at_launch NativeUnrTableCacheTag.launched_cache)
    _ _ _ Ready Ow Fit Earlier Prior pre data (A.outside false site start,0)
    tau own h frames 135 [RLoc (vars a);RLoc (at_cell b)] after Lt Beg eq_refl)
    as (_ & _ & _ & _ & Link).
  rewrite Mem in Link.
  destruct (variable_back_at i (fst data) tau own h frames (vars a) b after N c w s u
    (map var_row vt) atSite trace out back At Link Vars Get Key Found Text)
    as (picks & live & clock & answer & gen & Time & Map & -> & Seen & [(ix & Bound & -> & Correct)|(err & Kind & ->)]).
  - destruct x as [D X]. cbn [snd] in Back. subst X.
    right. right. exists picks,clock. split;[exact Time|].
    left. exists (map var_row vt),gen,ix.
    split;[exact (map_clock _ _ _ _ _ clock Map)|]. split;[exact Bound|].
    split;[exact (Correct _ _ _ _ _ _ eq_refl Model)|].
    exists (pre ++ trace),D,post,out,live.
    split;[now rewrite Cut,Split,app_assoc|]. split;[exact (routed_join _ _ _ _ _ Beg Head)|].
    split;[exact Tail|]. split;[exact Seen|].
    cbn [fst] in Saved. rewrite Saved. exact (Save _ _ _ _ Terms Flow Unchanged).
  - right. right. exists picks,clock. split;[exact Time|].
    right. exists err. split;[exact Kind|]. exists (pre ++ trace),x,post,out,live.
    split;[now rewrite Cut,Split,app_assoc|]. split;[exact (routed_join _ _ _ _ _ Beg Head)|].
    exact (conj Tail (conj Back Seen)).
Qed.

Lemma lookup_in_run : forall (open_case : Prop) prefix_rows i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall own M n F w s poly j g rows term ty f key d tail c,
  value_frame a n F M -> save_input a d key M w s -> a < d ->
  Syntax.int_ty_ok w s = true -> NativeKernelLinear.polynomial_fits w s poly ->
  next_factor prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c ->
  reached_key_by (current_variables open_case i init es z a M) prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  (field_write i init (List.length es) z a F_variables_ /\ open_case) \/
  raised_to_caller i init es z a own M n F \/
  found_variable open_case prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c.
Proof.
  intros open_case prefix_rows. intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Frame Input Low Valid Poly Next
    (pre & data & site & tau & h & suffix & fs & cf & P & b & rest & ds & limits & G & St & ts &
      Cut & Beg & Rem & At & [Terms Known0] & Pos & Nonempty & Site & Old & Later & Debit & Key & Model & Builder & Paid & Room & Gather).
  set (env := prepared_env a term ty n f key) in *.
  set (k := factor_callback env (prepared_exit n) d w j (Some tail)) in *.
  set (p := NativeUnrTablePathValue.item_at d 0 j) in *.
  set (arg := borrowed ty (NativeUnrTablePathState.factor_slot p)) in *.
  set (K := expression_stack d F) in *.
  set (L := expression_cells M d w s poly g rows 0) in *.
  set (r := Nat.pred (Nat.pred fuel_bound)) in *.
  set (u := Normalize.rfactors w s fs) in *.
  set (after := found_after a arg c rest w s u b) in *.
  set (frames := Automatic b :: division_stack c k K) in *.
  set (N := (b,Cell 0 (enc_typed w s u)) :: memory (frame_at a P c true)) in *.
  set (cmd := find_call a b after) in *.
  set (dest := at_host i rho held mem op J) in *.
  assert (Get : fetch N (at_cell b) = Some (enc_typed w s u)).
  { exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ (NativeCxxHeapLogic.lookup_cons_eq _ _ _)). }
  pose proof (NativeKernelLinearConstraints.builder_at_pop _ _ _ _ _ _ _ _ _
    (NativeKernelLinearConstraints.builder_at_pop _ _ _ _ _ _ _ _ _ Builder ltac:(lia)) Low) as Base.
  pose proof (current_move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Base Model eq_refl eq_refl eq_refl Known0) as Current.
  destruct (find_with _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End Path
    (current_terms open_case i init es z a N (S d) rows) (current_saved _ _ _ _ _ _ _ _ _)
    tau own N (S b) frames b after ds limits G r St w s u Model Get Key)
    as [Done|[(Bad & [_ Lost] & Recover)|(picks & clock & Time & [(rs & gen & ix & Updated & Bound & Correct & ReadAt)|(err & Kind & Failed)])]].
  { exists pre,data,suffix,site,h. exact (conj Cut (conj Beg (conj Rem (conj At (conj Terms Current))))). }
  { now left. }
  { destruct Lost as [Gone|[Active _]];[right;left;now split|left]. exact (Recover Active). }
  - assert (Size : S d < c).
    { destruct Next as (pre0 & data0 & site0 & tau0 & h0 & suffix0 & fs0 & cf0 & _ & _ & _ & Launch & _).
      exact (running_below _ _ _ _ _ _ _ _ Launch _ _ (NativeCxxHeapLogic.lookup_cons_eq _ _ _)). }
    assert (Kept : lookup (S d) N = Some (Cell g (enc_expression rows 0))).
    { unfold N,frame_at. cbn [born memory next].
      rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia.
      destruct (NativeKernelLinearMembers.level_assigned _ _ r _ Debit) as [[saved Put] _].
      rewrite Put,NativeCxxHeapLogic.lookup_update_other by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
    destruct (through_end open_case i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path
      picks own ty (NativeUnrTablePathState.factor_slot p) c rest b N clock frames gen rs
      ix (S d) g rows w s u ltac:(lia) ltac:(lia) Updated Kept ReadAt)
      as [DoneNow|[Bad|After]].
    { now left. }
    { right. now left. }
    unfold searched_term in After. destruct (Nat.eqb ix (List.length rs)).
    { right. right. right. right. exists picks,fs,cf,P,b,rest,ds,limits,G,St,ts,clock.
      split;[exact Pos|]. split;[exact Nonempty|]. split;[exact Site|]. split;[exact Old|].
      split;[exact Later|]. split;[exact Debit|]. split;[exact Key|]. split;[exact Model|].
      split;[exact Builder|]. split;[exact Paid|]. split;[exact Room|]. split;[exact Gather|].
      exact (conj Time (conj Correct After)). }
    destruct Correct as (idx & Known & Row).
    destruct After as (resume & Hit & Start).
    destruct (reference_in_run open_case i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path
      picks own L c P b clock k K (enc_typed w s u) rs gen ix resume (S d) g rows idx
      ds limits G r St Old ltac:(lia) ltac:(lia) Builder Debit Updated Row Kept
      (NativeCxxHeapLogic.lookup_cons_eq _ _ _) Hit Start)
      as [FoundNow|[Write|Returned]];[now left|right;now left|].
    destruct (NativeUnrTableVariableMonomial.variable_found i ds limits G (Nat.pred fuel_bound) St
      (NativeUnrTableFreshTerms.constraints_only prefix_rows) w s poly j fs cf ts rows a L c es (S (S clock)) idx
      Builder NativeUnrTablePathCoverage.accounted_empty Gather Poly Pos Valid ltac:(lia) Known)
      as (_ & _ & [(v & Result & Eq & Restored & Account & Growth & _ & Fits & _ & Fresh & Step)|
        (err & Eq & _)]);[|discriminate].
    right. right. right. left. exists picks,(S (S clock)),v,fs,cf.
    split;[exact Pos|]. split;[lia|]. split;[exact Fits|]. split;[exact Fresh|]. split.
    { exists ds,limits,G,Result,(ts ++ [(v,Linear.centered w cf)]).
      exact (conj Restored (conj Account (conj
        (NativeUnrTablePathCoverage.cache_after 0 0 _ _ Room Growth) Step))). }
    rewrite <- Eq. destruct Returned as (pre' & D & post & out & h' & Cut' & Beg' & Rem' & At' & [Saved Now]).
    exists pre',D,post,out,h'. exact (conj Cut' (conj Beg' (conj Rem' (conj At' (conj Saved
      (current_move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Model Base eq_refl eq_refl eq_refl Now)))))).
  - right. right. left. apply (release_scalar _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Frame Input).
    exists picks,clock,err. split;[exact Kind|].
    refine (advance_result i init es z picks own after frames N clock (Thrown err)
      (fun v => prepared_exit n (CReturn v)) F (State M clock) (Thrown err) [] dest End Failed _).
    apply pass_drop.
    refine (passage_join _ _ _ _ [] _
        (NativeUnrTablePathStep.release_raised _ _ _ _ _ _ _ _ _ _ Old
          (proj2 (NativeKernelLinearMembers.level_assigned _ _ r _ Debit))
          (undo_level _ _ _ _ _ _ r _ Builder Debit)) _).
    apply pass_drop. apply pass_drop. apply resting.
Qed.

Definition looked_up_progress prefix_rows i init es z state a own M n F w poly route c amount :=
  progress_with prefix_rows (fun term ty f key d s ps =>
    field_write i init (List.length es) z a F_variables_ \/
    raised_to_caller i init es z a own M n F \/
    found_variable True prefix_rows i init es z a own M n F w s poly 1 1 [(0,amount)] term ty f key d ps (S c))
    i init es z state a own M n F w poly route c amount.
