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
From CppL Require Import NativeUnrTableFactorLookup NativeUnrTableFactorLoop.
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
From CppL Require Import NativeUnrTableWrapRegistration.

Definition returned_product i init es z a M c f ty k J v ix w tau own x (nrow : nat) xs clock :=
  let n := S c in let F := negative_stack n a (at_cell f) ty k J in
  let ps := [(0,v);(ix,neg_mod w)] in
  let rs := xs ++ [(ix,(neg_mod w * -1)%Z)] in
  let d := S (product_clock clock) in
  let code := below_entry a (at_cell f) ty (successful rs (x * -1)) in
  let K := Caller k :: J in
  prior_tree i init es n \/
  match serve (actual i) (product_clock clock) 0 [Row (i_key T_terms) (i_value T_terms)] with
  | Some err => exists gen, past_result i init es z tau own (fun _ => Return (RVal VUnit)) F
      (State (working (S n) (factor_memory n (-1) M) gen xs 0) d) (Thrown err)
  | None =>
    exists pre y post site saved t,
      let start := at_host i tau own saved code K in
      es = pre ++ post /\ runs (initial i init) pre y /\ runs y post z /\
      snd y = (A.outside false site start,0) /\
      client_at i start (tau,Running code K (State M (S (S (S (S d)))))) /\
      stored_terms (fst (fst y)) f ps /\
      outgoing (fst (fst y)) = Some t /\ rows t = enc_terms rs
  end.

Lemma return_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall a M c f ty k J v ix w tau own g nrow xs clk x rho held mem cmd K,
  calling (snd z) = Some (at_host i rho held mem cmd K) ->
  f < c -> lookup f M = Some (Cell g (enc_expression [(0,v);(ix,neg_mod w)] x)) ->
  S (S c) < clk -> fits_wide x -> fits_wide (x * -1) ->
  last_product i init es z a M c f ty k J v ix w tau own g nrow xs clk ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  returned_product i init es z a M c f ty k J v ix w tau own x nrow xs clk.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Old Field Fresh Wide Neg
    [Lost|(_ & pre & [r node] & post & out & live & result & gen & _ & Split & Before & Keep & Back & At & Donor & Target & Served)].
  { right;now left. }
  cbn [snd] in Back. subst node.
  set (n := S c) in *. set (ps := [(0,v);(ix,neg_mod w)]) in *.
  set (y := (neg_mod w * -1)%Z) in *.
  set (F := negative_stack n a (at_cell f) ty k J) in *.
  set (code := scale_body (S n) n (at_cell f)).
  set (leave := scale_ret n (at_cell f)).
  set (cont := turn_cont (stamped g (terms f)) 1 2 0 code leave).
  set (d := S (product_clock clk)).
  set (dest := at_host i rho held mem cmd K) in *.
  destruct result as [answer|err].
  2:{ right;right. rewrite Served. exists gen.
      refine (advance_result i init es z tau own (drop_product cont) (Automatic clk::F)
        (product_memory (working (S n) (factor_memory n (-1) M) gen xs 0) clk y) d
        (Thrown err) _ _ _ _ [] dest End _ _).
      - exists pre,(r,(A.outside false out (response_point (actual i) tau own live (drop_product cont)
          (Automatic clk::F) (Thrown err) 0),0)),post,out,live.
        exact (conj Split (conj Before (conj Keep (conj eq_refl At)))).
      - apply pass_drop. apply resting. }
  set (rs := xs ++ [(ix,y)]).
  set (P := working (S n) (factor_memory n (-1) M) gen rs 0).
  set (U := product_memory P clk y).
  change (client_at i (at_host i tau own live (Leave (cont CNext)) (Automatic clk::F))
    (tau,Running (Leave (cont CNext)) (Automatic clk::F) (State U d))) in At.
  destruct (follow_expressions _ _ _ _ Ready Ow Fit Earlier Prior pre r out post tau own live (Automatic clk::F)
    U d (Leave (cont CNext)) (cont CNext) F P d [] dest Split Before Keep End At
    (pass_leave (actual i) clk (Cell 0 (V_wide y)) P d (cont CNext) F [] _ (resting _ _)))
    as (prefix & data & suffix & saved & Cut & Beg & Tail & Seen & Carry).
  assert (Read : lookup f P = Some (Cell g (enc_expression ps x))).
  { unfold P,working,factor_memory,n. now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. }
  assert (New : lookup (S n) P = Some (Cell gen (enc_expression rs 0))) by apply NativeCxxHeapLogic.lookup_cons_eq.
  assert (Lift : forall j, j < clk -> lookup j U = lookup j P).
  { intros j Low. unfold U,product_memory. now rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. }
  assert (Map : map_at T_terms (enc_terms ps) g (State P d) (terms f)).
  { exists (enc_expression ps x). split;[exact Read|split;[now left|reflexivity]]. }
  pose proof (Carry f g _ ps x (eq_trans (Lift f ltac:(unfold n in *;lia)) Read) Read Donor) as Stored.
  pose proof (Carry (S n) gen _ rs 0%Z (eq_trans (Lift (S n) Fresh) New) New Target) as Written.
  destruct (terms_cursor _ _ _ _ Ready Ow Fit Earlier Prior prefix data out suffix tau own saved F P d f g ps 1 125
    (fun it => NativeUnrSource.turns_over 123 125 0 it (RVal (VIter (stamped g (terms f)) 2)) code leave)
    rho held mem cmd K Cut Beg Tail End Seen Map Stored ltac:(cbn;lia) (or_intror eq_refl))
    as [Done|(before & rr & suffix0 & out0 & Split0 & Before0 & Keep0 & Seen0 & Saved)];[now left|].
  destruct (scale_given _ _ _ _ Ready Ow Fit Earlier Prior before rr out0 suffix0 tau own saved (Caller k::J)
    f n M (below_entry a (at_cell f) ty) dest g ps x gen rs d Split0 Before0 Keep0 End Seen0
    ltac:(unfold n;lia) Field Wide Neg)
    as (start & u & tail & final & _ & Cut1 & Beg1 & Tail1 & Back1 & At1 & Kept & Given).
  destruct (Saved _ _ Written) as (slot & tag & t & Found & Table & Rows).
  right;right. rewrite Served. exists start,u,tail,out0,final,t.
  split;[exact Cut1|]. split;[exact Beg1|]. split;[exact Tail1|].
  split;[exact Back1|]. split;[exact At1|].
  exact (conj (Kept (Saved _ _ Stored)) (conj (Given slot tag t Found Table) Rows)).
Qed.

Definition returned_in_range i init es z a M c f ty k J v ix w tau own g x :=
  after_first_with (returned_product i init es z a M c f ty k J v ix w tau own x)
    i init es z a M c f ty k J v ix (neg_mod w) [] tau own g.

From CppL Require Import NativeUnrTablePathStep NativeUnrTableBuildText.

Definition constrained_product i init es z a M c f ty k J v ix w s tau own x
    (nrow : nat) xs clock :=
  let n := S c in let d := S (S (S (S (S (product_clock clock))))) in
  let ps := [(0,v);(ix,neg_mod w)] in
  let rs := xs ++ [(ix,(neg_mod w * -1)%Z)] in
  let u := (x * -1)%Z in let b := S (S d) in
  prior_tree i init es n \/
  match serve (actual i) (product_clock clock) 0 [Row (i_key T_terms) (i_value T_terms)] with
  | Some err => exists gen, past_result i init es z tau own (fun _ => Return (RVal VUnit))
      (negative_stack n a (at_cell f) ty k J)
      (State (working (S n) (factor_memory n (-1) M) gen xs 0) (S (product_clock clock))) (Thrown err)
  | None =>
    exists R start, stored_terms R f ps /\
      constraint_response True start i init es z a b (held_sub d rs u M) rs (u + Semantics.min_int w s)
        tau own (lower_entry a (at_cell f) ty d) (result_stack d k J) M R
  end.

Lemma constrain_returned : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall a M c f ty k J v ix w s tau own x rho held mem cmd K,
  calling (snd z) = Some (at_host i rho held mem cmd K) ->
  arranged a M -> fetch M ty = Some (type_value w s) -> NativeKernelLinear.machine_width w ->
  fits_wide (x * -1) ->
  forall nrow xs clk, rows_fit (xs ++ [(ix,(neg_mod w * -1)%Z)]) ->
  returned_product i init es z a M c f ty k J v ix w tau own x nrow xs clk ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  constrained_product i init es z a M c f ty k J v ix w s tau own x nrow xs clk.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Layout Ty Width Safe. intros * Valid [Lost|Post].
  { right;now left. }
  destruct (serve (actual i) (product_clock clk) 0 [Row (i_key T_terms) (i_value T_terms)]) eqn:Decision.
  { right;right. now rewrite Decision. }
  destruct Post as (pre & [[R pending] state] & suffix & site & h & t & Cut & Beg & Tail & Back & At & Donor & Moved & Rows).
  cbn [snd] in Back. subst state.
  destruct Layout as (stamp & H & cs & Lookup).
  assert (Get : exists fields, fetch M (at_cell a) = Some (VObj C_Builder fields)).
  { unfold fetch. cbn [root at_cell]. rewrite Lookup. eexists. reflexivity. }
  set (d := S (S (S (S (S (product_clock clk)))))).
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  pose proof (Low _ _ Lookup) as Early.
  remember (xs ++ [(ix,(neg_mod w * -1)%Z)]) as rs eqn:Eq in *.
  destruct rs as [|[key val] more];[symmetry in Eq;apply app_eq_nil in Eq;destruct Eq as [_ Bad];discriminate|].
  destruct (lower_rows_in_run _ _ _ _ Ready Ow Fit Earlier Prior pre R pending site suffix tau own h
    M d a (at_cell f) ty w s key val more (x * -1)%Z k J t rho held mem cmd K Cut Beg Tail End At Moved Rows Get Ty Width)
    as [Done|Read];[now left|].
  destruct (lower_finish_rows _ _ _ _ Ready Ow Fit Earlier Prior pre M d tau own a (at_cell f) ty w s k J t R
    key val more (x * -1)%Z rho held mem cmd K End Low Width Rows Valid Safe Read) as [Done|Finish];[now left|].
  right;right. rewrite Decision,<- Eq. exists R,pre. split;[exact Donor|].
  refine (constraint_in_run True _ _ _ _ pre a _ _ _ _ _ _ tau own _ _ _ R _ Ready Ow Fit Earlier Prior End _ _ Finish).
  - fold d in Early. lia.
  - fold d in Early. apply arranged_fresh;[lia|]. exists stamp,H,cs. exact Lookup.
Qed.

From CppL Require Import NativeUnrTableBuildLimitRun.
From CppL Require LinearCanonical.

Lemma advance_range_prefix : forall i init es z a M c f ty k J v ix w tau own g (known : Prop)
    (from into : nat -> list (nat * Z) -> nat -> Prop),
  (forall nrow xs clk, S (S c) < clk -> rows_fit xs ->
       (xs = [] \/ xs = [(0,(v * -1)%Z)]) -> from nrow xs clk -> known \/ into nrow xs clk) ->
  after_first_with from i init es z a M c f ty k J v ix w [] tau own g ->
  known \/ after_first_with into i init es z a M c f ty k J v ix w [] tau own g.
Proof.
  intros * Step. unfold after_first_with.
  destruct (NativeCxxInteger.in_kind (KI 128) (v * -1)) eqn:Bound;[|intro;now right].
  destruct (Z.eqb (v * -1) 0).
  - exact (Step 0 [] (product_clock (S (S (S c)))) ltac:(unfold product_clock;lia) I (or_introl eq_refl)).
  - intros [Lost|Done];[right;now left|].
    match type of Done with context [match ?r with _ => _ end] => destruct r as [err|] end.
    + right;now right.
    + assert (Valid : rows_fit [(0,(v * -1)%Z)]).
      { split;[split;[unfold fits_index;cbn;lia|exact (proj1 (NativeKernelLinear.wide_in_kind _) Bound)]|exact I]. }
      destruct (Step 1 [(0,(v * -1)%Z)] (S (product_clock (S (S (S c)))))
        ltac:(unfold product_clock;lia) Valid (or_intror eq_refl) Done) as [Known|Post];[now left|right;now right].
Qed.

Lemma advance_range : forall i init es z a M c f ty k J v ix w tau own g (known : Prop)
    (from into : nat -> list (nat * Z) -> nat -> Prop),
  (forall nrow xs clk, S (S c) < clk -> rows_fit xs -> from nrow xs clk -> known \/ into nrow xs clk) ->
  after_first_with from i init es z a M c f ty k J v ix w [] tau own g ->
  known \/ after_first_with into i init es z a M c f ty k J v ix w [] tau own g.
Proof.
  intros * Step. apply advance_range_prefix. intros nrow xs clk Fresh Valid _.
  exact (Step nrow xs clk Fresh Valid).
Qed.

Lemma centered_bounds : forall w value, NativeKernelLinear.machine_width w ->
  let x := Linear.centered w value in fits_wide x /\ fits_wide (x * -1).
Proof.
  intros w value Width x. unfold x. rewrite NativeKernelLinear.centered_machine by exact Width.
  pose proof (NativeKernelLinear.machine_powers _ Width) as (P1 & P2).
  pose proof (Z.mod_pos_bound value (2 ^ Z.of_nat w) ltac:(lia)).
  destruct (2 ^ (Z.of_nat w - 1) <? value mod 2 ^ Z.of_nat w)%Z; unfold fits_wide; lia.
Qed.

Lemma range_return : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall a M c f ty k J v ix w tau own g value rho held mem cmd K,
  let x := Linear.centered w value in
  calling (snd z) = Some (at_host i rho held mem cmd K) ->
  f < c -> lookup f M = Some (Cell g (enc_expression [(0,v);(ix,neg_mod w)] x)) ->
  NativeKernelLinear.machine_width w ->
  last_in_range i init es z a M c f ty k J v ix w tau own g ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  returned_in_range i init es z a M c f ty k J v ix w tau own g x.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Old Field Width.
  destruct (centered_bounds w value Width) as [Wide Neg].
  unfold last_in_range,returned_in_range. apply advance_range. intros nrow xs clk Fresh Valid.
  exact (return_in_run i init es z Ready Ow Fit Earlier Prior a M c f ty k J v ix w tau own g
    nrow xs clk x rho held mem cmd K End Old Field Fresh Wide Neg).
Qed.

Definition constrained_range i init es z a M c f ty k J v ix w s tau own g x :=
  after_first_with (constrained_product i init es z a M c f ty k J v ix w s tau own x)
    i init es z a M c f ty k J v ix (neg_mod w) [] tau own g.

Lemma constrain_range : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall a M c f ty k J v ix w s tau own g value rho held mem cmd K,
  let x := Linear.centered w value in
  calling (snd z) = Some (at_host i rho held mem cmd K) ->
  arranged a M -> fetch M ty = Some (type_value w s) -> NativeKernelLinear.machine_width w -> fits_index ix ->
  returned_in_range i init es z a M c f ty k J v ix w tau own g x ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  constrained_range i init es z a M c f ty k J v ix w s tau own g x.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Layout Ty Width Index.
  unfold returned_in_range,constrained_range. apply advance_range. intros nrow xs clk Fresh Valid.
  refine (constrain_returned _ _ _ _ Ready Ow Fit Earlier Prior a M c f ty k J v ix w s tau own x
    rho held mem cmd K End Layout Ty Width (proj2 (centered_bounds w value Width)) nrow xs clk _).
  unfold rows_fit in *. apply every_forall. apply Forall_app. split;[now apply every_forall|].
  constructor;[|constructor]. split;[exact Index|]. cbn [snd].
  pose proof (NativeKernelLinear.machine_powers _ Width). unfold fits_wide,NativeUnrTablePathWrapText.negative_modulus;lia.
Qed.

Definition bounded_product i init es z a M c f ty k J v ix w s tau own x
    (nrow : nat) xs clock :=
  let n := S c in let ps := [(0,v);(ix,neg_mod w)] in
  let rs := xs ++ [(ix,(neg_mod w * -1)%Z)] in
  prior_tree i init es n \/
  match serve (actual i) (product_clock clock) 0 [Row (i_key T_terms) (i_value T_terms)] with
  | Some err => exists gen, past_result i init es z tau own (fun _ => Return (RVal VUnit))
      (negative_stack n a (at_cell f) ty k J)
      (State (working (S n) (factor_memory n (-1) M) gen xs 0) (S (product_clock clock))) (Thrown err)
  | None =>
    exists tag H cs, lookup a M = Some (Cell tag (around H cs)) /\
      bound_response_kept i init es z a M tau own k J H (bounds_written tag cs ps x w s rs (x * -1))
        (fun last => stored_terms last f ps)
  end.

Definition bounded_range i init es z a M c f ty k J v ix w s tau own g x :=
  after_first_with (bounded_product i init es z a M c f ty k J v ix w s tau own x)
    i init es z a M c f ty k J v ix (neg_mod w) [] tau own g.

Lemma bound_range : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall a M c f ty k J v ix w s tau own g value rho held mem cmd K,
  let x := Linear.centered w value in let ps := [(0,v);(ix,neg_mod w)] in
  calling (snd z) = Some (at_host i rho held mem cmd K) ->
  NativeCxxLogic.below c M -> a < f -> root ty <> a -> lookup f M = Some (Cell g (enc_expression ps x)) ->
  fetch M ty = Some (type_value w s) -> NativeKernelLinear.machine_width w ->
  0 < ix -> fits_index ix -> fits_wide v ->
  constrained_range i init es z a M c f ty k J v ix w s tau own g x ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  bounded_range i init es z a M c f ty k J v ix w s tau own g x.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Low Early Apart Field Ty Width Positive Index Wide.
  unfold constrained_range,bounded_range. apply advance_range_prefix.
  intros nrow xs clk Fresh Valid Shape [Lost|Post].
  { right;now left. }
  destruct (serve (actual i) (product_clock clk) 0 [Row (i_key T_terms) (i_value T_terms)]) eqn:Decision.
  { right;right. now rewrite Decision. }
  destruct Post as (R & start & Donor & Constraint).
  set (d := S (S (S (S (S (product_clock clk)))))).
  assert (Safe : rows_fit ps).
  { split;[split;[unfold fits_index;cbn;lia|exact Wide]|].
    split;[split;[exact Index|exact (NativeUnrTablePathWrapText.negative_modulus_fits _ Width)]|exact I]. }
  set (rs := xs ++ [(ix,(neg_mod w * -1)%Z)]).
  assert (Small : rows_fit rs).
  { unfold rs,rows_fit. apply every_forall. apply Forall_app. split;[now apply every_forall|].
    constructor;[|constructor]. split;[exact Index|]. cbn [snd].
    pose proof (NativeKernelLinear.machine_powers _ Width).
    unfold fits_wide,NativeUnrTablePathWrapText.negative_modulus;lia. }
  assert (Order : LinearCanonical.increasing rs).
  { unfold rs. destruct Shape as [->| ->].
    - constructor;constructor.
    - constructor;[constructor;constructor|constructor;[exact Positive|constructor]]. }
  destruct (bounds_rows _ _ _ _ Ready Ow Fit Earlier Prior start a M f ty w s d tau own k J R
    g 0 v [(ix,neg_mod w)] x rs (x * -1)%Z rho held mem cmd K End
    (NativeCxxLogic.below_later c d M Low ltac:(unfold d,product_clock;lia)) Early Apart Field Ty Width
    Donor Safe (proj1 (centered_bounds w value Width)) Small Order Constraint) as [Done|(tag & H & cs & Entry & Bound)].
  - now left.
  - right;right. rewrite Decision. exists tag,H,cs. split;[exact Entry|].
    eapply (bound_forget_reads start). exact Bound.
Qed.
Local Abbreviation cache_field a := (NativeCxxValue.member (at_cell a) F_values_).

Definition wrap_scan_by (keep : Linear.state -> Prop) i init es z a own M n term ty f key d F w s poly amount :=
  let env := prepared_env a term ty n f key in let K := expression_stack d F in
  let ret := after_range env (prepared_exit n) d in
  let ps := [(0,amount)] in let x := Linear.centered w (snd poly) in
  (exists tau b, past_result i init es z tau own (fun v => prepared_exit n (CReturn v)) F (State M b)
     (Normal (diagnostic_value NativeUnrTablePathMove.full_message))) \/
  scalar_raised i init es z own M n F \/
  exists cl, let U := update a cl M in
    (scalar_raised i init es z own U n F /\ NativeKernelLinear.level_at U a (Nat.pred fuel_bound)) \/
    exists tau b lo hi c ds limits G St v g k,
      let ix := List.length (Linear.svars St) in
      let ys := ps ++ [(ix,neg_mod w)] in
      let L := wrap_frame U d w s poly g ys x b lo hi ix in
      let J := registration_stack b K in
      S d < b /\ 0 < ix /\ fits_index ix /\ NativeKernelLinear.machine_width w /\
      NativeKernelLinear.builder_at U a ds limits G (Nat.pred fuel_bound)
        (with_wrap St w s v (Linear.mkE ps x)) /\
      (exists prefix, NativeUnrTableSingleReturn.clear_fields i init a prefix /\
         limit_item prefix i init es z a L c (S d) ty k J ys tau own g) /\
      wrap_continues i b J K ret k /\ keep St /\
      (fits_wide amount -> negative_product i init es z a L c (S d) ty k J amount [(ix,neg_mod w)] tau own g /\
       after_first_product i init es z a L c (S d) ty k J amount ix (neg_mod w) [] tau own g /\
        last_in_range i init es z a L c (S d) ty k J amount ix w tau own g /\
         returned_in_range i init es z a L c (S d) ty k J amount ix w tau own g x /\
         constrained_range i init es z a L c (S d) ty k J amount ix w s tau own g x /\
         bounded_range i init es z a L c (S d) ty k J amount ix w s tau own g x).

Definition wrap_scan := wrap_scan_by (fun _ => True).

Lemma scan_wrap_from : forall keep i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall a own M n term ty f key d F w s poly amount rho held mem cmd J,
  calling (snd z) = Some (at_host i rho held mem cmd J) ->
  NativeCxxLogic.below d M -> fetch M ty = Some (type_value w s) -> root ty <> a ->
  Syntax.int_ty_ok w s = true -> w <> 0 ->
  wrap_received_by keep i init es z a own M n term ty f key d F w s poly amount ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  wrap_scan_by keep i init es z a own M n term ty f key d F w s poly amount.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Below Ty Other OK Nonzero (origin & Clear & [Full|[Raised|(cl & Reply)]]).
  - right;now left.
  - right;right;now left.
  - destruct Reply as [Err|Next].
    { right;right;right. exists cl. now left. }
    destruct Next as (tau & b & lo & hi & pre & data & site & rest & h & c & ds & limits &
      G & St & v & g & k & Flow & Cut & Beg & Tail & At & Fresh & Index & Valid & Width & Model & Table & After & Extra).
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
    assert (Turn : row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
       (fits_wide amount -> negative_product i init es z a L c (S d) ty k K amount [(ix,neg_mod w)] tau own g /\
        after_first_product i init es z a L c (S d) ty k K amount ix (neg_mod w) [] tau own g /\
        last_in_range i init es z a L c (S d) ty k K amount ix w tau own g /\
         returned_in_range i init es z a L c (S d) ty k K amount ix w tau own g x /\
         constrained_range i init es z a L c (S d) ty k K amount ix w s tau own g x /\
         bounded_range i init es z a L c (S d) ty k K amount ix w s tau own g x)).
    { destruct (NativeCxxInteger.in_kind (KI 128) amount) eqn:Bound.
      - destruct (scaled_in_run pre _ _ _ _ Ready Ow Fit Earlier Prior a L c (S d) ty k K amount
          [(ix,neg_mod w)] tau own g rho held mem cmd J End
          (proj1 (NativeKernelLinear.wide_in_kind amount) Bound) Item) as [Done|Product];[now left|].
        destruct (product_in_range pre _ _ _ _ Ready Ow Fit Earlier Prior a L c (S d) ty k K amount
          ix (neg_mod w) [] tau own g rho held mem cmd J End Item Product) as [Done|Next];[now left|].
        destruct (product_at_end _ _ _ _ Ready Ow Fit Earlier Prior a L c (S d) ty k K amount
          ix w tau own g x rho held mem cmd J End (proj1 (proj2 Item)) Field Width Index Valid Next)
          as [Done|Last];[now left|].
        destruct (range_return _ _ _ _ Ready Ow Fit Earlier Prior a L c (S d) ty k K amount
           ix w tau own g (snd poly) rho held mem cmd J End (proj1 (proj2 Item)) Field Width Last)
           as [Done|Give];[now left|].
         assert (Layout : arranged a L).
         { destruct (NativeUnrTableBuildWrapBound.builder_arranged _ _ _ _ _ _ _ Model) as (v0 & H & cs & Old).
           pose proof (NativeCxxHeapLogic.below_update _ _ a cl Below _ _ Old) as Early.
           exists v0,H,cs. unfold L,wrap_frame,registration_cells,range_cells,expression_cells,wrap_index.
           now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. }
         destruct (constrain_range _ _ _ _ Ready Ow Fit Earlier Prior a L c (S d) ty k K amount
           ix w s tau own g (snd poly) rho held mem cmd J End Layout Read Width Valid Give)
           as [Done|Bounded];[now left|].
         pose proof (NativeCxxHeapLogic.below_update _ _ a cl Below) as Small.
         assert (Early : a < S d).
         { destruct (NativeUnrTableBuildWrapBound.builder_arranged _ _ _ _ _ _ _ Model) as (v0 & H & cs & Old).
           pose proof (Small _ _ Old). lia. }
         destruct (bound_range _ _ _ _ Ready Ow Fit Earlier Prior a L c (S d) ty k K amount
           ix w s tau own g (snd poly) rho held mem cmd J End (running_below _ _ _ _ _ _ _ _ At)
           Early Other Field Read Width Index Valid (proj1 (NativeKernelLinear.wide_in_kind amount) Bound) Bounded)
           as [Done|Returned];[now left|].
         right. intro. exact (conj Product (conj Next (conj Last (conj Give (conj Bounded Returned))))).
      - right. intro Wide. rewrite (proj2 (NativeKernelLinear.wide_in_kind amount) Wide) in Bound. discriminate. }
    destruct Turn as [Done|Paid];[now left|].
    right;right;right. exists cl. right. exists tau,b,lo,hi,c,ds,limits,G,St,v,g,k.
    split;[exact Fresh|]. split;[exact Index|]. split;[exact Valid|]. split;[exact Width|].
    split;[exact Model|]. split;[|exact (conj After (conj Extra Paid))].
    exists pre. split;[|exact Item].
    exact (NativeUnrTableSingleReturn.clear_through_terms _ _ _ _ _ Clear Flow).
Qed.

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
Proof. exact (scan_wrap_from (fun _ => True)). Qed.

Local Abbreviation room := (NativeUnrTablePathCoverage.cache_room 0).

Lemma registered_with_room : forall a d key M w s, save_input a d key M w s -> registered_factor a M ->
  exists ds limits G St,
    NativeKernelLinear.builder_at M a ds limits G (Nat.pred fuel_bound) St /\
    0 < List.length (Linear.svars St) /\ room St.
Proof.
  intros * (_ & _ & ds & limits & G & St & t & Builder & Room & _) (ds0 & L0 & G0 & B & Base & Index).
  exists ds,limits,G,St. split;[exact Builder|]. split;[|exact Room].
  destruct (builder_registered_count _ _ _ _ _ _ _ Builder) as (xs & Read & Len & _).
  destruct (builder_registered_count _ _ _ _ _ _ _ Base) as (ys & Old & Before & _).
  rewrite Read in Old. injection Old as ->.
  exact (eq_rect _ (fun n => 0 < n) Index _ (eq_trans (eq_sym Before) Len)).
Qed.

From CppL Require Import NativeUnrTableScaleInvocation.
From CppL Require NativeUnrTablePathCoverage.

From CppL Require Import NativeUnrTableFactorLimit NativeUnrTableBuildBoundary
  NativeUnrTableBuildFactorResult NativeUnrTablePathBound NativeUnrTableBuildFactor.
From CppL Require NativeKernelLinearSteps NativeKernelLinearValueModel.
From Stdlib Require Permutation.

Definition wrap_rows_with (loss : Prop) (finish : NativeCxxLogic.heap -> list (nat * Z) -> Z -> Prop)
    (failed : NativeCxxLogic.heap -> (nat -> nat) -> nat -> ending rv -> Prop)
    i init es z state a own M n term ty f key d F w s poly ps :=
  let x := Linear.centered w (snd poly) in
  (exists clock, prior_tree i init es clock) \/
  exists N, NativeKernelLinearMembers.moved a M N /\
    ((exists tau b msg,
      let r := Normal (diagnostic_value msg) in
      (msg = NativeUnrTablePathMove.full_message \/ msg = constant_message \/ msg = overflow_text) /\
      failed N tau b r /\
      past_result i init es z tau own (fun v => prepared_exit n (CReturn v)) F (State N b) r) \/
     exists gen ix, 0 < ix /\ fits_index ix /\
       after_save_by loss gen i init es z a state own N term ty n f key d F w s poly
         (ps ++ [(ix,neg_mod w)]) x /\ finish N (ps ++ [(ix,neg_mod w)]) x).

Definition wrap_exit_with finish failed i init es z state a own M n term ty f key d F w s poly amount :=
  wrap_rows_with (cache_write i init es z state a) finish failed i init es z state a own M n term ty f key d F w s poly [(0,amount)].

Definition wrap_exit i init es z state a :=
  wrap_exit_with (fun _ _ _ => True) (fun N _ _ _ => NativeKernelLinear.level_at N a (Nat.pred fuel_bound))
    i init es z state a.

Definition wrap_rows_done finish loss i init es z state a :=
  wrap_rows_with loss finish (fun N _ _ _ => NativeKernelLinear.level_at N a (Nat.pred fuel_bound))
    i init es z state a.

Definition wrap_rows_exit := wrap_rows_done (fun _ _ _ => True).

(* Retain the actual save on the successful bounds path. The continuation
   receives the state used for those bounds, with the key still in scope. *)
Definition wrap_delivery (finish : NativeCxxLogic.heap -> list (nat * Z) -> Z -> Prop) (loss : Prop) i init es z a own M n F w s ps x ds limits G St v d key (qualify : list event -> Prop) :=
  let e := Linear.mkE ps x in let ys := ps ++ [(List.length (Linear.svars St),neg_mod w)] in
  forall N, NativeKernelLinearMembers.moved a M N ->
    NativeKernelLinear.builder_at N a ds limits G (Nat.pred fuel_bound) (wrapped_state St w s v e) ->
    rows_fit ys -> fits_wide x ->
    (loss \/ exists start, qualify start /\ read_exit_from start i init es z a own n F N ys x d key) -> finish N ys x.

Lemma save_wrapped_rows : forall (loss : Prop) i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall own M n term ty f key d F w s poly ps cl ds limits G St v tag H cs j list g tau m
    pre data suffix out h rho held mem cmd J,
  let U := update a cl M in let N := update a (Cell j (around H list)) U in
  let x := Linear.centered w (snd poly) in let e := Linear.mkE ps x in
  let ix := List.length (Linear.svars St) in let ys := ps ++ [(ix,neg_mod w)] in
  let env := prepared_env a term ty n f key in let K := expression_stack d F in
  let code := after_range env (prepared_exit n) d CNext in let first := at_host i tau own h code K in
  let entry := (data,(A.outside false out first,0)) in
  let P := expression_cells N d w s poly g ys x in
  calling (snd z) = Some (at_host i rho held mem cmd J) ->
  declaration_path i init es z (src held mem) a -> a < d -> root ty <> a ->
  fetch M ty = Some (type_value w s) -> save_input a d key M w s ->
  NativeKernelLinear.builder_at U a ds limits G (Nat.pred fuel_bound) (with_wrap St w s v e) ->
  room St -> 0 < ix -> fits_index ix -> NativeKernelLinear.machine_width w -> rows_fit ys ->
  LinearCanonical.increasing ps -> LinearCanonical.increasing ys ->
  lookup a U = Some (Cell tag (around H cs)) ->
  bounds_written tag cs ys x w s (scaled_rows ys (-1)) (-x) j list ->
  es = pre ++ suffix -> runs (initial i init) pre entry -> runs entry suffix z ->
  client_at i first (tau,Running code K (State P m)) -> stored_terms (fst data) (S d) ys ->
  ((cache_write i init es z (src held mem) a -> loss) \/
    calls_before (reads_field (cache_field a)) i init a (List.length pre) /\ Linear.svalues St = []) ->
  forall finish, wrap_delivery finish loss i init es z a own M n F w s ps x ds limits G St v d key
    (fun start => start = pre) ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  wrap_rows_done finish loss i init es z (src held mem) a own M n term ty f key d F w s poly ps.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path Low Away Ty Input Builder Room Index Valid Width Safe Inc Order
    Old Written Cut Beg Tail At Stored Guard finish Deliver.
  assert (Positive : Syntax.int_ok w = true).
  { apply andb_true_iff. split;apply Nat.leb_le;apply Width. }
  assert (Original : expr_equiv ps x e).
  { split;[exact Inc|split;[intros;reflexivity|reflexivity]]. }
  pose proof (finite_expression _ _ _ _ _ Original Order) as Expr.
  pose proof (limit_model _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Builder Old Expr Safe Positive Written) as Model.
  assert (Typed : fetch N ty = Some (type_value w s)).
  { unfold N,U,fetch. now rewrite !NativeCxxHeapLogic.lookup_update_other by exact Away. }
  assert (InputN : save_input a d key N w s).
  { destruct Input as (Small & Below & ds0 & L0 & G0 & B & t & Base & _ & KeyFits & Key).
    assert (Apart : key <> a).
    { intros ->. destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Base) as [fields Get].
      rewrite Key in Get. discriminate. }
    split;[exact Small|]. split.
    - exact (NativeCxxHeapLogic.below_update _ _ _ _ (NativeCxxHeapLogic.below_update _ _ _ _ Below)).
    - exists ds,limits,G,(wrapped_state St w s v e),t. split;[exact Model|].
      split;[exact (wrapped_room _ _ _ _ _ _ Room)|]. split;[exact KeyFits|].
      unfold N,U,fetch. cbn [root at_cell]. now rewrite !NativeCxxHeapLogic.lookup_update_other by exact Apart. }
  assert (Source : physical_expression (fst data) (State P m) (S d) ys x).
  { split;[apply NativeCxxLogic.fetch_here|].
    destruct Stored as (slot & stamp & tree & Find & Table & Rows).
    exists slot,stamp,tree. split;[exact Find|]. split;[exact Table|].
    destruct Table as (_ & Nodes & _ & Height & Balanced).
    exact (conj Nodes (conj Height (conj Balanced (conj Rows (conj Safe Order))))). }
  assert (Save : code = save_call a key (S d)
    (save_resume (expression_names env d) (fun u => Leave (prepared_exit n u)))).
  { exact (save_begin a ty term (at_cell (S n)) (at_cell f) key (at_cell d) (S d) (RClass 9%positive)
      (normalized_type (frame_env a term ty n)) (polynomial_type env) (fun u => Leave (prepared_exit n u))). }
  unfold entry,first in Beg,Tail,At. rewrite Save in Beg,Tail,At.
  assert (Preserved : pre = es -> cache_write i init es z (src held mem) a ->
      memory (src held mem) = P -> loss).
  { intros <- WrittenCache Equal. destruct Guard as [Open|[Reads Empty]];[exact (Open WrittenCache)|].
    exfalso. refine (NativeUnrTableSystemResume.cache_not_written _ _ _ _ _ _ Ready Ow Fit Earlier Reads _ WrittenCache).
    rewrite Equal. unfold P,expression_cells.
    rewrite !NativeCxxLogic.fetch_there by (change (root (cache_field a)) with a;lia).
    apply (no_saved_values _ _ _ _ _ _ _ Model). destruct w;exact Empty. }
  destruct (save_stored_in_run_with _ _ _ _ _ Ready Ow Fit Earlier Prior own N term ty n f key d F w s poly g
    ys x pre data suffix out tau h m rho held mem cmd J End Path Low Typed InputN Cut Beg Tail At Source
    loss Preserved (fun start => start = pre) eq_refl)
    as [Done|Later];[now left|].
  right;right. exists N. split;[apply NativeKernelLinearMembers.moved_step;now exists cl|].
  right. exists g,ix. split;[exact Index|]. split;[exact Valid|]. split.
  { destruct Later as [Lost|(start & Eq & Rest)];[now left|].
    right. exists start. exact (conj I Rest). }
  assert (Move : NativeKernelLinearMembers.moved a M N)
    by (apply NativeKernelLinearMembers.moved_step;now exists cl).
  refine (Deliver N Move Model Safe
    (proj1 (centered_bounds _ (snd poly) Width)) _).
  destruct Later as [[Lost _]|(start & Eq & Exit & _)];[now left|].
  right. exists start. exact (conj Eq Exit).
Qed.

Lemma save_wrapped : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall own M n term ty f key d F w s poly amount cl ds limits G St v tag H cs j list g tau m
    pre data suffix out h rho held mem cmd J,
  let U := update a cl M in let N := update a (Cell j (around H list)) U in
  let ps := [(0,amount)] in let x := Linear.centered w (snd poly) in let e := Linear.mkE ps x in
  let ix := List.length (Linear.svars St) in let ys := [(0,amount);(ix,neg_mod w)] in
  let env := prepared_env a term ty n f key in let K := expression_stack d F in
  let code := after_range env (prepared_exit n) d CNext in let first := at_host i tau own h code K in
  let entry := (data,(A.outside false out first,0)) in
  let P := expression_cells N d w s poly g ys x in
  calling (snd z) = Some (at_host i rho held mem cmd J) ->
  declaration_path i init es z (src held mem) a -> a < d -> root ty <> a ->
  fetch M ty = Some (type_value w s) -> save_input a d key M w s ->
  NativeKernelLinear.builder_at U a ds limits G (Nat.pred fuel_bound) (with_wrap St w s v e) ->
  room St -> 0 < ix -> fits_index ix -> NativeKernelLinear.machine_width w -> fits_wide amount ->
  lookup a U = Some (Cell tag (around H cs)) ->
  bounds_written tag cs ys x w s (scaled_rows ys (-1)) (-x) j list ->
  es = pre ++ suffix -> runs (initial i init) pre entry -> runs entry suffix z ->
  client_at i first (tau,Running code K (State P m)) -> stored_terms (fst data) (S d) ys ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  wrap_exit i init es z (src held mem) a own M n term ty f key d F w s poly amount.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path Low Away Ty Input Builder Room Index Valid Width Wide
    Old Written Cut Beg Tail At Stored.
  assert (Safe : rows_fit ys).
  { split;[split;[unfold fits_index;cbn;lia|exact Wide]|].
    split;[split;[exact Valid|exact (NativeUnrTablePathWrapText.negative_modulus_fits _ Width)]|exact I]. }
  assert (Order : LinearCanonical.increasing ys).
  { constructor;[constructor;constructor|constructor;[exact Index|constructor]]. }
  exact (save_wrapped_rows (cache_write i init es z (src held mem) a) _ _ _ _ _ Ready Ow Fit Earlier Prior own M n term ty f key d F w s poly ps cl ds
    limits G St v tag H cs j list g tau m pre data suffix out h rho held mem cmd J End Path Low Away Ty Input
    Builder Room Index Valid Width Safe ltac:(constructor;constructor) Order Old Written Cut Beg Tail At Stored (or_introl (fun x => x))
    (fun _ _ _ => True) (fun _ _ _ _ _ _ => I)).
Qed.

Lemma exit_from_bound_rows : forall (loss : Prop) origin i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall own M n term ty f key d F w s poly ps cl ds limits G St v g tau b lo hi k
    rho held mem cmd J,
  let U := update a cl M in let x := Linear.centered w (snd poly) in let e := Linear.mkE ps x in
  let ix := List.length (Linear.svars St) in let ys := ps ++ [(ix,neg_mod w)] in
  let L := wrap_frame U d w s poly g ys x b lo hi ix in
  let env := prepared_env a term ty n f key in let K := expression_stack d F in
  let ret := after_range env (prepared_exit n) d in let T := registration_stack b K in
  let dest := at_host i rho held mem cmd J in
  calling (snd z) = Some dest -> declaration_path i init es z (src held mem) a -> a < d -> root ty <> a ->
  fetch M ty = Some (type_value w s) -> save_input a d key M w s ->
  NativeKernelLinear.builder_at U a ds limits G (Nat.pred fuel_bound) (with_wrap St w s v e) ->
  room St -> S d < b -> 0 < ix -> fits_index ix -> NativeKernelLinear.machine_width w -> rows_fit ys ->
  LinearCanonical.increasing ps -> LinearCanonical.increasing ys ->
  wrap_continues i b T K ret k ->
  ((cache_write i init es z (src held mem) a -> loss) \/
    calls_before (reads_field (cache_field a)) i init a (List.length origin) /\ Linear.svalues St = []) ->
  (exists tag H cs, lookup a L = Some (Cell tag (around H cs)) /\
    indexed_along origin i init es z a L tau own k T H (bounds_written tag cs ys x w s (scaled_rows ys (-1)) (x * -1))
      (fun last => stored_terms last (S d) ys)) ->
  forall finish, wrap_delivery finish loss i init es z a own M n F w s ps x ds limits G St v d key
    (terms_only i init origin) ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  wrap_rows_done finish loss i init es z (src held mem) a own M n term ty f key d F w s poly ps.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path Low Away Ty Input Builder Room Fresh Index Valid
    Width Safe Inc Order Next Guard (tag & H & cs & Old & Q & m & r & pre & [data point] & post & out & h &
    Flow & Cut & Beg & Tail & Place & At & Reply & Retained & j & list & Change & Written) finish Deliver.
  cbn [snd] in Place. subst point.
  set (N := update a (Cell j (around H list)) U).
  set (P := expression_cells N d w s poly g ys x).
  set (V := registration_cells P b lo hi ix).
  assert (Get : lookup a U = Some (Cell tag (around H cs))).
  { unfold L,wrap_frame,registration_cells,range_cells,expression_cells,wrap_index in Old.
    now rewrite !NativeCxxHeapLogic.lookup_cons_ne in Old by lia. }
  assert (Layout : Q = V).
  { rewrite Change. unfold L,wrap_frame,registration_cells,range_cells,expression_cells,wrap_index.
    now rewrite !NativeUnrTableTree.update_cons_ne by lia. }
  rewrite Layout in At.
  assert (Move : NativeKernelLinearMembers.moved a M N)
    by (apply NativeKernelLinearMembers.moved_step;now exists cl).
  assert (Level : NativeKernelLinear.level_at N a (Nat.pred fuel_bound)).
  { destruct (completed_view a H tag cs U 0 (State N 0) Get
      (ex_intro _ j (ex_intro _ list (conj eq_refl (le_n 0))))) as (_ & _ & _ & Fuel & _).
    exact (level_field _ _ _ _ Fuel (NativeKernelLinearConstraints.builder_level _ _ _ _ _ _ _ Builder)). }
  assert (Start : past_result i init es z tau own k T (State V m) (Normal r)).
  { exists pre,(data,(A.outside false out (response_point (actual i) tau own h k T (Normal r) 0),0)),post,out,h.
    exact (conj Cut (conj Beg (conj Tail (conj eq_refl At)))). }
  destruct (Next P lo hi ix m) as [OK Fail].
  destruct Reply as [->|(msg & -> & Kind)].
  - assert (Read : lookup (S d) V = Some (Cell g (enc_expression ys x))).
    { unfold V,registration_cells,range_cells,wrap_index. rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia.
      apply NativeCxxHeapLogic.lookup_cons_eq. }
    destruct (follow_terms_from _ _ _ _ Ready Ow Fit Earlier Prior pre data out post tau own h T V m (S d) g _ ys x
      (k (accepted VUnit)) (ret CNext) K P (S m) [] dest Cut Beg Tail End At Read
      (NativeCxxHeapLogic.lookup_cons_eq _ _ _) (Retained eq_refl) OK)
      as (prefix & data1 & suffix & saved & Leave & Split & Before & Keep & Seen & Stored).
    refine (save_wrapped_rows loss _ _ _ _ _ Ready Ow Fit Earlier Prior own M n term ty f key d F w s poly ps cl ds
      limits G St v tag H cs j list g tau (S m) prefix data1 suffix out saved rho held mem cmd J
      End Path Low Away Ty Input Builder Room Index Valid Width Safe Inc Order Get _ Split Before Keep Seen Stored _ finish _).
    + replace (x * -1)%Z with (- x)%Z in Written by lia.
      exact (Written eq_refl).
    + destruct Guard as [Open|[Reads Empty]];[now left|right].
      exact (conj (other_fields _ _ _ _ (after_reads _ _ _ _ _ _ Flow Leave) a F_values_ ltac:(discriminate) Reads) Empty).
    + intros Y ChangeY Built RowFit Wide [Lost|(start & -> & Back)].
      * exact (Deliver Y ChangeY Built RowFit Wide (or_introl Lost)).
      * refine (Deliver Y ChangeY Built RowFit Wide (or_intror _)).
        exists prefix. exact (conj (after_reads _ _ _ _ _ _ Flow Leave) Back).
  - assert (Nonempty : msg <> "") by (destruct Kind as [->| ->];discriminate).
    specialize (Fail msg Nonempty). unfold wrap_exception in Fail.
    right;right. exists N. split;[exact Move|]. left.
    destruct (serve (actual i) (S m) 0 [Text (String.length msg)]) as [err|] eqn:Cost.
    + exfalso. refine (no_thrown_result _ _ _ _ Ready Ow Fit Earlier tau own
        (fun v => prepared_exit n (CReturn v)) F (State N (S (S m))) err dest End
        (serve_kind _ _ _ _ _ Cost) _).
      refine (advance_result _ _ _ _ tau own k T V m _ _ _ _ _
        (NativeUnrTablePathRepeat.diagnostic_cost (S m) msg) dest End Start _).
      rewrite <- (app_nil_r (NativeUnrTablePathRepeat.diagnostic_cost (S m) msg)).
      refine (passage_join _ _ _ _ [] _ Fail _). apply pass_drop,pass_drop,resting.
    + exists tau,(S (S m)),msg.
      split;[now right|].
      split;[exact Level|].
      refine (advance_result _ _ _ _ tau own k T V m _ _ _ _ _
        (NativeUnrTablePathRepeat.diagnostic_cost (S m) msg) dest End Start _).
      rewrite <- (app_nil_r (NativeUnrTablePathRepeat.diagnostic_cost (S m) msg)).
      refine (passage_join _ _ _ _ [] _ Fail _). apply pass_leave,pass_leave,resting.
Qed.

Lemma exit_from_bound : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall own M n term ty f key d F w s poly amount cl ds limits G St v g tau b lo hi k
    rho held mem cmd J,
  let U := update a cl M in let x := Linear.centered w (snd poly) in let e := Linear.mkE [(0,amount)] x in
  let ix := List.length (Linear.svars St) in let ys := [(0,amount);(ix,neg_mod w)] in
  let L := wrap_frame U d w s poly g ys x b lo hi ix in
  let env := prepared_env a term ty n f key in let K := expression_stack d F in
  let ret := after_range env (prepared_exit n) d in let T := registration_stack b K in
  let dest := at_host i rho held mem cmd J in
  calling (snd z) = Some dest -> declaration_path i init es z (src held mem) a -> a < d -> root ty <> a ->
  fetch M ty = Some (type_value w s) -> save_input a d key M w s ->
  NativeKernelLinear.builder_at U a ds limits G (Nat.pred fuel_bound) (with_wrap St w s v e) ->
  room St -> S d < b -> 0 < ix -> fits_index ix -> NativeKernelLinear.machine_width w -> fits_wide amount ->
  wrap_continues i b T K ret k ->
  (exists tag H cs, lookup a L = Some (Cell tag (around H cs)) /\
    bound_response_kept i init es z a L tau own k T H (bounds_written tag cs ys x w s (scaled_rows ys (-1)) (x * -1))
      (fun last => stored_terms last (S d) ys)) ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  wrap_exit i init es z (src held mem) a own M n term ty f key d F w s poly amount.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path Low Away Ty Input Builder Room Fresh Index Valid
    Width Wide Next Both.
  assert (Safe : rows_fit ys).
  { split;[split;[unfold fits_index;cbn;lia|exact Wide]|].
    split;[split;[exact Valid|exact (NativeUnrTablePathWrapText.negative_modulus_fits _ Width)]|exact I]. }
  assert (Order : LinearCanonical.increasing ys).
  { constructor;[constructor;constructor|constructor;[exact Index|constructor]]. }
  destruct Both as (tag & H & cs & Entry & N & c & r & pre & point & suffix & out & live & Kept).
  refine (exit_from_bound_rows (cache_write i init es z (src held mem) a) pre _ _ _ _ _ Ready Ow Fit Earlier Prior own M n term ty f key d F w s poly
    [(0,amount)] cl ds limits G St v g tau b lo hi k rho held mem cmd J End Path Low Away Ty Input Builder
    Room Fresh Index Valid Width Safe ltac:(constructor;constructor) Order Next (or_introl (fun x => x)) _
    (fun _ _ _ => True) (fun _ _ _ _ _ _ => I)).
  exists tag,H,cs. split;[exact Entry|]. exists N,c,r,pre,point,suffix,out,live.
  split;[intros ? ? ? ? A;exact A|exact Kept].
Qed.

Lemma range_exit : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall own M n term ty f key d F w s poly cf cl ds limits G St v g tau b lo hi k c
    rho held mem cmd J,
  let amount := Linear.centered w cf in
  let U := update a cl M in let x := Linear.centered w (snd poly) in let e := Linear.mkE [(0,amount)] x in
  let ix := List.length (Linear.svars St) in let ys := [(0,amount);(ix,neg_mod w)] in
  let L := wrap_frame U d w s poly g ys x b lo hi ix in
  let env := prepared_env a term ty n f key in let K := expression_stack d F in
  let ret := after_range env (prepared_exit n) d in let T := registration_stack b K in
  let dest := at_host i rho held mem cmd J in
  calling (snd z) = Some dest -> declaration_path i init es z (src held mem) a -> a < d -> root ty <> a ->
  fetch M ty = Some (type_value w s) -> save_input a d key M w s ->
  NativeKernelLinear.builder_at U a ds limits G (Nat.pred fuel_bound) (with_wrap St w s v e) ->
  room St -> S d < b -> 0 < ix -> fits_index ix -> NativeKernelLinear.machine_width w ->
  wrap_continues i b T K ret k ->
  bounded_range i init es z a L c (S d) ty k T amount ix w s tau own g x ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  wrap_exit i init es z (src held mem) a own M n term ty f key d F w s poly amount.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path Low Away Ty Input Builder Room Fresh Index Valid
    Width Next.
  destruct (centered_bounds w cf Width) as [Wide Safe]. fold amount in Wide,Safe.
  set (j := S c). set (R := negative_stack j a (at_cell (S d)) ty k T).
  set (Closure := wrap_exit i init es z (src held mem) a own M n term ty f key d F w s poly amount).
  set (Now := row_origin i init (List.length es) (fst (fst z)) cmd (src held mem)).
  assert (Save : forall count xs clk, scaled_rows ys (-1) = xs ++ [(ix,(neg_mod w * -1)%Z)] ->
    bounded_product i init es z a L c (S d) ty k T amount ix w s tau own x count xs clk -> Now \/ Closure).
  { intros count xs clk Scale [Lost|Post].
    - right;left;now exists j.
    - destruct (serve (actual i) (product_clock clk) 0 [Row (i_key T_terms) (i_value T_terms)]) eqn:Cost.
      + destruct Post as [gen Past]. exfalso.
        exact (no_thrown_result _ _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ End
          (serve_kind _ _ _ _ _ Cost) Past).
      + rewrite <- Scale in Post.
        exact (exit_from_bound _ _ _ _ _ Ready Ow Fit Earlier Prior own M n term ty f key d F w s
          poly amount cl ds limits G St v g tau b lo hi k rho held mem cmd J End Path Low Away Ty Input
          Builder Room Fresh Index Valid Width Wide Next Post). }
  assert (Nonzero : Z.eqb (neg_mod w * -1) 0 = false).
  { apply Z.eqb_neq. pose proof (NativeKernelLinear.machine_powers _ Width).
    unfold NativeUnrTablePathWrapText.negative_modulus. lia. }
  unfold bounded_range,after_first_with.
  rewrite (proj2 (NativeKernelLinear.wide_in_kind _) Safe).
  set (clk := product_clock (S (S (S c)))).
  destruct (Z.eqb (amount * -1) 0) eqn:Zero.
  - apply (Save 0 [] clk).
    unfold scaled_rows,ys. cbn [map filter fst snd]. now rewrite Zero,Nonzero.
  - intros [[Lost _]|Later];[right;left;now exists j|].
    match type of Later with context [match ?r with _ => _ end] => destruct r as [err|] eqn:Cost end.
    + exfalso. exact (no_thrown_result _ _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ End
        (serve_kind _ _ _ _ _ Cost) Later).
    + refine (Save 1 [(0,(amount * -1)%Z)] (S clk) _ Later).
      unfold scaled_rows,ys. cbn [map filter fst snd]. now rewrite Zero,Nonzero.
Qed.

Definition wrap_keys i init es z a St :=
  Linear.svalues St = [] /\ Linear.sdivs St = [] /\
  forall start, NativeUnrTableSingleReturn.clear_fields i init a start ->
    variable_guard i init es z a (Linear.svarmap St) start.

Definition wrap_room (open_case : Prop) i init es z a St :=
  room St /\ (open_case \/ wrap_keys i init es z a St).

Definition wrapped_save i init es z a own n F d key N ys x :=
  exists start ds limits G B,
    NativeUnrTableSingleReturn.clear_fields i init a start /\
    read_exit_from start i init es z a own n F N ys x d key /\
    NativeKernelLinear.builder_at N a ds limits G (Nat.pred fuel_bound) B /\
    wrap_keys i init es z a B /\ 0 < List.length (Linear.svars B) /\
    Linear.bounded (List.length (Linear.svars B)) (Linear.mkE ys x) /\
    LinearConsistency.wraps B (Linear.mkE ys x) /\ rows_fit ys /\ fits_wide x.

Lemma wrapped_save_bound : forall (open_case : Prop) i init es z a own M n F w s amount x
    ds limits G St v d key prefix loss,
  let ps := [(0,amount)] in
  (loss -> open_case) ->
  NativeUnrTableSingleReturn.clear_fields i init a prefix ->
  wrap_keys i init es z a St ->
  wrap_delivery (fun N ys x => open_case \/ wrapped_save i init es z a own n F d key N ys x)
    loss i init es z a own M n F w s ps x ds limits G St v d key (terms_only i init prefix).
Proof.
  intros * Recover Clear Keys N Move Model Fit Wide [Lost|(start & Flow & Read)].
  - now left;apply Recover.
  - right. exists start,ds,limits,G,(wrapped_state St w s v (Linear.mkE ps x)).
    split;[exact (NativeUnrTableSingleReturn.clear_through_terms _ _ _ _ _ Clear Flow)|].
    split;[exact Read|]. split;[exact Model|]. split;[destruct w;exact Keys|].
    set (ix := List.length (Linear.svars St)).
    set (var := Linear.mkV Linear.RWrap w s v (Linear.mkE ps x)).
    assert (Vars : Linear.svars (wrapped_state St w s v (Linear.mkE ps x)) =
        Linear.svars St ++ [var]) by (destruct w;reflexivity).
    rewrite Vars,length_app. split;[cbn;lia|]. split.
    + constructor;[cbn;lia|]. constructor;[cbn;unfold ix;lia|constructor].
    + split;[|exact (conj Fit Wide)].
      exists ix,(neg_mod w),var. split;[right;now left|].
      split;[|reflexivity]. unfold ix. rewrite Vars,nth_error_app2 by lia. now rewrite Nat.sub_diag.
Qed.

Lemma finished_limits : forall (open_case : Prop) i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall own M n term ty f key d F w s poly ps cl ds limits G St v g tau b lo hi c k
    prefix rho held mem cmd J,
  let U := update a cl M in let x := Linear.centered w (snd poly) in
  let ix := List.length (Linear.svars St) in let ys := ps ++ [(ix,neg_mod w)] in
  let L := wrap_frame U d w s poly g ys x b lo hi ix in
  let K := expression_stack d F in let T := registration_stack b K in
  let ret := after_range (prepared_env a term ty n f key) (prepared_exit n) d in
  let dest := at_host i rho held mem cmd J in
  calling (snd z) = Some dest -> declaration_path i init es z (src held mem) a -> a < d -> root ty <> a ->
  fetch M ty = Some (type_value w s) -> save_input a d key M w s ->
  S d < b -> 0 < ix -> fits_index ix -> NativeKernelLinear.machine_width w ->
  NativeKernelLinear.builder_at U a ds limits G (Nat.pred fuel_bound)
    (with_wrap St w s v (Linear.mkE ps x)) ->
  wrap_continues i b T K ret k -> wrap_retained open_case i init es z a prefix ps St ->
  limit_item prefix i init es z a L c (S d) ty k T ys tau own g ->
  LinearCanonical.increasing ps -> rows_fit ps ->
  every (fun r => fits_wide (snd r * -1)) ps ->
  forall finish, wrap_delivery finish (cache_write i init es z (src held mem) a /\ open_case)
    i init es z a own M n F w s ps x ds limits G St v d key (terms_only i init prefix) ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  wrap_rows_done finish (cache_write i init es z (src held mem) a /\ open_case)
    i init es z (src held mem) a own M n term ty f key d F w s poly ps.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path Low Away Ty Input Fresh Index Valid Width
    Model After (Room & EarlierKeys & Status) Item Inc Fits NegRows finish Deliver.
  assert (Typed : fetch U ty = Some (type_value w s)).
  { unfold U,fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Away. exact Ty. }
  pose proof (NativeCxxHeapLogic.below_update _ _ a cl (proj1 (proj2 Input))) as Below.
  pose proof (wrap_type_read U d b w s poly g ys x lo hi ix ty Below Fresh Typed) as Read.
  assert (Field : lookup (S d) L = Some (Cell g (enc_expression ys x))).
  { unfold L,wrap_frame,registration_cells,range_cells,wrap_index.
    rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
  assert (Layout : arranged a L).
  { destruct (NativeUnrTableBuildWrapBound.builder_arranged _ _ _ _ _ _ _ Model) as (v0 & H & cs & Old).
    exists v0,H,cs. unfold L,wrap_frame,registration_cells,range_cells,expression_cells,wrap_index.
    now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. }
  destruct (centered_bounds w (snd poly) Width) as [Wide Safe].
  assert (Order : LinearCanonical.increasing ys).
  { refine (proj2 (proj2 (NativeKernelLinearSteps.rows_beyond ps ix (neg_mod w) Inc _))).
    apply every_forall. apply Forall_map in EarlierKeys. exact EarlierKeys. }
  assert (FitRows : rows_fit ys).
  { unfold ys,rows_fit. apply NativeKernelLinear.every_concat;[exact Fits|].
    exact (conj (conj Valid (NativeUnrTablePathWrapText.negative_modulus_fits _ Width)) I). }
  pose proof (NativeKernelLinear.machine_powers _ Width) as Powers.
  assert (Neg : every (fun r => fits_wide (snd r * -1)) ys).
  { unfold ys. apply NativeKernelLinear.every_concat.
    - exact NegRows.
    - split;[cbn [snd];unfold fits_wide,NativeUnrTablePathWrapText.negative_modulus;lia|exact I]. }
  assert (Nonempty : scaled_rows ys (-1) <> []).
  { assert (NZ : Z.eqb (neg_mod w * -1) 0 = false).
    { apply Z.eqb_neq. unfold NativeUnrTablePathWrapText.negative_modulus. lia. }
    unfold ys,scaled_rows. rewrite map_app,filter_app. cbn [map filter fst snd]. rewrite NZ.
    intro Empty. apply app_eq_nil in Empty. discriminate (proj2 Empty). }
  destruct (scaled_limits prefix i init es z Ready Ow Fit Earlier Prior a L c (S d) ty k T ys tau own g x w s
    rho held mem cmd J End ltac:(lia) Away Layout Field Read Width Wide Safe Order FitRows Neg Nonempty Item)
    as [Done|[Lost|Both]].
  - now left.
  - right;left;now exists (S c).
  - assert (Guard : (cache_write i init es z (src held mem) a ->
        cache_write i init es z (src held mem) a /\ open_case) \/
        calls_before (reads_field (cache_field a)) i init a (List.length prefix) /\ Linear.svalues St = []).
    { destruct Status as [Open|[[Calls _] [Empty _]]];[left;intro E;exact (conj E Open)|right;exact (conj Calls Empty)]. }
    exact (exit_from_bound_rows _ prefix _ _ _ _ _ Ready Ow Fit Earlier Prior own M n term ty f key d F w s
      poly ps cl ds limits G St v g tau b lo hi k rho held mem cmd J End Path Low Away Ty Input Model
      Room Fresh Index Valid Width FitRows Inc Order After Guard Both finish Deliver).
Qed.

Lemma scan_exit : forall (open_case : Prop) i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall own M n term ty f key d F w s poly cf rho held mem cmd J,
  let amount := Linear.centered w cf in
  calling (snd z) = Some (at_host i rho held mem cmd J) ->
  declaration_path i init es z (src held mem) a -> a < d -> root ty <> a ->
  fetch M ty = Some (type_value w s) -> save_input a d key M w s ->
  wrap_scan_by (wrap_room open_case i init es z a) i init es z a own M n term ty f key d F w s poly amount ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  wrap_rows_done (fun N ys x => open_case \/ wrapped_save i init es z a own n F d key N ys x)
    (cache_write i init es z (src held mem) a /\ open_case)
    i init es z (src held mem) a own M n term ty f key d F w s poly [(0,amount)].
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Path Low Away Ty Input Scan.
  assert (Same : NativeKernelLinearMembers.moved a M M).
  { destruct Input as (_ & _ & ds & limits & G & St & t & Builder & _).
    exact (NativeKernelLinearMembers.moved_refl _ _ _ _ _ _ _ Builder). }
  assert (Level : NativeKernelLinear.level_at M a (Nat.pred fuel_bound)).
  { destruct Input as (_ & _ & ds & limits & G & St & t & Builder & _).
    exact (NativeKernelLinearConstraints.builder_level _ _ _ _ _ _ _ Builder). }
  destruct Scan as [(tau & c & Full)|[Fail|(cl & Next)]].
  - right;right. exists M. split;[exact Same|]. left.
    exists tau,c,NativeUnrTablePathMove.full_message.
    split;[now left|exact (conj Level Full)].
  - exfalso. exact (no_scalar_raised _ _ _ _ Ready Ow Fit Earlier _ _ _ _ _ End Fail).
  - destruct Next as [Fail|(tau & b & lo & hi & c & ds & limits & G & St & v & g & k &
      Fresh & Index & Valid & Width & Model & (prefix & Reads & Item) & After & (Room & Status) & Paid)].
    + exfalso. exact (no_scalar_raised _ _ _ _ Ready Ow Fit Earlier _ _ _ _ _ End (proj1 Fail)).
    + destruct Status as [Open|Keys].
      * destruct (Paid (proj1 (centered_bounds _ cf Width))) as (_ & _ & _ & _ & _ & Bound).
        destruct (range_exit _ _ _ _ _ Ready Ow Fit Earlier Prior own M n term ty f key d F w s poly cf cl
          ds limits G St v g tau b lo hi k c rho held mem cmd J End Path Low Away Ty Input Model Room
          Fresh Index Valid Width After Bound) as [Done|[Lost|(N & Moved & [Err|(gen & j & Pos & FitJ & Saved & Trivial)])]].
        -- now left.
        -- right;now left.
        -- right;right. exists N. split;[exact Moved|now left].
        -- right;right. exists N. split;[exact Moved|right]. exists gen,j.
           split;[exact Pos|]. split;[exact FitJ|]. split;[|now left].
           destruct Saved as [[Written Eq]|Return];[left;exact (conj (conj Written Open) Eq)|now right].
      * destruct (centered_bounds w cf Width) as [Wide Neg].
        refine (finished_limits open_case _ _ _ _ _ Ready Ow Fit Earlier Prior own M n term ty f key d F w s
          poly [(0,amount)] cl ds limits G St v g tau b lo hi c k prefix
          rho held mem cmd J End Path Low Away Ty Input Fresh Index Valid Width Model After _ Item _ _ _ _ _).
        -- split;[exact Room|]. split;[constructor;[exact Index|constructor]|right].
           split;[split;[exact (proj1 Reads F_values_ ltac:(discriminate) ltac:(discriminate))|
                         exact (proj1 Reads F_divisions_ ltac:(discriminate) ltac:(discriminate))]|].
           destruct Keys as (Empty & Divs & Known). exact (conj Empty (conj Divs (Known prefix Reads))).
        -- constructor;constructor.
        -- split;[split;[unfold fits_index;cbn;lia|exact Wide]|exact I].
        -- exact (conj Neg I).
        -- exact (wrapped_save_bound open_case i init es z a own M n F w s amount _ ds limits G St v d key
             prefix _ (fun H => proj2 H) Reads Keys).
Qed.

Definition saved_factor_caller i init es z a (first : bool) own n F N ys x :=
  caller_read_at (Nat.pred fuel_bound) i init es z a own n F N ys x
    (fun _ _ R pre _ _ => exists start ds limits G B,
      (if first then NativeUnrTableSingleReturn.clear_fields i init a start else saved_fields i init a start) /\
      through_calls i init start pre (cache_put a) /\ recorded_cache i init es z a R pre /\
      NativeKernelLinear.builder_at R a ds limits G fuel_bound B /\
      Linear.sdivs B = [] /\ variable_guard i init es z a (Linear.svarmap B) start /\
      (if first then NativeUnrTablePathCoverage.cache_room 0 B else cache_space B) /\
      LinearCanonical.increasing ys /\ rows_fit ys /\ fits_wide x).

Lemma saved_wrap_caller : forall (first : bool) i init es z a own n F U N d key ys x w s t dest,
  calling (snd z) = Some dest -> value_frame a n F U ->
  NativeKernelLinearMembers.moved a U N -> key < d -> key <> a ->
  fetch U (at_cell key) = Some (enc_typed w s t) ->
  NativeKernelLinearValues.key_fits (w,s,t) -> Syntax.int_ty_ok w s = true ->
  fst (Normalize.read w s t) <> [] ->
  Linear.single (fst (Normalize.read w s t)) (snd (Normalize.read w s t)) = None ->
  LinearCanonical.increasing ys ->
  forall start ds limits G B,
  (if first then NativeUnrTableSingleReturn.clear_fields i init a start else saved_fields i init a start) ->
  read_exit_from start i init es z a own n F N ys x d key ->
  NativeKernelLinear.builder_at N a ds limits G (Nat.pred fuel_bound) B ->
  Linear.svalues B = [] -> Linear.sdivs B = [] -> variable_guard i init es z a (Linear.svarmap B) start ->
  0 < List.length (Linear.svars B) -> Linear.bounded (List.length (Linear.svars B)) (Linear.mkE ys x) ->
  LinearConsistency.wraps B (Linear.mkE ys x) -> rows_fit ys -> fits_wide x ->
  saved_factor_caller i init es z a first own n F N ys x.
Proof.
  intros * End Frame Move Low Away Key Typed Valid Terms Many Order
    start ds limits G B Clear Read Model Empty Divs Vars Count Bound Wrap Fit Wide.
  refine (read_to_caller_at start (Nat.pred fuel_bound) _ _ _ _ _ _ _ _ _ _ _ _ d key _
    (Nat.le_refl _) End (value_frame_moved _ _ _ _ _ Frame Move)
    (NativeKernelLinearConstraints.builder_level _ _ _ _ _ _ _ Model) Read _).
  intros f w' s' t' k K L R Stack Heap Apart Update pre who tick Returned Flow Cache.
  assert (KeyN : fetch N (at_cell key) = Some (enc_typed w s t)).
  { destruct Move as [cl ->]. unfold fetch. rewrite NativeCxxHeapLogic.lookup_update_other.
    - exact Key.
    - exact Away. }
  assert (Desc : LinearConsistency.described B w s t (Linear.mkE ys x)).
  { split;[exact Bound|].
    destruct (fst (Normalize.read w s t)) as [|p ps] eqn:Shape;[contradiction|].
    rewrite Many. now right. }
  exists start,ds,limits,G,(Linear.with_value B w s t (Linear.mkE ys x)).
  split;[exact Clear|]. split;[exact Flow|]. split;[exact Cache|]. split.
  - refine (Update _ _ _ _ _ _ _ _ Model Low KeyN Typed _ Fit Wide Desc Valid).
    split;[exact Order|split;reflexivity].
  - split;[exact Divs|]. split;[exact Vars|].
    split;[|exact (conj Order (conj Fit Wide))].
    enough (Space : NativeUnrTablePathCoverage.cache_room 0 (Linear.with_value B w s t (Linear.mkE ys x))).
    { destruct first;[exact Space|exact (uncharged_space _ Space)]. }
    unfold NativeUnrTablePathCoverage.cache_room. cbn [Linear.with_value Linear.svalues Linear.svars].
    rewrite Empty. cbn [List.app List.length]. lia.
Qed.

Lemma repeated_wrap_delivery : forall (open_case : Prop) i init es z a own M n F w s ps x ds limits G St v d key
    (poly : Normalize.poly) prefix state dest,
  calling (snd z) = Some dest -> value_frame a n F M -> save_input a d key M w s ->
  Syntax.int_ty_ok w s = true -> loop_key open_case M key w s poly ->
  LinearCanonical.increasing ps -> wrap_retained open_case i init es z a prefix ps St ->
  wrap_delivery (fun N ys x => open_case \/ saved_factor_caller i init es z a false own n F N ys x)
    (cache_write i init es z state a /\ open_case) i init es z a own M n F w s ps x ds limits G St v d key
    (terms_only i init prefix).
Proof.
  intros * End Frame Input Valid [Open|(Many & t & Read & Typed & Key)] Inc
    (_ & EarlierKeys & Status) N Move Model Fit Wide Seen;[now left|].
  destruct Seen as [[_ Open]|(start & Flow & Exit)];[now left|].
  destruct Status as [Open|(Fields & Empty & Divs & Vars)];[now left|right].
  destruct (saved_fields_through _ _ _ _ _ _ _ _ Fields Vars Flow) as [Safe Known].
  assert (Apart : key <> a).
  { destruct Input as (_ & _ & ds0 & limits0 & G0 & B & t0 & Base & _).
    intro Eq. subst key. destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Base) as [fields Get].
    rewrite Key in Get. discriminate. }
  set (ix := List.length (Linear.svars St)).
  set (var := Linear.mkV Linear.RWrap w s v (Linear.mkE ps x)).
  assert (Size : Linear.svars (wrapped_state St w s v (Linear.mkE ps x)) = Linear.svars St ++ [var])
    by (destruct w;reflexivity).
  apply Forall_map in EarlierKeys.
  assert (Order : LinearCanonical.increasing (ps ++ [(ix,neg_mod w)])).
  { refine (proj2 (proj2 (NativeKernelLinearSteps.rows_beyond ps ix (neg_mod w) Inc _))).
    apply every_forall. exact EarlierKeys. }
  refine (saved_wrap_caller false _ _ _ _ _ _ _ _ _ _ d key _ _ w s t _ End Frame Move
    (proj1 Input) Apart Key Typed Valid _ _ Order start ds limits G _ Safe Exit Model _ _ _ _ _ _ Fit Wide).
  - rewrite Read. intro Bad. rewrite Bad in Many. cbn in Many. lia.
  - rewrite Read. destruct (fst poly) as [|p [|q more]];try (cbn in Many;lia). destruct p. reflexivity.
  - destruct w;exact Empty.
  - destruct w;exact Divs.
  - destruct w;exact Known.
  - rewrite Size,length_app. cbn. lia.
  - unfold Linear.bounded. rewrite Size,length_app. cbn [Linear.eterms List.length].
    apply Forall_app. split.
    + refine (Forall_impl _ _ EarlierKeys). intros [idx cf] Bound. cbn in Bound |- *. lia.
    + constructor;[cbn;unfold ix;lia|constructor].
  - exists ix,(neg_mod w),var. split;[apply in_or_app;right;now left|].
    split;[|reflexivity]. rewrite Size. unfold ix. rewrite nth_error_app2 by lia. now rewrite Nat.sub_diag.
Qed.

Definition finite_caller_for (complete : NativeCxxLogic.heap -> list (nat * Z) -> Z -> Prop)
    (stop : Prop -> Prop) open_case i init es z state a own M n F w (poly : Normalize.poly) ps :=
  (exists clock, prior_tree i init es clock) \/ (cache_write i init es z state a /\ open_case) \/
  stop (exists tau N c msg,
      (msg = NativeUnrTablePathMove.full_message \/ msg = constant_message \/ msg = overflow_text) /\
    value_released i init es z a own n F M tau N c (Normal (diagnostic_value msg))) \/
  exists N ix, NativeKernelLinearMembers.moved a M N /\ 0 < ix /\ fits_index ix /\
    caller_read i init es z a own n F N (ps ++ [(ix,neg_mod w)]) (Linear.centered w (snd poly)) /\
    complete N (ps ++ [(ix,neg_mod w)]) (Linear.centered w (snd poly)).

Definition finite_caller_by := finite_caller_for (fun _ _ _ => True).
Definition finite_caller := finite_caller_by (fun P => P).

Lemma finite_to_caller_with : forall (finish : NativeCxxLogic.heap -> list (nat * Z) -> Z -> Prop)
    (open_case : Prop) prefix_rows i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall own M n term ty f key d F w s poly ps rho held mem cmd J,
  let dest := at_host i rho held mem cmd J in
  calling (snd z) = Some dest -> declaration_path i init es z (src held mem) a -> a < d -> root ty <> a ->
  fetch M ty = Some (type_value w s) -> value_frame a n F M -> save_input a d key M w s ->
  gathered_at prefix_rows a M w s poly (List.length (fst poly)) ps ->
  wrap_exit_rows open_case i init es z a own M n term ty f key d F w s poly ps ->
  (forall prefix ds limits G St v, LinearCanonical.increasing ps ->
    wrap_retained open_case i init es z a prefix ps St ->
    wrap_delivery finish (cache_write i init es z (src held mem) a /\ open_case)
      i init es z a own M n F w s ps (Linear.centered w (snd poly)) ds limits G St v d key
      (terms_only i init prefix)) ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  finite_caller_for finish (fun P => P) open_case i init es z (src held mem) a own M n F w poly ps.
Proof.
  intros finish open_case prefix_rows. intros * Ready Ow Fit Earlier Prior. intros * End Path Low Away Ty Frame Input
    (ds0 & limits0 & G0 & St0 & ts & Base & _ & _ & Gather)
    [(tau & N & c & Released)|(cl & tau & b & lo & hi & c & ds & limits & G & St & v & g & k &
      Fresh & Index & Valid & Width & Model & After & prefix & Retained & Item)] Deliver.
  { right;right;right;left. exists tau,N,c,NativeUnrTablePathMove.full_message.
    split;[now left|exact Released]. }
  destruct (NativeKernelLinearValueModel.gathered_keeps _ _ _ _
              (NativeUnrTableFreshTerms.constraints_only prefix_rows) _ _ _
    (proj1 NativeUnrTablePathCoverage.accounted_empty) _ _ _ _ Gather) as (_ & _ & Pairs).
  destruct Gather as (_ & Inc & Perm & Fits).
  assert (NegRows : every (fun r => fits_wide (snd r * -1)) ps).
  { - assert (All : Forall (fun r => fits_wide (snd r * -1)) ts).
      { clear - Pairs Width. induction Pairs as [|m r ms rs [_ E] Rest IH];[constructor|].
        constructor;[rewrite E;apply (proj2 (centered_bounds w _ Width))|exact IH]. }
      apply every_forall. rewrite Forall_forall in *. intros r InR.
      exact (All r (Permutation.Permutation_in _ Perm InR)). }
  destruct (finished_limits open_case _ _ _ _ _ Ready Ow Fit Earlier Prior own M n term ty f key d F w s
    poly ps cl ds limits G St v g tau b lo hi c k prefix rho held mem cmd J End Path Low Away Ty Input
    Fresh Index Valid Width Model After Retained Item Inc Fits NegRows finish (Deliver prefix ds limits G St v Inc Retained))
    as [Done|[Lost|(N & Moved & [Error|(gen & j & Pos & FitJ & Saved & Returned)])]].
  - now left.
  - right;now left.
  - destruct Error as (picks & clk & r & Kind & Paid & Past).
    right;right;right;left. exists picks,N,clk,r. split;[exact Kind|].
    exact (prepared_to_caller _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Frame Moved Paid Past).
  - destruct (save_to_caller _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End
      (value_frame_moved _ _ _ _ _ Frame Moved) Saved) as [Write|Return].
    + right;right;now left.
    + right;right;right;right. exists N,j. exact (conj Moved (conj Pos (conj FitJ (conj Return Returned)))).
Qed.

Lemma finite_to_caller : forall (open_case : Prop) prefix_rows i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall own M n term ty f key d F w s poly ps rho held mem cmd J,
  let dest := at_host i rho held mem cmd J in
  calling (snd z) = Some dest -> declaration_path i init es z (src held mem) a -> a < d -> root ty <> a ->
  fetch M ty = Some (type_value w s) -> value_frame a n F M -> save_input a d key M w s ->
  gathered_at prefix_rows a M w s poly (List.length (fst poly)) ps ->
  wrap_exit_rows open_case i init es z a own M n term ty f key d F w s poly ps ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  finite_caller open_case i init es z (src held mem) a own M n F w poly ps.
Proof.
  intros open_case prefix_rows. intros * Ready Ow Fit Earlier Prior. intros * End Path Low Away Ty Frame Input Gather Scan.
  exact (finite_to_caller_with (fun _ _ _ => True) open_case prefix_rows _ _ _ _ _ Ready Ow Fit Earlier Prior
    own M n term ty f key d F w s poly ps rho held mem cmd J End Path Low Away Ty Frame Input Gather Scan
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => I)).
Qed.

Definition loop_delivered_for (bounded : NativeCxxLogic.heap -> list (nat * Z) -> Z -> Prop) (returned : NativeCxxLogic.heap -> list (nat * Z) -> Prop -> Prop)
    (stop : Prop -> Prop) open_case prefix_rows i init es z state a own M n F w s poly term ty f key d :=
  loop_observed stop open_case prefix_rows (fun _ _ P => P) (fun _ P => P) i init es z state a own M n F w s poly term ty f key d /\
  exists U, NativeKernelLinearMembers.moved a M U /\ save_input a d key U w s /\
    loop_observed stop open_case prefix_rows (fun _ rows P => returned U rows P /\
      (w <> 0 -> wrap_exit_rows open_case i init es z a own U n term ty f key d F w s poly rows /\
                 finite_caller_for bounded stop open_case i init es z state a own U n F w poly rows))
      (fun j P => selection_stop_by stop i init es z a own n F U w s poly j /\ P)
      i init es z state a own U n F w s poly term ty f key d.

Definition loop_delivered_by stop open_case prefix_rows i init es z state a own M n F :=
  loop_delivered_for (fun N ys x => open_case \/ saved_factor_caller i init es z a false own n F N ys x)
    (fun _ _ P => P) stop open_case prefix_rows i init es z state a own M n F.
Definition loop_delivered := loop_delivered_by (fun P => P).

Lemma loop_to_caller : forall (open_case : Prop) prefix_rows i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall own M n F w s poly term ty f key d,
  value_frame a n F M -> save_input a d key M w s ->
  NativeUnrTableFreshTerms.normalized_slot f M -> a < d -> root ty <> a ->
  fetch M ty = Some (type_value w s) -> Syntax.int_ty_ok w s = true ->
  (exists t, Normalize.read w s t = poly) -> NativeKernelLinear.polynomial_fits w s poly ->
  forall remaining j g rows c, S j + remaining = List.length (fst poly) ->
  loop_key open_case M key w s poly ->
  next_factor_by (current_variables open_case i init es z a M) prefix_rows i init es z a own M n F w s poly j g rows term ty f key d
    (term_locations d (S j) remaining) c ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  loop_delivered open_case prefix_rows i init es z (src held mem) a own M n F w s poly term ty f key d.
Proof.
  intros open_case prefix_rows. intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Frame Input Norm Low Away Ty Valid Read Poly.
  intros * Size KeyInfo Next.
  destruct (loop_after_rows open_case prefix_rows i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path
    own M n F w s poly term ty f key d Frame Input Norm Low Away Ty Valid Read Poly remaining j g rows c Size KeyInfo Next)
    as [Done|[Original (U & Move & InU & Outcome)]];[now left|].
  destruct Outcome as [Bad|[Stopped|(tau & clock & gen & ps & Gather & Exact & Return & Wrap)]].
  - right. split;[exact Original|]. exists U. split;[exact Move|]. split;[exact InU|]. now left.
  - right. split;[exact Original|]. exists U. split;[exact Move|]. split;[exact InU|]. right;now left.
  - assert (Reach : row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
      (w <> 0 -> finite_caller_for (fun N ys x => open_case \/ saved_factor_caller i init es z a false own n F N ys x)
        (fun P => P) open_case i init es z (src held mem) a own U n F w poly ps)).
    { destruct (Nat.eq_dec w 0) as [->|NZ];[right;contradiction|].
      assert (TyU : fetch U ty = Some (type_value w s)).
      { destruct Move as [cl ->]. unfold fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Away.
        exact Ty. }
      assert (KeyU : loop_key open_case U key w s poly).
      { destruct KeyInfo as [Open|(Many & t & Eq & Typed & Key)];[now left|right].
        split;[exact Many|]. exists t. split;[exact Eq|]. split;[exact Typed|].
        assert (Apart : key <> a).
        { destruct Input as (_ & _ & ds & limits & G & B & t0 & Base & _).
          intro Same. subst key. destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Base) as [fields Get].
          rewrite Key in Get. discriminate. }
        destruct Move as [cl ->]. unfold fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Apart. exact Key. }
      pose proof (value_frame_moved _ _ _ _ _ Frame Move) as FrameU.
      destruct (finite_to_caller_with (fun N ys x => open_case \/ saved_factor_caller i init es z a false own n F N ys x)
        open_case prefix_rows _ _ _ _ _ Ready Ow Fit Earlier Prior own U n term ty f key d F w s poly ps
        rho held mem op J End Path Low Away TyU FrameU InU Gather (Wrap NZ)
        (fun prefix ds limits G St v => repeated_wrap_delivery open_case _ _ _ _ _ _ _ _ _ _ _ _ _
           ds limits G St v d key poly prefix (src held mem) _ End FrameU InU Valid KeyU))
        as [Done|Exit];[now left|right;intros _;exact Exit]. }
    destruct Reach as [Done|Exit];[now left|].
    right. split;[exact Original|]. exists U. split;[exact Move|]. split;[exact InU|].
    right;right. exists tau,clock,gen,ps.
    exact (conj Gather (conj Exact (conj Return (fun NZ => conj (Wrap NZ) (Exit NZ))))).
Qed.

From CppL Require NativeKernelLinearVariable LinearConsistency.

Lemma direct_first_values : forall prefix_rows a M w s poly rows parts cf ms,
  gathered_at prefix_rows a M w s poly 1 rows ->
  fst poly = (parts,cf)::ms -> branch w s parts = Direct ->
  fetch M (cache_field a) = Some (map_value T_values []) /\
  exists ds limits G, NativeKernelLinear.builder_at M a ds limits G (Nat.pred fuel_bound)
    (NativeKernelLinearVariable.variable_registered (NativeUnrTableFreshTerms.constraints_only prefix_rows)
      w s (Normalize.rfactors w s parts)).
Proof.
  intros * (ds & limits & G & U & ts & Model & _ & _ & [l Run] & _) Start Plain.
  specialize (Run (S l) (Nat.le_succ_diag_r _)). rewrite Start in Run.
  cbn [firstn Linear.each_var] in Run.
  set (B := NativeUnrTableFreshTerms.constraints_only prefix_rows) in *.
  set (reg := NativeKernelLinearVariable.variable_registered B w s (Normalize.rfactors w s parts)).
  enough (Eq : Linear.variable (NativeKernelInterface.signature_of ds) (NativeKernelInterface.body_of ds)
      G (S (max_term_depth limits)) (S l) B w s parts = Some (reg,0)).
  { rewrite Eq in Run. injection Run as <- _. split.
    - apply (no_saved_values _ _ _ _ _ _ _ Model). unfold reg. destruct w;reflexivity.
    - exists ds,limits,G. exact Model. }
  rewrite (NativeKernelLinearVariable.variable_new_model _ _ _ _ _ B w s parts _ eq_refl eq_refl).
  unfold reg. destruct parts as [|t [|u fs]];[reflexivity| |reflexivity].
  cbn [Normalize.rfactors Normalize.rmul].
  destruct t as [| | |op w' s' args| | | |];try reflexivity.
  cbn [branch] in Plain.
  destruct (Nat.eqb w' w && Bool.eqb s' s) eqn:Same.
  - destruct op;destruct args as [|x [|y [|b rest]]];try reflexivity;
      cbn [Linear.is_division andb] in Plain |- *;try discriminate;now rewrite ?Same.
  - destruct op;destruct args as [|x [|y [|b rest]]];try reflexivity;
      cbn [Linear.is_division andb];now rewrite ?Same.
Qed.

Lemma direct_description : forall prefix_rows w sign t poly d parts cf ms route amount,
  let reg := NativeKernelLinearVariable.variable_registered
    (NativeUnrTableFreshTerms.constraints_only prefix_rows) w sign (Normalize.rfactors w sign parts) in
  let x := factor_constant poly w route in
  Normalize.read w sign t = poly -> fst poly = (parts,cf)::ms ->
  route = first_route poly d -> amount = operand_amount route w (first_coefficient poly) ->
  (route = None \/ (route = Some [] /\ w = 0)) ->
  NativeKernelLinear.polynomial_fits w sign poly ->
  rows_fit [(0,Linear.centered w (first_coefficient poly))] ->
  expr_same [(0,amount)] x (Linear.mkE [(0,amount)] x) /\
  rows_fit [(0,amount)] /\ fits_wide x /\
  LinearConsistency.described reg w sign t (Linear.mkE [(0,amount)] x).
Proof.
  intros * Read First Route Amount One Fit Rows.
  assert (Bound : List.length (Linear.svars reg) = 1) by (unfold reg;destruct w;reflexivity).
  assert (OK : Linear.bounded (List.length (Linear.svars reg)) (Linear.mkE [(0,amount)] x)).
  { rewrite Bound. constructor;[exact (le_n 1)|constructor]. }
  unfold first_route in Route.
  destruct One as [->|[-> ->]].
  - destruct (Linear.single (fst poly) (snd poly)) as [fs|] eqn:Shape;[|discriminate].
    change (amount = 1%Z) in Amount. subst amount.
    split;[exact (NativeKernelLinearVariable.evar_same 0)|].
    split;[apply NativeKernelLinearVariable.evar_rows_fit;unfold fits_index;cbn;lia|].
    split;[unfold x,factor_constant,fits_wide;lia|].
    split;[exact OK|]. rewrite Read.
    destruct (NativeKernelLinearValueModel.single_shape _ _ _ Shape) as [Only Zero].
    rewrite First in Only. assert (fs = parts) by congruence. subst fs.
    rewrite First in Shape |- *. cbv beta iota zeta.
    lazymatch goal with |- context [Linear.single ?terms ?c] =>
      assert (Eq : Linear.single terms c = Some parts) by exact Shape; rewrite Eq end.
    exists 0. split;[|reflexivity].
    change (Linear.find_var (Linear.svarmap reg) w sign (Normalize.rfactors w sign parts) = Some 0).
    assert (Vars : Linear.svarmap reg = [(w,sign,Normalize.rfactors w sign parts,0)])
      by (unfold reg;destruct w;reflexivity).
    rewrite Vars. cbn [Linear.find_var]. now rewrite LinearConsistency.key_eqb_refl.
  - destruct (Linear.single (fst poly) (snd poly)) as [fs|] eqn:Shape;[discriminate|].
    split;[split;[repeat constructor|split;reflexivity]|].
    split;[rewrite Amount;exact Rows|]. split;[exact (proj1 (proj2 Fit))|].
    split;[exact OK|]. rewrite Read. rewrite First in Shape |- *. cbv beta iota zeta.
    lazymatch goal with |- context [Linear.single ?terms ?c] =>
      assert (Eq : Linear.single terms c = None) by exact Shape; rewrite Eq end. now left.
Qed.

Definition direct_saved prefix_rows i init es z a sign own M n F w poly route amount parts :=
  let reg := NativeKernelLinearVariable.variable_registered
    (NativeUnrTableFreshTerms.constraints_only prefix_rows) w sign (Normalize.rfactors w sign parts) in
  let rows := [(0,amount)] in let x := factor_constant poly w route in
  caller_read_at (Nat.pred fuel_bound) i init es z a own n F M rows x
    (fun _ _ R pre _ _ => exists start d key ds limits G t,
      NativeUnrTableSingleReturn.clear_fields i init a start /\
      through_calls i init start pre (cache_put a) /\ recorded_cache i init es z a R pre /\
      Normalize.read w sign t = poly /\ fetch M (at_cell key) = Some (enc_typed w sign t) /\
      NativeKernelLinear.builder_at M a ds limits G (Nat.pred fuel_bound) reg /\
      rows_fit rows /\ fits_wide x /\ saved_model a M d key rows x (Nat.pred fuel_bound) fuel_bound R /\
      NativeKernelLinear.builder_at R a ds limits G fuel_bound
        (Linear.with_value reg w sign t (Linear.mkE rows x))).

Definition delivered_progress_for (keep : slot_history) open_case prefix_rows i init es z state a sign term ty f key d own M n F w poly route c amount :=
  progress_with prefix_rows (fun _ _ _ _ _ _ _ =>
    loop_delivered open_case prefix_rows i init es z state a own M n F w sign poly term ty f key d)
    i init es z state a own M n F w poly route c amount /\
  keep n F M /\
  (forall parts cf ms, fst poly = (parts,cf)::ms -> branch w sign parts = Direct ->
    route = None \/ (route = Some [] /\ w = 0) ->
    direct_saved prefix_rows i init es z a sign own M n F w poly route amount parts).

Definition delivered_progress := delivered_progress_for (fun _ _ _ => True).

Definition wrap_failure (keep : slot_history) (stop : Prop -> Prop) i init es z a own :=
  forall U n F N rho tick msg, keep n F U ->
    NativeKernelLinearMembers.moved a U N -> NativeKernelLinear.level_at N a (Nat.pred fuel_bound) ->
    past_result i init es z rho own (fun v => prepared_exit n (CReturn v)) F (State N tick)
      (Normal (diagnostic_value msg)) ->
    forall P : Prop, P -> stop P.

Definition wrapped_caller i init es z a := saved_factor_caller i init es z a true.

Lemma repeated_caller : forall i init es z a own n F M d key s poly rows,
  loop_saved False i init es z a own n F M d key s poly rows ->
  saved_factor_caller i init es z a false own n F M rows (snd poly).
Proof.
  intros * (f & w & sign & value & k & J & L & picks & H & c & R & Low & High & Stack & Heap &
    Move & Level & Retain & Rows & pre & Here & Given & start & Flow & Cache & Update &
    [Bad|(ds & limits & G & St & t & ts & Read & Key & Model & Same & Built & Fields & Divs & Vars & Empty & Fits)]);
    [contradiction|].
  exists f,w,sign,value,k,J,L,picks,H,c,R. do 8 (split;[assumption|]).
  exists pre. split;[exact Here|]. split;[exact Given|].
  exists start,ds,limits,G,(Linear.with_value St 0 s t (Linear.mkE ts (snd poly))).
  split;[exact Fields|]. split;[exact Flow|]. split;[exact Cache|]. split;[exact Built|].
  split;[exact Divs|]. split;[exact Vars|]. split;[|exact (conj (proj1 Same) Fits)].
  exists 1. split;[|vm_compute;discriminate].
  unfold NativeUnrTablePathCoverage.cache_room. cbn [Linear.with_value Linear.svalues Linear.svars].
  rewrite Empty. cbn [List.app List.length]. lia.
Qed.

Lemma wrapped_to_caller : forall i init es z a own n F U N d key ys x w s t dest,
  calling (snd z) = Some dest -> value_frame a n F U ->
  NativeKernelLinearMembers.moved a U N -> key < d -> key <> a ->
  fetch U (at_cell key) = Some (enc_typed w s t) ->
  NativeKernelLinearValues.key_fits (w,s,t) -> Syntax.int_ty_ok w s = true ->
  fst (Normalize.read w s t) <> [] ->
  Linear.single (fst (Normalize.read w s t)) (snd (Normalize.read w s t)) = None ->
  LinearCanonical.increasing ys ->
  wrapped_save i init es z a own n F d key N ys x ->
  wrapped_caller i init es z a own n F N ys x.
Proof.
  intros * End Frame Move Low Away Key Typed Valid Terms Many Order
    (start & ds & limits & G & B & Clear & Read & Model & (Empty & Divs & Vars) & Count & Bound & Wrap & Fit & Wide).
  exact (saved_wrap_caller true _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Frame Move Low Away Key
    Typed Valid Terms Many Order start ds limits G B Clear Read Model Empty Divs (Vars start Clear)
    Count Bound Wrap Fit Wide).
Qed.

Definition registered_cache_with (keep : slot_history) (stop : Prop -> Prop) (open_case : Prop) i init es z a state own U n term ty f key d F w s poly amount :=
  wrapped_cache i init es z a own U n term ty f key d F w s poly amount /\
  wrap_request_by (wrap_room open_case i init es z a) i init es z a own U n term ty f key d F w s poly amount /\
  wrap_received_by (wrap_room open_case i init es z a) i init es z a own U n term ty f key d F w s poly amount /\
  fits_wide amount /\ wrap_scan_by (wrap_room open_case i init es z a) i init es z a own U n term ty f key d F w s poly amount /\
  wrap_rows_with (cache_write i init es z state a /\ open_case)
    (fun N ys x => (cache_write i init es z state a /\ open_case) \/ (caller_read i init es z a own n F N ys x /\
      (open_case \/ (keep n F U /\ (Linear.single (fst poly) (snd poly) = None ->
        wrapped_caller i init es z a own n F N ys x)))))
    (fun N rho c r => stop (value_released i init es z a own n F U rho N c r))
    i init es z state a own U n term ty f key d F w s poly [(0,amount)].

Definition registered_cache := registered_cache_with (fun _ _ _ => True) (fun P => P).

Lemma index_registered_for : forall (keep : slot_history) (stop : Prop -> Prop) (open_case : Prop) prefix_rows i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall tau own k K ty n w s parts,
  wrap_failure keep stop i init es z a own ->
  framed_site_for keep prefix_rows i init es a n k K ty w s parts ->
  ((branch w s parts = Direct /\
    (forall pre, NativeUnrTableSingleReturn.clear_fields i init a pre ->
      variable_guard i init es z a (Linear.svarmap (NativeKernelLinearVariable.variable_registered
        (NativeUnrTableFreshTerms.constraints_only prefix_rows) w s (Normalize.rfactors w s parts))) pre)) \/
    open_case) ->
  forall r base c res, index_result i init es z a tau own k K r base ty w s parts n c res ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  cache_after_index (fun _ _ _ _ => False) (delivered_progress_for keep open_case prefix_rows i init es z (src held mem) a s) i init es z (src held mem) a (registered_cache_with keep stop open_case i init es z a (src held mem)) tau own k K ty w s parts res.
Proof.
  intros keep stop open_case prefix_rows. intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Stop Site Registered budget initial_heap tick0 res Selection.
  pose (access := fun poly count F d j addr U =>
    save_input a d j U w s /\ registered_factor a U /\ (read_slot a w s j poly count F addr U /\ keep count F U) /\
    gathered_at prefix_rows a U w s poly 1 [(0,Linear.centered w (first_coefficient poly))] /\
    exists cf ms, fst poly = (parts,cf)::ms).
  destruct (index_progress prefix_rows _ _ _ _ Ready Ow Fit Earlier Prior a tau own k K ty n w s parts rho held mem op J End (proj1 Site)
    (fun j poly count F addr U => read_slot a w s j poly count F addr U /\ keep count F U) access
    (or_intror (conj Site (fun cf ms _ _ _ _ _ _ _ Saved Reg Norm Step =>
      conj Saved (conj Reg (conj Norm (conj Step (ex_intro _ cf (ex_intro _ ms eq_refl)))))))) budget initial_heap tick0 res Selection)
    as [Done|Later];[now left|].
  refine (written_index i init es z a Ready Ow Fit Earlier Prior tau own k K ty w s parts
    rho held mem op J End Path access (fun _ _ _ _ => False) (delivered_progress_for keep open_case prefix_rows i init es z (src held mem) a s)
    (registered_cache_with keep stop open_case i init es z a (src held mem)) (fun _ _ _ _ _ _ _ H => proj1 H) _ _ _ res Later).
  { intros poly count F d j addr U Grant.
    exact (no_scalar_raised _ _ _ _ Ready Ow Fit Earlier _ _ _ _ _ End). }
  { intros picks U count term addr key d F poly route clock amount
      (Input & _ & (((Norm & Frame) & (t & PolyRead & Typed & Key)) & History) & Step & cf0 & ms0 & First) Low Away Ty Valid Poly Route Amount Save.
    assert (Read : exists u, Normalize.read w s u = poly) by (exists t;exact PolyRead).
    assert (Continued : row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
        progress_with prefix_rows (fun _ _ _ _ _ _ _ =>
          loop_delivered open_case prefix_rows i init es z (src held mem) a own U count F w s poly term ty addr key d)
          i init es z (src held mem) a own U count F w poly route clock amount).
    { refine (progress_or prefix_rows i init es z Ready Ow Fit Earlier Prior (src held mem) a picks own U count
      term ty addr key d F w s poly route clock amount (at_host i rho held mem op J)
      End Frame Input Norm Low Away Ty Valid Read Route Amount Step _ _ _ Save).
    intros ps -> Next.
    assert (Size : 1 < List.length (fst poly)).
    { destruct Next as (pre & data & site & tau0 & h & suffix & fs & cf & _ & _ & _ & _ & _ & Pos & _).
      apply nth_error_Some. rewrite Pos. discriminate. }
    refine (loop_to_caller open_case prefix_rows i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path
      own U count F w s poly term ty addr key d Frame Input Norm Low Away Ty Valid Read Poly
      (List.length (skipn 2 (fst poly))) 1 1 [(0,amount)] (S clock)
      ltac:(rewrite skipn_length;lia) (or_intror (conj Size (ex_intro _ t (conj PolyRead (conj Typed Key))))) _).
    eapply next_factor_keep;[|exact Next]. intros pre Clear.
    destruct Registered as [[DirectCase Variables]|Open];[right|now left].
    destruct (direct_first_values _ _ _ _ _ _ _ _ _ _ Step First DirectCase)
      as (Empty & ds & limits & G & Current).
    split;[exact (variable_guard_at _ _ _ _ _ _ _ _ _ _ _ _ Current (Variables pre Clear))|].
    split;[exact (proj1 Clear F_values_ ltac:(discriminate) ltac:(discriminate))|].
    split;[exact Empty|]. split;[exact (proj1 Clear F_divisions_ ltac:(discriminate) ltac:(discriminate))|].
    apply (proj2 (empty_division_model _ _ _ _ _ _ _ Current)). destruct w;reflexivity. }
    destruct Continued as [Done|Completed];[now left|right]. split;[exact Completed|].
    split;[exact History|]. intros fs cf ms Pos DirectCase Single.
    destruct (direct_first_values _ _ _ _ _ _ _ _ _ _ Step Pos DirectCase)
      as (Empty & ds & limits & G & Model).
    pose proof (proj1 (proj1 Completed)) as Paid.
    unfold cache_exit in Save. rewrite Paid in Save.
    assert (Stored : after_save i init es z a (src held mem) own U term ty count addr key d F w s poly
        [(0,amount)] (factor_constant poly w route)).
    { destruct Single as [->|[-> ->]];exact Save. }
    destruct Stored as [[[Written Nonempty] _]|(start & Clear & Ended & Level & _)].
    { exfalso. exact (Nonempty Empty). }
    destruct Step as (ds0 & L0 & G0 & St & ts & _ & _ & _ & _ & _ & _ & Rows).
    destruct (direct_description prefix_rows w s t poly d fs cf ms route amount
      PolyRead Pos Route Amount Single Poly Rows) as (Same & Fits & Wide & Desc).
    refine (read_to_caller_at start (Nat.pred fuel_bound) _ _ _ _ _ _ _ _ _ _ _ _ d key _
      (Nat.le_refl _) End Frame Level Ended _).
    intros f' w' s' t' k' K' L R Stack Heap Move Update pre who tick Returned Flow Cache.
    exists start,d,key,ds,limits,G,t.
    split;[exact Clear|]. split;[exact Flow|]. split;[exact Cache|].
    split;[exact PolyRead|]. split;[exact Key|]. split;[exact Model|].
    split;[exact Fits|]. split;[exact Wide|]. split;[exact Update|].
    exact (Update _ _ _ _ _ _ _ _ Model (proj1 Input) Key Typed Same Fits Wide Desc Valid). }
  intros U count term addr key d F poly amount (Input & Reg & (((Norm & Frame) & (t & PolyRead & Typed & Key)) & History) & Step & head & ms & First)
    Low Other Read Valid Width Wide [cf Centered] Item.
  pose proof (proj1 (proj2 Input)) as Small.
  destruct (wrap_in_run i init es z Ready Ow Fit Earlier Prior a own U count term ty addr key d F w s
    poly amount rho held mem op J End Low Small Read Valid Width Wide Reg Item)
    as [Now|After];[now left|].
  assert (Kept : exists ds limits G St,
      NativeKernelLinear.builder_at U a ds limits G (Nat.pred fuel_bound) St /\
      0 < List.length (Linear.svars St) /\ wrap_room open_case i init es z a St).
  { destruct Registered as [[DirectCase Vars]|Open].
    - destruct (direct_first_values _ _ _ _ _ _ _ _ _ _ Step First DirectCase)
        as (_ & ds & limits & G & Builder).
      exists ds,limits,G. eexists. split;[exact Builder|]. split;[destruct w;exact (le_n 1)|].
      split;[destruct w;change (0 <= 2);lia|]. right.
      split;[destruct w;reflexivity|]. split;[destruct w;reflexivity|exact Vars].
    - destruct (registered_with_room _ _ _ _ _ _ Input Reg)
        as (ds & limits & G & St & Builder & Index & Room).
      exists ds,limits,G,St. exact (conj Builder (conj Index (conj Room (or_introl Open)))). }
  destruct (register_from (wrap_room open_case i init es z a) i init es z Ready Ow Fit Earlier Prior a own U count term ty addr key d F w s
    poly amount rho held mem op J End Low Small Read Other Valid Width Kept Norm After)
    as [Now|Write];[now left|].
  pose proof (wrap_reply_from (wrap_room open_case i init es z a) i init es z Ready Ow Fit Earlier Prior a own U count term ty addr key d F w s
    poly amount (at_host i rho held mem op J) End Low Write) as Bound.
  destruct (scan_wrap_from (wrap_room open_case i init es z a) i init es z Ready Ow Fit Earlier Prior a own U count term ty addr key d F w s
    poly amount rho held mem op J End Small Read Other Valid Width Bound) as [Now|Scan];[now left|].
  subst amount.
  destruct (scan_exit open_case _ _ _ _ _ Ready Ow Fit Earlier Prior own U count term ty addr key d F w s poly cf
    rho held mem op J End Path Low Other Read Input Scan) as [Now|Exit];[now left|].
  right. split;[exact (conj Item After)|]. split;[exact Write|]. split;[exact Bound|].
  split;[exact Wide|]. split;[exact Scan|].
  destruct Exit as [Pending|(N & Moved & [Error|(gen & ix & Index & ValidIndex & Saved & Details)])].
  - now left.
  - right. exists N. split;[exact Moved|]. left.
    destruct Error as (picks & clk & r & Kind & Paid & Past).
    exists picks,clk,r. split;[exact Kind|]. split;[|exact Past].
    refine (Stop U count F N picks clk r History Moved Paid Past _ _).
    exact (prepared_to_caller _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Frame Moved Paid Past).
  - right. exists N. split;[exact Moved|]. right. exists gen,ix.
    split;[exact Index|]. split;[exact ValidIndex|]. split;[exact Saved|].
    destruct (save_to_caller _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End
      (value_frame_moved _ _ _ _ _ Frame Moved) Saved) as [Lost|Caller];[now left|right].
    split;[exact Caller|]. destruct Details as [Open|Details];[now left|right].
    split;[exact History|]. intro Many.
    assert (Apart : key <> a).
    { destruct Input as (_ & _ & ds & limits & G & B & t0 & Model & _).
      intro Eq. subst key. destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as [fields Get].
      rewrite Key in Get. discriminate. }
    refine (wrapped_to_caller _ _ _ _ _ _ _ _ _ _ _ _ _ _ w s t _ End Frame Moved (proj1 Input)
      Apart Key Typed Valid _ _ _ Details).
    + rewrite PolyRead,First. discriminate.
    + now rewrite PolyRead.
    + constructor;[constructor;constructor|constructor;[exact Index|constructor]].
Qed.

Lemma index_registered : forall (open_case : Prop) prefix_rows i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall tau own k K ty n w s parts,
  framed_site prefix_rows i init es a n k K ty w s parts ->
  ((branch w s parts = Direct /\
    (forall pre, NativeUnrTableSingleReturn.clear_fields i init a pre ->
      variable_guard i init es z a (Linear.svarmap (NativeKernelLinearVariable.variable_registered
        (NativeUnrTableFreshTerms.constraints_only prefix_rows) w s (Normalize.rfactors w s parts))) pre)) \/
    open_case) ->
  forall r base c res, index_result i init es z a tau own k K r base ty w s parts n c res ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  cache_after_index (fun _ _ _ _ => False) (delivered_progress open_case prefix_rows i init es z (src held mem) a s) i init es z (src held mem) a (registered_cache open_case i init es z a (src held mem)) tau own k K ty w s parts res.
Proof.
  intros open_case prefix_rows i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path
    tau own k K ty n w s parts.
  refine (index_registered_for (fun _ _ _ => True) (fun P => P) open_case prefix_rows i init es z a
    Ready Ow Fit Earlier Prior rho held mem op J End Path tau own k K ty n w s parts _).
  unfold wrap_failure. intros. assumption.
Qed.

Lemma selection_registered : forall prefix_rows i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall tau own k K ty q n f idx b sf cv result yes no w s parts M T,
  framed_site prefix_rows i init es a n k K ty w s parts ->
  after_selection i init es z a tau own k K ty q n f idx b sf cv result yes no w s parts M T ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  cache_selection_at (fun _ _ _ _ => False) (delivered_progress True prefix_rows i init es z (src held mem) a s) i init es z (src held mem) a (registered_cache True i init es z a (src held mem)) tau own k K ty w s parts.
Proof.
  intros prefix_rows. intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Site
    [_ (r & base & L & _ & _ & _ & _ & _ & [(c & res & _ & Returned)|[Other _]])].
  2: { right. now left. }
  destruct (index_registered True prefix_rows _ _ _ _ _ Ready Ow Fit Earlier Prior rho held mem op J End Path
    tau own k K ty n w s parts Site (or_intror I) r base c res Returned)
    as [Done|Later];[now left|right;right;now exists res].
Qed.

Definition after_wrap_registration prefix_rows i init es z state a :=
  registration_result (fun tau own k K ty w s parts =>
    cache_selection_at (fun _ _ _ _ => False) (delivered_progress True prefix_rows i init es z state a s)
      i init es z state a (registered_cache True i init es z a state) tau own k K ty w s parts) i init es z a.
