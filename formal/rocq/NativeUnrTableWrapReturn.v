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
    [Lost|(pre & [r node] & post & out & live & result & gen & Split & Before & Keep & Back & At & Donor & Target & Served)].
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
    as (start & u & tail & final & Cut1 & Beg1 & Tail1 & Back1 & At1 & Kept & Given).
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
    exists R, stored_terms R f ps /\
      constraint_response i init es z a b (held_sub d rs u M) rs (u + Semantics.min_int w s)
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
  destruct (lower_finish_rows _ _ _ _ Ready Ow Fit Earlier Prior M d tau own a (at_cell f) ty w s k J t R
    key val more (x * -1)%Z rho held mem cmd K End Low Width Rows Valid Safe Read) as [Done|Finish];[now left|].
  right;right. rewrite Decision,<- Eq. exists R. split;[exact Donor|].
  refine (constraint_in_run _ _ _ _ a _ _ _ _ _ _ tau own _ _ _ R _ Ready Ow Fit Earlier Prior End _ _ Finish).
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
  destruct Post as (R & Donor & Constraint).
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
  destruct (bounds_rows _ _ _ _ Ready Ow Fit Earlier Prior a M f ty w s d tau own k J R
    g 0 v [(ix,neg_mod w)] x rs (x * -1)%Z rho held mem cmd K End
    (NativeCxxLogic.below_later c d M Low ltac:(unfold d,product_clock;lia)) Early Apart Field Ty Width
    Donor Safe (proj1 (centered_bounds w value Width)) Small Order Constraint) as [Done|Bound].
  - now left.
  - right;right. now rewrite Decision.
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
      wrap_continues i b J K ret k /\
      (fits_wide amount -> negative_product i init es z a L c (S d) ty k J amount [(ix,neg_mod w)] tau own g /\
       after_first_product i init es z a L c (S d) ty k J amount ix (neg_mod w) [] tau own g /\
        last_in_range i init es z a L c (S d) ty k J amount ix w tau own g /\
         returned_in_range i init es z a L c (S d) ty k J amount ix w tau own g x /\
         constrained_range i init es z a L c (S d) ty k J amount ix w s tau own g x /\
         bounded_range i init es z a L c (S d) ty k J amount ix w s tau own g x).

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
    assert (Turn : row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
       (fits_wide amount -> negative_product i init es z a L c (S d) ty k K amount [(ix,neg_mod w)] tau own g /\
        after_first_product i init es z a L c (S d) ty k K amount ix (neg_mod w) [] tau own g /\
        last_in_range i init es z a L c (S d) ty k K amount ix w tau own g /\
         returned_in_range i init es z a L c (S d) ty k K amount ix w tau own g x /\
         constrained_range i init es z a L c (S d) ty k K amount ix w s tau own g x /\
         bounded_range i init es z a L c (S d) ty k K amount ix w s tau own g x)).
    { destruct (NativeCxxInteger.in_kind (KI 128) amount) eqn:Bound.
      - destruct (scaled_in_run _ _ _ _ Ready Ow Fit Earlier Prior a L c (S d) ty k K amount
          [(ix,neg_mod w)] tau own g rho held mem cmd J End
          (proj1 (NativeKernelLinear.wide_in_kind amount) Bound) Item) as [Done|Product];[now left|].
        destruct (product_in_range _ _ _ _ Ready Ow Fit Earlier Prior a L c (S d) ty k K amount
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
    exact (conj Model (conj Item (conj After Paid))).
Qed.

Definition registered_cache i init es z a own U n term ty f key d F w s poly amount :=
  wrapped_cache i init es z a own U n term ty f key d F w s poly amount /\
  wrap_request i init es z a own U n term ty f key d F w s poly amount /\
  wrap_received i init es z a own U n term ty f key d F w s poly amount /\
  fits_wide amount /\ wrap_scan i init es z a own U n term ty f key d F w s poly amount.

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
  right. exact (conj (conj Item After) (conj Write (conj Bound (conj Wide Scan)))).
Qed.

Definition after_wrap_registration i init es z state a :=
  registration_result (cache_selection_with i init es z state a (registered_cache i init es z a)) i init es z a.
