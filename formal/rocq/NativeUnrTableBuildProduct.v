From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableLogic NativeUnrTableSearch
  NativeUnrTablePicks NativeUnrTablePickedHost NativeUnrTableRangeSteps NativeUnrTableBuilder NativeUnrTableBirth
  NativeUnrTableArguments NativeUnrTableClientPath NativeUnrTableRegistrationConstrain
  NativeUnrTablePathStep NativeUnrTableBuildPrefix.
From CppL Require NativeUnrSource NativeUnrRun NativeUnrMarks NativeUnrBufferEndpoint NativeUnrBufferHost
  NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees Linear.
Import BodySteps ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class
  NativeUnrMarks.table_entry NativeUnrMarks.given_here.
From CppL Require Import NativeUnrTableBuildProposition NativeUnrTableBuildEqualityInputs
  NativeUnrTableBuildValue NativeUnrTableBuildLinks NativeUnrTableBuildOperand NativeUnrTableBuildRunFinish
  NativeUnrTableBuildEmpty NativeUnrTableBuildText NativeUnrTableSubtractText NativeUnrTableValueLookup
  NativeUnrTableRegistrationNext NativeUnrTablePathRanges NativeUnrTablePathCoverage NativeUnrTablePathRepeat
  NativeUnrTableBuildPrefixFlow NativeUnrTableRegistrationInput.
From CppL Require NativeUnrTableStack NativeKernelLinearMembers Syntax.
Local Abbreviation charged := NativeUnrTableStack.charged.
From CppL Require Import NativeUnrTableBuildFactOperands NativeUnrTableBuildFactReturn
  NativeUnrTableBuildEntry NativeUnrTableBuildRemainder NativeUnrTablePathConvertText NativeUnrTableRegistrationBound.
From CppL Require Import NativeUnrTableBuildNormalPair NativeUnrTablePathGuard NativeUnrTablePathReturn.
From CppL Require NativeUnrBufferStack.
Local Abbreviation actual_plan i := (turn (actual i)).
From CppL Require Import NativeUnrTableBuildTruthTests NativeUnrTableBuildNormalCompare NativeUnrTableBuildFactCompare
  NativeUnrTableBuildNormalized NativeUnrTableBuildDiffer NativeUnrTableBuildQuotient
  NativeUnrTableTree NativeUnrTablePathEqualityCall.
From CppL Require NativeKernelLiteral.
From CppL Require Import NativeUnrTableBuildTruthCall NativeUnrTableRegistrationConstrain.
From CppL Require NativeKernelCheckRefinement NativeKernelSizes.
Local Opaque NativeCxxInteger.convert.
From CppL Require Import NativeUnrTableBuildTruthEntry NativeUnrTableIndexGuard NativeUnrTableBuildBoundsReturn.

From CppL Require Import NativeUnrTableBuildSameSign NativeUnrTableBuildLiteral
  NativeUnrTableBuildOperands NativeUnrTableStaticProductEntry NativeUnrTableStaticProductFailure
  NativeUnrTableStaticProductRanges NativeUnrTableBuildUnbounded NativeUnrTableBuildWrapTools
  NativeUnrTableScaleMultiply.
From CppL Require NativeKernelLinearTruth NativeKernelLinearValues.

Definition corner_result (ok : bool) := if ok then CNext else CReturn (product_answer false).
Definition corners_done E M n (body : prog control) :=
  exists ok c, n <= c /\ forall k K,
    passage E [] (Running (body k) K (State M n)) (Running (k (corner_result ok)) K (State M c)).
Definition corner_slot env (name : string) idx := (name,LObj (RInt (KI 128)) (at_cell idx))::env.
Definition corner_body env body := run_statement product_kind None env body (fun _ => done CNext).
Definition corner_heap M (n : nat) x := (n,Cell 0 (V_wide x))::M.
Definition run_extremes env name body x y :=
  NativeUnrSource.range_over (RVal (VInit [V_wide x;V_wide y]))
    (fun p => NativeUnrSource.declare kernel_names kernel_layout NativeUnrRun.kernel_marks division_scope
       (TyConst (TyName "Wide" [])) name (RLoc p) env (fun scope => corner_body scope body)).

Lemma both_extremes : forall E M n env name body x y,
  NativeCxxLogic.below n M -> fits_wide x -> fits_wide y ->
  (forall N m z, NativeCxxLogic.extends M N -> NativeCxxLogic.below m N -> fits_wide z ->
    corners_done E (corner_heap N m z) (S m) (corner_body (corner_slot env name m) body)) ->
  corners_done E M n (run_extremes env name body x y).
Proof.
  intros * Below X Y Step.
  set (N := (n,Cell 0 (VVec RAny [V_wide x;V_wide y]))::M).
  assert (Ext : NativeCxxLogic.extends M N).
  { eapply NativeCxxLogic.extends_cons;[apply NativeCxxLogic.extends_refl|exact Below|lia]. }
  assert (Low : NativeCxxLogic.below (S n) N).
  { apply NativeCxxLogic.below_cons;[eapply NativeCxxLogic.below_later;[exact Below|lia]|lia]. }
  destruct (Step N (S n) x Ext Low X) as (first & f & After & L).
  destruct (Step N f y Ext (NativeCxxLogic.below_later _ f _ Low ltac:(lia)) Y) as (last & d & End & R).
  exists (first && last),(if first then d else f). split;[destruct first;lia|]. intros k K.
  expose_source. apply pass_begin. expose_source.
  eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  eapply pass_part;[exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)|reflexivity|expose_source].
  eapply pass_load with (v:=V_wide x);
    [cbn [born memory];unfold fetch;cbn [root at_cell next];rewrite NativeCxxHeapLogic.lookup_cons_eq;reflexivity
    |reflexivity|reflexivity|expose_source].
  rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind x) X)).
  apply pass_begin. cbn [born memory next].
  lazymatch goal with |- passage _ _ (Running (?cmd ?after) ?stack _) _ =>
    eapply (passage_join E [] _ _ [] _ (L after stack))
  end.
  destruct first.
  2: { expose_source. do 2 apply pass_leave. apply resting. }
  expose_source. apply pass_leave. expose_source.
  eapply pass_load with (v:=V_wide y);
    [cbn [born memory];unfold fetch;cbn [root at_cell next];unfold N;
     rewrite NativeCxxHeapLogic.lookup_cons_eq;reflexivity|reflexivity|reflexivity|expose_source].
  rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind y) Y)).
  apply pass_begin. cbn [born memory next].
  lazymatch goal with |- passage _ _ (Running (?cmd ?after) ?stack _) _ =>
    eapply (passage_join E [] _ _ [] _ (R after stack))
  end.
  destruct last;expose_source;do 2 apply pass_leave;apply resting.
Qed.

Definition inner_check := Eval vm_compute in match after_right_range with
  SSeq _ (SSeq (SForRange _ _ _ inner) _) => inner | _ => SSkip end.
Definition corner_check := Eval vm_compute in match inner_check with
  SBlock (SForRange _ _ _ inner) => inner | _ => SSkip end.
Lemma test_corner : forall E M n a p l r f d i j x y w s,
  let env := corner_slot (corner_slot (product_right a p l r f d) "a" i) "b" j in
  NativeCxxLogic.below n M ->
  fetch M (at_cell i) = Some (V_wide x) -> fetch M (at_cell j) = Some (V_wide y) ->
  fetch M (NativeCxxValue.member p F_type) = Some (type_value w s) ->
  Syntax.int_ty_ok w s = true -> fits_wide x -> fits_wide y ->
  corners_done E M n (corner_body env corner_check).
Proof.
  intros * Below Left Right Ty Ok X Y.
  set (z := (x*y)%Z).
  set (c := S (S (S (S (S n))))).
  set (prod := NativeCxxInteger.convert (KI 128) z).
  set (N := corner_heap M n prod).
  assert (Ext : forall val, NativeCxxLogic.extends M (corner_heap M n val)).
  { intros val. eapply NativeCxxLogic.extends_cons;[apply NativeCxxLogic.extends_refl|exact Below|lia]. }
  pose proof (@multiply_local ClientOnly E M (S (S n)) n x y
    (NativeCxxLogic.below_later _ (S (S n)) _ Below ltac:(lia)) ltac:(lia) X Y) as Mul.
  assert (Limits : forall stamp, table_path E 430 [RLoc (NativeCxxValue.member p F_type)] (State N stamp) []
        (State N stamp) (Normal (RVal (V_wide (Semantics.min_int w s)))) /\
      table_path E 431 [RLoc (NativeCxxValue.member p F_type)] (State N stamp) []
        (State N stamp) (Normal (RVal (V_wide (Semantics.max_int w s))))).
  { intro stamp. exact (factor_bounds E (State N stamp) _ _ _ (NativeCxxLogic.fetch_extends _ _ _ _ Ty (Ext prod)) Ok). }
  set (low := (NativeCxxInteger.convert (KI 128) prod <?
               NativeCxxInteger.convert (KI 128) (Semantics.min_int w s))%Z).
  set (high := (NativeCxxInteger.convert (KI 128) (Semantics.max_int w s) <?
                NativeCxxInteger.convert (KI 128) prod)%Z).
  set (safe := NativeCxxInteger.in_kind (KI 128) (x*y)).
  exists (safe && negb low && negb high),(if safe then (if low then S c else S (S c)) else c).
  split;[unfold c;destruct safe,low;lia|]. intros k K.
  expose_source. apply pass_begin. expose_source.
  eapply product_order with (p:=at_cell i) (q:=at_cell j) (out:=at_cell n) (x:=x) (y:=y).
  1-3: intro;reflexivity.
  - exact (NativeCxxLogic.fetch_extends _ _ _ _ Left (Ext 0%Z)).
  - exact (NativeCxxLogic.fetch_extends _ _ _ _ Right (Ext 0%Z)).
  - exact X.
  - exact Y.
  - lazymatch goal with |- passage _ _ (Running (?cmd ?after) ?stack _) _ =>
      eapply (passage_join E [] _ _ [] _ (Mul after stack))
    end. cbn [ends]. expose_source.
    fold safe. destruct safe;expose_source.
    2: { apply pass_leave. apply resting. }
    eapply two_inputs with (v:=RLoc (at_cell n)) (w:=RVal (V_wide (Semantics.min_int w s))).
    + intros h J. apply resting.
    + intros h J. expose_source. apply pass_remember. expose_source.
      eapply (passage_join E [] _ _ [] _ (proj1 (Limits (S c)) _ _)).
      cbn [ends]. expose_source. apply pass_unchanged;[reflexivity|apply resting].
    + expose_source. eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
      change (Z.max 128 128) with 128%Z. fold z. fold prod. fold low. destruct low;expose_source.
      { apply pass_leave. apply resting. }
      eapply two_inputs with (v:=RLoc (at_cell n)) (w:=RVal (V_wide (Semantics.max_int w s))).
      * intros h J. apply resting.
      * intros h J. expose_source. apply pass_remember. expose_source.
        eapply (passage_join E [] _ _ [] _ (proj2 (Limits (S (S c))) _ _)).
        cbn [ends]. expose_source. apply pass_unchanged;[reflexivity|apply resting].
      * expose_source. eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
        change (Z.max 128 128) with 128%Z. fold z. fold prod. fold high.
        destruct high;expose_source;apply pass_leave;apply resting.
Qed.

Local Ltac range_field Mark Src Cell n x :=
  rewrite Mark;expose_source;
  do 2 (eapply pass_load;[exact Src|reflexivity|reflexivity|expose_source]);
  eapply pass_part;[exact Cell|reflexivity|expose_source];
  eapply pass_load with (v:=V_wide x);
  [cbn [memory];unfold fetch;change (root _) with n;rewrite Cell;reflexivity|reflexivity|reflexivity|expose_source].

Lemma inner_corners : forall E M n a p l r f d i x y0 y1 w s,
  let env := corner_slot (product_right a p l r f d) "a" i in
  NativeCxxLogic.below n M -> fetch M (at_cell i) = Some (V_wide x) ->
  lookup d M = Some (Cell 0 (range_cell (Some (y0,y1)))) ->
  fetch M (NativeCxxValue.member p F_type) = Some (type_value w s) ->
  Syntax.int_ty_ok w s = true -> fits_wide x -> fits_wide y0 -> fits_wide y1 ->
  corners_done E M n (corner_body env inner_check).
Proof.
  intros * Below Left RF Ty Ok X Y0 Y1.
  assert (Right : fetch M (at_cell d) = Some (range_cell (Some (y0,y1))))
    by exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ RF).
  assert (MarkR : NativeUnrMarks.iterator_here NativeUnrRun.kernel_marks division_scope
    (EId "right" []) = false) by (vm_compute;reflexivity).
  assert (TableR : NativeUnrMarks.table_here NativeUnrRun.kernel_marks division_scope
    (EList [EArrow (EId "right" []) "first";EArrow (EId "right" []) "second"]) = false)
    by (vm_compute;reflexivity).
  assert (Inner : corners_done E M n (run_extremes env "b" corner_check y0 y1)).
  { apply both_extremes;[exact Below|exact Y0|exact Y1|].
    intros N j y Ext Low Y.
    assert (More : NativeCxxLogic.extends M (corner_heap N j y)).
    { eapply (NativeCxxLogic.extends_cons _ _ _ _ j);[exact Ext| |lia].
      intros ix slot At. exact (Low ix slot (Ext ix slot At)). }
    apply (test_corner E _ (S j) a p l r f d i j x y w s).
    - apply NativeCxxLogic.below_cons;[eapply NativeCxxLogic.below_later;[exact Low|lia]|lia].
    - exact (NativeCxxLogic.fetch_extends _ _ _ _ Left More).
    - apply (NativeCxxLogic.fetch_here _ _ _ [] _).
    - exact (NativeCxxLogic.fetch_extends _ _ _ _ Ty More).
    - exact Ok.
    - exact X.
    - exact Y. }
  destruct Inner as (flag & clock & Later & Run).
  exists flag,clock. split;[exact Later|]. intros k K. expose_source.
  range_field MarkR Right RF d y0. range_field MarkR Right RF d y1.
  rewrite TableR.
  lazymatch goal with |- passage _ _ (Running (?cmd ?after) ?stack _) _ =>
    eapply (passage_join E [] _ _ [] _ (Run after stack))
  end.
  destruct flag;apply resting.
Qed.

Lemma checked_corners : forall E M a p l r f d lhs x rhs y w s lo hi k K,
  let N := range_heap (held_sub r rhs y (held_sub l lhs x M)) f d lo hi in
  let F := Automatic d::Automatic f::Automatic r::result_stack l k K in
  NativeCxxLogic.below (S d) N ->
  l < r -> r < f -> f < d ->
  fetch M (NativeCxxValue.member p F_type) = Some (type_value w s) -> root p < l ->
  Syntax.int_ty_ok w s = true -> fits_range lo -> fits_range hi ->
  exists b c, passage E [] (Running (check_ranges a p l r f d) F (State N (S d)))
    (Running (k (product_answer b)) K (State M c)).
Proof.
  intros * Below L R D Ty Back Ok Low High.
  assert (Left : fetch N (at_cell f) = Some (range_cell lo)).
  { unfold N,range_heap. rewrite NativeCxxLogic.fetch_there by (cbn;lia).
    apply (NativeCxxLogic.fetch_here _ _ _ [] _). }
  assert (Right : fetch N (at_cell d) = Some (range_cell hi))
    by apply (NativeCxxLogic.fetch_here _ _ _ [] _).
  destruct lo as [[x0 x1]|],hi as [[y0 y1]|].
  2-4: exists false,(S d);expose_source;
    eapply pass_load;[exact Left|reflexivity|reflexivity|expose_source].
  2: eapply pass_load;[exact Right|reflexivity|reflexivity|expose_source].
  2-4: do 4 apply pass_leave;step_control;apply resting.
  assert (MarkL : NativeUnrMarks.iterator_here NativeUnrRun.kernel_marks division_scope
    (EId "left" []) = false) by (vm_compute;reflexivity).
  assert (LF : lookup f N = Some (Cell 0 (range_cell (Some (x0,x1))))).
  { unfold N,range_heap. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
  assert (RF : lookup d N = Some (Cell 0 (range_cell (Some (y0,y1))))) by apply NativeCxxHeapLogic.lookup_cons_eq.
  assert (TableL : NativeUnrMarks.table_here NativeUnrRun.kernel_marks division_scope
    (EList [EArrow (EId "left" []) "first";EArrow (EId "left" []) "second"]) = false)
    by (vm_compute;reflexivity).
  destruct (Low x0 x1 eq_refl) as (X0 & X1).
  destruct (High y0 y1 eq_refl) as (Y0 & Y1).
  assert (TypeOf : fetch N (NativeCxxValue.member p F_type) = Some (type_value w s)).
  { unfold N,range_heap,held_sub. do 4 rewrite NativeCxxLogic.fetch_there by (cbn;lia). exact Ty. }
  assert (Outer : corners_done E N (S d) (run_extremes (product_right a p l r f d) "a" inner_check x0 x1)).
  { apply both_extremes;[exact Below|exact X0|exact X1|].
    intros Q i v Ext Small V.
    assert (More : NativeCxxLogic.extends N (corner_heap Q i v)).
    { eapply (NativeCxxLogic.extends_cons _ _ _ _ i);[exact Ext| |lia].
      intros ix slot At. exact (Small ix slot (Ext ix slot At)). }
    apply (inner_corners E _ (S i) a p l r f d i v y0 y1 w s).
    - apply NativeCxxLogic.below_cons;[eapply NativeCxxLogic.below_later;[exact Small|lia]|lia].
    - apply (NativeCxxLogic.fetch_here _ _ _ [] _).
    - exact (More _ _ RF).
    - exact (NativeCxxLogic.fetch_extends _ _ _ _ TypeOf More).
    - exact Ok.
    - exact V.
    - exact Y0.
    - exact Y1. }
  destruct Outer as (flag & clock & Later & Run).
  exists flag,clock. expose_source.
  eapply pass_load;[exact Left|reflexivity|reflexivity|expose_source].
  eapply pass_load;[exact Right|reflexivity|reflexivity|expose_source].
  range_field MarkL Left LF f x0. range_field MarkL Left LF f x1.
  rewrite TableL.
  lazymatch goal with |- passage _ _ (Running (?cmd ?after) ?stack _) _ =>
    eapply (passage_join E [] _ _ [] _ (Run after stack))
  end.
  destruct flag;expose_source;do 4 apply pass_leave;step_control;apply resting.
Qed.

Theorem product_invoked : forall i sigma own h k K M n a p ds limits G r St x y w s
    slot gen cq gq xc xg rc rg extra original u v,
  let cmd := product_start a p k in let site := (sigma,Running cmd K (State M n)) in
  let first := at_host i sigma own h cmd K in
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  builder_links a M slot gen cq gq xc xg rc rg ->
  accounted St -> cache_room extra St -> (Z.of_nat (extra + 1) <= 3 * 2 ^ 63)%Z ->
  fetch M p = Some (NativeKernelLinear.enc_prim Syntax.MulFits w s [x;y]) -> root p <> a ->
  NativeKernelTrees.term_fits x -> NativeKernelTrees.term_fits y -> Syntax.int_ty_ok w s = true ->
  consistent original ->
  NativeKernelLinear.eventually (fun j => NativeKernelLinear.operands ds limits G j original x y w s) (St,(u,v)) ->
  exists plan hist tau held R f result,
    let dest := (tau,ends k K (State R f) result) in
    let final := response_point (actual i) tau own held k K result 0 in
    copy_walk (actual i) first hist final /\ through_call i site (table_reply i plan) hist dest /\
    client_at i final dest /\ charged (actual i) result (requests hist) /\ NativeKernelLinearMembers.moved a M R /\
    (fit_error (RInt KBool) result \/
     (exists flag, result = Normal (product_answer flag)) /\
     NativeKernelLinear.builder_at R a ds limits G r St /\ builder_links a R slot gen cq gq xc xg rc rg).
Proof.
  intros * Ow Fit At Builder Links Acc Room Bound Prim Away X Y Ok Init First.
  destruct (fit_pair i sigma own h k K M n true a p Syntax.MulFits ds limits G r St x y w s
    slot gen cq gq xc xg rc rg extra ltac:(reflexivity) Ow Fit At Builder Links Acc Room Bound Prim Away X Y
    (NativeKernelLinearValues.int_ty_ok_width _ _ Ok))
    as [(plan & hist & tau & held & R & pos & f & prior & Walk & Run & Seen & Paid & Move & Error)|
        (plan & hist & tau & held & R & l & f & lhs & z & rhs & t & U & ex & ey & Walk & Run & Seen &
         Early & Late & Move & Model & Kept & Good & Space & _ & Left & Right & Both)].
  - destruct (product_failed i plan tau own k K R a p pos f prior held site hist Error Run Seen Paid)
      as (tail & events & top & d & result & Path & Cost & Calls & Back & Charge & _ & Exit).
    exists plan,(hist ++ tail),tau,top,R,d,result. split.
    + eapply copy_join;[exact Walk|]. apply followed_copy. exists events. now split.
    + split;[exact Calls|]. split;[exact Back|]. split;[exact Charge|]. split;[exact Move|]. now left.
  - destruct (NativeKernelLinearTruth.operands_repeated _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init Ok First Both)
      as (Same & _). subst U.
    pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
    pose proof (NativeCxxLogic.fetch_root _ _ _ _ Prim Low) as Below.
    assert (Under : NativeCxxLogic.below l R).
    { destruct Move as [cl ->]. apply NativeCxxHeapLogic.below_update.
      eapply NativeCxxLogic.below_later;[exact Low|lia]. }
    assert (Ty : fetch R (NativeCxxValue.member p F_type) = Some (type_value w s)).
    { destruct Move as [cl ->]. unfold fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Away.
      exact (proj1 (primitive_parts _ _ _ _ _ _ _ Prim)). }
    pose proof Kept as (D & m & vt & B & tree & C & mc & ct & A & ma & atree & _ & _ & _ & _ & _ & Range).
    destruct Left as (Rows & Wide & full & slotL & leaf & Table & Stored).
    destruct Right as (Terms & Size & more & slotR & branch & Other & Saved).
    destruct (product_ranges i plan tau own (State R l) A ma 0 0 rc rg atree R a p l f lhs z rhs t ds limits G r St
      (result_stack l k K) full slotL 0 leaf more slotR 0 branch Model Range Under Late
      Table Stored Rows Wide Other Saved Terms Size)
      as (j & d & lo & hi & Before & After & Lo & Hi & Ranges).
    destruct (Ranges held Seen) as (es & events & live & Path & Cost & Free & Trace & Current).
    destruct (checked_corners (actual i) R a p l f j d lhs z rhs t w s lo hi k K
      (running_below _ _ _ _ _ _ _ _ Current) Late ltac:(lia) ltac:(lia) Ty ltac:(lia) Ok Lo Hi)
      as (flag & clock & Check).
    destruct (reads_client i plan tau own _ _ _ _ _ _ Check live Current)
      as (qs & steps & top & End & No & Price & Final & Back).
    exists plan,((hist ++ es) ++ qs),tau,top,R,clock,(Normal (product_answer flag)).
    split.
    + eapply copy_join;[|apply followed_copy;exists steps;exact (conj End (eq_trans Price (eq_sym No)))].
      eapply copy_join;[exact Walk|]. apply followed_copy. exists events. exact (conj Path (eq_trans Free (eq_sym Cost))).
    + split.
      { apply keep_course;[|intros [Lost|Lost];discriminate Lost].
        eapply course_app;[|exact (proj1 Final)]. eapply course_app;[exact (proj1 Run)|exact (proj1 Trace)]. }
      split;[exact Back|]. split;[intros e Bad;discriminate Bad|]. split;[exact Move|].
      right. split;[now exists flag|]. exact (conj Model Kept).
Qed.
