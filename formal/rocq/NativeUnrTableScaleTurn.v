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
From CppL Require Import NativeUnrTableNaturalInsert NativeUnrTableScaleMultiply NativeUnrTableScaleProduct.
From CppL Require NativeUnrTablePathWrapTerm.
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
Local Abbreviation charged := NativeUnrTableStack.charged.

Lemma finish_with_rows : forall (P : list (nat * Z) -> Prop) i u sigma own K a M k cq gq ret origin initial
    full t keys g rs final f ctl (r : ending rv) es fs,
  let next := fun _ : rv => ret ctl in
  let target := (sigma,ends next K (State (working a M g rs k) f) r) in
  let at_end := response_point (actual i) sigma own final next K r 0 in
  natural_table T_terms full cq gq t keys -> rows t = enc_terms rs -> rows_fit rs ->
  step_result (Normal ctl) -> (forall v, r = Normal v -> ctl = CNext -> P rs) ->
  charged (actual i) r (requests es) ->
  physical_path initial fs at_end -> requests fs = requests es ->
  through_call i origin (table_reply i u) es target -> client_at i at_end target ->
  result_for (rows_on_next P) i u sigma own K a M k cq gq ret origin initial.
Proof.
  intros * Table Rows Fit Step Progress Charged Walk Cost Run Back.
  exists es,fs,final,f,full,t,keys,g,rs.
  destruct r as [v|e].
  - exists (Normal ctl). split; [exact Table|]. split; [exact Rows|]. split; [exact Fit|].
    split; [split;[exact Step|intros Same;injection Same as Eq;exact (Progress v eq_refl Eq)]|].
    split; [intros err Bad; discriminate|].
    exact (conj Walk (conj Cost (conj Run Back))).
  - exists (Thrown e). split; [exact Table|]. split; [exact Rows|]. split; [exact Fit|].
    split; [split;[exact I|intros Bad;discriminate Bad]|].
    split; [intros err Bad; injection Bad as <-; apply (Charged e eq_refl)|].
    exact (conj Walk (conj Cost (conj Run Back))).
Qed.

Lemma finish_product : forall i u sigma own K a M k cq gq ret origin initial
    full t keys g rs final f ctl (r : ending rv) es fs,
  let next := fun _ : rv => ret ctl in
  let target := (sigma,ends next K (State (working a M g rs k) f) r) in
  let at_end := response_point (actual i) sigma own final next K r 0 in
  natural_table T_terms full cq gq t keys -> rows t = enc_terms rs -> rows_fit rs ->
  step_result (Normal ctl) -> charged (actual i) r (requests es) ->
  physical_path initial fs at_end -> requests fs = requests es ->
  through_call i origin (table_reply i u) es target -> client_at i at_end target ->
  result_ready i u sigma own K a M k cq gq ret origin initial.
Proof.
  intros * Table Rows Fit Step Charged Walk Cost Run Back.
  apply (result_plain (fun _ => True)).
  exact (finish_with_rows _ i u sigma own K a M k cq gq ret origin initial full t keys g rs final f ctl
    r es fs Table Rows Fit Step (fun _ _ _ => I) Charged Walk Cost Run Back).
Qed.

(* Enter the actual #137 segment with the donor key and the product
   lvalue. The temporary is removed on both exits of the call. *)
Definition fresh_product (gq : nat) (rs : list (nat * Z)) ix z ys :=
  gq = 0 -> every (fun r => fst r < ix) rs -> ys = rs ++ [(ix,z)].

Lemma store_product_rows : forall i u sigma own h K M c full cq gq t keys g rs
    a donor ret ix z k,
  let N := working a M g rs k in
  let L := product_memory N c z in
  let d := product_clock c in let F := Automatic c :: K in
  let cmd := put_product a donor c ret in
  let start := (sigma,Running cmd F (State L d)) in
  let initial := at_host i sigma own h cmd F in
  natural_table T_terms full cq gq t keys -> rows t = enc_terms rs -> rows_fit rs ->
  root (result_terms a) <> c ->
  fetch L (variable_field donor) = Some (V_index ix) -> fits_index ix -> fits_wide z ->
  client_at i initial start ->
  result_for (rows_on_next (fresh_product gq rs ix z)) i u sigma own K a M k cq gq ret start initial.
Proof.
  intros i u sigma own h K M c [C D [B m] op part] cq gq t keys g rs
    a donor ret ix z k N L d F cmd start initial Table Rows Fit Other Key V Zok At.
  pose proof (natural_blocks _ _ (HStore (State [] d) (State L d) (State B m) op part) _ _ _ _
    eq_refl Table) as Ready.
  assert (Map : map_at T_terms (rows t) g (State L d) (result_terms a)).
  { rewrite Rows. destruct (working_map a M g rs k d) as (v & Here & Rest).
    exists v. split; [|exact Rest]. cbn [memory]. unfold L,product_memory.
    rewrite NativeCxxHeapLogic.lookup_cons_ne by exact Other. exact Here. }
  assert (Own : own_object (result_terms a))
    by (split; [reflexivity|constructor; [eexists; reflexivity|constructor]]).
  assert (Arg : insert_arguments T_terms L 137 [RLoc (at_cell c)] (V_wide z) (V_wide z)).
  { apply EmplaceLocal; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|exact (simple_wide _ Zok)]. }
  destruct (insert_segment i u (State L d) T_terms sigma own h (drop_product ret) F L d B m op part cq
    gq t keys g (result_terms a) (variable_field donor) ix 137 _ _ _ Ready Map Own Key V Arg
    (wide_coerces _ Zok) At)
    as (out & physical & es & body & ns & saved & U & f & r & tree & names & g' &
        Segment & Safe & Same & Agree & Autos & Later & Op & Asked & Clock & Time & Cost &
        Through & Back & Tbl & Last & Store & Run & Put & Text).
  destruct (inserted_terms _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ready Rows Fit V Zok Put Tbl)
    as (ys & Written & Values).
  pose proof (product_saved _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Other Store Last Written) as Shape.
  rewrite Shape in Through,Back.
  set (R := working a M g' ys k).
  assert (Pop : passage (actual i) []
    (ends (drop_product ret) F (State (product_memory R c z) f) r)
    (ends (fun _ => ret CNext) K (State R f) r)).
  { destruct r; [apply pass_leave|apply pass_drop]; apply resting. }
  destruct (response_progress i start es u sigma own (at_clock saved f) (drop_product ret) F
    (product_memory R c z) f r (fun _ => ret CNext) K (State R f) r [] Through Back Pop)
    as (more & tail & final & No & Free & Walk & Trace & Linked).
  refine (finish_with_rows _ i u sigma own K a M k cq gq ret start initial out tree names g' ys final f CNext r
    (es ++ more) (_ ++ tail) Tbl Written Values I _ _ (physical_join _ _ _ _ _
      (physical_member _ _ _ _ _ Segment) (physical_client _ _ _ Walk)) _ Trace Linked).
  - intros answer Eq _ -> Below. subst r.
    assert (Earlier : Forall (fun n => n < ix) (map fst rs))
      by (rewrite Forall_map;now apply every_forall).
    assert (Names : keys = map fst rs).
    { pose proof (terms_indexed _ _ Rows) as Correct.
      pose proof (proj1 (proj1 (proj2 (proj2 (proj2 Ready))))) as Actual.
      unfold indexed in Correct,Actual. rewrite Actual in Correct.
      clear - Correct. remember (map fst rs) as ns0. clear Heqns0. revert ns0 Correct.
      induction keys as [|v ks IH]; intros [|w ws] Correct; try discriminate; [reflexivity|].
      injection Correct as Eq1 Tail. apply Nat2Z.inj in Eq1. now rewrite Eq1,(IH _ Tail). }
    subst keys.
    destruct (NativeUnrTablePathWrapTerm.reduced_append _ _ _ _ rs _ _ _ _ _ _ _ _
      (proj1 (proj2 (proj2 Ready))) (proj1 (proj2 (proj2 Tbl))) Rows Earlier Agree Put)
        as (_ & _ & Actual).
    apply terms_inj. rewrite <- Written. exact Actual.
  - unfold requests. rewrite flat_map_app. change (charged (actual i) r (requests es ++ requests more)).
    rewrite No, app_nil_r,Same. exact Cost.
  - exact (charges_app _ _ _ _ (eq_sym Same) (eq_trans Free (eq_sym No))).
Qed.

Lemma store_product : forall i u sigma own h K M c full cq gq t keys g rs
    a donor ret ix z k,
  let N := working a M g rs k in
  let L := product_memory N c z in
  let d := product_clock c in let F := Automatic c :: K in
  let cmd := put_product a donor c ret in
  let start := (sigma,Running cmd F (State L d)) in
  let initial := at_host i sigma own h cmd F in
  natural_table T_terms full cq gq t keys -> rows t = enc_terms rs -> rows_fit rs ->
  root (result_terms a) <> c ->
  fetch L (variable_field donor) = Some (V_index ix) -> fits_index ix -> fits_wide z ->
  client_at i initial start ->
  result_ready i u sigma own K a M k cq gq ret start initial.
Proof.
  intros * Table Rows Fit Other Key V Zok At.
  apply (result_plain (fresh_product gq rs ix z)).
  exact (store_product_rows i u sigma own h K M c full cq gq t keys g rs a donor ret ix z k
    Table Rows Fit Other Key V Zok At).
Qed.

Definition next_product (gq : nat) (rs : list (nat * Z)) ix z ys :=
  if Z.eqb z 0 then ys = rs else fresh_product gq rs ix z ys.

Theorem scale_turn_rows : forall i u sigma own h K M c full cq gq t keys g rs
    a p q donor ret ix x y k,
  let N := working a M g rs k in
  let body := scale_body a p q donor ret in
  let start := (sigma,Running body K (State N c)) in
  let initial := at_host i sigma own h body K in
  natural_table T_terms full cq gq t keys -> rows t = enc_terms rs -> rows_fit rs ->
  fetch N donor = Some (VPair (V_index ix) (V_wide x)) ->
  fetch N (at_cell p) = Some (V_wide y) ->
  fits_index ix -> fits_wide x -> fits_wide y -> client_at i initial start ->
  result_for (rows_on_next (next_product gq rs ix (x*y))) i u sigma own K a M k cq gq ret start initial.
Proof.
  intros * Table Rows Fit Pair Factor V X Y At.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  assert (Before : through_call i start (table_reply i u) [] start)
    by (apply keep_course; [constructor|intros [Bad|Bad]; discriminate]).
  pose proof (product_step (actual i) N c a p q donor ix x y ret K Low Pair Factor X Y) as Step.
  set (d := product_clock c) in *. set (z := (x*y)%Z) in *.
  destruct (fits z) eqn:Ok.
  2: { destruct (client_progress i start [] u sigma own h body K N c (report_product ret) K
         (State N (diagnostic_clock (actual i) d overflow_text))
         (diagnostic_result (actual i) d overflow_text) _ Before At Step)
      as (es & fs & final & Cost & Bill & Walk & Through & Back).
    refine (finish_with_rows _ i u sigma own K a M k cq gq ret start initial full t keys g rs
      final _ (CReturn (diagnostic_value overflow_text)) _ es fs Table Rows Fit eq_refl (fun _ _ Bad => ltac:(discriminate Bad)) _
      (physical_client _ _ _ Walk) (eq_trans Bill (eq_sym Cost)) Through Back).
    rewrite Cost. unfold diagnostic_result.
    destruct (serve (actual i) d 0 [Text (String.length overflow_text)]) as [err|] eqn:Served.
    - intros e Eq _. injection Eq as <-. do 3 eexists. split; [now left|exact Served].
    - intros e Bad. discriminate. }
  destruct (Z.eqb z 0) eqn:Zero.
  - destruct (client_progress i start [] u sigma own h body K N c (fun _ => ret CNext) K
      (State N d) (Normal (RVal VUnit)) [] Before At Step)
      as (es & fs & final & Cost & Bill & Walk & Through & Back).
    refine (finish_with_rows _ i u sigma own K a M k cq gq ret start initial full t keys g rs
      final d CNext (Normal (RVal VUnit)) es fs Table Rows Fit I _ _
      (physical_client _ _ _ Walk) (eq_trans Bill (eq_sym Cost)) Through Back).
    + intros. unfold next_product. rewrite Zero. reflexivity.
    + intros e Bad. discriminate.
  - destruct (client_progress i start [] u sigma own h body K N c (fun _ => put_product a donor c ret)
      (Automatic c :: K) (State (product_memory N c z) d) (Normal (RVal VUnit)) [] Before At Step)
      as (es & fs & final & Cost & Bill & Walk & Through & Back).
    eapply prepend_for; [exact (physical_client _ _ _ Walk)|exact (eq_trans Bill (eq_sym Cost))|exact Through|].
    assert (Other : root (result_terms a) <> c).
    { exact (Nat.lt_neq _ _ (Low _ _ (NativeCxxHeapLogic.lookup_cons_eq _ _ _))). }
    assert (Read : fetch (product_memory N c z) (variable_field donor) = Some (V_index ix)).
    { pose proof (NativeCxxLogic.fetch_member _ _ F_first _ (V_index ix) Pair eq_refl) as Key.
      unfold product_memory. rewrite NativeCxxLogic.fetch_there; [exact Key|].
      exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Key Low)). }
    unfold next_product. rewrite Zero.
    exact (store_product_rows i u sigma own final K M c full cq gq t keys g rs a donor ret ix z k
      Table Rows Fit Other Read V (proj1 (NativeKernelLinear.wide_in_kind z) Ok) Back).
Qed.

Theorem scale_turn : forall i u sigma own h K M c full cq gq t keys g rs
    a p q donor ret ix x y k,
  let N := working a M g rs k in
  let body := scale_body a p q donor ret in
  let start := (sigma,Running body K (State N c)) in
  let initial := at_host i sigma own h body K in
  natural_table T_terms full cq gq t keys -> rows t = enc_terms rs -> rows_fit rs ->
  fetch N donor = Some (VPair (V_index ix) (V_wide x)) ->
  fetch N (at_cell p) = Some (V_wide y) ->
  fits_index ix -> fits_wide x -> fits_wide y -> client_at i initial start ->
  result_ready i u sigma own K a M k cq gq ret start initial.
Proof.
  intros * Table Rows Fit Pair Factor V X Y At.
  apply (result_plain (next_product gq rs ix (x*y))).
  exact (scale_turn_rows i u sigma own h K M c full cq gq t keys g rs a p q donor ret ix x y k
    Table Rows Fit Pair Factor V X Y At).
Qed.
