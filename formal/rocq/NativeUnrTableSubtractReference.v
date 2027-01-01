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
  NativeUnrTableBirth NativeUnrTableRegistrationHost NativeUnrTableSubtractCalls
  NativeUnrTableSubtractBridge NativeUnrTableClientPath NativeUnrTableRegistrationConstrain.
Import BodySteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.

Local Abbreviation kernel_marks := NativeUnrRun.kernel_marks.
Local Abbreviation turning := NativeCxxOrderBridge.turning.
Local Abbreviation entry := NativeUnrRun.kernel_enter.
Local Abbreviation opening := NativeUnrRun.kernel_open.
Local Abbreviation term_need := ([Row (i_key T_terms) (i_value T_terms)]).

Local Abbreviation at_exit M f r := (Stopped (NativeUnrTableStack.returned (State M f) r)).

(* These helpers have the same pointer arguments and overflow rule.
   Both write the converted result even when the arithmetic overflows. *)
Definition helper (subtract : bool) := if subtract then 427%positive else 424%positive.
Definition arithmetic (subtract : bool) (x y : Z) := if subtract then (x-y)%Z else (x+y)%Z.
Local Abbreviation converted op x y := (NativeCxxInteger.convert (KI 128) (arithmetic op x y)).
Local Abbreviation fits op x y := (NativeCxxInteger.in_kind (KI 128) (arithmetic op x y)).

Definition ask_event a j ns := [RequestAt a j ns].
Definition write_event b p v := [ChangeCell b p v].
Definition effects := flat_map (observed ask_event write_event).
Abbreviation recording := (@following ClientOnly event ask_event write_event).
Abbreviation direct_recording := (@following BeforeGive event ask_event write_event).

Lemma recorded_client : forall E rs x z, direct_recording E rs x z -> recording E rs x z.
Proof.
  intros * Run u. destruct (Run u) as (es & Steps & Cost).
  exists es. split;[now apply before_give_client|exact Cost].
Qed.

Lemma effect_requests : forall es, requests (effects es) = requests es.
Proof.
  induction es as [|e es IH]; [reflexivity|].
  change (requests (observed ask_event write_event e ++ effects es) = question e ++ requests es).
  unfold requests in *. rewrite flat_map_app,IH. destruct e; reflexivity.
Qed.

Lemma recording_cost : forall E rs x z, recording E rs x z -> passage E (requests rs) x z.
Proof.
  intros * Run u. destruct (Run u) as (es & Steps & <-).
  exists es. split; [exact Steps|symmetry;apply effect_requests].
Qed.

Lemma arithmetic_effects : forall subtract E M n a root_value x arg y N,
  NativeCxxLogic.below n M -> fetch M (at_cell (root a)) = Some root_value ->
  nonvector root_value = true -> fetch M a = Some (V_wide x) ->
  NativeCxxLogic.gives M arg (V_wide y) -> fits_wide y ->
  assign false M a (V_wide (converted subtract x y)) = Some N ->
  forall k K, direct_recording E [ChangeCell false a (V_wide (converted subtract x y))]
    (Running (Invoke (helper subtract) [RLoc a;arg] k) K (State M n))
    (ends k K (State N (S (S n))) (Normal (RVal (VBool (fits subtract x y))))).
Proof.
  intros * Low Root Plain Read Arg Fit Put k K.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Read Low) as Below.
  pose proof (proj2 (NativeKernelLinear.wide_in_kind y) Fit) as Wide.
  destruct subtract; cbn [helper arithmetic] in *.
  all: refine (seen_passage_join ask_event write_event E [] _ (Running (Begin (V_wide y) _) _ (State M n)) _ _ _ _).
  all: try solve [destruct arg as [v|q|q]; cbn [NativeCxxLogic.gives] in Arg; [subst v | | contradiction];
    (nested_call; expose_source; eapply (seen_pass_peek ask_event write_event); [exact Read|reflexivity|];
    expose_source; try (eapply (seen_pass_load ask_event write_event); [exact Arg|reflexivity|reflexivity|]; expose_source);
    rewrite (NativeCxxInteger.convert_in_kind _ _ Wide); apply (seen_resting ask_event write_event))].
  all: apply (seen_pass_begin ask_event write_event); expose_source; apply (seen_pass_order ask_event write_event); intro digit; cbv beta; triple_arguments.
  all: assert (Other : root a <> n) by lia.
  all: expose_source; eapply (seen_pass_load ask_event write_event);
    [cbn [tick born memory next]; rewrite NativeCxxLogic.fetch_there by exact Other; exact Read
    |reflexivity|reflexivity|].
  all: expose_source; eapply (seen_pass_load ask_event write_event); [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
  all: expose_source; eapply (seen_pass_peek ask_event write_event);
    [cbn [tick born memory next]; rewrite NativeCxxLogic.fetch_there by exact Other; exact Read|reflexivity|].
  all: expose_source; eapply (seen_pass_write ask_event write_event _ _ _ _ _ _ _ _ _ []);
    [cbn [tick born memory next]; rewrite NativeCxxLogic.fetch_there by exact Other; exact Root
    |exact Plain|exact (NativeCxxLogic.assign_there _ _ _ _ _ _ _ Other Put)|].
  all: expose_source; apply (seen_pass_leave ask_event write_event); expose_source; step_control.
  all: match goal with |- context [NativeCxxInteger.in_kind (KI 128) ?z] =>
    destruct (NativeCxxInteger.in_kind (KI 128) z); apply (seen_resting ask_event write_event) end.
Qed.

Lemma arithmetic_write : forall subtract E M n a root_value x arg y N,
  NativeCxxLogic.below n M -> fetch M (at_cell (root a)) = Some root_value ->
  nonvector root_value = true -> fetch M a = Some (V_wide x) ->
  NativeCxxLogic.gives M arg (V_wide y) -> fits_wide y ->
  assign false M a (V_wide (converted subtract x y)) = Some N ->
  forall k K, recording E [ChangeCell false a (V_wide (converted subtract x y))]
    (Running (Invoke (helper subtract) [RLoc a;arg] k) K (State M n))
    (ends k K (State N (S (S n))) (Normal (RVal (VBool (fits subtract x y))))).
Proof.
  intros * Low Root Plain Read Arg Fit Put k K.
  exact (recorded_client _ _ _ _ (arithmetic_effects _ _ _ _ _ _ _ _ _ _ Low Root Plain Read Arg Fit Put k K)).
Qed.

Lemma arithmetic_reference : forall subtract E M n a root_value x arg y N,
  NativeCxxLogic.below n M -> fetch M (at_cell (root a)) = Some root_value ->
  nonvector root_value = true -> fetch M a = Some (V_wide x) ->
  NativeCxxLogic.gives M arg (V_wide y) -> fits_wide y ->
  assign false M a (V_wide (converted subtract x y)) = Some N ->
  table_path E (helper subtract) [RLoc a;arg] (State M n) [] (State N (S (S n)))
    (Normal (RVal (VBool (fits subtract x y)))).
Proof.
  intros * Low Root Plain Read Arg Fit Put k K.
  exact (recording_cost _ _ _ _ (arithmetic_write _ _ _ _ _ _ _ _ _ _ Low Root Plain Read Arg Fit Put k K)).
Qed.

Lemma wide_reference : forall E M n a root_value x arg y N,
  NativeCxxLogic.below n M -> fetch M (at_cell (root a)) = Some root_value ->
  nonvector root_value = true -> fetch M a = Some (V_wide x) ->
  NativeCxxLogic.gives M arg (V_wide y) -> fits_wide y ->
  assign false M a (V_wide (NativeCxxInteger.convert (KI 128) (x-y))) = Some N ->
  table_path E 427 [RLoc a;arg] (State M n) [] (State N (S (S n)))
    (Normal (RVal (VBool (NativeCxxInteger.in_kind (KI 128) (x-y))))).
Proof. exact (arithmetic_reference true). Qed.

Lemma term_selected : forall E c p g t keys v f t' keys' g' physical a reqs rs,
  term_change E c p g t keys v false f t' keys' g' physical (Normal a) reqs ->
  indexed t keys -> rows t = enc_terms rs ->
  exists j b x rs', a = RLoc (referenced_term p g' j) /\
    physical = Normal (HLoc (mapped_spot b)) /\ nth_error (cells t') j = Some b /\
    stands keys' v j true /\ rows t' = enc_terms rs' /\
    nth_error (rows t') j = Some (V_index v,V_wide x).
Proof.
  intros * Change. inversion Change as [j b Rank At |j b t1 Rank Serve Rows Cells At| | |];
    subst; intros Index Rows0.
  - destruct Rank as (Le & Bef & Hit). cbn in Hit.
    assert (K : nth_error (map fst (rows t')) j = Some (V_index v)).
    { unfold indexed in Index. rewrite Index, nth_error_map, Hit. reflexivity. }
    rewrite nth_error_map,Rows0 in K. unfold enc_terms in K. rewrite nth_error_map in K.
    destruct (nth_error rs j) as [[ix x]|] eqn:J; [|discriminate].
    cbn [option_map fst] in K. injection K as Key.
    exists j,b,x,rs. split; [reflexivity|]. split; [reflexivity|]. split; [exact At|].
    split; [exact (conj Le (conj Bef Hit))|]. split; [exact Rows0|].
    rewrite Rows0, (NativeKernelLinear.nth_terms _ _ _ J). cbn [fst snd]. now rewrite Key.
  - destruct Rank as (Le & Bef & _).
    exists j,b,0%Z,(insert_at j (v,0%Z) rs).
    split; [reflexivity|]. split; [reflexivity|]. split; [exact At|].
    split.
    + split; [rewrite NativeCxxMaps.length_insert_at by exact Le; lia|].
      split; [|exact (NativeCxxMaps.nth_insert_at _ _ _ _ Le)].
      unfold insert_at. rewrite firstn_app, firstn_firstn, Nat.min_id, length_firstn, Nat.min_l by exact Le.
      rewrite Nat.sub_diag. cbn [firstn]. now rewrite app_nil_r.
    + split; [now rewrite Rows,Rows0,NativeKernelLinear.insert_terms|].
      rewrite Rows. apply NativeCxxMaps.nth_insert_at.
      rewrite NativeUnrTableInsert.rows_cells, <- (indexed_length _ _ Index). exact Le.
Qed.

Lemma term_reads : forall full cq gq t keys g p M c j b v x,
  natural_table T_terms full cq gq t keys -> map_at T_terms (rows t) g (State M c) p ->
  nth_error (cells t) j = Some b -> nth_error (rows t) j = Some (V_index v,V_wide x) ->
  spot_fetch full (mapped_spot b) = Some (V_wide x) /\
  fetch M (referenced_term p g j) = Some (V_wide x).
Proof.
  intros * (_ & _ & (_ & Nodes & _) & _) Map At Row.
  destruct (handed_reads _ _ _ _ _ _ _ _ Nodes Map At) as (k & value & Here & Phys & Log).
  rewrite Row in Here. injection Here as <- <-.
  split; [exact (NativeCxxLogic.fetch_member _ _ s_second _ _ Phys eq_refl)|].
  exact (NativeCxxLogic.fetch_member _ _ s_second _ _ Log eq_refl).
Qed.

Lemma term_container : forall rs g M c p,
  map_at T_terms rs g (State M c) p -> own_object p ->
  exists w, fetch M (at_cell (root p)) = Some w /\ nonvector w = true.
Proof.
  intros * (w & CellAt & _ & Get) (_ & Paths).
  exists w. split; [exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ CellAt)|].
  destruct w; try reflexivity.
  destruct (NativeCxxValue.path p) as [|st tail]; [discriminate Get|].
  destruct (Forall_inv Paths) as [field ->]. discriminate Get.
Qed.

(* Use the two mapped lvalues from the actual successful subscript.
   The structural generation stays fixed during the scalar write.
   The physical key, the row rank and the reference remain live even
   if the signed result overflows. *)
Theorem held_arithmetic : forall subtract E c p g t keys v f t' keys' g' physical a reqs rs full cq gq M,
  term_change E c p g t keys v false f t' keys' g' physical (Normal a) reqs ->
  indexed t keys -> rows t = enc_terms rs ->
  natural_table T_terms full cq gq t' keys' -> map_at T_terms (rows t') g' (State M f) p ->
  own_object p -> NativeCxxLogic.below f M ->
  exists j b x rs',
    a = RLoc (referenced_term p g' j) /\ physical = Normal (HLoc (mapped_spot b)) /\
    nth_error (cells t') j = Some b /\ stands keys' v j true /\
    rows t' = enc_terms rs' /\ nth_error (rows t') j = Some (V_index v,V_wide x) /\
    spot_fetch full (mapped_spot b) = Some (V_wide x) /\
    fetch M (referenced_term p g' j) = Some (V_wide x) /\
    forall arg y, NativeCxxLogic.gives M arg (V_wide y) -> fits_wide y ->
    let z := converted subtract x y in let adjusted := remapped b (V_wide z) t' in
    exists saved N,
      table_path E (helper subtract) [a;arg] (State M f) [] (State N (S (S f)))
        (Normal (RVal (VBool (fits subtract x y)))) /\
      spot_assign false full (mapped_spot b) (V_wide z) = Some saved /\
      assign false M (referenced_term p g' j) (V_wide z) = Some N /\
      natural_table T_terms saved cq gq adjusted keys' /\
      map_at T_terms (rows adjusted) g' (State N (S (S f))) p /\
      rows adjusted = enc_terms (NativeCxxMaps.replace_at j (v,z) rs') /\
      nth_error (cells adjusted) j = Some b /\
      spot_fetch saved (mapped_spot b) = Some (V_wide z) /\
      fetch N (referenced_term p g' j) = Some (V_wide z).
Proof.
  intros * Change Index Rows Table Map Own Low.
  destruct (term_selected _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Change Index Rows)
    as (j & b & x & rs' & -> & Th & At & Rank & Enc & Row).
  destruct (term_reads _ _ _ _ _ _ _ _ _ _ _ _ _ Table Map At Row) as [Phys Read].
  exists j,b,x,rs'. split; [reflexivity|]. split; [exact Th|]. split; [exact At|].
  split; [exact Rank|]. split; [exact Enc|]. split; [exact Row|]. split; [exact Phys|].
  split; [exact Read|]. intros arg y Arg Fit z adjusted.
  destruct (mapped_write_agrees _ _ _ _ _ _ _ _ _ _ _ (V_wide z) Table Map Own At)
    as (saved & N & Store & _ & _ & Tbl & Cells & Put & Next).
  destruct (term_container _ _ _ _ _ Map Own) as (base & Root & Plain).
  pose proof (proj2 (proj1 (NoDup_cons_iff _ _)
    (proj1 (proj2 (proj2 (proj1 (proj2 (proj2 Table)))))))) as Unique.
  assert (Written : rows adjusted = NativeCxxMaps.replace_at j (V_index v,V_wide z) (rows t')).
  { unfold adjusted. rewrite (remapped_rows _ _ _ j Unique At). unfold row_set. now rewrite Row. }
  assert (New : nth_error (rows adjusted) j = Some (V_index v,V_wide z)).
  { rewrite Written. apply NativeCxxMaps.nth_replace_at. apply nth_error_Some. now rewrite Row. }
  assert (Here : nth_error (cells adjusted) j = Some b) by (unfold adjusted; rewrite Cells; exact At).
  exists saved,N. split.
  - exact (arithmetic_reference subtract _ _ _ (referenced_term p g' j) _ _ _ _ _ Low Root Plain Read Arg Fit Put).
  - split; [exact Store|]. split; [exact Put|]. split; [exact Tbl|]. split; [exact Next|].
    split; [now rewrite Written, Enc, NativeKernelLinear.replace_terms|].
    split; [exact Here|]. exact (term_reads _ _ _ _ _ _ _ _ _ _ _ _ _ Tbl Next Here New).
Qed.

Theorem held_subtraction : forall E c p g t keys v f t' keys' g' physical a reqs rs full cq gq M,
  term_change E c p g t keys v false f t' keys' g' physical (Normal a) reqs ->
  indexed t keys -> rows t = enc_terms rs ->
  natural_table T_terms full cq gq t' keys' -> map_at T_terms (rows t') g' (State M f) p ->
  own_object p -> NativeCxxLogic.below f M ->
  exists j b x rs',
    a = RLoc (referenced_term p g' j) /\ physical = Normal (HLoc (mapped_spot b)) /\
    nth_error (cells t') j = Some b /\ stands keys' v j true /\
    rows t' = enc_terms rs' /\ nth_error (rows t') j = Some (V_index v,V_wide x) /\
    spot_fetch full (mapped_spot b) = Some (V_wide x) /\
    fetch M (referenced_term p g' j) = Some (V_wide x) /\
    forall arg y, NativeCxxLogic.gives M arg (V_wide y) -> fits_wide y ->
    let z := NativeCxxInteger.convert (KI 128) (x-y) in let adjusted := remapped b (V_wide z) t' in
    exists saved N,
      table_path E 427 [a;arg] (State M f) [] (State N (S (S f)))
        (Normal (RVal (VBool (NativeCxxInteger.in_kind (KI 128) (x-y))))) /\
      spot_assign false full (mapped_spot b) (V_wide z) = Some saved /\
      assign false M (referenced_term p g' j) (V_wide z) = Some N /\
      natural_table T_terms saved cq gq adjusted keys' /\
      map_at T_terms (rows adjusted) g' (State N (S (S f))) p /\
      rows adjusted = enc_terms (NativeCxxMaps.replace_at j (v,z) rs') /\
      nth_error (cells adjusted) j = Some b /\
      spot_fetch saved (mapped_spot b) = Some (V_wide z) /\
      fetch N (referenced_term p g' j) = Some (V_wide z).
Proof. exact (held_arithmetic true). Qed.

Lemma rank_again : forall keys v j i there,
  stands keys v j true -> stands keys v i there -> j = i /\ there = true.
Proof.
  induction keys as [|a keys IH]; intros v [|j] [|i] there (L & Pre & Found) (L' & Pre' & Search);
    cbn [List.length firstn nth_error] in *; try lia; try discriminate.
  - destruct there; [now split|]. injection Found as ->.
    pose proof (Forall_inv Search) as X. cbn in X. lia.
  - injection Found as ->. pose proof (Forall_inv Pre') as X. cbn in X. lia.
  - pose proof (Forall_inv Pre) as X. cbn in X. destruct there.
    + injection Search as ->. lia.
    + pose proof (Forall_inv Search) as Y. cbn in Y. lia.
  - assert (First : stands keys v j true).
    { split; [lia|exact (conj (Forall_inv_tail Pre) Found)]. }
    assert (Second : stands keys v i there).
    { split; [lia|exact (conj (Forall_inv_tail Pre') Search)]. }
    destruct (IH _ _ _ _ First Second) as [-> ->]. now split.
Qed.

(* Once the zero coefficient is erased, the returned reference is
   invalid in both representations. No source write can use its old
   generation, and the node is absent from the new physical tree. *)
Lemma erased_reference : forall E c p g t keys v f t' keys' g' physical r reqs j b M,
  term_change E c p g t keys v true f t' keys' g' physical r reqs ->
  stands keys v j true -> nth_error (cells t) j = Some b -> NoDup (cells t) ->
  map_at T_terms (rows t') g' (State M f) p ->
  f = c /\ g' = S g /\ r = Normal (RVal (VSize 1)) /\
  rows t' = remove_at j (rows t) /\ ~ In b (cells t') /\
  fetch M (referenced_term p g j) = None /\
  forall w, assign false M (referenced_term p g j) w = None.
Proof.
  intros * Change Rank At Unique. inversion Change as [| | |i Miss|i a u Found Here Removed Cells]; subst.
  { discriminate (proj2 (rank_again _ _ _ _ _ Rank Miss)). }
  intros (object & Lookup & _). destruct (rank_again _ _ _ _ _ Rank Found) as [-> _].
  rewrite At in Here. injection Here as <-.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Removed|].
  split.
  - exact (proj1 (proj1 (NoDup_cons_iff _ _) (Permutation_NoDup (Permutation_sym Cells) Unique))).
  - assert (Old : fetch M (referenced_term p g i) = None).
    { unfold fetch, referenced_term, NativeCxxValue.member, row_at, stamped, current.
      cbn [root version]. cbn [memory] in Lookup. rewrite Lookup. cbn [generation].
      now rewrite (proj2 (Nat.eqb_neq g (S g)) ltac:(lia)). }
    split; [exact Old|]. intros w. destruct (assign false M (referenced_term p g i) w) eqn:Write;
      [|reflexivity]. destruct (NativeCxxLogic.assign_reads _ _ _ _ _ Write) as [old Read].
    rewrite Old in Read. discriminate.
Qed.
