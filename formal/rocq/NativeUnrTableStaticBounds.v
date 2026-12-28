(* A missing bound aborts exactly for the unbounded type. Both
   narrowings use the iterator's original map and generation. *)
From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTablePickedHost NativeUnrTableCallbacks NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues NativeKernelLinearMembers
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeUnrTableRank NativeUnrTableValues NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeCxxOrderBridge NativeUnrCalls NativeUnrBufferTags.
From CppL Require Import NativeUnrTableDispatch NativeUnrTableSource
  NativeUnrTablePathStep NativeUnrTableClientPath NativeUnrTableRangeSteps.
From CppL Require Import NativeUnrTableSubtractRange NativeUnrTableSubtractText NativeUnrTableSubtractCopy NativeUnrTableQueries.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

From CppL Require Import NativeUnrTableBuildEmpty NativeUnrTableArguments
  NativeUnrTableRegistrationConstrain NativeUnrTableScaleMultiply NativeUnrTableNatural NativeUnrTableIterators.
From CppL Require Import NativeUnrTableStaticTypes NativeUnrTableStaticSites NativeUnrTableSubtractLoop NativeUnrTableIndexGuard.
From CppL Require Linear Semantics.
From CppL Require Import NativeUnrTableStaticEntry NativeUnrTableBuildWrapTools.
From CppL Require NativeKernelLinearWrap.
From CppL Require NativeKernelCells NativeKernelLinearStatic NativeKernelLinearConstraints.
Import BodySteps.

Local Abbreviation kernel_marks := NativeUnrRun.kernel_marks.
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.table_entry NativeUnrMarks.iterator_here NativeCxxInteger.convert.

Definition narrowed_place a g := stamped g (static_narrow (at_cell a)).
Definition narrowed_value a g idx := VIter (narrowed_place a g) idx.
Definition narrowed_mem M a g idx (c : nat) := (c,Cell 0 (narrowed_value a g idx)) :: M.
Definition narrowed_init := Eval vm_compute in match after_known with SSeq (SDecl _ _ init) _ => init | _ => INone end.
Definition narrowed_tail := Eval vm_compute in match after_known with SSeq _ (SSeq _ rest) => rest | _ => SSkip end.
Definition narrowed_env n a p donor known c :=
  let env := known_names n a p donor known in
  let ty := declared_type kernel_names kernel_global kernel_tables division_scope
                    (NativeUnrSource.declared env) RAny narrowed_init in
  ("narrowed",LObj ty (at_cell c)) :: env.
Definition narrowed_leave (ret : control -> command) out := Leave (then_ (done out) (done CNext) ret).
Definition narrowed_start n a p donor known c ret :=
  run_statement static_kind None (narrowed_env n a p donor known c) narrowed_tail
    (fun _ => done CNext) (narrowed_leave ret).
Definition narrowed_clock w c := if w =? 0 then S (S c) else S c.
Definition unbounded_miss w idx rt := (w =? 0) && (idx =? List.length (rt:list (nat * (Z * Z)))).

Local Lemma static_past : NativeUnrMarks.table_entry kernel_marks (NativeUnrMarks.Calls "end")
    (NativeUnrSource.forms []) = Some 134%positive.
Proof. exact (proj1 (proj2 (proj2 (proj2 range_marks)))). Qed.
Local Ltac to_past :=
  apply pass_order; intro digit; cbv beta; binary_arguments; expose_source; apply pass_remember;
  expose_source; rewrite range_marked; expose_source;
  rewrite static_past; expose_source.
Local Ltac after_past It Table :=
  expose_source; apply pass_unchanged; [reflexivity|];
  expose_source; eapply pass_load; [exact It|reflexivity|reflexivity|];
  expose_source; eapply pass_peek; [exact Table|reflexivity|];
  expose_source; eapply pass_peek; [exact Table|reflexivity|];
  expose_source; rewrite NativeKernelCells.same_place_refl.

Lemma narrowed_guard : forall i u sigma own (A : state) B (m op j : nat) cq gq t rt g
    M c n a p donor known idx w sign ret K,
  let N := narrowed_mem M a g idx c in let step := narrowed_clock w c in
  let miss := unbounded_miss w idx rt in
  table_in B cq gq t -> rows t = map range_row rt ->
  map_at T_ranges (map range_row rt) g (State M c) (static_narrow (at_cell a)) ->
  NativeCxxLogic.below c M ->
  fetch M (member known F_type) = Some (type_value w sign) -> Syntax.int_ty_ok w sign = true ->
  reads_to i u sigma own (static_found n a p donor known ret (RVal (narrowed_value a g idx))) K (State M c)
    (if miss then static_failed ret else narrowed_start n a p donor known c ret)
    (if miss then K else Automatic c :: K) (State (if miss then M else N) step).
Proof.
  intros i u sigma own A B m op j cq gq t rt g M c n a p donor known idx w sign ret K
    N step miss Table Rows Map Low Ty OK.
  assert (Typed : fetch N (member known F_type) = Some (type_value w sign)).
  { unfold N,narrowed_mem. rewrite NativeCxxLogic.fetch_there by
      exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Ty Low)). exact Ty. }
  assert (Live : map_at T_ranges (map range_row rt) g (State N (S (S c))) (static_narrow (at_cell a))).
  { eapply fresh_map; [|exact Map]. exact (Nat.lt_neq _ _
      (NativeCxxLogic.fetch_root _ _ _ _ (map_fetch _ _ _ _ _ Map) Low)). }
  pose proof (map_fetch _ _ _ _ _ (map_stamped _ _ _ _ _ Live)) as Marked.
  assert (It : fetch N (at_cell c) = Some (narrowed_value a g idx))
    by exact (NativeCxxLogic.fetch_here _ _ _ [] _).
  eapply reads_join.
  { apply reads_client. expose_source. apply pass_begin. expose_source.
    eapply (passage_join _ [] _ _ _ _
      (unbounded_passage _ (State N (S c)) _ _ _ Typed OK _ _)). cbn [ends]. apply resting. }
  unfold miss, unbounded_miss, step, narrowed_clock. destruct (Nat.eqb w 0) eqn:Zero.
  2: { apply reads_client. apply resting. }
  eapply reads_join.
  { apply reads_client. expose_source. to_past. apply resting. }
  eapply reads_join; [exact (static_end i u sigma own A B m op j cq gq t rt g _ N _ _ _ Table Rows Live)|].
  apply reads_client. after_past It Marked. destruct (Nat.eqb idx (List.length rt)).
  - expose_source. apply pass_leave. apply resting.
  - apply resting.
Qed.

Definition low_init w sign := if Nat.eqb w 0 then 0%Z else Semantics.min_int w sign.
Definition high_init w sign := if Nat.eqb w 0 then 0%Z else Semantics.max_int w sign.
Definition after_bounds := Eval vm_compute in match narrowed_tail with SSeq _ (SSeq _ rest) => rest | _ => SSkip end.
Definition bounds_names n a p donor known c f :=
  ("high", LObj (RInt (KI 128)) (at_cell (S f))) ::
  ("low", LObj (RInt (KI 128)) (at_cell f)) :: narrowed_env n a p donor known c.
Definition drop_bounds (ret : control -> command) out := Leave (Leave (narrowed_leave ret out)).
Definition bounds_command n a p donor known c f ret :=
  run_statement static_kind None (bounds_names n a p donor known c f) after_bounds
    (fun _ => done CNext) (drop_bounds ret).

Lemma static_bounds : forall E N c f n a p donor known w sign ret F,
  let ty := member known F_type in
  fetch N ty = Some (type_value w sign) -> Syntax.int_ty_ok w sign = true ->
  NativeCxxLogic.below f N ->
  passage E [] (Running (narrowed_start n a p donor known c ret) F (State N f))
    (Running (bounds_command n a p donor known c f ret) (Automatic (S f)::Automatic f::F)
      (State (static_store f N (low_init w sign) (high_init w sign)) (S (S f)))).
Proof.
  intros * Get OK Low. expose_source.
  eapply (passage_join _ [] _ _ _ _ (unbounded_passage E (State N f) _ _ _ Get OK _ _)).
  cbn [ends].
  destruct (NativeKernelLinearWrap.admitted_bounds w sign OK) as [Lo Hi].
  assert (LF : NativeCxxInteger.in_kind (KI 128) (Semantics.min_int w sign) = true)
    by (apply NativeKernelLinear.wide_in_kind; unfold fits_wide; lia).
  assert (HF : NativeCxxInteger.in_kind (KI 128) (Semantics.max_int w sign) = true)
    by (apply NativeKernelLinear.wide_in_kind; unfold fits_wide; lia).
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Get Low) as Root.
  assert (Again : forall x, fetch ((f,Cell 0 (V_wide x)) :: N) ty = Some (type_value w sign)).
  { intros. rewrite NativeCxxLogic.fetch_there by lia. exact Get. }
  destruct (Nat.eqb w 0)  eqn:Test; expose_source.
  2: eapply (passage_join _ [] _ _ _ _ (proj1 (factor_bounds E (State N f) _ _ _ Get OK) _ _));
     cbn [ends]; expose_source.
  all: unfold low_init, high_init; rewrite Test.
  all: rewrite ?(NativeCxxInteger.convert_in_kind (KI 128) 0 eq_refl), ?(NativeCxxInteger.convert_in_kind _ _ LF).
  all: apply pass_begin; expose_source.
  all: lazymatch goal with |- passage _ _ (Running _ _ ?s) _ =>
    eapply (passage_join _ [] _ _ _ _ (unbounded_passage E s ty w sign (Again _) OK _ _))
    end; cbn [ends]; rewrite Test; expose_source.
  2: lazymatch goal with |- passage _ _ (Running _ _ ?s) _ =>
    eapply (passage_join _ [] _ _ _ _ (proj2 (factor_bounds E s ty w sign (Again _) OK) _ _))
    end; cbn [ends]; expose_source.
  all: rewrite ?(NativeCxxInteger.convert_in_kind (KI 128) 0 eq_refl), ?(NativeCxxInteger.convert_in_kind _ _ HF).
  all: apply pass_begin; apply resting.
Qed.

Definition after_projection := Eval vm_compute in match after_bounds with SSeq _ tail => tail | _ => SSkip end.
Definition static_math n a p donor known c f ret :=
  run_statement static_kind None (bounds_names n a p donor known c f) after_projection
    (fun _ => done CNext) (drop_bounds ret).
Definition selected_bounds (rt : list (nat * (Z * Z))) idx lo hi :=
  match nth_error rt idx with Some (_,r) => r | None => (lo,hi) end.

Local Lemma static_follow : NativeUnrMarks.table_entry kernel_marks NativeUnrMarks.Follows
    (NativeUnrSource.forms []) = Some 124%positive.
Proof. vm_compute. reflexivity. Qed.
Local Lemma narrowed_marked :
  NativeUnrMarks.iterator_here kernel_marks division_scope (EId "narrowed" []) = true.
Proof. vm_compute. reflexivity. Qed.
Local Ltac to_follow := expose_source; rewrite narrowed_marked; expose_source; rewrite static_follow; expose_source.

Lemma static_adjust : forall i u sigma own (A : state) B (m op j : nat) cq gq t rt g
    N c f n a p donor known idx lo hi ret F,
  let bounds := selected_bounds rt idx lo hi in
  table_in B cq gq t -> rows t = map range_row rt -> NativeCxxLogic.below m B ->
  map_at T_ranges (map range_row rt) g (State N f) (static_narrow (at_cell a)) ->
  NativeCxxLogic.below f N -> fetch N (at_cell c) = Some (narrowed_value a g idx) ->
  idx <= List.length rt ->
  (forall v r, nth_error rt idx = Some (v,r) -> fits_wide (fst r) /\ fits_wide (snd r)) ->
  reads_to i u sigma own (bounds_command n a p donor known c f ret) F
    (State (static_store f N lo hi) (S (S f)))
    (static_math n a p donor known c f ret) F
    (State (static_store f N (fst bounds) (snd bounds)) (S (S (S f)))).
Proof.
  intros i u sigma own A B m op j cq gq t rt g N c f n a p donor known idx lo hi ret F bounds Table Rows Small Map Low It Bound Fits.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ It Low) as C. change (c < f) in C.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ (map_fetch _ _ _ _ _ Map) Low) as Early.
  assert (Seen : forall x, fetch (static_store f N x hi) (at_cell c) = Some (narrowed_value a g idx)).
  { intros. unfold static_store. rewrite !NativeCxxLogic.fetch_there by (cbn [root at_cell]; lia). exact It. }
  assert (Live : forall x, map_at T_ranges (map range_row rt) g
      (State (static_store f N x hi) (S (S (S f)))) (static_narrow (at_cell a))).
  { intros. eapply (fresh_map _ _ _ _ (S f)); [|eapply fresh_map; [|exact Map]]; lia. }
  pose proof (map_fetch _ _ _ _ _ (map_stamped _ _ _ _ _ (Live lo))) as Marked.
  eapply reads_join.
  { apply reads_client. expose_source. to_past. apply resting. }
  eapply reads_join; [exact (static_end i u sigma own A B m op j cq gq t rt g _ _ _ _ _ Table Rows (Live lo))|].
  destruct (Nat.eqb_spec idx (List.length rt)) as [->|Other].
  - unfold bounds,selected_bounds. rewrite (proj2 (nth_error_None _ _) (le_n _)).
    apply reads_client. after_past (Seen lo) Marked. rewrite Nat.eqb_refl. apply resting.
  - assert (Here : idx < List.length rt) by lia.
    destruct (nth_error rt idx) as [[v [x y]]|] eqn:Row; [|apply nth_error_None in Row; lia].
    unfold bounds,selected_bounds. rewrite Row. cbn [fst snd].
    destruct (Fits v (x,y) eq_refl) as [X Y]. cbn [fst snd] in X,Y.
    eapply reads_join.
    { apply reads_client. after_past (Seen lo) Marked. rewrite (proj2 (Nat.eqb_neq _ _) Other).
      to_follow. apply resting. }
    eapply reads_join; [exact (static_arrow i u sigma own A B m op j cq gq t rt g _ _ _ _ idx _ _ Table Rows Small (Live lo) Here (Seen lo))|].
    assert (Pair : forall z, fetch (static_store f N z hi) (NativeUnrSource.row_at (narrowed_place a g) idx) =
        Some (VPair (V_index v) (VPair (V_wide x) (V_wide y)))).
    { intros. eapply (map_row _ _ _ _ _ idx _ _ (Live z)). rewrite nth_error_map, Row. reflexivity. }
    eapply reads_join.
    { apply reads_client. expose_source.
      pose proof (NativeCxxLogic.fetch_member _ _ F_second _ (VPair (V_wide x) (V_wide y)) (Pair lo) eq_refl) as Values.
      pose proof (NativeCxxLogic.fetch_member _ _ F_first _ (V_wide x) Values eq_refl) as First.
      eapply pass_load; [exact First|reflexivity|reflexivity|]. expose_source.
      assert (Lo : fetch (static_store f N lo hi) (at_cell f) = Some (V_wide lo)).
      { unfold static_store. rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell]; lia).
        exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
      eapply pass_peek; [exact Lo|reflexivity|]. expose_source.
      rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind x) X)).
      eapply pass_write with (M:= static_store f N x hi);
        [exact Lo|reflexivity|apply NativeCxxLogic.assign_there;
          [cbn [root at_cell]; lia|apply NativeCxxLogic.assign_here; reflexivity]|].
      to_follow. apply resting. }
    eapply reads_join; [exact (static_arrow i u sigma own A B (S m) op j cq gq t rt g _ _ _ _ idx _ _ Table Rows
      (NativeCxxLogic.below_later _ (S m) _ Small (Nat.le_succ_diag_r _)) (Live x) Here (Seen x))|].
    apply reads_client. expose_source.
    pose proof (NativeCxxLogic.fetch_member _ _ F_second _ (VPair (V_wide x) (V_wide y)) (Pair x) eq_refl) as Values.
    pose proof (NativeCxxLogic.fetch_member _ _ F_second _ (V_wide y) Values eq_refl) as Second.
    eapply pass_load; [exact Second|reflexivity|reflexivity|]. expose_source.
    assert (Hi : fetch (static_store f N x hi) (at_cell (S f)) = Some (V_wide hi))
      by exact (NativeCxxLogic.fetch_here _ _ _ [] _).
    eapply pass_peek; [exact Hi|reflexivity|]. expose_source.
    rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind y) Y)).
    eapply pass_write with (M:= static_store f N x y);
      [exact Hi|reflexivity|apply NativeCxxLogic.assign_here; reflexivity|].
    apply resting.
Qed.
