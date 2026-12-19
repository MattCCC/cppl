(* Check every charge against the live pair at that donor position.
   External blocks can include the original source table and other
   objects. A repeated key needs no free space. *)
From Stdlib Require Import String List Sorting.Sorted ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxSemantics NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeKernelProgram NativeKernelFrameBuffer
  NativeKernelOrderedTable NativeKernelOrderedTableEqual NativeKernelOrderedTableRotate
  NativeKernelOrderedTableRemovePure NativeKernelOrderedTableRemoveErase
  NativeKernelOrderedTableStorage NativeKernelOrderedTableInsert NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory NativeKernelOrderedTableKeys
  NativeKernelOrderedTableSurvivors NativeKernelOrderedTableBorrow NativeKernelSubscriptRows NativeKernelSubscriptStep NativeKernelSubscriptBorrow
  NativeKernelSubscriptWrite NativeKernelSubscriptReplay NativeKernelSubscriptPlacement NativeWideSource
  NativeCxxMaps NativeKernelOrderedTableOutside NativeKernelSubscriptSubtract
  NativeKernelOrderedTableHeights NativeKernelOrderedTableRemoveSuccessor
  NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelLinear NativeKernelSubscriptAllocation
  NativeKernelSubscriptOperands NativeKernelOrderedTableEnd NativeKernelSubtractEntry NativeKernelSubtractSchedule NativeKernelSubtractTraversal NativeKernelSubtractLoop
  NativeKernelInterface NativeKernelSubtractExits NativeKernelSubtractDiagnostic NativeKernelSubtractReporting NativeKernelSubtractAgreement
  NativeKernelOrderedTableCopy NativeKernelSubtractCopy.
From CppL Require Import NativeKernelSubtractResources NativeKernelSubtractOutcome.
From CppL Require Import NativeKernelNodeSearch NativeKernelNodePacking NativeKernelPhysicalNodes.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


Definition active_nodes (f : nat -> block) t u := map f (cells t ++ cells u).

Lemma managed_nth : forall offset steps E choose a c b d h u i s w step,
  managed E choose a c b d h u i s w steps ->
  nth_error steps offset = Some step ->
  exists f g t z s' w',
    term_pair E f a c b d g h t u s' w' /\
    nth_error (cells u) (i+offset) = Some z /\
    allocator step = terms_policy E (next_address choose f t u) f t u.
Proof.
  induction offset as [|offset IH]; intros [|head tail] E choose a c b d h u i s w step Run At;
    try discriminate.
  - injection At as <-. destruct Run as (f & g & t & z & Pair & Cursor & A & _).
    exists f,g,t,z,s,w. now rewrite Nat.add_0_r.
  - destruct Run as (f & g & t & z & _ & _ & _ & More).
    destruct tail as [|x tail].
    + destruct offset; discriminate.
    + destruct More as (M & n & m & w' & Left & Right & Later).
      destruct (IH _ _ _ _ _ _ _ _ _ _ _ _ _ Later At) as (f' & g' & t' & z' & src & dst & H).
      exists f',g',t',z',src,dst. now replace (i + S offset) with (S i + offset) by lia.
Qed.

Definition charge E reserve a c b d h u i step :=
  exists f g t z s w,
    term_pair E f a c b d g h t u s w /\ nth_error (cells u) i = Some z /\
    let bs := active_nodes f t u in
    let addr := automatic E reserve bs in
    allocator step = terms_policy E addr f t u /\
    forall j,
      (serves_node (allocator step) j = None <->
        serves_node E j = None /\ exists p, room_for E (bs ++ reserve) p = true) /\
      (serves_node (allocator step) j = None ->
        fits_node E (RInt (KU 32)) (RInt (KI 128)) f (cells t ++ cells u)
          (node_at E (addr j)) /\
        (aligned (node_request E) | addr j)%Z /\
        Forall (fun block => separate (node_at E (addr j)) block = true) reserve).

Theorem charged_steps : forall E reserve steps a c b d h u s w,
  managed E (automatic E reserve) a c b d h u 0 s w steps ->
  forall i step, nth_error steps i = Some step -> charge E reserve a c b d h u i step.
Proof.
  intros E reserve steps a c b d h u s w Plan i step Found.
  destruct (managed_nth _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plan Found)
    as (f & g & t & z & src & dst & Pair & Cursor & Policy).
  exists f,g,t,z,src,dst. split; [exact Pair|]. split; [exact Cursor|].
  intros bs addr. split; [exact Policy|]. intros j. rewrite Policy.
  split; [exact (automatic_complete E reserve bs j)|]. intros Grant.
  destruct (proj1 (automatic_placement E reserve bs j) Grant) as [_ Ok].
  rewrite available_append in Ok. apply Bool.andb_true_iff in Ok as [Here Other].
  pose proof Pair as [_ [_ [Live _]]].
  destruct (available_fits _ _ _ _ _ _ Live Here) as [Fit Div].
  split; [exact Fit|]. split; [exact Div|].
  rewrite Forall_forall. exact (proj1 (forallb_forall _ _) Other).
Qed.

Definition explains_refusal E reserve step j :=
  serves_node E j <> None \/
  exists bs, allocator step =
    node_allocator E (RInt (KU 32)) (RInt (KI 128)) bs (automatic E reserve bs) /\
    forall p, room_for E (bs ++ reserve) p = false.

Theorem last_refusal : forall E reserve steps a c b d h u R work src dst pre view e,
  managed E (automatic E reserve) a c b d h u 0 src dst steps ->
  walk_result E a c b d h u R work steps pre view (Failed e) ->
  exists front A m j,
    steps = front ++ [Trial A (Some (m,j))] /\ serves_node A j = Some e /\
    explains_refusal E reserve (Trial A (Some (m,j))) j.
Proof.
  intros E reserve steps a c b d h u R work src dst pre view e Run Walk.
  destruct Walk as (prefix & v & y & tail & _ & _ & _ & _ & _ & f & g & t &
    _ & _ & front & A & m & j & Steps & Failure & _).
  exists front,A,m,j. split; [exact Steps|]. split; [exact Failure|].
  assert (At : nth_error steps (length front) = Some (Trial A (Some (m,j)))).
  { rewrite Steps, nth_error_app2, Nat.sub_diag by lia. reflexivity. }
  destruct (charged_steps _ _ _ _ _ _ _ _ _ _ _ Run _ _ At)
    as (F & G & T & z & s & w & _ & _ & Policy & Control).
  destruct (serves_node E j) as [x|] eqn:Base; [left; congruence|].
  right. exists (active_nodes F T u). split; [exact Policy|]. intros p.
  destruct (room_for E (active_nodes F T u ++ reserve) p) eqn:Gap; [|reflexivity].
  pose proof (proj2 (proj1 (Control j)) (conj Base (ex_intro _ p Gap))) as Grant.
  cbn [allocator] in Grant. congruence.
Qed.

(* On a successful copy there are two distinct questions. Does a
   physical layout exist, and what does subtraction do starting in it?
   Failure of the former is a correspondence gap, not a C++ exception. *)
Definition copy_result E reserve sc env n f b d h u V m R D x y t' s :=
  let ids := cells t' in let old := cells u in
  let bs := map f old ++ reserve in
  match place_nodes E bs (length ids) with
  | None => ~ exists ps, length ps = length ids /\ physical E bs ps
  | Some ps =>
      let address := addresses ids ps in let blocks := copy_blocks E n f address in
      let k := next s in let start := install_tree (memory s) k t' in
      let checker := install_map V m t' in
      map address ids = ps /\ disjoint (map blocks (ids ++ old) ++ reserve) /\
      term_pair E blocks k m b d 0 h t' u start checker /\
      managed_pair E (automatic E reserve) sc env k m b d h u
        (memory start) (S k) (memory checker) (S m) R D x y
  end.

Theorem copy_automatic : forall E reserve sc env f M n a b t u d h V m R D x y,
  table_holds index_domain index_less M a t ->
  table_rep E (RInt (KU 32)) (RInt (KI 128)) f index_domain index_less b d None h u
    (State M n) (State V m) ->
  disjoint (map f (cells u) ++ reserve) ->
  below m V -> rows t = enc_terms R -> rows_fit R -> rows u = enc_terms D ->
  rows_fit D -> fits_wide x -> fits_wide y ->
  wp (copy_local E a)
    (fun s r => exists t',
      r = RVal (VObj s_table [(s_root,owner_of t')]) /\ copy_of t t' /\ rows t' = enc_terms R /\
      copy_result E reserve sc env n f b d h u V m R D x y t' s)
    (fun s e => memory s = M /\ only_allocation e) (State M n).
Proof.
  intros E reserve sc env f M n a b t u d h V m R D x y T U Together BV Rows Fit Donor Good X Y.
  pose proof U as [Held B Live _]. cbn [memory next] in Held,B.
  eapply wp_mono; [exact (table_copy_construct_spec E _ _ _ index_steady M n a t _ _
    T B (scalar_copyable _ _ Rows Fit))| |].
  - intros [W k] r (Time & Bound & t' & L & Return & Copy & Ext & Cells & Unique & Fresh & Nodes).
    cbn [memory next] in *.
    assert (NewRows : rows t' = enc_terms R) by (rewrite (proj1 (copy_rows _ _ Copy)); exact Rows).
    exists t'. split; [exact Return|]. split; [exact Copy|]. split; [exact NewRows|].
    unfold copy_result. cbn [memory next].
    destruct (place_nodes E (map f (cells u) ++ reserve) (length (cells t'))) as [ps|] eqn:Plan.
    2: { exact (proj1 (packing_exact _ _ _ Together) Plan). }
    assert (Old : Forall (fun i => i < n) (cells u)).
    { apply Forall_forall. intros i H. exact (nodes_cells_below _ _ _ _ _ (table_nodes _ _ _ _ _ Held) B H). }
    destruct (constructor_placement E n f (cells t') (cells u) reserve ps
      (Permutation_NoDup (preorder_cells t') Unique) (Permutation_Forall (preorder_cells t') Fresh)
      Old Live Together Plan) as [Space [Ps Disjoint]].
    pose proof (copied_pair E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T U BV Time Bound Copy Ext Unique Fresh Nodes Space) as Pair.
    split; [exact Ps|]. split; [exact Disjoint|]. split; [exact Pair|].
    assert (Next : below (S m) (memory (install_map V m t'))).
    { apply below_cons; [eapply below_le; [exact BV|lia]|lia]. }
    exact (managed_report E (automatic E reserve) sc env _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Pair Next NewRows Fit Donor Good X Y).
  - intros s e [Store Bad]. exact (conj Store (scalar_copy_failure _ _ _ Rows Bad)).
Qed.
