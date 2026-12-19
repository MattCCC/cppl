(* The local table is built by the captured copy constructor. Its
   actual new cells, not guessed row indices, select the candidate
   blocks. A failed placement check makes no claim about the host. *)
From Stdlib Require Import List Sorting.Sorted ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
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
  NativeKernelSubscriptOperands NativeKernelOrderedTableEnd NativeKernelSubtractEntry NativeKernelSubtractSchedule NativeKernelSubtractTraversal NativeKernelSubtractLoop NativeKernelSubtractExits
  NativeKernelOrderedTableCopy NativeKernelSubtractResources NativeKernelSubtractAgreement.
Import ListNotations.
Local Open Scope bool_scope.
Local Open Scope nat_scope.

Lemma scalar_copyable : forall t R, rows t = enc_terms R -> rows_fit R ->
  copyable (RInt (KU 32)) (RInt (KI 128)) t.
Proof.
  intros t R Rows Fit. unfold copyable. rewrite Rows. clear t Rows.
  induction R as [|[k x] tail IH]; [constructor|].
  destruct Fit as [[K X] Rest]. constructor; [|exact (IH Rest)].
  assert (Index : in_kind (KU 32) (Z.of_nat k) = true).
  { apply Bool.andb_true_iff. split; [apply Z.leb_le; lia|now apply Z.ltb_lt]. }
  cbn [fst snd]. repeat split; try discriminate; try reflexivity.
  - cbn [coerce conversion_depth]. now rewrite convert_in_kind by exact Index.
  - cbn [coerce conversion_depth]. now rewrite convert_in_kind by (apply wide_in_kind; exact X).
Qed.

Lemma scalar_copy_failure : forall t R e, rows t = enc_terms R ->
  copy_fails t e -> only_allocation e.
Proof.
  intros t R e Rows [Alloc|[_ Bad]]; [exact Alloc|].
  rewrite Rows in Bad. apply Exists_exists in Bad as [row [InRow Empty]].
  apply in_map_iff in InRow as [[k x] [<- _]]. destruct Empty; discriminate.
Qed.

Definition copy_blocks E n f (address : nat -> Z) i :=
  if i <? n then f i else candidate (node_request E) (address i).

Fixpoint copy_space E f (address : nat -> Z) ids live :=
  match ids with
  | [] => true
  | i :: rest =>
      available E (RInt (KU 32)) (RInt (KI 128)) (map f (rest ++ live)) (address i) &&
      copy_space E f address rest live
  end.

Lemma copied_blocks : forall ids E n f address live,
  Forall (fun i => i < n) live -> Forall (fun i => n <= i) ids ->
  resident E (RInt (KU 32)) (RInt (KI 128)) f live ->
  copy_space E (copy_blocks E n f address) address ids live = true ->
  resident E (RInt (KU 32)) (RInt (KI 128)) (copy_blocks E n f address) (ids ++ live).
Proof.
  induction ids as [|i rest IH]; intros E n f address live Old New Resident Valid.
  - assert (Same : map (copy_blocks E n f address) live = map f live).
    { apply map_ext_in. intros i H. apply Forall_forall with (x:=i) in Old; [|exact H].
      unfold copy_blocks. now rewrite (proj2 (Nat.ltb_lt _ _) Old). }
    cbn [app]. unfold resident. now rewrite Same.
  - apply Forall_cons_iff in New as [Time Tail]. apply Bool.andb_true_iff in Valid as [Ok Rest].
    pose proof (IH _ _ _ _ _ Old Tail Resident Rest) as Prior.
    destruct (available_fits _ _ _ _ _ _ Prior Ok) as [[Separate Fits] Align].
    cbn [app]. unfold resident. cbn [map].
    replace (copy_blocks E n f address i) with (candidate (node_request E) (address i))
      by (unfold copy_blocks; now rewrite (proj2 (Nat.ltb_ge _ _) Time)).
    split; [exact Separate|constructor; [exact Fits|exact (proj2 Prior)]].
Qed.

Definition install_tree M k t :=
  State ((k,Cell 0 (VObj s_table [(s_root,owner_of t)])) :: M) (S k).
Definition install_map V m t :=
  State ((m,Cell 0 (VMap None (RInt (KU 32)) (RInt (KI 128)) (rows t))) :: V) (S m).

Lemma installed_copy : forall M a t t' k W,
  table_holds index_domain index_less M a t -> copy_of t t' ->
  NoDup (preorder t') -> nodes_in W None t' -> below k W ->
  table_holds index_domain index_less (memory (install_tree W k t')) k t'.
Proof.
  intros M a t t' k W [_ _ _ Keys Order Balance] Copy Unique Nodes Below.
  destruct (copy_rows _ _ Copy) as [Rows Shape].
  assert (Fresh : ~ In k (cells t')).
  { intro H. exact (Nat.lt_irrefl _ (nodes_cells_below _ _ _ _ _ Nodes Below H)). }
  constructor.
  - exists 0. apply lookup_cons_eq.
  - now apply nodes_in_cons_out.
  - constructor; [exact Fresh|exact (Permutation_NoDup (preorder_cells t') Unique)].
  - now rewrite Rows.
  - now rewrite Rows.
  - destruct (balanced_parts _ Balance) as [Heights AVL].
    destruct (copy_depth _ _ Copy Heights) as [Height Depth].
    apply balanced_of_parts; [exact Height|now rewrite Shape|rewrite Depth; pose proof (depth_word _ Balance); lia].
Qed.

Lemma retained_donor : forall M n b u W L k t,
  table_holds index_domain index_less M b u -> below n M -> n <= k -> W = M ++ L ->
  table_holds index_domain index_less (memory (install_tree W k t)) b u.
Proof.
  intros M n b u W L k t [[g Lookup] Nodes Unique Keys Order Balance] Below Time ->.
  constructor; try assumption.
  - exists g. cbn [install_tree memory]. rewrite lookup_cons_ne.
    + now apply lookup_app_old.
    + pose proof (lookup_below _ _ _ _ Below Lookup). lia.
  - apply nodes_in_cons_out; [now apply nodes_in_app|].
    intro H. pose proof (nodes_cells_below _ _ _ _ _ Nodes Below H). lia.
Qed.

Lemma copied_pair : forall E f M n a b t u d h V m W k L t' address,
  table_holds index_domain index_less M a t ->
  table_rep E (RInt (KU 32)) (RInt (KI 128)) f index_domain index_less b d None h u
    (State M n) (State V m) ->
  below m V -> n <= k -> below k W -> copy_of t t' -> W = M ++ L ->
  NoDup (preorder t') -> Forall (fun i => n <= i) (preorder t') -> nodes_in W None t' ->
  copy_space E (copy_blocks E n f address) address (cells t') (cells u) = true ->
  term_pair E (copy_blocks E n f address) k m b d 0 h t' u
    (install_tree W k t') (install_map V m t').
Proof.
  intros E f M n a b t u d h V m W k L t' address T [U B Live View] BV Time Bound Copy Ext Unique Fresh Nodes Space.
  cbn [memory next] in U,B,View.
  assert (K : k <> b).
  { destruct (table_object _ _ _ _ _ U) as [g H]. pose proof (lookup_below _ _ _ _ B H). lia. }
  assert (D : m <> d) by (pose proof (lookup_below _ _ _ _ BV View); lia).
  assert (Old : Forall (fun i => i < n) (cells u)).
  { apply Forall_forall. intros i H. exact (nodes_cells_below _ _ _ _ _ (table_nodes _ _ _ _ _ U) B H). }
  pose proof (copied_blocks _ _ _ _ _ _ Old (Permutation_Forall (preorder_cells t') Fresh) Live Space) as Both.
  assert (After : below (S k) (memory (install_tree W k t'))).
  { apply below_cons; [eapply below_le; [exact Bound|lia]|lia]. }
  split; [exact K|]. split; [exact D|]. split; [exact Both|]. split; constructor.
  - exact (installed_copy _ _ _ _ _ _ T Copy Unique Nodes Bound).
  - exact After.
  - eapply resident_subset; [exact Both|exact (Permutation_NoDup (preorder_cells t') Unique)|apply incl_appl, incl_refl].
  - apply lookup_cons_eq.
  - exact (retained_donor _ _ _ _ _ _ _ _ U B Time Ext).
  - exact After.
  - eapply resident_subset; [exact Both| |apply incl_appr, incl_refl].
    exact (proj2 (proj1 (NoDup_cons_iff _ _) (table_owned _ _ _ _ _ U))).
  - cbn [memory install_map]. rewrite lookup_cons_ne by lia. exact View.
Qed.

Definition copy_local E a := term_method E tb_copy_construct [RLoc (at_cell a)].

(* The inputs may alias. Only the local copy must be fresh. No storage
   certificate is needed to classify constructor failures. On success
   check a block for each actual cell before entering the loop. *)
Theorem copy_then_subtract : forall E f M n a b t u d h V m R D x y,
  table_holds index_domain index_less M a t ->
  table_rep E (RInt (KU 32)) (RInt (KI 128)) f index_domain index_less b d None h u
    (State M n) (State V m) ->
  below m V -> rows t = enc_terms R -> rows_fit R -> rows u = enc_terms D ->
  rows_fit D -> fits_wide x -> fits_wide y ->
  wp (copy_local E a)
    (fun s r => exists t',
      r = RVal (VObj s_table [(s_root,owner_of t')]) /\ copy_of t t' /\ rows t' = enc_terms R /\
      forall address proposals,
        copy_space E (copy_blocks E n f address) address (cells t') (cells u) = true ->
        let k := next s in
        let start := install_tree (memory s) k t' in
        let checker := install_map V m t' in
        exists steps pre view how final checked,
          intervals (S m) (S k) steps /\ Forall (routed (replay_policy E steps)) steps /\
          (exists j, S k <= j /\ sourced E proposals k m b d h u 0
            (State (memory start) j) checker steps) /\
          walk_result E k m b d h u R D steps pre view how /\
          ends (complete_terms E x y (release_terms k) (source_loop E k b steps)) start
            (exit_at final (after_constant x y how)) /\
          ends (complete_terms E x y (free_cell m) (checker_loop E (replay_policy E steps) m d h))
            checker (exit_at checked (after_constant x y how)) /\
          exits E k m b d h u R D x y final checked (after_constant x y how))
    (fun s e => memory s = M /\ only_allocation e) (State M n).
Proof.
  intros E f M n a b t u d h V m R D x y T U BV Rows Fit Donor Good X Y.
  pose proof U as [_ B _ _].
  eapply wp_mono; [exact (table_copy_construct_spec E _ _ _ index_steady M n a t _ _
    T B (scalar_copyable _ _ Rows Fit))| |].
  - intros [W k] r (Time & Bound & t' & L & Return & Copy & Ext & Cells & Unique & Fresh & Nodes).
    cbn [memory next] in *.
    assert (NewRows : rows t' = enc_terms R) by (rewrite (proj1 (copy_rows _ _ Copy)); exact Rows).
    exists t'. split; [exact Return|]. split; [exact Copy|]. split; [exact NewRows|].
    intros address proposals Space.
    pose proof (copied_pair E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T U BV Time Bound Copy Ext Unique Fresh Nodes Space) as Pair.
    assert (Next : below (S m) (memory (install_map V m t'))).
    { apply below_cons; [eapply below_le; [exact BV|lia]|lia]. }
    exact (subtract_exits E proposals _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pair Next NewRows
      (live_increasing _ _ _ _ T Rows) Fit Donor Good X Y).
  - intros s e [Store Bad]. exact (conj Store (scalar_copy_failure _ _ _ Rows Bad)).
Qed.

(* Conversely every aligned layout of these actual allocations passes
   the check, in any address order. *)
Theorem copy_space_complete : forall ids E n f address live,
  Forall (fun i => n <= i) ids ->
  Forall (fun i => (aligned (node_request E) | address i)%Z) ids ->
  resident E (RInt (KU 32)) (RInt (KI 128)) (copy_blocks E n f address) (ids ++ live) ->
  copy_space E (copy_blocks E n f address) address ids live = true.
Proof.
  induction ids as [|i rest IH]; intros E n f address live Fresh Align Resident; [reflexivity|].
  apply Forall_cons_iff in Fresh as [Bound Late]. apply Forall_cons_iff in Align as [A Next].
  destruct Resident as [D Sizes]. cbn [map app] in D, Sizes.
  apply Forall_cons_iff in Sizes as [Size Tail].
  assert (Stored : resident E (RInt (KU 32)) (RInt (KI 128)) (copy_blocks E n f address) (rest ++ live)).
  { split; [eapply disjoint_tail; exact D|exact Tail]. }
  apply Bool.andb_true_iff. split; [|exact (IH _ _ _ _ _ Late Next Stored)].
  apply (legal_candidate _ _ _ _ _ _ Stored). split; [|exact A].
  replace (candidate (node_request E) (address i)) with (copy_blocks E n f address i)
    by (unfold copy_blocks; now rewrite (proj2 (Nat.ltb_ge _ _) Bound)).
  exact (conj D Size).
Qed.
