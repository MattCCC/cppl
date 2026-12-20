(* A donor may be nested below a vector, map, aggregate or other
   enclosing object. Keep every allocation outside its exact interval,
   including allocations of other fields in that same object. *)
From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxRepresentation
  NativeKernelObjects NativeKernelLinearState NativeKernelOrderedTable
  NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory NativeKernelOrderedTableCopy
  NativeKernelSubscriptAllocation NativeKernelSubtractSchedule NativeKernelSubtractCopy
  NativeKernelNodeSearch NativeKernelNodePacking NativeKernelPhysicalNodes
  NativeKernelAutomaticSubtract NativeKernelImageStorage NativeKernelExpressionImage
  NativeKernelImageNodes NativeKernelImagePacking NativeKernelImageSubtract
  NativeKernelArgumentImage NativeKernelArgumentSlices NativeKernelImageSlices
  NativeKernelStackOwners NativeKernelBorrowedWindow NativeKernelOwnerStorage.
Import ListNotations.
Local Open Scope list_scope.

Definition nested_nodes im pos (D : list (nat * Z)) :=
  window (allocations im) (snd (pos : nat * nat)) (length D).
Definition surrounding im pos (D : list (nat * Z)) :=
  remainder_blocks (allocations im) (snd (pos : nat * nat)) (length D).
Definition nested_mapping im pos D u := owner_block (cells u) (nested_nodes im pos D).

Lemma nested_expression : forall E low under V args im p pos D y,
  read_image E low under (owners_of V args) im = true ->
  fetch V p = Some (enc_expression D y) -> borrowed_offsets under V p = Some pos ->
  let sub := section_at under pos (enc_expression D y) im in
  read_image E low under [enc_expression D y] sub = true /\
  allocations sub = nested_nodes im pos D /\
  rows_fit D /\ fits_wide y /\ length (nested_nodes im pos D) = length D.
Proof.
  intros * Read Get At sub.
  assert (View : borrowed_image under V p im = Some (enc_expression D y,sub)).
  { apply section_borrowed. split; [exact Get|]. now exists pos. }
  pose proof (borrowed_image_valid _ _ _ _ _ _ _ _ _ Read View) as Good.
  assert (Same : allocations sub = nested_nodes im pos D).
  { unfold sub, section_at, nested_nodes. cbn [allocations]. now rewrite expression_needs, repeat_length. }
  split; [exact Good|]. split; [exact Same|].
  destruct (image_storage _ _ _ _ _ Good) as [W _].
  destruct (expression_written _ _ _ _ (Forall_inv W)) as [Fit Y].
  split; [exact Fit|]. split; [exact Y|].
  pose proof (proj2 (image_lengths _ _ _ _ _ Good)) as Count.
  unfold block_count in Count. cbn [flat_map] in Count.
  rewrite app_nil_r, expression_needs, repeat_length, Same in Count. now symmetry.
Qed.

Lemma reserve_interval : forall bs pos count,
  Permutation (window bs pos count ++ remainder_blocks bs pos count) bs.
Proof.
  intros. unfold window, remainder_blocks.
  rewrite app_assoc. eapply Permutation_trans.
  - apply Permutation_app_tail, Permutation_app_comm.
  - rewrite <- app_assoc, !firstn_skipn. reflexivity.
Qed.

Theorem nested_resident : forall E low under V args im p pos D y u,
  read_image E low under (owners_of V args) im = true ->
  fetch V p = Some (enc_expression D y) -> borrowed_offsets under V p = Some pos ->
  forallb (accommodates E) (nested_nodes im pos D) = true ->
  NoDup (cells u) -> rows u = enc_terms D ->
  let f := nested_mapping im pos D u in
  let bs := map f (cells u) ++ surrounding im pos D in
  map f (cells u) = nested_nodes im pos D /\
  resident E (RInt (KU 32)) (RInt (KI 128)) f (cells u) /\
  disjoint bs /\ Permutation bs (allocations im).
Proof.
  intros * Read Get At Check Unique Rows f bs.
  destruct (nested_expression _ _ _ _ _ _ _ _ _ _ Read Get At) as (_ & _ & _ & _ & Count).
  assert (Same : map f (cells u) = nested_nodes im pos D).
  { apply recover_blocks; [exact Unique|]. rewrite cells_length, Rows.
    unfold enc_terms. rewrite length_map. exact Count. }
  assert (Perm : Permutation bs (allocations im)).
  { unfold bs. rewrite Same. apply reserve_interval. }
  assert (All : disjoint bs).
  { destruct (image_storage _ _ _ _ _ Read) as [_ [[sorted [Q OK]] _]].
    exists sorted. split; [eapply Permutation_trans; eassumption|exact OK]. }
  split; [exact Same|]. split; [|exact (conj All Perm)].
  split.
  - apply (middle_blocks [] _ (surrounding im pos D)). exact All.
  - rewrite Same, Forall_forall. intros b Member. rewrite forallb_forall in Check.
    specialize (Check _ Member). apply accommodates_exact in Check. lia.
Qed.

Theorem nested_table : forall E low under V args im p pos D y u M n b d h H m,
  read_image E low under (owners_of V args) im = true ->
  fetch V p = Some (enc_expression D y) -> borrowed_offsets under V p = Some pos ->
  forallb (accommodates E) (nested_nodes im pos D) = true ->
  table_holds index_domain index_less M b u -> below n M -> rows u = enc_terms D ->
  lookup d H = Some (Cell h (VMap None (RInt (KU 32)) (RInt (KI 128)) (enc_terms D))) ->
  let f := nested_mapping im pos D u in
  let bs := map f (cells u) ++ surrounding im pos D in
  table_rep E (RInt (KU 32)) (RInt (KI 128)) f index_domain index_less b d None h u
    (State M n) (State H m) /\
  disjoint bs /\ Permutation bs (allocations im).
Proof.
  intros * Read Get At Ready Table Bound Rows Lookup f bs.
  pose proof (table_owned _ _ _ _ _ Table) as Owned.
  apply NoDup_cons_iff in Owned as [_ Unique].
  destruct (nested_resident _ _ _ _ _ _ _ _ _ _ _ Read Get At Ready Unique Rows)
    as [_ [Live Both]].
  split; [|exact Both]. constructor; [exact Table|exact Bound|exact Live|].
  now rewrite Rows.
Qed.
