From Stdlib Require Import List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxSemantics NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeCxxHeapLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelLinearState NativeOrderedTable NativeKernelOrderedTable NativeKernelOrderedTableRotate
  NativeKernelOrderedTableHeights NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrKernelMembers NativeUnrAdaptive NativeUnrBufferMachine
  NativeUnrTableMachine NativeUnrTableLoan NativeUnrTablePickedHost NativeUnrTablePicks
  NativeUnrTableTree NativeUnrTableMembers NativeUnrTableSites NativeUnrTableStored NativeUnrTableAgreement
  NativeUnrTableProjection NativeUnrTableStorage NativeUnrTableRouting NativeUnrTableAllocation
  NativeUnrTableDonors NativeUnrTableAddressPath NativeUnrTableNaturalInsert.
From CppL Require NativeCxxMaps NativeUnrBufferSource.
From CppL Require NativeCxxFrames NativeUnrTableEnds.

From CppL Require Import NativeUnrTableReclamation NativeUnrTableOwnership NativeUnrTableOrigin.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module C := NativeCxxLogic.
Module D := NativeUnrTableEnds.
Local Abbreviation field a f := (NativeCxxValue.member (at_cell a) f).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Local Abbreviation store R := (memory (space R)).

Definition saves_except R s q :=
  owned_heap (save R s) /\
  forall p u, addresses R p = Some u -> u <> q ->
    exists l cs, same_place l p = true /\ footprint (store R) (l,u) cs /\ NoDup cs /\
    forall c, In c cs -> lookup c (memory (node_store s)) = lookup c (store R).

Lemma region_head : forall M p q cs, footprint M (p,q) cs -> hd_error cs = Some q.
Proof.
  intros * (g & t & Table & How).
  destruct (same_place _ _) in How;[destruct How as (ts & _ & ->)|subst cs];reflexivity.
Qed.

Lemma kept_table : forall M N l q cs g t, footprint M (l,q) cs ->
  (forall c, In c cs -> lookup c N = lookup c M) ->
  table_in M q g t -> table_in N q g t.
Proof.
  intros * (g' & t' & Other & How) Same Table.
  pose proof (read_table_exact _ _ _ _ Table) as Eq.
  rewrite (read_table_exact _ _ _ _ Other) in Eq. injection Eq as ->.
  apply (frame_slot _ _ _ _ _ Table).
  destruct (same_place _ _) in How;[|now subst cs].
  destruct How as (ts & _ & ->).
  intros c [Eq|Used];apply Same;[now left|right;apply in_or_app;now left].
Qed.

Lemma saved_table : forall R s q p u g t, saves_except R s q ->
  addresses R p = Some u -> u <> q -> table_in (store R) u g t ->
  table_in (memory (node_store s)) u g t.
Proof.
  intros * [_ Keep] Addr Diff Table.
  destruct (Keep _ _ Addr Diff) as (l & cs & _ & Item & _ & Same).
  exact (kept_table _ _ _ _ _ _ _ Item Same Table).
Qed.

(* A member may rebalance any part of its own tree. The identities of
   every other tree and the outstanding return value stay fixed. *)
Lemma replace_region : forall R s p q, owned_heap R ->
  C.below (next (space R)) (store R) -> addresses R p = Some q ->
  (forall l cs, same_place l p = true -> footprint (store R) (l,q) cs ->
     NoDup cs ->
     exists ds, footprint (memory (node_store s)) (l,q) ds /\ NoDup ds /\
       (forall c, c < next (space R) -> ~ In c cs ->
         ~ In c ds /\ lookup c (memory (node_store s)) = lookup c (store R))) ->
  saves_except R s q.
Proof.
  intros R s p q (regions & Layout & Unique & Loose) Low Addr Change.
  unfold addresses in Addr. destruct (find _ _) as [[l slot]|] eqn:At;[|discriminate].
  injection Addr as ->. apply find_some in At as [Here Same].
  pose proof (occupied _ _ Layout Loose Low) as Bound.
  apply in_split in Here as (before & after & Eq). rewrite Eq in Layout.
  apply Forall2_app_inv_l in Layout as (left & rest & Prefix & Suffix & ->).
  inversion Suffix as [|? cs ? right Item Tail];subst.
  set (old := cells (detached R) ++ concat left ++ concat right).
  assert (Shape : Permutation (cells (detached R) ++ concat (left ++ cs :: right)) (cs ++ old)).
  { unfold old. rewrite concat_app. cbn [concat]. D.counted. }
  apply (Permutation_NoDup Shape) in Unique.
  destruct (Change l cs Same Item (nodup_app_left _ _ Unique)) as (ds & New & Distinct & Keep).
  assert (Fr : forall c, In c old ->
    ~ In c ds /\ lookup c (memory (node_store s)) = lookup c (store R)).
  { intros c InC. apply Keep.
    - apply Bound. apply (Permutation_in _ (Permutation_sym Shape)). apply in_or_app. now right.
    - intro Bad. exact (nodup_app_apart _ _ c Unique Bad InC). }
  split.
  2: { intros p' u Addr Diff.
       assert (Full : Forall2 (footprint (store R)) (headers R) (left ++ cs :: right)).
       { rewrite Eq. apply Forall2_app;[exact Prefix|now constructor]. }
       destruct (located _ _ _ _ _ Addr Full) as (w & xs & Match & Used & Elements).
       exists w,xs. split;[exact Match|]. split;[exact Elements|].
       split.
       { apply in_split in Used as (first & last & EqRows).
         assert (DistinctOld : NoDup (concat (left ++ cs :: right))).
         { apply (Permutation_NoDup (Permutation_sym Shape)) in Unique.
           exact (nodup_app_right _ _ Unique). }
         rewrite EqRows,concat_app in DistinctOld.
         exact (nodup_app_left _ _ (nodup_app_right _ _ DistinctOld)). }
       intros c InC. apply Fr,in_or_app. right.
       apply in_app_or in Used as [Used|[Same'|Used]].
       - apply in_or_app. left. apply in_concat. now exists xs.
       - exfalso. subst xs. apply Diff.
         pose proof (region_head _ _ _ _ Item) as A.
         rewrite (region_head _ _ _ _ Elements) in A. now injection A.
       - apply in_or_app. right. apply in_concat. now exists xs. }
  exists (left ++ ds :: right). split.
  - cbn [save headers]. rewrite Eq. apply Forall2_app.
    + apply (regions_frame _ _ _ _ Prefix). intros c Used. apply Fr.
      apply in_or_app. right. apply in_or_app. now left.
    + constructor;[exact New|]. apply (regions_frame _ _ _ _ Tail). intros c Used.
      apply Fr,in_or_app. right. apply in_or_app. now right.
  - split.
    + apply (Permutation_NoDup (l := ds ++ old)).
      * change (Permutation (ds ++ old) (cells (detached R) ++ concat (left ++ ds :: right))).
        unfold old. rewrite concat_app. cbn [concat]. D.counted.
      * apply nodup_app_iff. split;[exact Distinct|]. split;[exact (nodup_app_right _ _ Unique)|].
        intros c Used InC. exact (proj1 (Fr c InC) Used).
    + apply (detached_frame _ _ _ Loose). intros c InC. apply Fr,in_or_app. now left.
Qed.

Definition ordinary p := same_place p (field (root p) F_values_) = false.

Lemma slot_unique : forall R p l q, separated R ->
  addresses R p = Some q -> addresses R l = Some q -> same_place l p = true.
Proof.
  intros * Packed Addr At.
  destruct (same_place l p) eqn:Other;[reflexivity|exfalso].
  destruct (receiver_table _ _ _ Packed Addr) as (g & t & Table).
  pose proof (eq_trans (vacate_spares R p l Other) At) as Keep.
  unfold vacate in Keep. rewrite Addr,(read_table_exact _ _ _ _ Table) in Keep.
  destruct Packed as (regions & Layout & Unique).
  unfold addresses in Addr. destruct (find _ _) as [[w j]|] eqn:Here;[|discriminate].
  injection Addr as ->. apply find_some in Here as [Used Same]. cbn [fst] in Same.
  destruct (take_region _ _ _ _ _ _ Layout Unique Used Same)
    as (cs & rest & Item & Held & Apart).
  destruct (located _ _ _ _ _ Keep Held) as (v & xs & _ & Found & Part).
  apply (nodup_app_apart _ _ q Apart).
  - pose proof (region_head _ _ _ _ Item) as Head.
    destruct cs;[discriminate|]. injection Head as ->. now left.
  - apply in_concat. exists xs. split;[exact Found|].
    pose proof (region_head _ _ _ _ Part) as Head.
    destruct xs;[discriminate|]. injection Head as ->. now left.
Qed.

Definition spares_cache R s q :=
  forall a, addresses R (field a F_values_) = Some q ->
    memory (node_store s) = store R.

Definition ordinary_update R s q := saves_except R s q /\ spares_cache R s q.

Lemma ordinary_slot : forall R s p q, owned_heap R -> addresses R p = Some q ->
  ordinary p -> spares_cache R s q.
Proof.
  intros * Owned Addr Plain a Cache.
  pose proof (slot_unique _ _ _ _ (directory_owned _ Owned) Cache Addr) as Eq.
  unfold ordinary in Plain. rewrite (same_root _ _ Eq) in Plain.
  change (same_place p (field a F_values_) = false) in Plain. congruence.
Qed.

Lemma ordinary_saved : forall R s p q t g t' g',
  owned_heap R -> C.below (next (space R)) (store R) ->
  addresses R p = Some q -> ordinary p ->
  table_in (store R) q g t -> table_in (memory (node_store s)) q g' t' ->
  (forall c, In c (cells t') -> In c (cells t) \/ next (space R) <= c) ->
  (forall c, c < next (space R) -> ~ In c (q :: cells t) ->
    lookup c (memory (node_store s)) = lookup c (store R)) ->
  ordinary_update R s q.
Proof.
  intros * Own Low Addr Plain Table New Names Touch.
  split;[|exact (ordinary_slot _ _ _ _ Own Addr Plain)].
  apply (replace_region _ _ _ _ Own Low Addr). intros l cs Same (g0 & t0 & Slot & How) Unique.
  assert (Other : ordinary l).
  { unfold ordinary. destruct (same_place l (field (root l) F_values_)) eqn:Test;[|reflexivity].
    exfalso. unfold ordinary in Plain. rewrite (same_root _ _ Same) in Test.
    pose proof (NativeCxxFrames.same_place_paths p (field (root p) F_values_)
      (eq_trans (eq_sym (same_root _ _ Same)) (same_root _ _ Test))
      (eq_trans (eq_sym (place_paths _ _ Same)) (place_paths _ _ Test))) as Eq. congruence. }
  unfold ordinary in Other. rewrite Other in How. subst cs.
  pose proof (read_table_exact _ _ _ _ Slot) as Read.
  rewrite (read_table_exact _ _ _ _ Table) in Read. injection Read as <-.
  exists (q::cells t'). split.
  - exists g',t'. split;[exact New|]. now rewrite Other.
  - split;[exact (proj1 (proj2 (proj2 New)))|].
    intros c Lt Away. split;[|exact (Touch _ Lt Away)].
    intros [->|InT];[apply Away;now left|].
    destruct (Names _ InT) as [Old|Ge];[apply Away;now right|lia].
Qed.

Lemma write_nodes : forall s p x t g tree, write_through s p x = Some t ->
  table_in (memory (node_store s)) (slot s) g tree ->
  exists a, In a (cells tree) /\
    table_in (memory (node_store t)) (slot s) g (remapped a x tree) /\
    touches [a] (memory (node_store s)) (memory (node_store t)) /\ slot t = slot s.
Proof.
  intros * Write Table.
  unfold write_through in Write. rewrite (read_table_exact _ _ _ _ Table) in Write.
  destruct (version p);[|discriminate].
  destruct (skipn _ _) as [|step rest];[discriminate|]. destruct step;try discriminate.
  destruct rest as [|step rest];[discriminate|]. destruct step;try discriminate.
  destruct rest;[|discriminate]. destruct (same_place _ _);[|discriminate].
  destruct (nth_error _ _) as [a|] eqn:At;[|discriminate].
  pose proof (nth_error_In _ _ At) as Here. exists a. split;[exact Here|].
  destruct Table as (Header & Nodes & Unique & Height & Avl).
  pose proof (proj1 (NoDup_cons_iff _ _) Unique) as [Apart Du].
  destruct (remapped_nodes _ x _ _ _ Nodes Du Here) as (ga & key & val & l & r & par & hh & Read & Updated).
  assert (Ne : slot s <> a) by (intro Eq;rewrite <- Eq in Here;exact (Apart Here)).
  cbn [mapped_spot spot_assign blocks memory next client autos operation asked] in Write.
  unfold assign in Write. cbn in Write. rewrite Read in Write.
  injection Write as <-.
  cbn [stored_at node_store blocks memory]. split.
  - unfold table_in,table_object in *. rewrite remapped_owner,remapped_cells,lookup_update_other by exact Ne.
    exact (conj Header (conj Updated (conj Unique
      (conj (remapped_heights _ _ _ Height) (remapped_balanced _ _ _ Avl))))).
  - split;[|reflexivity]. intros c Other. apply lookup_update_other. intros ->. apply Other. now left.
Qed.

Theorem write_owned : forall R s p x t,
  owned_heap R -> C.below (next (space R)) (store R) ->
  addresses R (receiver s) = Some (slot s) -> ordinary (receiver s) ->
  memory (node_store s) = store R -> write_through s p x = Some t ->
  ordinary_update R t (slot t).
Proof.
  intros * Own Low Addr Plain Heap Write.
  destruct (receiver_table _ _ _ (directory_owned _ Own) Addr) as (g & tree & Table).
  rewrite <- Heap in Table.
  destruct (write_nodes _ _ _ _ _ _ Write Table) as (a & Here & After & Frame & Slot).
  rewrite Slot.
  rewrite Heap in Table,Frame.
  apply (ordinary_saved _ _ _ _ _ _ _ _ Own Low Addr Plain Table After).
  - rewrite remapped_cells. intros c Used. now left.
  - intros c _ Away. apply Frame. intros [->|[]]. apply Away. now right.
Qed.

Lemma unchanged_space : forall R s q, owned_heap R -> memory (node_store s) = store R ->
  saves_except R s q.
Proof.
  intros * Own Eq. split.
  - unfold owned_heap,detached. cbn [headers outgoing save space]. now rewrite Eq.
  - intros p u Addr _. destruct Own as (regions & Layout & Unique & _).
    destruct (located _ _ _ _ _ Addr Layout) as (l & cs & Same & Used & Parts).
    exists l,cs. rewrite Eq. split;[exact Same|]. split;[exact Parts|]. split;[|reflexivity].
    apply in_split in Used as (first & last & ->). rewrite concat_app in Unique.
    exact (nodup_app_left _ _ (nodup_app_right _ _ (nodup_app_right _ _ Unique))).
Qed.

Lemma unchanged_ordinary : forall R s q, owned_heap R -> memory (node_store s) = store R ->
  ordinary_update R s q.
Proof. intros * Own Eq. split;[exact (unchanged_space _ _ _ Own Eq)|now intros a _]. Qed.

Lemma natural_put : forall E T ix x found made h cq g t keys ns full reply R s p,
  owned_heap R -> blocks h = space R -> addresses R p = Some cq -> ordinary p ->
  natural_table T h cq g t keys -> put_natural E T ix x found made h cq g t keys ns full reply ->
  memory (node_store s) = memory (blocks full) -> ordinary_update R s cq.
Proof.
  intros * Owned Initial Addr Plain (_ & _ & Table & _ & Small)
    (_ & _ & _ & _ & j & [(a & _ & _ & _ & _ & Same & _)|(_ & _ & _ & Result)]) After.
  - apply unchanged_ordinary;[exact Owned|]. now rewrite After,Same,Initial.
  - match type of Result with context [match ?r with _ => _ end] => destruct r as [err|] end.
    + apply unchanged_ordinary;[exact Owned|]. now rewrite After,(proj2 Result),Initial.
    + destruct Result as (_ & _ & _ & Touch & t' & (_ & _ & New & _) & _ & Cells).
      rewrite Initial in Small,Table,Touch,Cells.
      rewrite <- After in New,Touch.
      apply (ordinary_saved _ _ _ _ _ _ _ _ Owned Small Addr Plain Table New).
      * intros c Here. rewrite Cells in Here. apply NativeCxxMaps.in_insert_at in Here.
        destruct Here as [->|Old];[right;apply Nat.le_refl|now left].
      * intros c Lt Away. apply Touch. intros [Eq|Bad];[subst c;exact (Nat.lt_irrefl _ Lt)|exact (Away Bad)].
Qed.

Definition response_memory (back : B.point) : NativeCxxLogic.heap :=
  match snd (snd back) with
  | H.PRunning _ _ own h | H.PUnwound _ _ own h => memory (src own h)
  | _ => [] end.

Theorem numeric_return : forall i R sigma own h k K M c D m T cq gq t keys g p q ix id args raw x s es after back,
  let stored := HStore (State [] c) (State M c) (space R) (calls R) (claims R) in
  let cmd := Invoke id (inserting p q args) k in
  let y := (allocator (environment i),(sigma,H.PRunning cmd K own h)) in
  let d := (sigma,Running cmd K (State M c)) in
  owned_heap R -> space R = State D m ->
  addresses R p = Some cq -> ordinary p ->
  natural_table T stored cq gq t keys -> map_at T (rows t) g (State M c) p -> own_object p ->
  fetch M q = Some (V_index ix) -> fits_index ix -> insert_arguments T M id args raw x ->
  coerce kernel_layout conversion_depth (i_value T) raw = Some x ->
  B.observes i y d -> locate R y = Some s ->
  walk segment event segment_step (AtSite s y) es (AtClient after back) ->
  ordinary_update R after (slot after) /\
  exists t' keys', table_in (memory (node_store after)) cq gq t' /\
    keyed_by t' keys' /\ fetch (response_memory back) p = Some (map_value T (rows t')).
Proof.
  intros * Own Mem Addr Plain Table Map Object Got Fit Args Coerce View Found Run.
  assert (Client : B.client_at i y d).
  { destruct View as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  assert (Target : target (memory (view NativeUnrBufferSource.kernel_anatomy own h)) id (inserting p q args) = Some p).
  { destruct Args;reflexivity. }
  pose proof (located_at _ _ _ _ _ _ _ _ _ _ _ _ Target Addr Found) as Site.
  rewrite Site,Mem in Run.
  unfold stored in Table. rewrite Mem in Table.
  destruct (insert_segment i sigma (local_store s) T sigma own h k K M c D m (calls R) (claims R)
    cq gq t keys g p q ix id args raw x Table Map Object Got Fit Args Coerce Client)
    as (full & physical & events & steps & ns & saved & N & f & r & tree & keys' & g' &
        Move & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Next & (_ & _ & Held & Keys & _) & Map' & _ & _ & Put & _).
  destruct (NativeUnrTableRecorded.one_receipt _ _ _ Run eq_refl _ _ Move eq_refl) as [_ Back].
  assert (Header : slot after = cq) by (injection Back as -> _;reflexivity).
  split.
  2: { injection Back as -> ->. exists tree,keys'. split;[exact Held|]. split;[exact Keys|].
       destruct Next as [[_ See] _]. pose proof (map_fetch _ _ _ _ _ Map') as Get.
       destruct r;inversion See;subst;exact Get. }
  rewrite Header. exact (natural_put _ _ _ _ _ _ (HStore (State [] c) (State M c) (State D m) (calls R) (claims R)) cq gq t keys ns full physical R after p Own (eq_sym Mem) Addr Plain Table Put
    (same_blocks _ _ _ _ Run _ _ _ Move)).
Qed.
