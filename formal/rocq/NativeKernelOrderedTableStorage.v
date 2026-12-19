(* Storage of the nodes owned by one or more live OrderedTables. *)
From Stdlib Require Import List ZArith Lia Permutation.
From CppL Require Import Syntax NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxRepresentation NativeCxxHeap NativeCxxHeapLogic
  NativeKernelProgram NativeKernelEncoding NativeKernelTrees NativeKernelTreeCopies
  NativeKernelLinearState NativeKernelOrderedTable NativeKernelOrderedTableRotate
  NativeKernelOrderedTableInsert NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableRemovePure NativeKernelOrderedTableRemoveErase NativeKernelOrderedTableCopy
  NativeKernelPlatforms.
Import ListNotations.
Local Open Scope nat_scope.

(* The non-overlapping members row, left, right, parent and height in
   ordered_table.hpp. Padding can only increase the storage required. *)
Definition node_members (E : platform) (tk tv : rty) : Z :=
  (object_size E (RPair tk tv) + 2 * object_size E (RUniq (RClass s_node)) +
   object_size E RPtr + object_size E (RInt (KI 32)))%Z.

Lemma node_bytes : forall E tk tv, (5 <= node_members E tk tv)%Z.
Proof.
  intros. unfold node_members. pose proof (object_positive E (RPair tk tv)).
  pose proof (object_positive E (RUniq (RClass s_node))).
  pose proof (object_positive E RPtr). pose proof (object_positive E (RInt (KI 32))). lia.
Qed.

(* One placement for all live owners. Each owning edge denotes an
   allocation, so two edges cannot use the same bytes. *)
Definition placed_nodes (E : platform) (tk tv : rty) (ids : list nat) : Prop :=
  exists place : nat -> block, disjoint (map place ids) /\
    Forall (fun b => (node_members E tk tv <= extent b)%Z) (map place ids).

Lemma allocated_total : forall E tk tv bs,
  Forall (fun b => (node_members E tk tv <= extent b)%Z) bs ->
  (5 * Z.of_nat (List.length bs) <= total bs)%Z.
Proof.
  intros E tk tv bs H. pose proof (node_bytes E tk tv).
  induction H; unfold total in *; cbn [List.length fold_right] in *; lia.
Qed.

Lemma placed_rows : forall E tk tv t, placed_nodes E tk tv (cells t) ->
  (Z.of_nat (List.length (rows t)) < 2 ^ 62)%Z.
Proof.
  intros E tk tv t [f [D F]]. pose proof (disjoint_total _ D) as T.
  pose proof (allocated_total _ _ _ _ F) as A. rewrite length_map, cells_length in A.
  unfold size_max, size_bits in T. lia.
Qed.

Lemma laid_minimum : forall bs l b, laid l bs -> In b bs -> (l <= base b)%Z.
Proof.
  induction bs as [|a bs IH]; intros l b L I; [contradiction|].
  destruct L as [A [B C]]. destruct I as [<-|I]; [exact A|].
  pose proof (IH _ _ C I). lia.
Qed.

Lemma allocated_once : forall bs l, laid l bs ->
  Forall (fun b => (0 < extent b)%Z) bs -> NoDup bs.
Proof.
  induction bs as [|b bs IH]; intros l L F; [constructor|].
  destruct L as [_ [_ Lt]]. inversion_clear F as [|? ? B Bs].
  constructor; [intro I; pose proof (laid_minimum _ _ _ Lt I); lia | eapply IH; eassumption].
Qed.

Lemma placed_unique : forall E tk tv ids, placed_nodes E tk tv ids -> NoDup ids.
Proof.
  intros E tk tv ids [f [[bs [P L]] F]].
  apply (NoDup_map_inv f). eapply Permutation_NoDup; [exact (Permutation_sym P)|].
  eapply allocated_once; [exact L|].
  apply (Permutation_Forall P). apply Forall_forall. intros b I.
  apply Forall_forall with (x:=b) in F; [pose proof (node_bytes E tk tv); lia | exact I].
Qed.

Lemma distinct_owners : forall E tk tv t u,
  placed_nodes E tk tv (cells t ++ cells u) ->
  forall c, In c (cells t) -> ~ In c (cells u).
Proof.
  intros E tk tv t u P. apply placed_unique, nodup_app_iff in P. exact (proj2 (proj2 P)).
Qed.

(* The two key types instantiated by linear.cpp and certificate.cpp. *)
Inductive native_key : rty -> value -> Prop :=
| index_key : forall z, in_kind (KU 32) z = true -> native_key (RInt (KU 32)) (VInt (KU 32) z)
| typed_key : forall w s t, native_key (RClass C_TypedTerm) (enc_typed w s t).

Lemma key_storage : forall tk x, native_key tk x -> key_ready tk x /\ copying x = CopyOk.
Proof.
  intros tk x K. destruct K as [z I|w s t].
  - repeat split; try discriminate; try reflexivity.
    cbn [coerce conversion_depth]. rewrite convert_in_kind by exact I. reflexivity.
  - split; [repeat split; discriminate || reflexivity|].
    cbn [enc_typed enc_int copying]. rewrite intact_term. reflexivity.
Qed.

(* A pair of allocations can be placed. Counting the same cell twice
   cannot describe two live nodes, even in an otherwise empty store. *)
Lemma place_distinct_nodes :
  placed_nodes gnu_example (RInt (KU 32)) (RInt (KI 128)) [0; 1].
Proof.
  exists (fun id => Block (64 * Z.of_nat id) 64). split.
  - exists [Block 0 64; Block 64 64]. split; [apply Permutation_refl | vm_compute; intuition discriminate].
  - repeat constructor; vm_compute; discriminate.
Qed.

Lemma reject_shared_node : forall E tk tv i, ~ placed_nodes E tk tv [i; i].
Proof.
  intros E tk tv i P. apply placed_unique in P. inversion P. simpl in *. tauto.
Qed.

Theorem placed_subscript : forall refuse tk tv less, steady less -> forall M n a t dom ltb kq x xv,
  strict_weak dom less ltb -> table_holds dom ltb M a t -> below n M -> placed_nodes refuse tk tv (cells t) ->
  dom x -> native_key tk x -> fetch M kq = Some x -> blank kernel_layout 8 tv = Some xv ->
  ~ In (root kq) (a :: cells t) ->
  wp (table_run refuse tk tv less tb_subscript [RLoc (at_cell a); RLoc kq])
     (subscripted refuse dom ltb less M a t x xv n) (unplaced dom ltb M M a t (RLoc kq) x [] xv) (State M n).
Proof.
  intros refuse tk tv less St M n a t dom ltb kq x xv SW H B0 Place Dx Key Fk Bv Away.
  destruct (key_storage _ _ Key) as [Sk Ck].
  exact (table_subscript_spec refuse tk tv less St M n a t dom ltb kq x xv SW H B0
    (placed_rows _ _ _ _ Place) Dx Fk ltac:(congruence) (proj1 Sk) Bv Away).
Qed.

Theorem placed_try_emplace : forall refuse tk tv less, steady less -> forall M n a t dom ltb kq rk x rs xv M1 M2,
  strict_weak dom less ltb -> table_holds dom ltb M a t -> below n M -> placed_nodes refuse tk tv (cells t) ->
  dom x -> native_key tk x -> (rk = RLoc kq \/ rk = RMove kq) -> fetch M kq = Some x -> taken rk x M M1 ->
  made tv rs xv M1 M2 -> (forall c, In c (source rk :: sources rs) -> ~ In c (a :: cells t)) ->
  wp (table_run refuse tk tv less tb_try_emplace (RLoc (at_cell a) :: rk :: rs))
     (emplaced refuse dom ltb less M M2 a t x xv n) (unplaced dom ltb M M1 a t rk x rs xv) (State M n).
Proof.
  intros refuse tk tv less St M n a t dom ltb kq rk x rs xv M1 M2 SW H B0 Place Dx Key Rk Fk Tk Mv Away.
  destruct (key_storage _ _ Key) as [Sk Ck].
  exact (table_try_emplace_spec refuse tk tv less St M n a t dom ltb kq rk x rs xv M1 M2 SW H B0
    (placed_rows _ _ _ _ Place) Dx Rk Fk Tk Sk Mv Away).
Qed.

Theorem placed_emplace : forall refuse tk tv less, steady less -> forall M n a t dom ltb kq rk x vq rv xv M1 M2,
  strict_weak dom less ltb -> table_holds dom ltb M a t -> below n M -> placed_nodes refuse tk tv (cells t) ->
  dom x -> native_key tk x -> (rk = RLoc kq \/ rk = RMove kq) -> fetch M kq = Some x -> taken rk x M M1 ->
  (rv = RLoc vq \/ rv = RMove vq) -> made tv [rv] xv M1 M2 -> (forall c, In c (source rk :: sources [rv]) -> ~ In c (a :: cells t)) ->
  wp (table_run refuse tk tv less tb_emplace [RLoc (at_cell a); rk; rv])
     (emplaced refuse dom ltb less M M2 a t x xv n) (unplaced dom ltb M M1 a t rk x [rv] xv) (State M n).
Proof.
  intros refuse tk tv less St M n a t dom ltb kq rk x vq rv xv M1 M2 SW H B0 Place Dx Key Rk Fk Tk Rv Mv Away.
  destruct (key_storage _ _ Key) as [Sk Ck].
  exact (table_emplace_spec refuse tk tv less St M n a t dom ltb kq rk x vq rv xv M1 M2 SW H B0
    (placed_rows _ _ _ _ Place) Dx Rk Fk Tk Sk Rv Mv Away).
Qed.

Theorem placed_erase : forall refuse tk tv less, steady less -> forall M n a t dom ltb q x,
  strict_weak dom less ltb -> table_holds dom ltb M a t -> fetch M q = Some x -> dom x -> below n M ->
  placed_nodes refuse tk tv (cells t) ->
  wp (table_run refuse tk tv less tb_erase [RLoc (at_cell a); RLoc q])
     (erased_table dom ltb less M a t x n) (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less St M n a t dom ltb q x SW H F Dx B0 Place.
  exact (table_erase_spec refuse tk tv less St M n a t dom ltb q x SW H F Dx B0
    (placed_rows _ _ _ _ Place)).
Qed.

Theorem placed_copy_assign_keeps : forall refuse tk tv less, steady less -> forall M n a b t u dom ltb,
  table_holds dom ltb M a t -> table_holds dom ltb M b u -> a <> b -> below n M -> copyable tk tv u ->
  placed_nodes refuse tk tv (cells t ++ cells u) ->
  wp (table_run refuse tk tv less tb_copy_assign [RLoc (at_cell a); RLoc (at_cell b)])
     (fun s r => r = RLoc (at_cell a) /\ exists u', copy_of u u' /\ rows u' = rows u /\
        table_holds dom ltb (memory s) a u' /\ table_holds dom ltb (memory s) b u)
     (fun s e => memory s = M /\ copy_fails u e) (State M n).
Proof.
  intros refuse tk tv less St M n a b t u dom ltb Ha Hb D B0 Cp Place.
  exact (table_copy_assign_keeps refuse tk tv less St M n a b t u dom ltb Ha Hb D B0 Cp (distinct_owners _ _ _ _ _ Place)).
Qed.
