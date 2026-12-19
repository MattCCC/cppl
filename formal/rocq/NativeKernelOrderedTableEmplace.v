(* detail::OrderedTable try_emplace, emplace and operator[] from their source, against the machine's map_emplace and
   map_subscript. *)
From Stdlib Require Import ZArith List String Bool Arith Lia Sorting Permutation.
From CppL Require Import NativeOrderedTable NativeOrderedBalance NativeCxxPlatform.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeCxxLogic NativeCxxDepth NativeCxxHeap NativeCxxHeapLogic NativeCxxHeapDepth
  NativeKernelFrameBuffer NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableRotateRight NativeKernelOrderedTableBalance NativeKernelOrderedTableRebalance NativeKernelOrderedTableHeights
  NativeKernelOrderedTableInsert NativeKernelOrderedTableInsertRight.
Import ListNotations.
Local Open Scope exec_scope.


#[local] Arguments wp : simpl never.
#[local] Arguments chain : simpl never.
#[local] Arguments ret : simpl never.
#[local] Arguments raise : simpl never.
#[local] Arguments undefined : simpl never.
#[local] Arguments load : simpl never.
#[local] Arguments peek : simpl never.
#[local] Arguments store : simpl never.
#[local] Arguments quiet : simpl never.
#[local] Arguments then_ : simpl never.
#[local] Arguments catching : simpl never.
#[local] Arguments with_cell : simpl never.
#[local] Arguments NativeCxxMachine.repeat : simpl never.
#[local] Arguments acquire : simpl never.
#[local] Arguments new_cell : simpl never.
#[local] Arguments free_cell : simpl never.
#[local] Arguments heap_run : simpl never.
#[local] Arguments binary : simpl never.
#[local] Arguments copy : simpl never.
#[local] Arguments into : simpl never.
#[local] Arguments truthy : simpl never.
#[local] Arguments local : simpl never.
#[local] Arguments htruth : simpl never.
#[local] Arguments hinto : simpl never.
#[local] Arguments put : simpl never.
#[local] Arguments drop : simpl never.
#[local] Arguments pointed : simpl never.
#[local] Arguments call_member : simpl never.
#[local] Arguments hmethod : simpl never.
#[local] Arguments dereference_heap : simpl never.

#[local] Arguments depth : simpl never.
#[local] Arguments owner_of : simpl never.
#[local] Arguments refreshed : simpl never.
#[local] Arguments forwarding : simpl never.
#[local] Arguments class_templates : simpl never.
#[local] Arguments blank : simpl never.
Definition tb_try_emplace := Eval vm_compute in table_function "detail::OrderedTable::try_emplace".
Definition tb_emplace := Eval vm_compute in table_function "detail::OrderedTable::emplace".
Definition tb_subscript := Eval vm_compute in table_function "detail::OrderedTable::operator[]".
Ltac estep := repeat (first [ lazymatch goal with
  | |- wp (members_of _) _ _ _ => unfold members_of
  | |- wp (copy _ (VInt _ _)) _ _ _ => unfold copy
  | |- wp (copy _ (VBool _)) _ _ _ => unfold copy
  | |- wp (pointed (VPtr (Some _))) _ _ _ => apply wp_pointed_cell
  | |- wp (hinto _ _ (RPair _ _) (RVal _)) _ _ _ => apply wp_hinto_value; unfold initialize end
  | istep1 | progress rewrite ?Nat.eqb_refl | settle_forwarding
  | eapply wp_member; [ifetch |] ]; cbn).

Lemma table_frame : forall dom ltb M M' a t, table_holds dom ltb M a t ->
  (forall c, In c (a :: cells t) -> lookup c M' = lookup c M) -> table_holds dom ltb M' a t.
Proof.
  intros dom ltb M M' a t [[g L] N ND D S B] F. constructor; try assumption.
  - exists g. rewrite (F a (or_introl eq_refl)). exact L.
  - eapply nodes_in_frame; [| exact N]. intros c I. exact (F c (or_intror I)).
Qed.
Lemma nth_insert_at : forall A m (y : A) L, m <= List.length L -> nth_error (insert_at m y L) m = Some y.
Proof.
  intros. unfold insert_at. rewrite nth_error_app2 by (rewrite length_firstn; lia).
  rewrite length_firstn, Nat.min_l, Nat.sub_diag by lia. reflexivity.
Qed.
(* The table after an insertion that added the node b: rows at their sorted place, balanced, owned once. *)
Lemma holds_inserted : forall dom less ltb M M3 a g t t' x xv b m,
  strict_weak dom less ltb -> table_holds dom ltb M a t -> dom x -> ~ In b (a :: cells t) ->
  lookup a M3 = Some (Cell g (holder s_table [] [] s_root (owner_of t'))) -> nodes_in M3 None t' ->
  Permutation (cells t') (b :: cells t) -> locate ltb x (rows t) 0 = (m, false) -> rows t' = insert_at m (x, xv) (rows t) ->
  heights_ok t' -> avl_balanced (shape t') -> (depth t' < 2 ^ 31)%Z -> table_holds dom ltb M3 a t'.
Proof.
  intros dom less ltb M M3 a g t t' x xv b m SW H Dx Nb L N Pc Lc Rw Hs Av Dt.
  constructor.
  - exists g. exact L.
  - exact N.
  - apply (Permutation_NoDup (l := a :: b :: cells t)); [apply perm_skip; apply Permutation_sym; exact Pc|].
    apply nodup_insert2; [exact (table_owned _ _ _ _ _ H) | exact Nb].
  - rewrite Rw. pose proof (table_keys _ _ _ _ _ H) as D. rewrite Forall_forall in D |- *. intros row I.
    apply (Permutation_in _ (insert_at_perm _ m (x, xv) (rows t))) in I. destruct I as [<-|I]; [exact Dx | exact (D _ I)].
  - rewrite Rw. apply StronglySorted_Sorted. eapply sorted_insert_at; [exact SW | exact Dx | exact (table_keys _ _ _ _ _ H)
      | exact (sorted_strongly _ _ _ _ SW (table_keys _ _ _ _ _ H) (table_sorted _ _ _ _ _ H)) | exact Lc].
  - apply balanced_of_parts; assumption.
Qed.

(* const_iterator(n) from a pointer held in q, keeping the heap's bound. *)
Lemma iterator_at_spec : forall refuse tk tv less, steady less -> forall M n q o,
  fetch M q = Some (VPtr o) -> below n M ->
  wp (table_run refuse tk tv less tb_iterator [RLoc q])
     (fun s r => memory s = M /\ n <= next s /\ r = RVal (VObj s_iterator [(s_position, VPtr o)])) (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less St M n q o F B. pose proof (fetch_below _ _ _ _ B F) as Bq.
  table_enter tb_iterator. cbn. go.
  apply wp_cell. cbn. go.
  eapply wp_hinto_pointer; [rewrite fetch_cons_other by lia; exact F|]. cbn. go.
  eapply wp_hinto_pointer; [fetch_tac|]. cbn. go.
  eapply wp_store; [eapply assign_field; [look; reflexivity | reflexivity]|].
  rewrite update_cons_ne by lia. rewrite update_cons_eq. cbn. go. apply wp_unwinding. go. cbn. go.
  eapply wp_peek; [fetch_tac|]. go. cbn. repeat split; lia.
Qed.
(* What try_emplace leaves: the table holds the rows with (x, xv) at the place position finds when x is absent, in the
   one new node b, else the same rows and heap; the result is the iterator at that row and whether it was added. *)
Definition emplaced (E : platform) (dom : value -> Prop) (ltb : value -> value -> bool) (less : precedes) (M M2 : heap) (a : nat)
    (t : tree) (x xv : value) (n : nat) (s : state) (r : rv) : Prop :=
  n <= next s /\ below (next s) (memory s) /\ forall s0, exists i found,
  ends (position less x (rows t) 0) s0 (Returned s0 (i, found)) /\ exists t',
  table_holds dom ltb (memory s) a t' /\
  r = RVal (VPair (VObj s_iterator [(s_position, VPtr (option_map at_cell (nth_error (cells t') i)))]) (VBool (negb found))) /\
  if found then t' = t /\ memory s = M
  else rows t' = insert_at i (x, xv) (rows t) /\ exists b, n <= b /\ nth_error (cells t') i = Some b /\
    node_grant E n b /\ cells t' = insert_at i b (cells t) /\
    map fst (memory s) = map fst M2 ++ [b] /\ touches (b :: a :: cells t) M2 (memory s).
(* What a failed try_emplace leaves: the table as it was and no new cell; the key taken only when the element failed. *)
Definition unplaced (dom : value -> Prop) (ltb : value -> value -> bool) (M M1 : heap) (a : nat) (t : tree) (rk : rv)
    (x : value) (rs : list rv) (xv : value) (s : state) (e : exception_kind) : Prop :=
  table_holds dom ltb (memory s) a t /\
  (memory s = M /\ (only_allocation e \/ throws rk x e) \/ memory s = M1 /\ fails rs xv e).

Lemma insert_error_kind : forall E n ltb t rk x rs xv M M1 s e,
  insert_error E n ltb t rk x rs xv M M1 s e ->
  memory s = M /\ (only_allocation e \/ throws rk x e) \/ memory s = M1 /\ fails rs xv e.
Proof.
  intros E n ltb t rk x rs xv M M1 s e [_ [[Keep [[j [_ Fail]]|Key]]|Other]].
  - left. split; [exact Keep|left; exact (serve_kind _ _ _ _ _ Fail)].
  - left. split; [exact Keep|right]. destruct rs; [exact (proj1 Key)|exact Key].
  - right. exact Other.
Qed.

(* try_emplace(key, args...): map_emplace on the rows. *)
Theorem table_try_emplace_spec : forall refuse tk tv less, steady less -> forall M n a t dom ltb kq rk x rs xv M1 M2,
  strict_weak dom less ltb -> table_holds dom ltb M a t -> below n M -> (Z.of_nat (List.length (rows t)) < 2 ^ 62)%Z ->
  dom x -> (rk = RLoc kq \/ rk = RMove kq) -> fetch M kq = Some x -> taken rk x M M1 -> key_ready tk x ->
  made tv rs xv M1 M2 -> (forall c, In c (source rk :: sources rs) -> ~ In c (a :: cells t)) ->
  wp (table_run refuse tk tv less tb_try_emplace (RLoc (at_cell a) :: rk :: rs))
     (emplaced refuse dom ltb less M M2 a t x xv n) (unplaced dom ltb M M1 a t rk x rs xv) (State M n).
Proof.
  intros refuse tk tv less St M n a t dom ltb kq rk x rs xv M1 M2 SW H B0 Len Dx Rk Fk Tk Sk Mv Away.
  unfold emplaced, unplaced.
  pose proof H as H0. destruct H0 as [[g L] Nt ND Dr So Bt].
  destruct (balanced_parts t Bt) as [Hs Av]. pose proof (balanced_short t Hs Av ltac:(lia)) as Dt.
  pose proof (fun c (I : In c (cells t)) => nodes_cells_below _ _ _ _ _ Nt B0 I) as Ct.
  assert (An : a < n) by exact (lookup_below _ _ _ _ B0 L).
  table_enter tb_try_emplace. cbn.
  destruct Rk as [-> | ->]; istep.
  all: rewrite app_nil_r; eapply wp_mono;
    [ eapply (insert_spec refuse tk tv less dom ltb St t M n a g s_table [] [] s_root None kq _ x rs xv M1 M2);
      [ exact SW | exact L | constructor | exact Nt | exact ND | exact B0 | exact Hs | exact Av | lia | exact Dr | exact Dx
      | first [left; reflexivity | right; reflexivity] | exact Fk | exact Tk | exact Sk | exact Mv | exact Away ]
    | intros [M3 n3] r3 Post | intros [M3 n3] e3 Exc ].
  2,4: apply insert_error_kind in Exc; cbn [memory] in Exc |- *; split; [| exact Exc];
    destruct Exc as [[-> _] | [-> _]]; [exact H | apply (table_frame _ _ M); [exact H |]];
    intros c0 I0; apply (taken_other _ _ _ _ _ Tk); intro E0; apply (Away c0 (or_introl (eq_sym E0))); exact I0.
  all: destruct Post as [Hn3 [Bs3 [b [Hb Hins]]]]; cbn [memory next] in Hn3, Bs3, Hins.
  all: pose proof (hinsert_rows dom less ltb x xv b t 0 SW Dx Dr (sorted_strongly _ _ _ _ SW Dr So)) as Hr.
  all: pose proof (hinsert_cells ltb x xv b t) as Pc. all: pose proof (hinsert_avl ltb x xv b t Hs Av) as Hav.
  all: destruct (hinsert ltb x xv b t) as [[t' c] [|]] eqn:Ei; cbn [fst] in Hav.
  all: destruct Hins as [Hr3 Hins]; destruct Hr3 as [-> | ->]; estep.
  all: eapply wp_mono; [eapply (iterator_at_spec _ _ _ _ St); [ifetch | apply below_cons; [eapply below_le; [exact Bs3 | lia] | lia]]
    | intros [M4 n4] r4 [E4 [Hn4 ->]] | intros ? ? []].
  all: cbn [memory next] in E4, Hn4; subst M4; estep.
  all: split; [lia|]; split; [eapply below_le; [exact Bs3 | lia]|]; intros s0.
  all: pose proof (position_locate dom less ltb x (rows t) 0 s0 SW Dx Dr) as Ps.
  all: first
    [ destruct Hr as [-> [m [Lc [Rw Cw]]]]; rewrite Nat.add_0_l in Lc; rewrite Lc in Ps;
      destruct Hins as [Grant [Sp3 [To3 [La3 N3]]]];
      assert (Bm : m <= List.length (cells t))
        by (pose proof (locate_bound ltb x (rows t) 0) as Lb; rewrite Lc in Lb; cbn in Lb; rewrite cells_length; lia);
      exists m, false; split; [exact Ps|]; exists t'; split;
      [ eapply (holds_inserted dom less ltb M M3 a g t t' x xv b m); [exact SW | exact H | exact Dx
        | intros [E|E]; [lia | specialize (Ct _ E); lia] | exact La3 | exact N3
        | exact Pc | exact Lc | exact Rw | exact (proj1 Hav) | exact (proj1 (proj2 Hav)) | lia] |];
      rewrite Cw, nth_insert_at by exact Bm; split; [reflexivity|];
      split; [exact Rw|]; exists b; split; [lia|]; split; [reflexivity|];
      split; [eapply node_grant_before; [|exact Grant]; lia|]; split; [reflexivity|]; split; [exact Sp3 | exact To3]
    | destruct Hr as [-> [m [Lc Nm]]]; rewrite Nat.add_0_l in Lc; rewrite Lc in Ps; subst M3;
      exists m, true; split; [exact Ps|]; exists t; split; [exact H|]; rewrite Nm; split; [reflexivity | split; reflexivity] ].
Qed.

(* emplace(key, value): try_emplace with the one element argument. *)
Theorem table_emplace_spec : forall refuse tk tv less, steady less -> forall M n a t dom ltb kq rk x vq rv xv M1 M2,
  strict_weak dom less ltb -> table_holds dom ltb M a t -> below n M -> (Z.of_nat (List.length (rows t)) < 2 ^ 62)%Z ->
  dom x -> (rk = RLoc kq \/ rk = RMove kq) -> fetch M kq = Some x -> taken rk x M M1 -> key_ready tk x ->
  (rv = RLoc vq \/ rv = RMove vq) -> made tv [rv] xv M1 M2 -> (forall c, In c (source rk :: sources [rv]) -> ~ In c (a :: cells t)) ->
  wp (table_run refuse tk tv less tb_emplace [RLoc (at_cell a); rk; rv])
     (emplaced refuse dom ltb less M M2 a t x xv n) (unplaced dom ltb M M1 a t rk x [rv] xv) (State M n).
Proof.
  intros refuse tk tv less St M n a t dom ltb kq rk x vq rv xv M1 M2 SW H B0 Len Dx Rk Fk Tk Sk Rv Mv Away.
  destruct (table_object _ _ _ _ _ H) as [g L]. assert (An : a < n) by exact (lookup_below _ _ _ _ B0 L).
  table_enter tb_emplace. cbn.
  destruct Rk as [-> | ->]; destruct Rv as [-> | ->]; estep.
  all: eapply wp_mono;
    [ eapply (table_try_emplace_spec refuse tk tv less St M n a t dom ltb kq _ x [_] xv M1 M2);
      [ exact SW | exact H | exact B0 | exact Len | exact Dx | first [left; reflexivity | right; reflexivity]
      | exact Fk | exact Tk | exact Sk | exact Mv | exact Away ]
    | intros [M5 n5] r5 Post | intros s5 e5 Exc; exact Exc ].
  all: pose proof Post as P5; destruct P5 as [_ [_ P5]]; destruct (P5 (State M n)) as [i [found [_ [t' [_ [-> _]]]]]].
  all: unfold VPair; estep; exact Post.
Qed.

(* What operator[] leaves: the table holds the rows with (x, xv) at the place position finds when x is absent, in the
   one new node c, else the same rows and heap; the result is the element of the row in c. *)
Definition subscript_at (E : platform) (dom : value -> Prop) (ltb : value -> value -> bool) (less : precedes) (M : heap) (a : nat)
    (t : tree) (x xv : value) (n : nat) (s : state) (r : rv) s0 i found : Prop :=
  ends (position less x (rows t) 0) s0 (Returned s0 (i, found)) /\ exists t' c,
  table_holds dom ltb (memory s) a t' /\ nth_error (cells t') i = Some c /\
  r = RLoc (member (member (at_cell c) s_row) s_second) /\
  if found then t' = t /\ memory s = M
  else rows t' = insert_at i (x, xv) (rows t) /\ n <= c /\
    node_grant E n c /\ cells t' = insert_at i c (cells t) /\
    map fst (memory s) = map fst M ++ [c] /\ touches (c :: a :: cells t) M (memory s).

Definition subscripted E dom ltb less M a t x xv n (s : state) r :=
  n <= next s /\ below (next s) (memory s) /\ forall s0, exists i found,
  subscript_at E dom ltb less M a t x xv n s r s0 i found.

(* operator[](key): map_subscript on the rows, the element value-initialized. *)
Theorem table_subscript_trace : forall refuse tk tv less, steady less -> forall M n a t dom ltb kq x xv,
  strict_weak dom less ltb -> table_holds dom ltb M a t -> below n M -> (Z.of_nat (List.length (rows t)) < 2 ^ 62)%Z ->
  dom x -> fetch M kq = Some x -> copying x <> CopyMoved -> settled kernel_layout tk x -> blank kernel_layout 8 tv = Some xv ->
  ~ In (root kq) (a :: cells t) ->
  wp (table_run refuse tk tv less tb_subscript [RLoc (at_cell a); RLoc kq])
     (subscripted refuse dom ltb less M a t x xv n) (insert_error refuse n ltb t (RLoc kq) x [] xv M M) (State M n).
Proof.
  intros refuse tk tv less St M n a t dom ltb kq x xv SW H B0 Len Dx Fk Ck Sk Bv Away.
  unfold subscripted, subscript_at, unplaced.
  pose proof H as H0. destruct H0 as [[g L] Nt ND Dr So Bt].
  destruct (balanced_parts t Bt) as [Hs Av]. pose proof (balanced_short t Hs Av ltac:(lia)) as Dt.
  pose proof (fun c (I : In c (cells t)) => nodes_cells_below _ _ _ _ _ Nt B0 I) as Ct.
  assert (An : a < n) by exact (lookup_below _ _ _ _ B0 L).
  table_enter tb_subscript. cbn. estep.
  eapply wp_mono;
    [ eapply (insert_spec refuse tk tv less dom ltb St t M n a g s_table [] [] s_root None kq (RLoc kq) x [] xv M M);
      [ exact SW | exact L | constructor | exact Nt | exact ND | exact B0 | exact Hs | exact Av | lia | exact Dr | exact Dx
      | left; reflexivity | exact Fk | split; [exact Fk | split; [exact Ck | reflexivity]] | exact (copyable_key_ready _ _ Ck Sk) | split; [exact Bv | reflexivity]
      | intros c [<-|[]]; exact Away ]
    | intros [M3 n3] r3 Post | intros [M3 n3] e3 Exc ].
  2: exact Exc.
  destruct Post as [Hn3 [Bs3 [b [Hb Hins]]]]; cbn [memory next] in Hn3, Bs3, Hins.
  pose proof (hinsert_rows dom less ltb x xv b t 0 SW Dx Dr (sorted_strongly _ _ _ _ SW Dr So)) as Hr.
  pose proof (hinsert_cells ltb x xv b t) as Pc. pose proof (hinsert_avl ltb x xv b t Hs Av) as Hav.
  destruct (hinsert ltb x xv b t) as [[t' c] [|]] eqn:Ei; cbn [fst] in Hav.
  all: destruct Hins as [Hr3 Hins]; destruct Hr3 as [-> | ->]; unfold VPair, result_pair; estep.
  all: split; [lia|]; split; [eapply below_le; [exact Bs3 | lia]|]; intros s0.
  all: pose proof (position_locate dom less ltb x (rows t) 0 s0 SW Dx Dr) as Ps.
  all: first
    [ destruct Hr as [-> [m [Lc [Rw Cw]]]]; rewrite Nat.add_0_l in Lc; rewrite Lc in Ps;
      destruct Hins as [Grant [Sp3 [To3 [La3 N3]]]];
      assert (Bm : m <= List.length (cells t))
        by (pose proof (locate_bound ltb x (rows t) 0) as Lb; rewrite Lc in Lb; cbn in Lb; rewrite cells_length; lia);
      exists m, false; split; [exact Ps|]; exists t', b; split;
      [ eapply (holds_inserted dom less ltb M M3 a g t t' x xv b m); [exact SW | exact H | exact Dx
        | intros [E|E]; [lia | specialize (Ct _ E); lia] | exact La3 | exact N3
        | exact Pc | exact Lc | exact Rw | exact (proj1 Hav) | exact (proj1 (proj2 Hav)) | lia] |];
      rewrite Cw, nth_insert_at by exact Bm; split; [reflexivity|]; split; [reflexivity|];
      split; [exact Rw|]; split; [lia|]; split; [eapply node_grant_before; [|exact Grant]; lia|];
      split; [reflexivity|]; split; [exact Sp3 | exact To3]
    | destruct Hr as [-> [m [Lc Nm]]]; rewrite Nat.add_0_l in Lc; rewrite Lc in Ps; subst M3;
      exists m, true; split; [exact Ps|]; exists t, c; split; [exact H|]; split; [exact Nm|];
      split; [reflexivity | split; reflexivity] ].
Qed.

Theorem table_subscript_spec : forall refuse tk tv less, steady less -> forall M n a t dom ltb kq x xv,
  strict_weak dom less ltb -> table_holds dom ltb M a t -> below n M -> (Z.of_nat (List.length (rows t)) < 2 ^ 62)%Z ->
  dom x -> fetch M kq = Some x -> copying x <> CopyMoved -> settled kernel_layout tk x -> blank kernel_layout 8 tv = Some xv ->
  ~ In (root kq) (a :: cells t) ->
  wp (table_run refuse tk tv less tb_subscript [RLoc (at_cell a); RLoc kq])
     (subscripted refuse dom ltb less M a t x xv n) (unplaced dom ltb M M a t (RLoc kq) x [] xv) (State M n).
Proof.
  intros refuse tk tv less St M n a t dom ltb kq x xv SW H B Len Dx Fk Ck Sk Bv Away.
  eapply wp_mono; [eapply table_subscript_trace; eassumption|auto|].
  intros s e Exc. apply insert_error_kind in Exc.
  split; [destruct Exc as [[-> _]|[-> _]]; exact H|exact Exc].
Qed.
