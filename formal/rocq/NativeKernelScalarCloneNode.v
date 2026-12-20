From Stdlib Require Import ZArith List String Bool Arith Lia Sorting Permutation.
From CppL Require Import NativeOrderedTable NativeOrderedBalance.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeCxxLogic NativeCxxDepth NativeCxxHeap NativeCxxHeapLogic NativeCxxHeapDepth
  NativeKernelFrameBuffer NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableRotateRight NativeKernelOrderedTableBalance NativeKernelOrderedTableRebalance
  NativeKernelOrderedTableHeights NativeKernelOrderedTableInsert.
From CppL Require Import NativeKernelOrderedTableCopy NativeKernelLinearState
  NativeKernelSubscriptAllocation NativeKernelSubtractSchedule.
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

(* In clone the node owns no copied object for scalar keys and
   coefficients. Only the separate acquisition can raise. *)
Definition shallow_value v := copying v = CopyOk /\ owns_storage v = false.
Definition shallow_tree t :=
  Forall (fun kv => shallow_value (fst kv) /\ shallow_value (snd kv)) (rows t).

Lemma shallow_terms : forall t R, rows t = enc_terms R -> shallow_tree t.
Proof.
  intros * Rows. unfold shallow_tree. rewrite Rows. unfold enc_terms.
  apply Forall_forall. intros kv Member. apply in_map_iff in Member as ([v y] & <- & _).
  repeat split.
Qed.

Lemma shallow_branch : forall l a k v h r, shallow_tree (Branch l a k v h r) ->
  shallow_tree l /\ shallow_value k /\ shallow_value v /\ shallow_tree r.
Proof.
  intros * All. unfold shallow_tree in *. cbn [rows] in All.
  apply Forall_app in All as [L More]. apply Forall_cons_iff in More as [[K V] R].
  exact (conj L (conj K (conj V R))).
Qed.

Lemma shallow_into : forall refuse layout t r x M M1 (Q : state -> value -> Prop) E n,
  taken r x M M1 -> settled layout t x -> shallow_value x ->
  (forall m, n <= m <= S n -> Q (State M1 m) x) ->
  wp (into refuse layout t r) Q E (State M n).
Proof.
  intros * Taken Ready [Copy Own] Done.
  eapply into_key;[exact Taken|exact Ready|exact Done|].
  intros m e Time [_ Need]. specialize (Need Copy). congruence.
Qed.

Lemma read_shallow : forall refuse layout t q x M M1 (Q : state -> value -> Prop) E n,
  taken (RLoc q) x M M1 -> settled layout t x -> shallow_value x ->
  Q (State M1 n) x -> wp (into refuse layout t (RLoc q)) Q E (State M n).
Proof.
  intros * [Read [Copy ->]] Ready [Ok Small] Next.
  eapply wp_into_copy;[exact Read|exact Ready|]. unfold copied. now rewrite Ok,Small.
Qed.

Theorem shallow_node : forall refuse tk tv less, steady less ->
  forall M n pq p kq xk vq xv (Q : state -> rv -> Prop) (E : state -> exception_kind -> Prop),
  fetch M pq = Some (VPtr (option_map at_cell p)) -> below n M ->
  taken (RLoc kq) xk M M -> key_ready tk xk -> made tv [RLoc vq] xv M M ->
  shallow_value xk -> shallow_value xv ->
  (forall m, m = S (S n) -> Q (State M m) (RVal (node xk xv Leaf Leaf p 1))) ->
  wp (table_run refuse tk tv less tb_node [RLoc pq;RLoc kq;RLoc vq]) Q E (State M n).
Proof.
  intros refuse tk tv less St M n pq p kq xk vq xv Q E Fp B0 Tk [Sk Nk] [Tv Sv] K V Done.
  pose proof (fetch_below _ _ _ _ B0 Fp) as Pn.
  pose proof (taken_root _ _ _ _ _ Tk B0) as Kn.
  pose proof (taken_root _ _ _ _ _ Tv B0) as Vn. cbn [source] in Kn,Vn.
  table_enter_as tb_node node_fn. cbn.
  repeat (first [lazymatch goal with
    | |- wp (into _ _ _ _) _ _ _ => eapply read_shallow;
      [repeat (apply taken_cons; [| cbn [source root]; lia]); eassumption | eassumption | eassumption |] end
    | istep1 | progress rewrite ?Nat.eqb_refl | settle_forwarding]; cbn).
  apply Done. reflexivity.
Qed.
