(* detail::OrderedTable::successor from its source: the next node in key order, through the parent pointers. *)
From Stdlib Require Import ZArith List String Bool Arith Lia Sorting Permutation.
From CppL Require Import NativeOrderedTable NativeOrderedBalance.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeCxxLogic NativeCxxDepth NativeCxxHeap NativeCxxHeapLogic NativeCxxHeapDepth
  NativeKernelFrameBuffer NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableRotateRight NativeKernelOrderedTableBalance NativeKernelOrderedTableRebalance
  NativeKernelOrderedTableHeights NativeKernelOrderedTableInsert NativeKernelOrderedTableRemovePure.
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
#[local] Arguments allocate : simpl never.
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
#[local] Arguments class_of : simpl never.
#[local] Arguments hmethod : simpl never.
#[local] Arguments dereference_heap : simpl never.

#[local] Arguments depth : simpl never.
#[local] Arguments owner_of : simpl never.
#[local] Arguments refreshed : simpl never.
#[local] Arguments forwarding : simpl never.
#[local] Arguments class_templates : simpl never.
#[local] Arguments blank : simpl never.
#[local] Arguments hrebalance : simpl never.
#[local] Arguments rebalanced : simpl never.

Definition tb_successor := Eval vm_compute in table_function "detail::OrderedTable::successor".
Definition successor_fn := Eval vm_compute in function_of tb_successor.

Lemma wp_equal_cells : forall refuse a b (Q : state -> value -> Prop) E s,
  cell_present s a -> cell_present s b ->
  Q s (VBool (Nat.eqb a b)) -> wp (binary refuse BEq (VPtr (Some (at_cell a))) (VPtr (Some (at_cell b)))) Q E s.
Proof.
  intros refuse a b Q E s A B H. apply (wp_now _ _ s (VBool (Nat.eqb a b))); [|exact H]. intros d.
  change (chain (same_pointer (Some (at_cell a)) (Some (at_cell b))) (fun x => ret (VBool x)) d s =
    Some (Returned s (VBool (Nat.eqb a b)))).
  unfold chain. rewrite (compare_cells _ _ _ d A B). reflexivity.
Qed.
Lemma wp_equal_null : forall refuse a (Q : state -> value -> Prop) E s,
  Q s (VBool false) -> wp (binary refuse BEq (VPtr (Some (at_cell a))) (VPtr None)) Q E s.
Proof.
  intros. apply (wp_now _ _ s (VBool false)); [|exact H]. intros d.
  unfold binary, chain, equality, ret. cbn. reflexivity.
Qed.

(* A path from a subtree up to the root: each frame is a parent with the subtree on its left or on its right. *)
Inductive frame : Type :=
| FLeft (a : nat) (k v : value) (h : Z) (r : tree)
| FRight (l : tree) (a : nat) (k v : value) (h : Z).
Fixpoint plug (u : tree) (fs : list frame) : tree :=
  match fs with
  | [] => u
  | FLeft a k v h r :: fs => plug (Branch u a k v h r) fs
  | FRight l a k v h :: fs => plug (Branch l a k v h u) fs
  end.
Definition up (fs : list frame) : option nat :=
  match fs with [] => None | FLeft a _ _ _ _ :: _ => Some a | FRight _ a _ _ _ :: _ => Some a end.
(* The cells before and after the subtree in key order. *)
Fixpoint before (fs : list frame) : list nat :=
  match fs with [] => [] | FLeft _ _ _ _ _ :: fs => before fs | FRight l a _ _ _ :: fs => before fs ++ cells l ++ [a] end.
Fixpoint after (fs : list frame) : list nat :=
  match fs with [] => [] | FLeft a _ _ _ r :: fs => a :: cells r ++ after fs | FRight _ _ _ _ _ :: fs => after fs end.
(* The parents on the path, each with the subtree below it as a child. *)
Fixpoint frames_in (M : heap) (u : tree) (fs : list frame) : Prop :=
  match fs with
  | [] => True
  | FLeft a k v h r :: fs' => (exists g, lookup a M = Some (Cell g (node k v u r (up fs') h))) /\ frames_in M (Branch u a k v h r) fs'
  | FRight l a k v h :: fs' => (exists g, lookup a M = Some (Cell g (node k v l u (up fs') h))) /\ frames_in M (Branch l a k v h u) fs'
  end.

Lemma cells_plug : forall fs u, cells (plug u fs) = before fs ++ cells u ++ after fs.
Proof.
  induction fs as [|[a k v h r|l a k v h] fs IH]; intros u; cbn [plug before after].
  - rewrite app_nil_r. reflexivity.
  - rewrite IH. cbn [cells]. rewrite <- app_assoc. reflexivity.
  - rewrite IH. cbn [cells]. rewrite <- !app_assoc. reflexivity.
Qed.
Lemma plug_nodes : forall M fs u, nodes_in M None (plug u fs) -> nodes_in M (up fs) u /\ frames_in M u fs.
Proof.
  intros M fs. induction fs as [|[a k v h r|l a k v h] fs IH]; intros u N; cbn [plug] in N.
  - split; [exact N | exact I].
  - destruct (IH _ N) as [[La [Nu Nr]] F]. split; [exact Nu | split; [exact La | exact F]].
  - destruct (IH _ N) as [[La [Nl Nu]] F]. split; [exact Nu | split; [exact La | exact F]].
Qed.
Lemma plug_app : forall fs gs u, plug u (fs ++ gs) = plug (plug u fs) gs.
Proof. induction fs as [|[a k v h r|l a k v h] fs IH]; intros gs u; cbn; [reflexivity | apply IH | apply IH]. Qed.
Lemma before_app : forall fs gs, before (fs ++ gs) = before gs ++ before fs.
Proof.
  induction fs as [|[a k v h r|l a k v h] fs IH]; intros gs; cbn [app before];
    [rewrite app_nil_r; reflexivity | apply IH | rewrite IH, <- app_assoc; reflexivity].
Qed.
(* Every node of a tree is the root of a subtree on a path to the root. *)
Lemma zipper : forall t i c, nth_error (cells t) i = Some c ->
  exists fs l k v h r, plug (Branch l c k v h r) fs = t /\ i = List.length (before fs) + List.length (cells l).
Proof.
  induction t as [|l IHl a k v h r IHr]; intros i c E; [destruct i; discriminate|].
  cbn [cells] in E. destruct (Nat.lt_ge_cases i (List.length (cells l))) as [Lt|Ge].
  - rewrite nth_error_app1 in E by exact Lt. destruct (IHl _ _ E) as [fs [l0 [k0 [v0 [h0 [r0 [P Ei]]]]]]].
    exists (fs ++ [FLeft a k v h r]), l0, k0, v0, h0, r0. rewrite plug_app, P, before_app.
    split; [reflexivity | cbn [before app]; exact Ei].
  - rewrite nth_error_app2 in E by exact Ge. destruct (i - List.length (cells l)) as [|j] eqn:Ej.
    + injection E as <-. exists [], l, k, v, h, r. split; [reflexivity | cbn; lia].
    + destruct (IHr _ _ E) as [fs [l0 [k0 [v0 [h0 [r0 [P Ei]]]]]]].
      exists (fs ++ [FRight l a k v h]), l0, k0, v0, h0, r0. rewrite plug_app, P, before_app.
      split; [reflexivity|]. cbn [before app]. rewrite !length_app. cbn [List.length]. lia.
Qed.
Lemma next_index : forall fs l c k v h r,
  nth_error (cells (plug (Branch l c k v h r) fs)) (S (List.length (before fs) + List.length (cells l))) =
  hd_error (cells r ++ after fs).
Proof.
  intros. rewrite cells_plug. cbn [cells]. rewrite nth_error_app2 by lia.
  replace (S (List.length (before fs) + List.length (cells l)) - List.length (before fs)) with (S (List.length (cells l))) by lia.
  rewrite <- app_assoc. rewrite nth_error_app2 by lia. replace (S (List.length (cells l)) - List.length (cells l)) with 1 by lia.
  cbn. destruct (cells r ++ after fs); reflexivity.
Qed.
(* On the path the subtree's root is no node of a right sibling. *)
Lemma plug_apart : forall fs u a k v h r x, NoDup (cells (plug u (FLeft a k v h r :: fs))) -> In x (cells u) -> ~ In x (cells r).
Proof.
  intros fs u a k v h r x N Iu Ir. rewrite cells_plug in N. cbn [before after] in N.
  apply nodup_app_right in N.
  exact (nodup_app_apart _ _ x N Iu (or_intror (in_or_app _ _ _ (or_introl Ir)))).
Qed.
Lemma hd_cells : forall t X, t <> Leaf -> hd_error (cells t ++ X) = leftmost t.
Proof.
  intros t X N. rewrite leftmost_first. destruct t as [|l a k v h r]; [contradiction|]. cbn [cells]. rewrite <- app_assoc.
  destruct (cells l) as [|y ys]; reflexivity.
Qed.
Lemma top_in : forall l a k v h r, In a (cells (Branch l a k v h r)).
Proof. intros. cbn [cells]. apply in_or_app. right. left. reflexivity. Qed.

