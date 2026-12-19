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

(* successor(n): the node of the next row, nullptr after the last one. *)
Theorem successor_clock : forall refuse tk tv less, steady less -> forall M n a t dom ltb i c,
  table_holds dom ltb M a t -> below n M -> nth_error (cells t) i = Some c ->
  wp (table_run refuse tk tv less tb_successor [RVal (VPtr (Some (at_cell c)))])
     (fun s r => memory s = M /\ n <= next s /\ r = RVal (VPtr (option_map at_cell (nth_error (cells t) (S i))))) (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less St M n a t dom ltb i c H B E.
  pose proof (table_nodes _ _ _ _ _ H) as Nt. pose proof (nodup_tail _ _ (table_owned _ _ _ _ _ H)) as ND.
  destruct (zipper t i c E) as [fs [l [k [v [h [r [P ->]]]]]]]. subst t. rewrite next_index.
  destruct (plug_nodes M fs _ Nt) as [[[g Lc] [Nl Nr]] F].
  assert (Cn : c < n) by exact (lookup_below _ _ _ _ B Lc).
  table_enter_as tb_successor successor_fn. cbn. rstep.
  destruct r as [|rl d kd vd hd rr]; cbn; rstep.
  2: { eapply wp_mono;
         [ exact (table_first_clock refuse tk tv less St _ (S n) (Branch rl d kd vd hd rr) (Some c)
             (nodes_in_cons _ _ _ _ _ Nr B) (below_cons (S n) n _ M (below_le n (S n) M B (Nat.le_succ_diag_r n)) (Nat.lt_succ_diag_r n)))
         | intros [M1 n1] r1 [E1 [Time ->]] | intros ? ? [] ].
       cbn [memory next] in E1, Time. subst M1. rstep.
       split; [lia|]. destruct rl as [|rl1 e ke ve he rl2]; [reflexivity|]. rewrite <- app_assoc, hd_cells by discriminate. reflexivity. }
  apply wp_repeat with (k := List.length fs) (I := fun k0 s => exists ul cu uk uv uh ur fs', k0 = List.length fs' /\
    s = State ((n, Cell 0 (VPtr (Some (at_cell cu)))) :: M) (S n) /\
    plug (Branch ul cu uk uv uh ur) fs' = plug (Branch l c k v h Leaf) fs /\
    hd_error (after fs') = hd_error (cells Leaf ++ after fs) /\
    (exists g0, lookup cu M = Some (Cell g0 (node uk uv ul ur (up fs') uh))) /\ frames_in M (Branch ul cu uk uv uh ur) fs').
  { exists l, c, k, v, h, Leaf, fs. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exists g; exact Lc | exact F]. }
  intros k0 s [ul [cu [uk [uv [uh [ur [fs' [-> [-> [Pe [He [[gu Lu] Fu]]]]]]]]]]]].
  assert (Un : cu < n) by exact (lookup_below _ _ _ _ B Lu).
  destruct fs' as [|[a1 k1 v1 h1 r1|l1 a1 k1 v1 h1] fs'']; cbn; rstep.
  1: cbn in He; rewrite <- He; split; [lia|reflexivity].
  all: destruct Fu as [[g1 La1] Fu']; assert (A1 : a1 < n) by exact (lookup_below _ _ _ _ B La1).
  1: destruct r1 as [|r1l e ke ve he r1r].
  all: rstep.
  1: apply wp_equal_null; rstep; cbn in He; rewrite <- He; split; [lia|reflexivity].
  1: { rewrite <- Pe in Nt.
       destruct (plug_nodes M fs'' (Branch (Branch ul cu uk uv uh ur) a1 k1 v1 h1 (Branch r1l e ke ve he r1r)) Nt)
         as [[_ [_ [[ge Le] _]]] _].
       assert (En : e < n) by exact (lookup_below _ _ _ _ B Le).
       apply wp_equal_cells; [eexists; cbn [memory]; rewrite lookup_cons_ne by lia; exact Lu
                             |eexists; cbn [memory]; rewrite lookup_cons_ne by lia; exact Le|].
       destruct (Nat.eqb_spec cu e) as [->|Ne].
       { exfalso. rewrite <- Pe in ND. exact (plug_apart fs'' (Branch ul e uk uv uh ur) a1 k1 v1 h1 (Branch r1l e ke ve he r1r) e ND
           (top_in _ _ _ _ _ _) (top_in _ _ _ _ _ _)). }
       rstep. cbn in He; rewrite <- He; split; [lia|reflexivity]. }
  apply wp_equal_cells; [eexists; cbn [memory]; rewrite lookup_cons_ne by lia; exact Lu
                        |eexists; cbn [memory]; rewrite lookup_cons_ne by lia; exact Lu|].
  rewrite Nat.eqb_refl. rstep. rewrite put_cons_eq.
  exists (List.length fs''). split; [lia|].
  exists l1, a1, k1, v1, h1, (Branch ul cu uk uv uh ur), fs''.
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Pe|].
  split; [exact He|]. split; [exists g1; exact La1 | exact Fu'].
Qed.


Theorem table_successor_spec : forall refuse tk tv less, steady less -> forall M n a t dom ltb i c,
  table_holds dom ltb M a t -> below n M -> nth_error (cells t) i = Some c ->
  wp (table_run refuse tk tv less tb_successor [RVal (VPtr (Some (at_cell c)))])
     (fun s r => memory s = M /\ r = RVal (VPtr (option_map at_cell (nth_error (cells t) (S i))))) (fun _ _ => False) (State M n).
Proof.
  intros. eapply wp_mono; [eapply successor_clock; eassumption| |auto].
  intros s r [Mem [_ Ret]]. auto.
Qed.

