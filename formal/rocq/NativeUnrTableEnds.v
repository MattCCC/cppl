(* The end of each table of the kernel: its nodes go back to the storage.

   A table has no destructor of its own, so its end is that of its owner of
   the root, and NativeUnrTableDelete frees the nodes of a tree whose rows
   free nothing at their end (`inert`). For five of the six tables that is so
   (`rows_inert`, by NativeUnrTableStored), and `table_end` says what is
   left: the storage without the nodes (`dropped`), no request, everything
   else as it was. `expression_end` says it of an Expression, by the table in
   it.

   The rows of values_ do free something: each holds an Expression with a
   table (NativeUnrTableStored.value_row_owns). `values_end` is about that
   table. Its premises name the tree in each row (`nested`) and say that no
   cell belongs to two of the trees; what is left is the storage without the
   nodes of all of them.

   `owned` puts the two premises into one fact about values_. The table
   starts with it (`owned_empty`), storage with more cells keeps it, as after
   a copy of an Expression (`owned_over`), and so does a put (`owned_put`,
   which NativeUnrTableCompared.values_put_agrees applies to the text's run).

   Place under the M7 theorem: the ends of `coefficients`, of an Expression
   and of the four members of the Builder, where a run must have a meaning
   and make no request. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Permutation.
From CppL Require Import NativeOrderedTable.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelLinearState
  NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableHeights
  NativeKernelOrderedTableRemovePure NativeKernelOrderedTableCopy
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLibrary
  NativeUnrTableSource NativeUnrTableCode NativeUnrTableLogic NativeUnrTableTree NativeUnrTableGoals
  NativeUnrTableDelete NativeUnrTableValues NativeUnrTableStored.
Import ListNotations.
Local Open Scope list_scope.
Local Abbreviation dropped := NativeKernelOrderedTable.dropped.

(* The store with other storage. *)
Definition with_storage (M : list (nat * cell)) (h : hstore) : hstore :=
  HStore (client h) (autos h) (State M (next (blocks h))) (operation h) (asked h).
(* The storage without the cells cs, taken out one after the other. *)
Definition swept (cs : list nat) (M : list (nat * cell)) : list (nat * cell) := fold_left (fun M c => drop c M) cs M.
Lemma swept_app : forall a b M, swept (a ++ b) M = swept b (swept a M).
Proof. intros a b M. apply fold_left_app. Qed.
Lemma lookup_swept_other : forall cs c M, ~ In c cs -> lookup c (swept cs M) = lookup c M.
Proof.
  induction cs as [|a cs IH]; intros c M N; [reflexivity|]. cbn [swept fold_left]. fold (swept cs (drop a M)).
  rewrite IH by (intros I0; apply N; right; exact I0). apply lookup_drop_other. intros ->. apply N. left. reflexivity.
Qed.
Ltac counted :=
  apply (Permutation_count_occ Nat.eq_dec); intros ?x; repeat rewrite count_occ_app; cbn [count_occ];
  repeat match goal with |- context[Nat.eq_dec ?a ?b] => destruct (Nat.eq_dec a b) end; lia.
(* The nodes of a tree in the order in which their cells go. *)
Fixpoint leaving (t : tree) : list nat := match t with Leaf => [] | Branch l a _ _ _ r => leaving r ++ leaving l ++ [a] end.
Lemma leaving_cells : forall t, Permutation (leaving t) (cells t).
Proof.
  induction t as [|l IHl a k v h r IHr]; [constructor|]. cbn [leaving cells]. rewrite IHr, IHl. counted.
Qed.
Lemma dropped_swept : forall t M, dropped t M = swept (leaving t) M.
Proof.
  induction t as [|l IHl a k v h r IHr]; intros M; [reflexivity|]. cbn [dropped leaving].
  rewrite !swept_app, IHr, IHl. reflexivity.
Qed.

Section Ends.
Variable E : platform.
Local Abbreviation does := (twp E kernel_table).

(* The end of a table whose rows free nothing at theirs. *)
Theorem table_end : forall t h, nodes_in (memory (blocks h)) None t -> NoDup (cells t) -> rows_inert E t ->
  does (delete (table_object t)) h (fun ns h' r =>
    ns = [] /\ r = Normal tt /\ h' = with_storage (dropped t (memory (blocks h))) h).
Proof.
  intros t h N U In k K. unfold delete, table_object. apply reach_delete_object. cbn [parts map snd rev app delete_all].
  apply (delete_goal_holds E t None _ K h _ N U In). apply reach_here. eexists _, (Normal tt). repeat split.
Qed.

(* The end of an Expression, with what is to follow. *)
Lemma expression_deleted : forall te x k K h (R : list note -> tconfig -> Prop),
  nodes_in (memory (blocks h)) None te -> NoDup (cells te) -> rows_inert E te ->
  reach E kernel_table (TRunning k K (with_storage (dropped te (memory (blocks h))) h)) R ->
  reach E kernel_table (TRunning (TDelete (expression_at te x) k) K h) R.
Proof.
  intros te x k K h R N U In H. unfold expression_at. apply reach_delete_object. cbn [parts map snd rev app delete_all].
  apply reach_delete_int. eapply reach_step; [reflexivity | exact I |]. cbn [tnoted entries flat_map fst snd rev app delete_all].
  eapply reach_step; [reflexivity | exact I |]. cbn [tnoted].
  exact (delete_goal_holds E te None k K h _ N U In H).
Qed.
Theorem expression_end : forall te rs x h, holds_terms (memory (blocks h)) te rs -> NoDup (cells te) ->
  does (delete (expression_at te x)) h (fun ns h' r =>
    ns = [] /\ r = Normal tt /\ h' = with_storage (dropped te (memory (blocks h))) h).
Proof.
  intros te rs x h (N & _ & _ & Er & _) U k K. unfold delete.
  apply (expression_deleted te x _ K h _ N U (terms_inert E te rs Er)). apply reach_here. eexists _, (Normal tt). repeat split.
Qed.

(* ------------------------------------------------------------------------ *)
(* values_. *)

(* A row of values_, whose Expression has its terms in the tree te. *)
Definition nested (M : list (nat * cell)) (row : value * value) (te : tree) : Prop :=
  (exists w s u, fst row = enc_typed w s u) /\ exists rs x, snd row = expression_at te x /\ holds_terms M te rs.
Lemma nested_frame : forall M M' rs ts, (forall c, In c (flat_map cells ts) -> lookup c M' = lookup c M) ->
  Forall2 (nested M) rs ts -> Forall2 (nested M') rs ts.
Proof.
  intros M M' rs ts Fr H. induction H as [|row te rs ts [K (es & x & Ex & Ne & Rest)] H IH]; [constructor|]. cbn [flat_map] in Fr. constructor.
  - split; [exact K|]. exists es, x. split; [exact Ex|]. split; [|exact Rest].
    apply (nodes_in_frame te M); [|exact Ne]. intros c I0. apply Fr. apply in_or_app. left. exact I0.
  - apply IH. intros c I0. apply Fr. apply in_or_app. right. exact I0.
Qed.
Lemma nested_held : forall M rs ts c, Forall2 (nested M) rs ts -> In c (flat_map cells ts) -> exists y, lookup c M = Some y.
Proof.
  intros M rs ts c H. induction H as [|row te rs ts [_ (es & x & _ & Ne & _)] _ IH]; intros I0; [destruct I0|].
  apply in_app_or in I0 as [I0|I0]; [exact (nodes_in_cells _ _ _ _ Ne I0) | exact (IH I0)].
Qed.

(* values_ as the tree t: no cell belongs to two of the trees. *)
Definition owned (M : list (nat * cell)) (t : tree) : Prop :=
  exists ts, Forall2 (nested M) (rows t) ts /\ NoDup (cells t ++ flat_map cells ts).
Lemma owned_empty : forall M, owned M Leaf.
Proof. intros M. exists []. split; constructor. Qed.
Lemma owned_over : forall M M' t, (forall c y, lookup c M = Some y -> lookup c M' = Some y) -> owned M t -> owned M' t.
Proof.
  intros M M' t Fr (ts & H & U). exists ts. split; [|exact U]. apply (nested_frame M); [|exact H].
  intros c I0. destruct (nested_held _ _ _ _ H I0) as [y Ly]. rewrite Ly. exact (Fr c y Ly).
Qed.
Lemma forall2_inserted : forall A B (P Q : A -> B -> Prop) l l' i a b, Forall2 P l l' -> (forall x y, In x l -> P x y -> Q x y) -> Q a b ->
  Forall2 Q (insert_at i a l) (insert_at i b l').
Proof.
  intros A B P Q l l' i a b H. revert i. induction H as [|x y l l' Hxy H IH]; intros i Imp Hab.
  - unfold insert_at. rewrite !firstn_nil, !skipn_nil. constructor; [exact Hab | constructor].
  - destruct i as [|i]; unfold insert_at in *; cbn [firstn skipn app].
    + constructor; [exact Hab|]. constructor; [apply Imp; [left; reflexivity | exact Hxy]|].
      specialize (IH 0 (fun u w I0 => Imp u w (or_intror I0)) Hab). cbn [firstn skipn app] in IH. inversion IH; assumption.
    + constructor; [apply Imp; [left; reflexivity | exact Hxy]|]. exact (IH i (fun u w I0 => Imp u w (or_intror I0)) Hab).
Qed.
(* The node b of the row and the nodes te of the Expression in it are new cells. *)
Lemma owned_put : forall M M' t t' i b row te, nodes_in M None t -> owned M t -> nested M' row te ->
  rows t' = insert_at i row (rows t) -> cells t' = insert_at i b (cells t) ->
  NoDup (b :: cells te) -> (forall c, In c (b :: cells te) -> lookup c M = None) ->
  (forall x y, In x (rows t) -> nested M x y -> nested M' x y) -> owned M' t'.
Proof.
  intros M M' t t' i b row te N (ts & H & U) Hr Rw Cl Un New Keep. exists (insert_at i te ts). split.
  - rewrite Rw. exact (forall2_inserted _ _ _ _ _ _ i row te H Keep Hr).
  - assert (P : Permutation ((b :: cells te) ++ cells t ++ flat_map cells ts) (cells t' ++ flat_map cells (insert_at i te ts))).
    { rewrite Cl, (insert_at_perm _ i b (cells t)), (Permutation_flat_map cells (insert_at_perm _ i te ts)). cbn [flat_map]. counted. }
    apply (Permutation_NoDup P). apply NoDup_app; [exact Un | exact U|]. intros c Ib Io. pose proof (New c Ib) as No.
    apply in_app_or in Io as [Io|Io]; [destruct (nodes_in_cells _ _ _ _ N Io) as [y Ly] | destruct (nested_held _ _ _ _ H Io) as [y Ly]];
      rewrite Ly in No; discriminate No.
Qed.
Lemma values_deleted : forall t ts p k K h (R : list note -> tconfig -> Prop),
  nodes_in (memory (blocks h)) p t -> Forall2 (nested (memory (blocks h))) (rows t) ts -> NoDup (cells t ++ flat_map cells ts) ->
  (forall cs, Permutation cs (cells t ++ flat_map cells ts) ->
     reach E kernel_table (TRunning k K (with_storage (swept cs (memory (blocks h))) h)) R) ->
  reach E kernel_table (TRunning (TDelete (owner_of t) k) K h) R.
Proof.
  induction t as [|l IHl a kk v hh r IHr]; intros ts p k K [C A [B m] op q] R N H U Next; unfold with_storage in *;
    cbn [client autos blocks memory next operation asked] in *.
  - cbn [owner_of]. apply reach_delete_null. cbn [rows] in H. inversion H; subst. exact (Next [] (perm_nil nat)).
  - cbn [nodes_in] in N. destruct N as [[g La] [Nl Nr]]. cbn [rows] in H.
    apply Forall2_app_inv_l in H as (tl & ts0 & Hl & Hr & ->). inversion Hr as [|x te ls tr [(w & s & u & Ek) (es & x0 & Ex & Ht)] Hr']; subst.
    cbn [fst snd] in Ek, Ex. subst v kk. cbn [cells] in U, Next. rewrite flat_map_app in U, Next. cbn [flat_map] in U, Next.
    (* the cells in the order in which they go: right, left, those of the row, the node *)
    set (Cr := cells r ++ flat_map cells tr) in *. set (Cl := cells l ++ flat_map cells tl) in *.
    assert (P : Permutation (Cr ++ Cl ++ cells te ++ [a]) ((cells l ++ a :: cells r) ++ flat_map cells tl ++ cells te ++ flat_map cells tr))
      by (subst Cr Cl; counted).
    apply (Permutation_NoDup (Permutation_sym P)) in U.
    assert (Ur : NoDup Cr) by exact (nodup_app_left _ _ U).
    assert (U1 : NoDup (Cl ++ cells te ++ [a])) by exact (nodup_app_right _ _ U).
    assert (Ul : NoDup Cl) by exact (nodup_app_left _ _ U1).
    assert (U2 : NoDup (cells te ++ [a])) by exact (nodup_app_right _ _ U1).
    assert (Ar : forall c, In c (Cl ++ cells te ++ [a]) -> ~ In c Cr) by (intros c I0 I1; exact (nodup_app_apart _ _ c U I1 I0)).
    assert (Al : forall c, In c (cells te ++ [a]) -> ~ In c Cl) by (intros c I0 I1; exact (nodup_app_apart _ _ c U1 I1 I0)).
    assert (Ae : ~ In a (cells te)) by (intros I0; exact (nodup_app_apart _ _ a U2 I0 (or_introl eq_refl))).
    assert (Sw : forall cs Cs M c, Permutation cs Cs -> ~ In c Cs -> lookup c (swept cs M) = lookup c M).
    { intros cs Cs M c Pm Nc. apply lookup_swept_other. intros I0. exact (Nc (Permutation_in c Pm I0)). }
    cbn [owner_of]. eapply reach_delete_node; [exact La|]. cbn [parts map snd rev app delete_all].
    apply reach_delete_int. apply reach_delete_pointer.
    eapply (IHr tr (Some a)); [exact Nr | exact Hr' | exact Ur |]. intros cr Pr. cbn [client autos blocks memory next operation asked].
    eapply (IHl tl (Some a)); [| | exact Ul |]; cbn [client autos blocks memory next operation asked].
    { apply (nodes_in_frame l B); [|exact Nl]. intros c I0. apply (Sw cr Cr B c Pr). apply Ar. apply in_or_app. left. apply in_or_app. left. exact I0. }
    { apply (nested_frame B); [|exact Hl]. intros c I0. apply (Sw cr Cr B c Pr). apply Ar. apply in_or_app. left. apply in_or_app. right. exact I0. }
    intros cl Pl. set (M2 := swept cl (swept cr B)). apply reach_delete_object. cbn [parts map snd rev app delete_all].
    assert (F2 : forall c, In c (cells te ++ [a]) -> lookup c M2 = lookup c B).
    { intros c I0. unfold M2. rewrite (Sw cl Cl _ c Pl (Al c I0)). apply (Sw cr Cr B c Pr). apply Ar. apply in_or_app. right. exact I0. }
    destruct Ht as (Ne & _ & _ & Er & _).
    apply expression_deleted; cbn [client autos blocks memory next operation asked];
      [apply (nodes_in_frame te B); [|exact Ne]; intros c I0; apply F2, in_or_app; left; exact I0
      | exact (nodup_app_left _ _ U2) | exact (terms_inert E te es Er) |].
    unfold with_storage. cbn [client autos blocks memory next operation asked].
    apply (whole_inert E (enc_typed w s u) (whole_typed w s u)).
    assert (L3 : lookup a (dropped te M2) = lookup a B)
      by (rewrite lookup_dropped_other by exact Ae; apply F2, in_or_app; right; left; reflexivity).
    eapply reach_drop.
    { unfold NativeUnrTableMachine.dropped. cbn [blocks memory next client autos operation asked].
      erewrite remove_cell_drop; [reflexivity | rewrite L3; exact La]. }
    specialize (Next (cr ++ cl ++ leaving te ++ [a])). rewrite !swept_app in Next. fold M2 in Next. rewrite <- dropped_swept in Next.
    apply Next. rewrite <- P, Pr, Pl, leaving_cells. reflexivity.
Qed.
(* The end of values_: the nodes of the table and of the tables in its rows go. *)
Theorem values_end : forall t ts h, nodes_in (memory (blocks h)) None t -> Forall2 (nested (memory (blocks h))) (rows t) ts ->
  NoDup (cells t ++ flat_map cells ts) ->
  does (delete (table_object t)) h (fun ns h' r => ns = [] /\ r = Normal tt /\
    exists cs, Permutation cs (cells t ++ flat_map cells ts) /\ h' = with_storage (swept cs (memory (blocks h))) h).
Proof.
  intros t ts h N H U k K. unfold delete, table_object. apply reach_delete_object. cbn [parts map snd rev app delete_all].
  apply (values_deleted t ts None _ K h _ N H U). intros cs P. apply reach_here. eexists _, (Normal tt).
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exists cs. split; [exact P | reflexivity].
Qed.
End Ends.
