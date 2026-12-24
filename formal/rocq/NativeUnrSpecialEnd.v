(* The end of an object gives back the cells it owns, and nothing else
   (`end_goal`).

   `TDelete w` walks w as the destructors do: the members last to first, for a
   Box the object it owns and then its cell, for a table the nodes and what the
   rows hold. A premise that no cell belongs to two parts of the object
   (`NoDup A`) is needed, and enough: the end of one part leaves the cells of
   the others. The cells go in the order of the destructors; what is left is
   the storage without them, whatever the order (NativeUnrSpecialStores.
   cleared_same). *)
From Stdlib Require Import ZArith List String Bool Arith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxLogic
  NativeCxxHeap NativeCxxHeapLogic NativeKernelEncoding NativeKernelOrderedTable NativeKernelOrderedTableCopy
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine.
From CppL Require Import NativeUnrTableLibrary NativeUnrTableLogic NativeUnrTableNames NativeUnrTableTree.
From CppL Require Import NativeUnrSpecialLibrary NativeUnrSpecialSource NativeUnrSpecialGoals NativeUnrSpecialValues
  NativeUnrSpecialStores.
Import ListNotations.
Local Open Scope list_scope.

(* Two rows of cells that are the same up to their order. *)
Ltac reorder := apply (Permutation_count_occ Nat.eq_dec);
  let x := fresh "x" in intros x; repeat rewrite count_occ_app; cbn [count_occ app]; repeat rewrite count_occ_app;
  repeat match goal with |- context [Nat.eq_dec ?a ?b] => destruct (Nat.eq_dec a b) end; cbn [count_occ]; lia.
Lemma without_reordered : forall X Y h, Permutation X Y -> without X h = without Y h.
Proof.
  intros X Y h P. apply without_same. intros a. split; apply Permutation_in; [exact P | exact (Permutation_sym P)].
Qed.
Lemma nodup_apart : forall (X Y : list nat) a, NoDup (X ++ Y) -> In a X -> ~ In a Y.
Proof.
  intros X Y a N I0 I1. induction X as [|x X IH]; [destruct I0|]. cbn [app] in N. apply NoDup_cons_iff in N.
  destruct N as [N1 N2]. destruct I0 as [->|I0]; [apply N1, in_or_app; right; exact I1 | exact (IH N2 I0)].
Qed.

Section End.
Variable E : platform.
Variable enter : bool -> instance -> positive -> list hrv -> tcommand.
Local Abbreviation goes := (reach E enter).

(* The end of a value without parts, and the first step of the end of one with parts. *)
Lemma delete_simple : forall w k K h (R : list note -> tconfig -> Prop),
  match w with
  | VObj _ _ | VVec _ (_ :: _) | VMap _ _ _ (_ :: _) | VOpt _ (Some _) | VExp _ _ _ _ | VUnexpected _ | VAlt _ _ | VUniq (Some _) => False
  | _ => True end ->
  goes (TRunning k K h) R -> goes (TRunning (TDelete w k) K h) R.
Proof.
  intros w k K h R S H.
  destruct w as [c z|e z|s|c fs|t [|x xs]|t [x|]|t e g x|x|i x|[x|]|o|o c z [|r rs]|p|p|p i n|p i|c|xs| | |c]; try contradiction S;
    (eapply reach_step; [reflexivity | exact I | exact H]).
Qed.
Lemma delete_part : forall w x k K h (R : list note -> tconfig -> Prop),
  match w with VOpt _ (Some y) | VExp _ _ _ y | VUnexpected y | VAlt _ y => x = y | _ => False end ->
  goes (TRunning (TDelete x k) K h) R -> goes (TRunning (TDelete w k) K h) R.
Proof.
  intros w x k K h R S H.
  destruct w as [c z|e z|s|c fs|t xs|t [y|]|t e g y|y|i y|o|o|o c z rs|p|p|p i n|p i|c|xs| | |c]; try contradiction S; subst x;
    (eapply reach_step; [reflexivity | exact I | exact H]).
Qed.
Lemma delete_vector : forall t xs k K h (R : list note -> tconfig -> Prop),
  goes (TRunning (delete_all (rev xs) k) K h) R -> goes (TRunning (TDelete (VVec t xs) k) K h) R.
Proof. intros t xs k K h R H. eapply reach_step; [reflexivity | exact I | exact H]. Qed.
Lemma delete_table : forall o c z rs k K h (R : list note -> tconfig -> Prop),
  goes (TRunning (delete_all (entries rs) k) K h) R -> goes (TRunning (TDelete (VMap o c z rs) k) K h) R.
Proof. intros o c z rs k K h R H. eapply reach_step; [reflexivity | exact I | exact H]. Qed.
Lemma delete_all_app : forall xs ys k, delete_all (xs ++ ys) k = delete_all xs (delete_all ys k).
Proof. induction xs as [|x xs IH]; intros ys k; [reflexivity|]. cbn [app delete_all]. rewrite IH. reflexivity. Qed.

(* The end of w after its first step, if w is an object: the end of what a Box
   owns begins with the members. *)
Definition inner (w : value) (k : tcommand) : tcommand :=
  match w with VObj _ gs => delete_all (parts gs) k | _ => TDelete w k end.
Lemma reach_inner : forall w k K h (R : list note -> tconfig -> Prop),
  goes (TRunning (inner w k) K h) R -> goes (TRunning (TDelete w k) K h) R.
Proof. intros w k K h R H. destruct w; try exact H. apply reach_delete_object. exact H. Qed.

Section Storage.
Variable M : heap.
(* The end of w gives back the cells A, wherever they are as they are in M. *)
Definition as_here (A : list nat) (h : hstore) : Prop := forall a, In a A -> lookup a (memory (blocks h)) = lookup a M.
Definition ended (w : value) (A : list nat) : Prop := forall h k K (R : list note -> tconfig -> Prop),
  as_here A h -> NoDup A -> numbered h -> goes (TRunning k K (without A h)) R -> goes (TRunning (inner w k) K h) R.
Lemma ended_reordered : forall w A B, Permutation A B -> ended w A -> ended w B.
Proof.
  intros w A B P H h k K R S N Nu G. apply H.
  - intros a I0. apply S. exact (Permutation_in _ P I0).
  - exact (Permutation_NoDup (Permutation_sym P) N).
  - exact Nu.
  - rewrite (without_reordered _ _ _ P). exact G.
Qed.
Lemma as_here_later : forall A B h, NoDup (A ++ B) -> as_here (A ++ B) h -> as_here B (without A h).
Proof.
  intros A B h N S a I0. cbn [without blocks memory]. fold (cleared A (memory (blocks h))).
  rewrite lookup_cleared; [apply S, in_or_app; right; exact I0|]. intros I1. exact (nodup_apart _ _ a N I1 I0).
Qed.
(* A row of values that end one after the other. *)
Inductive in_row : list value -> list nat -> Prop :=
| INone : in_row [] []
| IMore w ws B C : ended w B -> in_row ws C -> in_row (w :: ws) (B ++ C).
Lemma row_ends : forall ws A, in_row ws A -> forall h k K (R : list note -> tconfig -> Prop),
  as_here A h -> NoDup A -> numbered h -> goes (TRunning k K (without A h)) R -> goes (TRunning (delete_all ws k) K h) R.
Proof.
  intros ws A H. induction H as [|w ws B C Hw H IH]; intros h k K R S N Nu G.
  - rewrite without_nil in G. exact G.
  - cbn [delete_all]. apply reach_inner. apply Hw.
    + intros a I0. apply S, in_or_app. left. exact I0.
    + exact (nodup_app_left _ _ N).
    + exact Nu.
    + apply IH; [exact (as_here_later _ _ _ N S) | exact (nodup_app_right _ _ N) | exact (numbered_without _ _ Nu)|].
      rewrite without_without. exact G.
Qed.
Lemma row_app : forall xs A ys B, in_row xs A -> in_row ys B -> in_row (xs ++ ys) (A ++ B).
Proof.
  intros xs A ys B H G. induction H as [|w ws C D Hw H IH]; [exact G|]. cbn [app]. rewrite <- app_assoc. constructor; assumption.
Qed.
(* The parts of an object, last to first. *)
Lemma row_reversed : forall vs ws A, elements (fun _ w A => ended w A) vs ws A ->
  exists B, Permutation B A /\ in_row (rev ws) B.
Proof.
  intros vs ws A H. induction H as [|v w vs ws B C Hw H (D & P & IH)]; [exists []; split; constructor|].
  exists (D ++ B). split; [rewrite P; apply Permutation_app_comm|]. cbn [rev]. apply row_app; [exact IH|].
  rewrite <- (app_nil_r B). constructor; [exact Hw | constructor].
Qed.
Lemma elements_ended : forall vs ws A h k K (R : list note -> tconfig -> Prop), elements (fun _ w A => ended w A) vs ws A ->
  as_here A h -> NoDup A -> numbered h -> goes (TRunning k K (without A h)) R -> goes (TRunning (delete_all (rev ws) k) K h) R.
Proof.
  intros vs ws A h k K R H S N Nu G. destruct (row_reversed _ _ _ H) as (B & P & Row). apply (row_ends _ _ Row).
  - intros a I0. apply S. exact (Permutation_in _ P I0).
  - exact (Permutation_NoDup (Permutation_sym P) N).
  - exact Nu.
  - rewrite (without_reordered _ _ _ P). exact G.
Qed.
Lemma object_ended : forall c fs gs A, members (fun _ w A => ended w A) fs gs A -> ended (VObj c gs) A.
Proof.
  intros c fs gs A H h k K R S N Nu G. cbn [inner]. unfold parts. apply (elements_ended (map snd fs) (map snd gs) A); try assumption.
  clear -H. induction H as [|f v w fs gs B C Hw H IH]; [constructor|]. cbn [map snd]. constructor; [exact Hw | exact IH].
Qed.
Lemma vector_ended : forall t vs ws A, elements (fun _ w A => ended w A) vs ws A -> ended (VVec t ws) A.
Proof. intros t vs ws A H h k K R S N Nu G. cbn [inner]. apply delete_vector. exact (elements_ended _ _ _ _ _ _ _ H S N Nu G). Qed.
Lemma simple_ended : forall w, match w with
  | VObj _ _ | VVec _ (_ :: _) | VMap _ _ _ (_ :: _) | VOpt _ (Some _) | VExp _ _ _ _ | VUnexpected _ | VAlt _ _ | VUniq (Some _) => False
  | _ => True end -> ended w [].
Proof.
  intros w S h k K R _ _ _ G. rewrite without_nil in G. apply (delete_simple w k K h R S) in G. destruct w; try exact G. contradiction S.
Qed.
Lemma part_ended : forall w x A, match w with VOpt _ (Some y) | VExp _ _ _ y | VUnexpected y | VAlt _ y => x = y | _ => False end ->
  ended x A -> ended w A.
Proof.
  intros w x A S H h k K R Sh N Nu G. pose proof (delete_part w x k K h R S (reach_inner _ _ _ _ _ (H h k K R Sh N Nu G))) as D.
  destruct w; try exact D. contradiction S.
Qed.
(* A cell given back. *)
Lemma cell_ended : forall a k K h (R : list note -> tconfig -> Prop) c, lookup a (memory (blocks h)) = Some c -> numbered h ->
  goes (TRunning k K (without [a] h)) R -> goes (TRunning (TDrop a k) K h) R.
Proof.
  intros a k K h R c L [N _] G. eapply reach_drop; [|exact G]. unfold dropped. rewrite (remove_cell_drop _ _ _ L), (drop_cleared _ _ N).
  reflexivity.
Qed.
(* The object of a Box or of a node, and then its cell. *)
Lemma owner_ended : forall a g c gs B, lookup a M = Some (Cell g (VObj c gs)) -> ended (VObj c gs) B -> ended (owner a) (a :: B).
Proof.
  intros a g c gs B L H h k K R S N Nu G. cbn [inner owner]. change (VUniq (Some (VPtr (Some (at_cell a))))) with (owner a).
  apply (reach_delete_node E enter a g c gs); [rewrite (S a (or_introl eq_refl)); exact L|].
  apply NoDup_cons_iff in N. destruct N as [N1 N2].
  apply (H h (TDrop a k) K R); [intros b I0; apply S; right; exact I0 | exact N2 | exact Nu|].
  apply (cell_ended _ _ _ _ _ (Cell g (VObj c gs))).
  - cbn [without blocks memory]. fold (cleared B (memory (blocks h))). rewrite (lookup_cleared _ _ _ N1), (S a (or_introl eq_refl)). exact L.
  - exact (numbered_without _ _ Nu).
  - rewrite without_without, (without_reordered _ (a :: B)); [exact G | exact (Permutation_app_comm B [a])].
Qed.

(* The rows of a tree in two halves. *)
Lemma entries_app : forall R xs ys rs A, entries_of R rs (xs ++ ys) A ->
  exists r1 r2 B C, rs = r1 ++ r2 /\ A = B ++ C /\ entries_of R r1 xs B /\ entries_of R r2 ys C.
Proof.
  intros R. induction xs as [|[x y] xs IH]; intros ys rs A H; cbn [app] in H.
  - exists [], rs, [], A. split; [reflexivity|]. split; [reflexivity|]. split; [constructor | exact H].
  - inversion H as [|a b x' y' rs' xs' B C D Ha Hb H']; subst. destruct (IH _ _ _ H') as (r1 & r2 & B1 & C1 & -> & -> & H1 & H2).
    exists ((a, b) :: r1), r2, (B ++ C ++ B1), C1. split; [reflexivity|]. split; [rewrite <- !app_assoc; reflexivity|].
    split; [constructor; assumption | exact H2].
Qed.
Lemma tree_ended : forall t p rs B, nodes_in M p t -> entries_of (fun _ w A => ended w A) rs (rows t) B ->
  ended (owner_of t) (preorder t ++ B).
Proof.
  induction t as [|l IHl a k v h r IHr]; intros p rs B N H.
  - inversion H; subst. apply simple_ended. exact I.
  - destruct N as ([g L] & Nl & Nr). cbn [rows] in H.
    destruct (entries_app _ _ _ _ _ H) as (r1 & r2 & B1 & B2 & -> & -> & H1 & H2).
    inversion H2 as [|x y x' y' rs' xs' Bk Bv Br Hk Hv H3]; subst.
    pose proof (IHl _ _ _ Nl H1) as El. pose proof (IHr _ _ _ Nr H3) as Er. cbn [owner_of preorder].
    refine (ended_reordered _ (a :: (Bk ++ Bv ++ []) ++ (preorder l ++ B1) ++ (preorder r ++ Br) ++ [] ++ [] ++ []) _ _ _); [reorder|].
    apply (owner_ended a g s_node _ _ L). apply (object_ended s_node
      [(s_row, VUnit); (s_left, VUnit); (s_right, VUnit); (s_parent, VUnit); (s_height, VUnit)]).
    repeat constructor.
    + apply (object_ended s_pair [(s_first, VUnit); (s_second, VUnit)]). constructor; [exact Hk|]. constructor; [exact Hv | constructor].
    + exact El.
    + exact Er.
    + apply simple_ended. exact I.
    + apply simple_ended. exact I.
Qed.
End Storage.

(* An object that owns nothing has nothing to give back. *)
Lemma hollow_ended : forall M w, hollow w -> ended M w [].
Proof.
  intros M. apply (value_nested (fun w => hollow w -> ended M w [])). intros w IH H.
  destruct w as [c z|e z|s|c fs|t xs|t [x|]|t e g x|x|i x|[x|]|o|o c z rs|p|p|p i n|p i|c|xs| | |c];
    cbn [children] in IH; try contradiction H; try (apply simple_ended; exact I);
    try (inversion IH as [|y ys G _]; subst; eapply part_ended; [reflexivity | exact (G H)]).
  - (* an object *)
    assert (Hs : Forall (fun g => ended M (snd g) []) fs).
    { destruct (Pos.eq_dec c C_Box) as [->|Ne].
      - change (fs = [(F_own, VUniq None)]) in H. subst fs. constructor; [|constructor]. apply simple_ended. exact I.
      - apply (proj1 (hollow_object _ _ Ne)) in H. destruct H as [_ H]. apply Forall_map in IH.
        rewrite Forall_forall in *. intros f I0. exact (IH f I0 (H f I0)). }
    apply (object_ended M c fs). clear -Hs. induction Hs as [|[f x] fs Hx _ IH]; [constructor|]. exact (MMore _ f x x fs fs [] [] Hx IH).
  - (* a vector *)
    apply (vector_ended M t xs). apply (proj1 (hollow_vector t xs)) in H.
    induction xs as [|x xs IHx]; [constructor|]. inversion IH as [|? ? Gx Gs]; subst. inversion H as [|? ? Hx Hs]; subst.
    exact (EMore _ x x xs xs [] [] (Gx Hx) (IHx Gs Hs)).
  - (* a table that lost its rows *)
    change (VMap o c z rs = planted o c z (VUniq None)) in H. rewrite H. intros h k K R _ _ _ G. rewrite without_nil in G.
    cbn [inner planted]. apply delete_table. unfold NativeUnrTableMachine.entries. cbn [flat_map app fst snd rev delete_all].
    apply delete_simple; [exact I|]. apply delete_simple; [exact I | exact G].
Qed.

(* The end of an object. *)
Theorem lies_ended : forall points M v w A, lies points M v w A -> ended M w A.
Proof.
  intros points M. apply (lies_nested points M (fun _ w A => ended M w A)).
  - intros w H. exact (hollow_ended M w H).
  - intros v H. apply simple_ended. destruct v as [k z|e z|s|c fs|t xs|t o|t e g x|x|i x|o|o|o k z rs|[p|]|p|p i n|p i|c|xs| | |k];
      try contradiction H; exact I.
  - apply (object_ended M C_Box [(F_own, VUnit)]). refine (MMore _ F_own _ _ [] [] [] [] _ (MNone _)). apply simple_ended. exact I.
  - intros x y a g B O L [Hl H]. destruct (lies_object points M x y B O Hl) as [_ (c & gs & ->)].
    apply (object_ended M C_Box [(F_own, VUnit)]). rewrite <- (app_nil_r (a :: B)).
    refine (MMore _ F_own _ _ [] [] (a :: B) [] _ (MNone _)). exact (owner_ended M a g c gs B L H).
  - intros c fs gs A _ _ H. apply (object_ended M c fs). revert H. apply members_mono. intros v w B _ [_ H]. exact H.
  - intros t vs ws A H. apply (vector_ended M t vs). revert H. apply elements_mono. intros v w B _ [_ H]. exact H.
  - intros t. apply simple_ended. exact I.
  - intros t v w A [_ H]. exact (part_ended M (VOpt t (Some w)) w A eq_refl H).
  - intros t e b v w A [_ H]. exact (part_ended M (VExp t e b w) w A eq_refl H).
  - intros v w A [_ H]. exact (part_ended M (VUnexpected w) w A eq_refl H).
  - intros i v w A [_ H]. exact (part_ended M (VAlt i w) w A eq_refl H).
  - intros o k z rs t B N _ _ _ H. assert (T : ended M (owner_of t) (preorder t ++ B)).
    { apply (tree_ended M t None rs B N). revert H. apply entries_mono. intros v w C _ [_ H]. exact H. }
    intros h c K R S Nd Nu G. cbn [inner planted]. apply delete_table. unfold NativeUnrTableMachine.entries.
    cbn [flat_map app fst snd rev delete_all]. apply delete_simple; [exact I|]. apply reach_inner. exact (T h c K R S Nd Nu G).
  - intros p q _. apply simple_ended. exact I.
  - intros p q _. apply simple_ended. exact I.
  - intros p q i n _. apply simple_ended. exact I.
  - intros p q i _. apply simple_ended. exact I.
Qed.
Theorem lies_deleted : forall points h v w A k K (R : list note -> tconfig -> Prop),
  lies points (memory (blocks h)) v w A -> NoDup A -> numbered h ->
  goes (TRunning k K (without A h)) R -> goes (TRunning (TDelete w k) K h) R.
Proof.
  intros points h v w A k K R L N Nu G. apply reach_inner.
  apply (lies_ended _ _ _ _ _ L); [intros a _; reflexivity | exact N | exact Nu | exact G].
Qed.
Lemma hollow_deleted : forall h w k K (R : list note -> tconfig -> Prop), hollow w -> numbered h ->
  goes (TRunning k K h) R -> goes (TRunning (TDelete w k) K h) R.
Proof.
  intros h w k K R H Nu G. apply reach_inner. apply (hollow_ended (memory (blocks h)) w H);
    [intros a [] | constructor | exact Nu | rewrite without_nil; exact G].
Qed.
End End.

Theorem end_goal_holds : end_goal.
Proof.
  intros points E h v w A k K R S N Nu G. apply stands_lies in S. exact (lies_deleted E kernel_special points h v w A k K R S N Nu G).
Qed.
