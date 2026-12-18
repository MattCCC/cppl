(* Relate OrderedTable nodes to the checker's row numbers. A structural
   change advances the checker's generation. Surviving nodes keep their
   original blocks, even when rebalancing changes their parents. *)
From Stdlib Require Import List ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeKernelProgram NativeKernelFrameBuffer
  NativeKernelOrderedTable NativeKernelOrderedTableEqual NativeKernelOrderedTableRotate
  NativeKernelOrderedTableRemovePure NativeKernelOrderedTableRemoveErase
  NativeKernelOrderedTableStorage.
Import ListNotations.
Local Open Scope nat_scope.

Definition resident E tk tv (f : nat -> block) ids :=
  disjoint (map f ids) /\ Forall (fun b => (node_members E tk tv <= extent b)%Z) (map f ids).

Record table_rep E tk tv f dom ltb a c o g t (s u : state) : Prop := {
  source_table : table_holds dom ltb (memory s) a t;
  source_bound : below (next s) (memory s);
  live_blocks : resident E tk tv f (cells t);
  checker_table : lookup c (memory u) = Some (Cell g (VMap o tk tv (rows t)))
}.

Lemma laid_without : forall pre b post start,
  laid start (pre ++ b :: post) -> laid start (pre ++ post).
Proof.
  induction pre as [|a pre IH]; intros b post start H.
  - destruct H as [L [[N _] H]]. destruct post as [|p ps].
    + cbn [laid app] in H |- *. lia.
    + destruct H as [B H]. split; [lia|exact H].
  - destruct H as [L [N H]]. split; [exact L|]. split; [exact N|]. eapply IH. exact H.
Qed.

Lemma disjoint_tail : forall b bs, disjoint (b :: bs) -> disjoint bs.
Proof.
  intros b bs [cs [P H]].
  destruct (in_split b cs (Permutation_in _ P (or_introl eq_refl))) as [l [r ->]].
  exists (l ++ r). split; [|eapply laid_without; exact H].
  eapply Permutation_cons_inv. eapply Permutation_trans; [exact P|].
  apply Permutation_sym, Permutation_middle.
Qed.

Lemma resident_remove : forall E tk tv f ids i b,
  resident E tk tv f ids -> nth_error ids i = Some b ->
  resident E tk tv f (remove_at i ids).
Proof.
  intros E tk tv f ids i b [D F] N.
  assert (P : Permutation (map f ids) (f b :: map f (remove_at i ids))).
  { change (Permutation (map f ids) (map f (b :: remove_at i ids))). apply Permutation_map.
    clear D F. revert ids N. induction i as [|i IH]; intros [|x xs] H; try discriminate.
    - injection H as ->. apply Permutation_refl.
    - change (Permutation (x :: xs) (b :: x :: remove_at i xs)).
      eapply Permutation_trans; [apply perm_skip, IH; exact H|apply perm_swap]. }
  split.
  - apply (disjoint_tail (f b)). destruct D as [cs [Q L]]. exists cs. split; [|exact L].
    eapply Permutation_trans; [apply Permutation_sym; exact P|exact Q].
  - exact (Forall_inv_tail (Permutation_Forall P F)).
Qed.

Lemma key_coercion : forall tk x, native_key tk x ->
  coerce kernel_layout conversion_depth tk x = Some x.
Proof.
  intros tk x K. destruct (key_storage _ _ K) as [[[_ [_ H]] _] _].
  destruct K; exact H.
Qed.

Lemma rows_read : forall c V m g o tk tv rs (Q : state -> _ -> Prop) X,
  lookup c V = Some (Cell g (VMap o tk tv rs)) ->
  Q (State V m) (o, tk, tv, rs) -> wp (as_map (at_cell c)) Q X (State V m).
Proof.
  intros c V m g o tk tv rs Q X L H. unfold as_map. apply wp_chain.
  eapply wp_load; [apply (fetch_cell _ _ _ _ L)|reflexivity|]. apply wp_ret. exact H.
Qed.

Lemma row_iterator : forall c V m g v i (Q : state -> value -> Prop) X,
  lookup c V = Some (Cell g v) ->
  Q (State V m) (VIter (Place c (Some g) []) i) ->
  wp (iterator (at_cell c) i) Q X (State V m).
Proof.
  intros c V m g v i Q X L H. unfold iterator. apply wp_chain.
  eapply wp_anchor_at; [exact L|reflexivity|]. apply wp_ret. exact H.
Qed.

Lemma found_bound : forall less x rs start i d s u,
  position less x rs start d s = Some (Returned u (i, true)) -> i < start + length rs.
Proof.
  intros less x rs. induction rs as [|[k v] rs IH]; intros start i d s u H; [discriminate|].
  cbn [position] in H. unfold chain in H. destruct (less k x d s) as [[p b| | |]|]; try discriminate.
  destruct b.
  - specialize (IH (S start) i d p u H). cbn [length]. lia.
  - destruct (less x k d p) as [[w b| | |]|]; try discriminate.
    injection H as _ <- _. cbn [length]. lia.
Qed.

Definition iterator_rep t c g i r w :=
  i <= length (rows t) /\ r = RVal (iterator_at (nth_error (cells t) i)) /\
  w = RVal (VIter (Place c (Some g) []) i).

Theorem find_step : forall E tk tv f dom less ltb a c o g t M n V m q x,
  steady less -> strict_weak dom less ltb ->
  table_rep E tk tv f dom ltb a c o g t (State M n) (State V m) ->
  fetch M q = Some x -> dom x -> native_key tk x ->
  wp (table_run E tk tv less tb_find [RLoc (at_cell a); RLoc q])
    (fun s r => memory s = M /\ wp (map_find kernel_layout less (at_cell c) x)
      (fun u w => u = State V m /\ exists i, iterator_rep t c g i r w)
      (fun _ _ => False) (State V m))
    (fun _ _ => False) (State M n).
Proof.
  intros E tk tv f dom less ltb a c o g t M n V m q x St SW [T B D L] F Dx K.
  eapply wp_mono; [exact (table_find_spec E tk tv less St M n a t dom ltb q x SW T F Dx B)| |intros ? ? []].
  intros s r [Ms R]. split; [exact Ms|]. destruct (R (State V m)) as [i [found [P ->]]].
  unfold map_find. apply wp_chain. eapply rows_read; [exact L|].
  apply wp_chain. eapply wp_of_option; [exact (key_coercion _ _ K)|].
  apply wp_chain. exists (Returned (State V m) (i, found)). split; [exact P|].
  apply wp_chain. eapply row_iterator; [exact L|]. apply wp_ret. split; [reflexivity|].
  destruct found.
  - exists i. split; [destruct P as [d H]; pose proof (found_bound _ _ _ _ _ _ _ _ (H d (Nat.le_refl d))); lia|]. split; reflexivity.
  - exists (length (rows t)). unfold iterator_rep. rewrite (proj2 (nth_error_None _ _)) by (rewrite cells_length; lia).
    split; [apply Nat.le_refl|]. split; reflexivity.
Qed.

(* The shared map operation returns the number removed. The captured
   OrderedTable returns a bool. linear.cpp discards this result. Record
   both values and the exact conversion, including on an absent key. *)
Lemma erase_rows : forall V m c g o tk tv rs x less i found (Q : state -> rv -> Prop) X,
  lookup c V = Some (Cell g (VMap o tk tv rs)) -> native_key tk x ->
  ends (position less x rs 0) (State V m) (Returned (State V m) (i, found)) ->
  Q (State (if found then update c (Cell (S g) (VMap o tk tv (remove_at i rs))) V else V) m)
    (RVal (VSize (if found then 1 else 0))) ->
  wp (map_erase kernel_layout less (at_cell c) x) Q X (State V m).
Proof.
  intros V m c g o tk tv rs x less i found Q X L K P H.
  unfold map_erase. apply wp_chain. eapply rows_read; [exact L|].
  pose proof (key_coercion _ _ K) as C.
  destruct K; apply wp_chain; eapply wp_of_option; [exact C| |exact C|].
  all: apply wp_chain; exists (Returned (State V m) (i, found)); split; [exact P|].
  all: destruct found; [apply wp_chain; eapply wp_store; [eapply assign_cell_bump; exact L|]|];
    apply wp_ret; exact H.
Qed.

Lemma old_row_stale : forall V c g v i,
  lookup c V = Some (Cell (S g) v) -> fetch V (Place c (Some g) [PRow i]) = None.
Proof.
  intros V c g v i L. unfold fetch. cbn [root]. rewrite L.
  cbn [current version generation]. rewrite (proj2 (Nat.eqb_neq g (S g))) by lia. reflexivity.
Qed.

Theorem erase_step : forall E tk tv f dom less ltb a c o g t M n V m q x,
  steady less -> strict_weak dom less ltb ->
  table_rep E tk tv f dom ltb a c o g t (State M n) (State V m) ->
  fetch M q = Some x -> dom x -> native_key tk x ->
  wp (table_run E tk tv less tb_erase [RLoc (at_cell a); RLoc q])
    (fun s r => n <= next s /\ touches (a :: cells t) M (memory s) /\
      wp (map_erase kernel_layout less (at_cell c) x)
        (fun u w => exists found t',
          r = RVal (VBool found) /\ w = RVal (VSize (if found then 1 else 0)) /\
          table_rep E tk tv f dom ltb a c o (if found then S g else g) t' s u /\
          if found then
            (exists i b, nth_error (cells t) i = Some b /\ cells t' = remove_at i (cells t) /\
               rows t' = remove_at i (rows t)) /\
            (forall j, fetch (memory u) (Place c (Some g) [PRow j]) = None)
          else memory s = M /\ u = State V m /\ t' = t)
        (fun _ _ => False) (State V m))
    (fun _ _ => False) (State M n).
Proof.
  intros E tk tv f dom less ltb a c o g t M n V m q x St SW [T B D L] F Dx K.
  eapply wp_mono; [exact (placed_erase E tk tv less St M n a t dom ltb q x SW T F Dx B (ex_intro _ f D))| |intros ? ? []].
  intros s r [N [B' R]]. split; [exact N|]. destruct (R (State V m)) as [i [found [P [-> H]]]].
  destruct found.
  - destruct H as (t' & b & T' & Rows & At & Cells & Spine & Outside). split; [exact Outside|].
    eapply erase_rows; [exact L|exact K|exact P|]. exists true, t'. split; [reflexivity|]. split; [reflexivity|].
    pose proof (lookup_update_same c (Cell (S g) (VMap o tk tv (remove_at i (rows t)))) V _ L) as L'.
    split.
    + constructor; [exact T'|exact B'| |].
      * rewrite Cells. eapply resident_remove; eassumption.
      * rewrite Rows. exact L'.
    + split; [exists i, b; auto|]. intros j. eapply old_row_stale. exact L'.
  - split; [intros z _; now rewrite H|].
    eapply erase_rows; [exact L|exact K|exact P|]. exists false, t. split; [reflexivity|]. split; [reflexivity|].
    split; [constructor; [now rewrite H|exact B'|exact D|exact L]|]. auto.
Qed.

Lemma current_map : forall V c g v, lookup c V = Some (Cell g v) ->
  fetch V (Place c (Some g) []) = Some v.
Proof.
  intros V c g v L. unfold fetch. cbn [root]. rewrite L.
  cbn [current version generation]. rewrite Nat.eqb_refl. reflexivity.
Qed.

(* Exactly one past-the-end position. Without the upper bounds any two
   out-of-range indices would compare equal as null pointers. *)
Lemma node_numbers : forall ids i j,
  NoDup ids -> i <= length ids -> j <= length ids ->
  same_position (nth_error ids i) (nth_error ids j) = Nat.eqb i j.
Proof.
  intros ids i j D I J. destruct (Nat.eqb_spec i j) as [->|N].
  - apply same_position_decides. reflexivity.
  - destruct (same_position _ _) eqn:E; [|reflexivity].
    apply same_position_decides in E. exfalso. apply N.
    destruct (nth_error ids i) as [b|] eqn:A.
    + apply (proj1 (NoDup_nth_error _) D); [apply nth_error_Some; congruence|congruence].
    + symmetry in E. apply nth_error_None in E. apply nth_error_None in A. lia.
Qed.

Theorem compare_step : forall E tk tv f dom ltb a c o g t s u i j,
  table_rep E tk tv f dom ltb a c o g t s u ->
  i <= length (rows t) -> j <= length (rows t) ->
  let r k := iterator_at (nth_error (cells t) k) in
  let w k := VIter (Place c (Some g) []) k in
  forall op, op = BEq \/ op = BNe ->
  wp (combine E op (r i) (r j))
    (fun s' b => s' = s /\ wp (binary E op (w i) (w j))
      (fun u' b' => u' = u /\ b = b') (fun _ _ => False) u)
    (fun _ _ => False) s.
Proof.
  intros E tk tv f dom ltb a c o g t s u i j [T B D L] I J r w op H.
  destruct (table_position_equality E dom ltb s a t i j T) as [Eq Ne].
  pose proof (current_map _ _ _ _ L) as F.
  assert (N : same_position (nth_error (cells t) i) (nth_error (cells t) j) = Nat.eqb i j).
  { apply node_numbers; [exact (placed_unique E tk tv _ (ex_intro _ f D))| |]; rewrite cells_length; assumption. }
  destruct H as [-> | ->].
  - eapply wp_mono; [exact Eq| |intros ? ? []]. intros ? ? [-> ->]. split; [reflexivity|].
    eapply wp_equal_iterators; [exact F|exact F|reflexivity|reflexivity|]. rewrite N. split; reflexivity.
  - eapply wp_mono; [exact Ne| |intros ? ? []]. intros ? ? [-> ->]. split; [reflexivity|].
    eapply wp_differ_iterators; [exact F|exact F|reflexivity|reflexivity|]. rewrite N. split; reflexivity.
Qed.

Theorem endpoints_step : forall E tk tv f dom less ltb a c o g t M n V m,
  steady less -> table_rep E tk tv f dom ltb a c o g t (State M n) (State V m) ->
  forall last : bool,
  let i := if last then length (rows t) else 0 in
  wp (table_run E tk tv less (if last then tb_end else tb_begin) [RLoc (at_cell a)])
    (fun s r => memory s = M /\
      wp (call_method E kernel_layout (if last then MEnd else MBegin) (RLoc (at_cell c)) [])
        (fun u w => u = State V m /\ iterator_rep t c g i r w) (fun _ _ => False) (State V m))
    (fun _ _ => False) (State M n).
Proof.
  intros E tk tv f dom less ltb a c o g t M n V m St [T B D L] last i.
  destruct last; unfold i.
  - eapply wp_mono; [exact (table_end_spec E tk tv less St M n a)| |intros ? ? []].
    intros s r [Ms ->]. split; [exact Ms|]. unfold call_method. apply wp_chain.
    eapply wp_load; [exact (fetch_cell _ _ _ _ L)|reflexivity|]. apply wp_chain_ret, wp_chain.
    eapply row_iterator; [exact L|]. apply wp_ret. split; [reflexivity|].
    unfold iterator_rep. cbn beta iota. rewrite (proj2 (nth_error_None _ _)) by (rewrite cells_length; lia).
    split; [lia|]. split; reflexivity.
  - eapply wp_mono; [exact (table_begin_spec E tk tv less St M n a t dom ltb T B)| |intros ? ? []].
    intros s r [Ms ->]. split; [exact Ms|]. unfold call_method. apply wp_chain.
    eapply wp_load; [exact (fetch_cell _ _ _ _ L)|reflexivity|]. apply wp_chain.
    eapply row_iterator; [exact L|]. apply wp_ret. split; [reflexivity|].
    split; [apply Nat.le_0_l|]. split; reflexivity.
Qed.

Theorem dereference_step : forall E tk tv f dom less ltb a c o g t M n V m i q,
  steady less -> table_rep E tk tv f dom ltb a c o g t (State M n) (State V m) ->
  i < length (rows t) -> fetch M q = Some (iterator_at (nth_error (cells t) i)) ->
  wp (table_run E tk tv less tb_deref [RLoc q])
    (fun s r => memory s = M /\
      wp (pointee (RVal (VIter (Place c (Some g) []) i)))
        (fun u p => u = State V m /\ exists b k v, nth_error (cells t) i = Some b /\
          nth_error (rows t) i = Some (k,v) /\ r = RLoc (member (at_cell b) s_row) /\
          fetch (memory s) (member (at_cell b) s_row) = Some (VPair k v) /\
          fetch (memory u) p = Some (VPair k v))
        (fun _ _ => False) (State V m))
    (fun _ _ => False) (State M n).
Proof.
  intros E tk tv f dom less ltb a c o g t M n V m i q St [T B D L] I F.
  destruct (nth_error (cells t) i) as [b|] eqn:A.
  2: apply nth_error_None in A; rewrite cells_length in A; lia.
  destruct (node_row _ _ _ _ _ (table_nodes _ _ _ _ _ T) A) as
    (h & row & R & G & k & v & left & right & parent & height & Node & ->).
  eapply wp_mono; [exact (table_deref_spec E tk tv less St M n q b h k v left right parent height F Node)| |intros ? ? []].
  intros s r [Ms ->]. split; [exact Ms|]. unfold pointee. apply wp_chain_ret, wp_chain.
  eapply wp_load; [exact (current_map _ _ _ _ L)|reflexivity|].
  eapply wp_part_at; [exact L|cbn [current version generation]; apply Nat.eqb_refl|].
  split; [reflexivity|]. exists b, k, v. split; [reflexivity|]. split; [exact R|].
  split; [reflexivity|]. split; [rewrite Ms; exact G|].
  eapply fetch_extend; [exact L|exact (current_map _ _ _ _ L)|]. cbn [step_get]. rewrite R. reflexivity.
Qed.
