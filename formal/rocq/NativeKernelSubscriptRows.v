(* The subscript used by Builder::subtract returns a reference, not a
   copy. Track the checker location and its generation on a hit, an
   insertion or a failed row request. *)
From Stdlib Require Import List ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeKernelProgram NativeKernelFrameBuffer
  NativeKernelOrderedTable NativeKernelOrderedTableEqual NativeKernelOrderedTableRotate
  NativeKernelOrderedTableRemovePure NativeKernelOrderedTableRemoveErase
  NativeKernelOrderedTableStorage NativeKernelOrderedTableInsert NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableSteps.
Import ListNotations.
Local Open Scope nat_scope.

Definition mapped_place c g i :=
  member (extend g (at_cell c) (PRow i)) s_second.

Definition node_mapped b := member (member (at_cell b) s_row) s_second.

Definition subscript_rows_after (found : bool) i x v (rs : list (value * value)) :=
  if found then rs else insert_at i (x,v) rs.

Definition subscript_generation (found : bool) g := if found then g else S g.

Definition subscript_store (found : bool) c g o tk tv rs V m :=
  if found then State V m
  else State (update c (Cell (S g) (VMap o tk tv rs)) V) (S m).

Lemma checker_mapped : forall V c g o tk tv rs i k v,
  lookup c V = Some (Cell g (VMap o tk tv rs)) ->
  nth_error rs i = Some (k,v) -> fetch V (mapped_place c g i) = Some v.
Proof.
  intros V c g o tk tv rs i k v L R. unfold mapped_place.
  eapply fetch_member with (v := VPair k v); [|reflexivity].
  exact (fetch_extend V (at_cell c) (PRow i) (VMap o tk tv rs) (VPair k v)
    (Cell g (VMap o tk tv rs)) L (fetch_cell _ _ _ _ L)
    ltac:(cbn [step_get]; rewrite R; reflexivity)).
Qed.

Lemma mapped_stale : forall V c g v i,
  lookup c V = Some (Cell (S g) v) -> fetch V (mapped_place c g i) = None.
Proof.
  intros V c g v i L. unfold fetch, mapped_place. cbn [root member extend at_cell].
  rewrite L. cbn [current version generation member extend at_cell is_dynamic].
  rewrite (proj2 (Nat.eqb_neq g (S g))) by lia. reflexivity.
Qed.

Lemma request_row : forall E tk tv V m (Q : state -> unit -> Prop) X,
  (serve E m 0 [Row tk tv] = None -> Q (State V (S m)) tt) ->
  (forall e, serve E m 0 [Row tk tv] = Some e -> only_allocation e -> X (State V (S m)) e) ->
  wp (acquire E [Row tk tv]) Q X (State V m).
Proof.
  intros E tk tv V m Q X Success Failure.
  destruct (serve E m 0 [Row tk tv]) eqn:R.
  - eapply wp_now_raises; [|exact (Failure _ eq_refl (serve_kind _ _ _ _ _ R))].
    intros d. unfold acquire. cbn [memory next]. rewrite R. reflexivity.
  - eapply wp_now; [|exact (Success eq_refl)].
    intros d. unfold acquire. cbn [memory next]. rewrite R. reflexivity.
Qed.

Lemma subscript_rows : forall E V m c g o tk tv rs x xv less i found
    (Q : state -> rv -> Prop) (X : state -> exception_kind -> Prop),
  lookup c V = Some (Cell g (VMap o tk tv rs)) -> native_key tk x ->
  blank kernel_layout 8 tv = Some xv ->
  ends (position less x rs 0) (State V m) (Returned (State V m) (i,found)) ->
  (let rs' := subscript_rows_after found i x xv rs in
   let u := subscript_store found c g o tk tv rs' V m in
   (found = false -> serve E m 0 [Row tk tv] = None) ->
   lookup c (memory u) = Some (Cell (subscript_generation found g) (VMap o tk tv rs')) ->
   Q u (RLoc (mapped_place c (subscript_generation found g) i))) ->
  (forall e, found = false -> serve E m 0 [Row tk tv] = Some e ->
    only_allocation e -> X (State V (S m)) e) ->
  wp (map_subscript E kernel_layout less (at_cell c) x) Q X (State V m).
Proof.
  intros E V m c g o tk tv rs x xv less i found Q X L Key Blank Pos Done Fail.
  unfold map_subscript. apply wp_chain. eapply rows_read; [exact L|].
  apply wp_chain. eapply wp_of_option; [exact (key_coercion _ _ Key)|].
  apply wp_chain. exists (Returned (State V m) (i,found)). split; [exact Pos|].
  destruct found; cbn [fst snd subscript_rows_after subscript_generation subscript_store] in Done |- *.
  - apply wp_chain_ret, wp_chain. eapply wp_part_at; [exact L | reflexivity |].
    apply wp_ret. exact (Done ltac:(discriminate) L).
  - apply wp_chain, wp_chain. eapply wp_of_option; [exact Blank|].
    apply wp_chain. eapply request_row; [|intros e R F; exact (Fail e eq_refl R F)].
    intros R. eapply wp_store; [eapply assign_cell_bump; exact L|].
    apply wp_chain. pose proof (lookup_update_same c
      (Cell (S g) (VMap o tk tv (insert_at i (x,xv) rs))) V _ L) as L'.
    eapply wp_part_at; [exact L' | reflexivity |]. apply wp_ret. exact (Done (fun _ => R) L').
Qed.

(* On a normal source return, both references name the mapped value
   of the same in-order row. This includes a rebalanced tree. *)
Lemma mapped_agreement : forall dom ltb M a t b i V c g o tk tv,
  table_holds dom ltb M a t -> nth_error (cells t) i = Some b ->
  lookup c V = Some (Cell g (VMap o tk tv (rows t))) ->
  exists k v, nth_error (rows t) i = Some (k,v) /\
    fetch M (node_mapped b) = Some v /\ fetch V (mapped_place c g i) = Some v.
Proof.
  intros dom ltb M a t b i V c g o tk tv T At L.
  destruct (node_row _ _ _ _ _ (table_nodes _ _ _ _ _ T) At) as (h & [k v] & R & Read & _).
  exists k, v. split; [exact R|]. split.
  - unfold node_mapped. eapply fetch_member; [exact Read|reflexivity].
  - exact (checker_mapped _ _ _ _ _ _ _ _ _ _ L R).
Qed.
