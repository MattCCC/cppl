(* The captured table returns a node member. The checker's map returns
   a generation-tagged place. Compare their contents and distinguish
   the two allocation sites, including an unsuccessful insertion. *)
From Stdlib Require Import List ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeKernelProgram NativeKernelFrameBuffer
  NativeKernelOrderedTable NativeKernelOrderedTableEqual NativeKernelOrderedTableRotate
  NativeKernelOrderedTableRemovePure NativeKernelOrderedTableRemoveErase
  NativeKernelOrderedTableStorage NativeKernelOrderedTableInsert NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableSteps NativeKernelSubscriptRows.
Import ListNotations.
Local Open Scope nat_scope.


Lemma index_after_insert : forall A (rs : list A) i x,
  i < length (insert_at i x rs) -> i <= length rs.
Proof.
  intros A rs i x H. unfold insert_at in H.
  rewrite length_app, length_firstn in H. cbn [length] in H. rewrite length_skipn in H. lia.
Qed.

Definition subscript_result E dom ltb tk tv a c o g t M n V m x xv
    (s : state) (r : rv) (u : state) (w : rv) :=
  exists i found t' b k v,
    table_holds dom ltb (memory s) a t' /\
    nth_error (cells t') i = Some b /\ nth_error (rows t') i = Some (k,v) /\
    r = RLoc (node_mapped b) /\ w = RLoc (mapped_place c (subscript_generation found g) i) /\
    fetch (memory s) (node_mapped b) = Some v /\
    fetch (memory u) (mapped_place c (subscript_generation found g) i) = Some v /\
    lookup c (memory u) = Some (Cell (subscript_generation found g) (VMap o tk tv (rows t'))) /\
    if found then t' = t /\ memory s = M /\ u = State V m
    else k = x /\ v = xv /\ n <= b /\
      rows t' = insert_at i (x,xv) (rows t) /\
      touches (b :: a :: cells t) M (memory s) /\
      u = State (update c (Cell (S g) (VMap o tk tv (rows t'))) V) (S m) /\
      serve E m 0 [Row tk tv] = None /\
      forall j, fetch (memory u) (mapped_place c g j) = None.

Definition row_refusal E tk tv V m (u : state) e :=
  u = State V (S m) /\ serve E m 0 [Row tk tv] = Some e /\ only_allocation e.

Lemma compare_subscript : forall E tk tv dom less ltb a c o g t M n V m x xv s r,
  native_key tk x -> blank kernel_layout 8 tv = Some xv ->
  lookup c V = Some (Cell g (VMap o tk tv (rows t))) ->
  subscripted dom ltb less M a t x xv n s r ->
  wp (map_subscript E kernel_layout less (at_cell c) x)
    (subscript_result E dom ltb tk tv a c o g t M n V m x xv s r)
    (row_refusal E tk tv V m) (State V m).
Proof.
  intros E tk tv dom less ltb a c o g t M n V m x xv s r Key Blank L [_ [_ Run]].
  destruct (Run (State V m)) as (i & found & Pos & t' & b & T & At & -> & Effect).
  eapply subscript_rows; [exact L | exact Key | exact Blank | exact Pos | |].
  2: { intros e Miss Fail Kind. exact (conj eq_refl (conj Fail Kind)). }
  intros rs' u Ready Map.
  assert (Rows : rs' = rows t').
  { unfold rs', subscript_rows_after. destruct found.
    - destruct Effect as [-> _]. reflexivity.
    - symmetry. exact (proj1 Effect). }
  rewrite Rows in Map.
  destruct (mapped_agreement _ _ _ _ _ _ _ _ _ _ _ _ _ T At Map) as (k & v & Read & A & B).
  exists i, found, t', b, k, v. split; [exact T|]. split; [exact At|]. split; [exact Read|].
  split; [reflexivity|]. split; [reflexivity|]. split; [exact A|]. split; [exact B|]. split; [exact Map|].
  destruct found.
  - exact (conj (proj1 Effect) (conj (proj2 Effect) eq_refl)).
  - destruct Effect as [Inserted [Fresh [_ Writes]]].
    assert (I : i <= length (rows t)).
    { eapply index_after_insert. rewrite <- Inserted.
      apply nth_error_Some. rewrite Read. discriminate. }
    rewrite Inserted, nth_insert_at in Read by exact I. injection Read as <- <-.
    split; [reflexivity|]. split; [reflexivity|]. split; [exact Fresh|]. split; [exact Inserted|].
    split; [exact Writes|]. split; [unfold u; rewrite Rows; reflexivity|].
    split; [exact (Ready eq_refl)|]. intros j. eapply mapped_stale; exact Map.
Qed.

Theorem subscript_step : forall E tk tv f dom less ltb a c o g t M n V m q x xv,
  steady less -> strict_weak dom less ltb ->
  table_rep E tk tv f dom ltb a c o g t (State M n) (State V m) ->
  fetch M q = Some x -> dom x -> native_key tk x ->
  blank kernel_layout 8 tv = Some xv -> ~ In (root q) (a :: cells t) ->
  wp (table_run E tk tv less tb_subscript [RLoc (at_cell a); RLoc q])
    (fun s r => n <= next s /\ below (next s) (memory s) /\
      wp (map_subscript E kernel_layout less (at_cell c) x)
        (subscript_result E dom ltb tk tv a c o g t M n V m x xv s r)
        (row_refusal E tk tv V m) (State V m))
    (fun s e => memory s = M /\ only_allocation e) (State M n).
Proof.
  intros E tk tv f dom less ltb a c o g t M n V m q x xv St SW [T Bound Blocks L] F Dx Key Blank Apart.
  eapply wp_mono; [exact (placed_subscript E tk tv less St M n a t dom ltb q x xv SW T Bound
    (ex_intro _ f Blocks) Dx Key F Blank Apart)| |].
  - intros s r Post. split; [exact (proj1 Post)|]. split; [exact (proj1 (proj2 Post))|].
    exact (compare_subscript _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Key Blank L Post).
  - intros s e [_ [[Keep [Storage|Copy]]|[_ Bad]]]; [auto| |contradiction].
    destruct Copy as [Storage|[Empty _]]; [auto|].
    pose proof (proj2 (key_storage _ _ Key)). congruence.
Qed.
