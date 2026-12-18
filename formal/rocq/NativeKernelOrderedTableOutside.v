(* The shared map operation changes only the receiver. Its comparator
   is the pure strict weak order already required by the table proof. *)
From Stdlib Require Import List ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeCxxDepth NativeCxxMaps NativeKernelProgram
  NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableRemovePure
  NativeKernelOrderedTableRemoveErase NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableStorage NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory
  NativeKernelPlatforms NativeKernelOrderedTableKeys.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Lemma erasures_outside : forall tk tv dom less ltb c o,
  strict_weak dom less ltb -> forall xs,
  Forall (fun x => dom x /\ native_key tk x) xs ->
  forall g rs V m, lookup c V = Some (Cell g (VMap o tk tv rs)) ->
  Forall (fun row => dom (fst row)) rs ->
  wp (run_keys (map_erase kernel_layout less (at_cell c)) xs)
    (fun u _ => next u = m /\ touches [c] V (memory u))
    (fun _ _ => False) (State V m).
Proof.
  intros tk tv dom less ltb c o Order xs Keys. induction Keys as [|x xs [Dx K] Keys IH];
    intros g rs V m L All.
  - apply wp_ret. split; [reflexivity|intros z _; reflexivity].
  - cbn [run_keys]. apply wp_chain.
    pose proof (position_locate dom less ltb x rs 0 (State V m) Order Dx All) as P.
    destruct (locate ltb x rs 0) as [i found].
    eapply erase_rows; [exact L|exact K|exact P|].
    destruct found.
    + pose proof (lookup_update_same c (Cell (S g) (VMap o tk tv (remove_at i rs))) V _ L) as New.
      apply wp_chain. eapply wp_mono; [exact (IH _ _ _ m New (Forall_remove_at _ _ _ _ All))| |auto].
      intros u answers [Clock Outside]. apply wp_ret. split; [exact Clock|].
      intros z Away. rewrite Outside by exact Away. apply lookup_update_other.
      intros ->. apply Away. now left.
    + apply wp_chain. eapply wp_mono; [exact (IH g rs V m L All)| |auto].
      intros u answers H. now apply wp_ret.
Qed.

Lemma both_results : forall A (op : exec A) (P Q : state -> A -> Prop) s,
  wp op P (fun _ _ => False) s -> wp op Q (fun _ _ => False) s ->
  wp op (fun t r => P t r /\ Q t r) (fun _ _ => False) s.
Proof.
  intros A op P Q s [[t a| | |] [[n H] First]] [[u b| | |] [[m J] Second]]; try contradiction.
  pose proof (H (Nat.max n m) (Nat.le_max_l _ _)) as R.
  rewrite (J _ (Nat.le_max_r _ _)) in R. injection R as -> ->.
  exists (Returned t a). split; [now exists n|auto].
Qed.

Lemma untouched_table : forall E tk tv f dom ltb b d o g u M n V m,
  table_rep E tk tv f dom ltb b d o g u (State M n) (State V m) ->
  forall a t c s v,
  (forall z, In z (b :: cells u) -> ~ In z (a :: cells t)) -> c <> d ->
  below (next s) (memory s) -> touches (a :: cells t) M (memory s) -> touches [c] V (memory v) ->
  table_rep E tk tv f dom ltb b d o g u s v.
Proof.
  intros E tk tv f dom ltb b d o g u M n V m [T _ D L] a t c s v Apart Ne Clock Source Map.
  constructor.
  - eapply table_frame; [exact T|]. intros z InTable. exact (Source _ (Apart _ InTable)).
  - exact Clock.
  - exact D.
  - rewrite Map; [exact L|]. intros [Eq|[]]. contradiction.
Qed.
