(* Replay the checker's single row request against the request for the
   actual Node, at the operation that obtained it. The allocator may
   distinguish both size and alignment, as well as operation numbers. *)
From Stdlib Require Import List ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeKernelProgram NativeKernelFrameBuffer
  NativeKernelOrderedTable NativeKernelOrderedTableEqual NativeKernelOrderedTableRotate
  NativeKernelOrderedTableRemovePure NativeKernelOrderedTableRemoveErase
  NativeKernelOrderedTableStorage NativeKernelOrderedTableInsert NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableSteps NativeKernelSubscriptRows NativeKernelSubscriptStep.
Import ListNotations.
Local Open Scope nat_scope.

Definition node_request E :=
  Request (object_size E (RClass s_node)) (object_alignment E (RClass s_node)).

Definition node_view (E : platform) m j : platform :=
  {| object_size := object_size E; object_alignment := object_alignment E;
     row_size := row_size E; row_alignment := row_alignment E;
     shared_size := shared_size E; shared_alignment := shared_alignment E;
     max_size := max_size E; text_limit := text_limit E; inline_text := inline_text E;
     spare := spare E; NativeCxxPlatform.grown := NativeCxxPlatform.grown E;
     buffer := buffer E; turn := turn E;
     refuses := fun op i r =>
       if andb (Nat.eqb op m) (Nat.eqb i 0) then refuses E j 0 (node_request E)
       else refuses E op i r;
     object_positive := object_positive E; object_aligned := object_aligned E;
     object_multiple := object_multiple E; object_bounded := object_bounded E;
     row_positive := row_positive E; row_aligned := row_aligned E; row_holds := row_holds E;
     shared_positive := shared_positive E; shared_aligned := shared_aligned E;
     max_size_bytes := max_size_bytes E; max_size_distance := max_size_distance E;
     max_size_largest := max_size_largest E; text_limit_bytes := text_limit_bytes E;
     inline_text_fits := inline_text_fits E;
     spare_natural := spare_natural E |}.

Lemma node_view_outside : forall E m j op i r,
  op <> m \/ i <> 0 ->
  refuses (node_view E m j) op i r = refuses E op i r.
Proof.
  intros E m j op i r Out. cbn [node_view refuses].
  destruct (Nat.eqb_spec op m), (Nat.eqb_spec i 0); cbn; intuition.
Qed.

Lemma node_view_request : forall E m j tk tv,
  serve (node_view E m j) m 0 [Row tk tv] = serve E j 0 [Object (RClass s_node)].
Proof.
  intros E m j tk tv. cbn [serve demand_of bytes node_view refuses row_size].
  rewrite Nat.eqb_refl. cbn [andb].
  rewrite (proj2 (Z.ltb_ge _ _) (proj2 (row_positive E tk tv))).
  rewrite (proj2 (Z.ltb_ge _ _) (object_bounded E (RClass s_node))). reflexivity.
Qed.

Definition replay_for E (n m : nat) found b F :=
  if found : bool then F = E
  else exists j, n <= j < b /\ serve E j 0 [Object (RClass s_node)] = None /\ F = node_view E m j.

(* A hit does not consult the allocator. On a miss the source grant
   supplies the replay and rules out a spurious checker exception. *)
Theorem replay_subscript : forall E tk tv dom less ltb a c o g t M n V m x xv s r,
  native_key tk x -> blank kernel_layout 8 tv = Some xv ->
  lookup c V = Some (Cell g (VMap o tk tv (rows t))) ->
  subscripted E dom ltb less M a t x xv n s r ->
  exists F i found b,
    subscript_at E dom ltb less M a t x xv n s r (State V m) i found /\
    r = RLoc (node_mapped b) /\ replay_for E n m found b F /\
    wp (map_subscript F kernel_layout less (at_cell c) x)
      (result_for E F dom ltb tk tv a c o g t M n V m x xv s r)
      (fun _ _ => False) (State V m).
Proof.
  intros E tk tv dom less ltb a c o g t M n V m x xv s r Key Blank L [_ [_ Run]].
  destruct (Run (State V m)) as (i & found & At).
  pose proof At as Copy. destruct Copy as (_ & t' & b & _ & _ & R & Effect).
  assert (View : exists F, replay_for E n m found b F /\
      (found = false -> serve F m 0 [Row tk tv] = None)).
  { destruct found.
    - exists E. split; [reflexivity|discriminate].
    - destruct Effect as [_ [_ [[j [Before Grant]] _]]].
      exists (node_view E m j). split.
      + exists j. auto.
      + intros _. rewrite node_view_request. exact Grant. }
  destruct View as [F [Replay Success]]. exists F, i, found, b.
  split; [exact At|]. split; [exact R|]. split; [exact Replay|].
  eapply wp_mono; [exact (compare_subscript_at E F tk tv dom less ltb a c o g t M n V m x xv s r i found
    Key Blank L At)| |].
  - intros u w Post. exact Post.
  - intros u e [Miss [_ [Fail _]]]. rewrite (Success Miss) in Fail. discriminate.
Qed.
