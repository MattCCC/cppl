From Stdlib Require Import List ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeCxxDepth NativeCxxMaps NativeKernelProgram
  NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory
  NativeKernelFrameBufferIsolation NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence
  NativeKernelFrameBufferShared NativeKernelOrderedTable NativeKernelOrderedTableRotate
  NativeKernelOrderedTableRemovePure NativeKernelOrderedTableRemoveErase NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableStorage NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory
  NativeKernelPlatforms NativeKernelOrderedTableKeys NativeKernelOrderedTableOutside
  NativeKernelOrderedTableSurvivors NativeKernelOrderedTableBorrow NativeKernelContainerSeparation.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

(* The lender stays live while a receiver erases borrowed keys.
   Buffer operations use the same heaps and allocation counters. *)
Record arena := Arena {
  policy : platform;
  key_type : rty;
  mapped_type : rty;
  placement : nat -> block;
  domain : value -> Prop;
  compare_keys : precedes;
  prior : value -> value -> bool;
  target_object : nat;
  target_map : nat;
  lender_object : nat;
  lender_map : nat;
  comparison_tag : option sym;
  lender_generation : nat;
  lender_tree : tree
}.

Definition valid_order p :=
  steady (compare_keys p) /\ strict_weak (domain p) (compare_keys p) (prior p) /\
  forall x, domain p x -> native_key (key_type p) x.

Definition live p bs g t s v :=
  together (policy p) s v bs /\
  paired_tables (policy p) (key_type p) (mapped_type p) (placement p) (domain p) (prior p)
    (target_object p) (target_map p) (lender_object p) (lender_map p)
    (comparison_tag p) g (lender_generation p) t (lender_tree p) s v.

Lemma live_bound : forall p bs g t s v, live p bs g t s v -> below (next s) (memory s).
Proof.
  intros p bs g t s v [_ [_ [_ [_ [Left _]]]]].
  exact (source_bound _ _ _ _ _ _ _ _ _ _ _ _ _ Left).
Qed.

Lemma borrowed_alive : forall p bs g t s v, valid_order p -> live p bs g t s v ->
  Forall (external_key (key_type p) (domain p) (memory s) (target_object p) t)
    (borrowed_keys (lender_tree p)).
Proof.
  intros p bs g t s v [_ [_ Typed]] [_ [AB [_ [Placed [A B]]]]].
  pose proof (source_table _ _ _ _ _ _ _ _ _ _ _ _ _ A) as T.
  pose proof (source_table _ _ _ _ _ _ _ _ _ _ _ _ _ B) as U.
  pose proof (owner_apart (policy p) (key_type p) (mapped_type p) _ _ _ _ _ _ _
    T U (ex_intro _ (placement p) Placed) AB) as Apart.
  exact (borrowed_external _ _ _ _ _ _ _ _ U Apart Typed).
Qed.

Inductive operation :=
| ChangeBuffer (cmd : command)
| RemoveBorrowed (args : list (place * value)).

Inductive allowed p : buffers -> operation -> buffers -> Prop :=
| buffer_op bs cmd ds : dispatch bs cmd ds -> allowed p bs (ChangeBuffer cmd) ds
| table_op bs args : incl args (borrowed_keys (lender_tree p)) ->
    allowed p bs (RemoveBorrowed args) bs.

Definition pack (call : exec rv) := chain call (fun r => NativeCxxMachine.ret [r]).

Definition source_operation p op :=
  match op with
  | ChangeBuffer cmd => pack (source_call (policy p) cmd)
  | RemoveBorrowed args =>
      run_keys (fun q => table_run (policy p) (key_type p) (mapped_type p) (compare_keys p)
        tb_erase [RLoc (at_cell (target_object p)); RLoc q]) (map fst args)
  end.

Definition checker_operation p f op :=
  match op with
  | ChangeBuffer cmd => pack (checker_call (policy p) f cmd)
  | RemoveBorrowed args => run_keys (map_erase kernel_layout (compare_keys p)
      (at_cell (target_map p))) (map snd args)
  end.

Definition agrees op xs ys :=
  match op with
  | ChangeBuffer _ => xs = [RVal VUnit] /\ ys = xs
  | RemoveBorrowed args => exists bits, length bits = length args /\
      xs = booleans bits /\ ys = counts bits
  end.

Definition advances g t j u :=
  incl (cells u) (cells t) /\ g <= j /\ j + length (rows u) = g + length (rows t).

Definition effect p op ds g t n V m s xs :=
  exists es W ys j u, chronological n (next s) es /\ advances g t j u /\
    live p ds j u s (State W (m + length es)) /\ agrees op xs ys /\
    forall f, covers f m es ->
      wp (checker_operation p f op) (fun v zs => v = State W (m + length es) /\ zs = ys)
        (fun _ _ => False) (State V m).

Definition broken p op M n V m s e :=
  exists cmd, op = ChangeBuffer cmd /\ failed (policy p) (counterpart cmd) M n V m (action cmd) s e.

Theorem mixed_step : forall p bs op ds g t M n V m,
  valid_order p -> live p bs g t (State M n) (State V m) -> allowed p bs op ds ->
  wp (source_operation p op) (effect p op ds g t n V m) (broken p op M n V m) (State M n).
Proof.
  intros p bs op ds g t M n V m [St [SW Typed]] Live Legal.
  pose proof (live_bound _ _ _ _ _ _ Live) as B. cbn [memory next] in B.
  destruct Live as [Buffers Tables]. destruct Legal as [bs cmd ds Step|bs args Sub].
  - destruct Step as [a b op ys cap A Step].
    pose proof (proj1 Buffers a b A) as Before.
    destruct Tables as [AB [CD [Placed [Left Right]]]].
    apply wp_chain. eapply wp_mono;
      [exact (edit_step _ _ _ _ _ _ _ _ _ _ _ _ _ B Before Step)| |].
    + intros [N i] r [-> [Bound (es & W & Time & After & [C Same] & Check)]].
      apply wp_ret. exists es, W, [RVal VUnit], g, t.
      split; [exact Time|]. split; [unfold advances; repeat split; auto using incl_refl|].
      split.
      * split.
        -- exact (shared_update _ _ _ _ _ _ _ _ _ _ _ _ _ _ B Buffers A After C Same).
        -- split; [exact AB|]. split; [exact CD|]. split; [exact Placed|].
           split; eapply table_after_edit; eassumption.
      * split; [now split|]. intros f Cov. apply wp_chain.
        eapply wp_mono; [exact (Check f Cov)| |intros ? ? []].
        intros v w [-> ->]. now apply wp_ret.
    + intros s e Bad. eexists. split; [reflexivity|exact Bad].
  - eapply wp_mono;
      [exact (erase_borrowed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ St SW Typed Tables Sub)| |intros ? ? []].
    intros s xs [Time [Outside [[ [W j] ys| | |] [Run Post]]]]; try contradiction.
    destruct Post as [Clock [Keep (bits & last & Len & Match & Counts & Size & Incl & Pair & _)]].
    cbn [next] in Clock. subst j.
    exists [], W, ys, (g + count_occ Bool.bool_dec bits true), last.
    rewrite Nat.add_0_r. split; [exact Time|]. split; [unfold advances; split; [exact Incl|lia]|].
    split.
    + split; [|exact Pair].
      destruct Tables as [_ [_ [_ [Left _]]]].
      exact (buffers_after_erase _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Left Buffers Outside Keep).
    + split; [now exists bits|]. intros f _. exists (Returned (State W m) ys). auto.
Qed.
