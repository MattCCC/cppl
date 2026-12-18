From Stdlib Require Import List ZArith Lia.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelTrees NativeKernelInterface NativeKernelFrameBuffer NativeKernelFrameBufferSteps.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Iteration and indexing must yield the same live places, including the
   generation used for the load. A zero length range yields no places. *)
Definition reads_range (s : state) r xs :=
  wp (NativeCxxMachine.elements r)
    (fun u ps => u = s /\ length ps = length xs /\
      forall i x, nth_error xs i = Some x ->
        exists p, nth_error ps i = Some p /\
          wp (subscript r (VSize i)) (fun v y => v = s /\ y = RLoc p)
            (fun _ _ => False) s /\
          wp (load p) (fun v y => v = s /\ y = x) (fun _ _ => False) s)
    (fun _ _ => False) s.

Lemma range_at : forall M n b ver c xs,
  lookup b M = Some c -> current (Place b ver []) c = true ->
  (forall i x, nth_error xs i = Some x ->
    step_get (PIdx i) (contents c) = Some x /\ proper x = true) ->
  reads_range (State M n) (RVal (VSpan (Place b ver []) 0 (length xs))) xs.
Proof.
  intros M n b ver c xs L Valid Each.
  unfold reads_range, NativeCxxMachine.elements. apply wp_chain.
  eapply wp_part_at; [exact L|exact Valid|]. apply wp_ret.
  split; [reflexivity|]. split; [now rewrite length_map, length_seq|].
  intros i x N. pose proof (Each _ _ N) as [Get Ok].
  assert (Lt : i < length xs) by (apply nth_error_Some; congruence).
  exists (extend (generation c) (Place b ver []) (PIdx i)).
  split.
  - rewrite nth_error_map, nth_error_seq, (proj2 (Nat.ltb_lt _ _) Lt).
    reflexivity.
  - split.
    + unfold subscript. rewrite index_size. apply wp_chain_ret. cbv beta iota.
      rewrite (proj2 (Nat.ltb_lt _ _) Lt). apply wp_chain.
      eapply wp_part_at; [exact L|exact Valid|]. now apply wp_ret.
    + eapply wp_load; [|exact Ok|now split].
      eapply fetch_extend; [exact L| |exact Get].
      unfold fetch. cbn [root memory]. rewrite L, Valid. reflexivity.
Qed.

Lemma prefix_range : forall M n b ver g t xs tail,
  lookup b M = Some (Cell g (VVec t (xs ++ tail))) ->
  current (Place b ver []) (Cell g (VVec t (xs ++ tail))) = true ->
  Forall (settled kernel_layout t) xs ->
  reads_range (State M n) (RVal (VSpan (Place b ver []) 0 (length xs))) xs.
Proof.
  intros M n b ver g t xs tail L Valid Good.
  eapply range_at; [exact L|exact Valid|].
  intros i x N. split.
  - cbn [contents step_get]. rewrite nth_error_app1; [exact N|apply nth_error_Some; congruence].
  - apply Forall_forall with (x := x) in Good; [exact (proj1 (proj1 (proj2 Good)))|].
    now apply nth_error_In in N.
Qed.

(* For a null data pointer the heap interpreter constructs a length-zero
   span with root 0. Its range operation consults this root even though
   it returns no places. Cell 0 is live in the stack and fact layouts. *)
Definition source_view E t a :=
  frame_run E t (object_size E t) fb_span [RLoc (at_cell a)].
Definition checker_view E c := into E kernel_layout RSpan (RLoc (at_cell c)).

Lemma source_range : forall E t a M n d xs cap,
  holds t (object_size E t) M a d xs cap ->
  (d = None -> exists c, lookup 0 M = Some c) ->
  wp (source_view E t a)
    (fun s r => s = State M n /\ reads_range s r xs /\
      exists p, r = RVal (VSpan p 0 (length xs)))
    (fun _ _ => False) (State M n).
Proof.
  intros E t a M n d xs cap H Root.
  eapply wp_mono; [exact (frame_span_spec E t _ M n a d xs cap H)| |intros ? ? []].
  intros s r [-> ->]. split; [reflexivity|].
  pose proof (holds_storage _ _ _ _ _ _ _ H) as Data.
  destruct d as [b|].
  - split; [|eexists; reflexivity]. destruct Data as [_ [g L]]. eapply (prefix_range M n b None g t xs (List.repeat vacant (cap - length xs)));
      [exact L|reflexivity|exact (holds_elements _ _ _ _ _ _ _ H)].
  - destruct (Root eq_refl) as [c L]. pose proof (holds_size _ _ _ _ _ _ _ H).
    destruct xs as [|x xs]; [|cbn [length] in *; lia].
    split; [|eexists; reflexivity]. eapply (range_at M n 0 None c []); [exact L|reflexivity|]. intros [|i] x N; discriminate.
Qed.

Lemma checker_range : forall E t c V m g xs,
  lookup c V = Some (Cell g (VVec t xs)) -> Forall (settled kernel_layout t) xs ->
  wp (checker_view E c)
    (fun s v => s = State V m /\ reads_range s (RVal v) xs /\
      shows V (RVal v) xs /\ v = VSpan (Place c (Some g) []) 0 (length xs))
    (fun _ _ => False) (State V m).
Proof.
  intros E t c V m g xs L Good. unfold checker_view, into. apply wp_chain.
  eapply wp_load; [exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ L)|reflexivity|].
  cbv beta iota. apply wp_chain. eapply wp_part_at; [exact L|reflexivity|].
  apply wp_ret. split; [reflexivity|]. split.
  - eapply (prefix_range V m c (Some g) g t xs []).
    + now rewrite app_nil_r.
    + apply Nat.eqb_refl.
    + exact Good.
  - split; [|reflexivity]. right. exists (Place c (Some g) []), 0, t, [], [].
    split; [reflexivity|]. split; [reflexivity|]. rewrite app_nil_r.
    unfold fetch, current. cbn [root version]. rewrite L. cbn [generation]. now rewrite Nat.eqb_refl.
Qed.

Theorem matching_views : forall E t a c M n V m xs cap,
  buffer_rep E t a c (State M n) (State V m) xs cap ->
  (exists root, lookup 0 M = Some root) ->
  wp (source_view E t a)
    (fun s r => s = State M n /\ reads_range s r xs /\
      wp (checker_view E c)
        (fun v y => v = State V m /\ reads_range v (RVal y) xs /\ shows V (RVal y) xs)
        (fun _ _ => False) (State V m))
    (fun _ _ => False) (State M n).
Proof.
  intros E t a c M n V m xs cap [_ [[d H] [g L]]] Root.
  eapply wp_mono; [exact (source_range E t a M n d xs cap H (fun _ => Root))| |intros ? ? []].
  intros s r [-> [Read _]]. split; [reflexivity|]. split; [exact Read|].
  eapply wp_mono; [exact (checker_range E t c V m g xs L (holds_elements _ _ _ _ _ _ _ H))| |intros ? ? []].
  intros v y [-> [R [S _]]]. auto.
Qed.
