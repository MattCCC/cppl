(* A source push grows its array successfully and then fails while
   copying the argument from the old array. The checker must fail at
   the second request too, keeping the previous generation live. *)
From Stdlib Require Import String List ZArith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic
  NativeKernelProgram NativeKernelFrameBuffer NativeKernelFrameBufferAppend
  NativeKernelFrameBufferGrowth NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory
  NativeKernelFrameBufferAlias NativeKernelFrameBufferCopy.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope Z_scope.

(* The layout and growth policy of example_platform, with refusals
   determined by the byte count. Two string objects need 32 bytes.
   The 16-character value exceeds inline storage and asks for 33. *)
Definition refuse_text : platform.
Proof.
  refine {| object_size := fun _ => 16%Z; object_alignment := fun _ => 16%Z;
     row_size := fun _ _ => 64%Z; row_alignment := fun _ _ => 16%Z;
     shared_size := 32%Z; shared_alignment := 16%Z;
     max_size := fun _ => (difference_max / 16)%Z; text_limit := (difference_max - 1)%Z;
     inline_text := 15%Z; spare := fun _ => 0%Z;
     NativeCxxPlatform.grown := fun _ z => (2 * z)%Z; buffer := fun _ => false;
     refuses := fun _ _ r => Z.eqb (bytes r) 33; turn := fun n => n |}; intros;
    first [exists 4; split; [lia | reflexivity] | exists 1; reflexivity
      | vm_compute; intuition discriminate].
Defined.

Local Open Scope nat_scope.
Definition text_value := VStr "0123456789abcdef"%string.
Definition initial_heap := [(0, Cell 0 (frame (Some 1) 1 1)); (1, Cell 0 (slots RStr [text_value] 1))].
Definition initial_vector := [(0, Cell 0 (VVec RStr [text_value]))].

Lemma second_request : forall p o,
  append_window refuse_text RStr 16 1 2 (RLoc (slot 1 0)) text_value 3 p o ->
  o = Some AllocationFailure /\ exists i j, 3 <= i < j /\ j < p /\
    serve refuse_text i 0 [Slots RStr 16 2] = None /\
    into_result refuse_text j (RLoc (slot 1 0)) text_value = Some AllocationFailure.
Proof.
  intros p o [j [a [L [U [Win Copy]]]]].
  change (exists i, 3 <= i < j /\ serve refuse_text i 0 [Slots RStr 16 2] = a) in Win.
  destruct Win as [i [I A]]. change (None = a) in A. subst a.
  destruct Copy as [Tick R]. change (j + 1 <= p) in Tick. change (Some AllocationFailure = o) in R.
  split; [exact (eq_sym R)|]. exists i, j. split; [exact I|]. split; [lia|]. split; reflexivity.
Qed.

Theorem rollback_after_growth :
  wp (indexed_copy refuse_text RStr 0 0) (fun _ _ => False)
    (fun s e => e = AllocationFailure /\ memory s = initial_heap /\
      fetch (memory s) (slot 1 0) = Some text_value /\
      exists i j, 3 <= i < j /\ j < next s /\
        let f := replay 1 [(i, Some 0); (j, None)] in
        serve (scheduled refuse_text f) 1 0 [Append RStr 2] = None /\
        wp (vector_copy (scheduled refuse_text f) 0 0) (fun _ _ => False)
          (fun u d => d = e /\ u = State initial_vector 3 /\
            fetch (memory u) (element 0 0 0) = Some text_value) (State initial_vector 1))
    (State initial_heap 2).
Proof.
  assert (W : sizeof_ok (object_size refuse_text RStr)) by apply element_width.
  assert (Sx : settled kernel_layout RStr text_value) by (vm_compute; intuition discriminate).
  assert (H : holds RStr (object_size refuse_text RStr) initial_heap 0 (Some 1) [text_value] 1).
  { constructor.
    - now exists 0.
    - exact (Nat.le_refl _).
    - vm_compute. discriminate.
    - constructor; [exact Sx|constructor].
    - split; [discriminate|now exists 0]. }
  assert (B : below 2 initial_heap).
  { apply below_cons; [apply below_cons; [intros ? ? H0; discriminate|lia]|lia]. }
  unfold indexed_copy. apply wp_chain.
  eapply wp_mono; [exact (frame_index_counted refuse_text RStr _ initial_heap 2 0 (Some 1) [text_value] 1 0
    W H B ltac:(unfold word; lia))| |intros ? ? [_ [_ Bad]]; cbn in Bad; lia].
  intros s r [-> [b [D [_ ->]]]]. injection D as <-.
  eapply wp_mono; [exact (frame_push_copy_indexed refuse_text RStr _ initial_heap 3 0 (Some 1) [text_value]
    1 (slot 1 0) text_value W H (below_later 2 3 _ B ltac:(lia)) eq_refl ltac:(discriminate) Sx)| |].
  - intros s r [Win _]. destruct (second_request _ _ Win) as [Bad _]. discriminate.
  - intros s e [Win [_ [Keep _]]]. destruct (second_request _ _ Win) as [Eq [i [j [Order [End _]]]]].
    injection Eq as ->. split; [reflexivity|]. split; [exact Keep|]. split; [rewrite Keep; reflexivity|].
    exists i, j. split; [exact Order|]. split; [exact End|].
    set (f := replay 1 [(i, Some 0); (j, None)]). split; [reflexivity|].
    eapply wp_mono; [exact (traced_copy (scheduled refuse_text f) initial_vector 1 0 0 RStr [text_value]
      0 text_value (Some AllocationFailure) 2 eq_refl eq_refl ltac:(discriminate) Sx
      ltac:(split; reflexivity))|intros ? ? [Bad _]; discriminate|].
    intros u d [-> [Eq|[[? [? [Bad _]]]|[? [? [Bad _]]]]]]; [injection Eq as <-|discriminate|discriminate].
    repeat split; reflexivity.
Qed.
