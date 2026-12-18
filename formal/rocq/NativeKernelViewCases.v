From Stdlib Require Import List ZArith Lia.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelTrees NativeKernelInterface NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeKernelFrameBufferViews.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma past_span : forall p n k s, n <= k ->
  ends (subscript (RVal (VSpan p 0 n)) (VSize k)) s Undefined.
Proof.
  intros p n k s Le. unfold subscript. rewrite index_size.
  exists 0. intros d _. unfold chain, of_option, ret. cbv beta iota.
  now rewrite (proj2 (Nat.ltb_ge _ _) Le).
Qed.

Lemma expired_range : forall M n c g h v k,
  lookup c M = Some (Cell h v) -> g <> h ->
  ends (NativeCxxMachine.elements (RVal (VSpan (Place c (Some g) []) 0 k))) (State M n) Undefined.
Proof.
  intros M n c g h v k L Ne. exists 0. intros d _.
  unfold NativeCxxMachine.elements, span_places, chain, part, current.
  cbn [memory root version path]. rewrite L. cbn [generation].
  now rewrite (proj2 (Nat.eqb_neq _ _) Ne).
Qed.

Lemma retired_array : forall M n b k,
  lookup b M = None ->
  ends (NativeCxxMachine.elements (RVal (VSpan (at_cell b) 0 k))) (State M n) Undefined.
Proof.
  intros M n b k Gone. exists 0. intros d _.
  unfold NativeCxxMachine.elements, span_places, chain, part. cbn [memory root path at_cell]. now rewrite Gone.
Qed.

Example spare_slot_is_hidden : forall t,
  let M := [(1, Cell 0 (slots t [VUnit] 2))] in
  let r := RVal (VSpan (at_cell 1) 0 1) in
  reads_range (State M 2) r [VUnit] /\
  ends (subscript r (VSize 1)) (State M 2) Undefined.
Proof.
  intros t M r. split; [|apply past_span; lia].
  eapply (range_at M 2 1 None (Cell 0 (slots t [VUnit] 2)) [VUnit]); [reflexivity|reflexivity|].
  intros [|[|i]] x N; try discriminate. injection N as <-. now split.
Qed.

(* No implicit cell zero, including on an entirely empty heap. A
   dangling array at address zero must still fail, even at length zero. *)
Example empty_without_root :
  reads_range (State [] 7) (RVal null_span) [] /\
  ends (NativeCxxMachine.elements (RVal (VSpan (at_cell 0) 0 0))) (State [] 7) Undefined.
Proof. split; [apply null_range|apply retired_array; reflexivity]. Qed.

Example empty_in_parameter :
  let M := [(8, Cell 0 null_span)] in
  wp (NativeCxxMachine.elements (RLoc (at_cell 8)))
    (fun t ps => t = State M 9 /\ ps = []) (fun _ _ => False) (State M 9).
Proof. eapply wp_now; [intros; reflexivity|now split]. Qed.

Lemma null_has_no_object : forall M v,
  fetch M null_origin = None /\ assign false M null_origin v = None /\
  assign true M null_origin v = None.
Proof.
  intros M v. unfold fetch, assign, null_origin. cbn [root].
  destruct (lookup 0 M) as [[g w]|]; [destruct w|]; repeat split.
Qed.

Lemma null_indices : forall s i,
  ends (subscript (RVal null_span) (VSize i)) s Undefined.
Proof. intros. apply past_span, Nat.le_0_l. Qed.

Example malformed_null_range : forall s n,
  ends (NativeCxxMachine.elements (RVal (VSpan null_origin 0 (S n)))) s Undefined /\
  ends (NativeCxxMachine.elements (RVal (VSpan null_origin (S n) 0))) s Undefined.
Proof. intros. split; exists 0; reflexivity. Qed.

Lemma null_constructor : forall s n,
  ends (span_of (VPtr None) (VSize 0)) s (Returned s null_span) /\
  ends (span_of (VPtr None) (VSize (S n))) s Undefined.
Proof. intros. split; exists 0; reflexivity. Qed.
