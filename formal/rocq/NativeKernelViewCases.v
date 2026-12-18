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
  unfold NativeCxxMachine.elements, chain, part, current.
  cbn [memory root version]. rewrite L. cbn [generation].
  now rewrite (proj2 (Nat.eqb_neq _ _) Ne).
Qed.

Lemma retired_array : forall M n b k,
  lookup b M = None ->
  ends (NativeCxxMachine.elements (RVal (VSpan (at_cell b) 0 k))) (State M n) Undefined.
Proof.
  intros M n b k Gone. exists 0. intros d _.
  unfold NativeCxxMachine.elements, chain, part. cbn [memory root at_cell]. now rewrite Gone.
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
