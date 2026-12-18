(* Time intervals are in the checker's original allocator clock. A
   completed scope advances the generation twice, even if it reuses
   its sibling's capacity. The copy may consume an additional tick. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions NativeKernelEvidence NativeTypeAdmission
  NativeKernelChecker NativeKernelSizes NativeKernelValidation NativeCxxPlatform NativeKernelFrameBufferContext NativeKernelValidationSpace
  NativeCxxHeap NativeCxxHeapLogic NativeKernelFrameBuffer NativeKernelFrameBufferAppend.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Fixpoint binder_changes (P : native_prop) : nat :=
  match P with
  | NAll _ Q | NEx _ Q => S (S (binder_changes Q))
  | NAnd A B | NOr A B | NImp A B => binder_changes A + binder_changes B
  | NFalse | NEq _ _ _ => 0
  end.

Definition copied_at E n x m :=
  copying x = CopyOk /\
  if owns_storage x then m = S n /\ serve E n 0 (copy_needs x) = None else m = n.

Definition paid_push E h x i j :=
  serve E i 0 [Append binders (S h)] = None /\ copied_at E (S i) x j.

Fixpoint issued (E : platform) (P : native_prop) (h n m : nat) : Prop :=
  match P with
  | NAll T Q | NEx T Q =>
      exists i j, n <= i /\ paid_push E h (enc_type T) i j /\ issued E Q (S h) j m
  | NAnd A B | NOr A B | NImp A B =>
      exists i, issued E A h n i /\ issued E B h i m
  | NFalse | NEq _ _ _ => n <= m
  end.

Lemma issued_wider : forall E P h n m, issued E P h n m ->
  forall l r, l <= n -> m <= r -> issued E P h l r.
Proof.
  intros E P. induction P; cbn [issued]; intros h n m Run l r L R;
    try solve [lia].
  1,5: destruct Run as [i [j [Lo [Paid Body]]]]; exists i, j;
       split; [lia|]; split; [exact Paid|]; eapply IHP; [exact Body|lia|lia].
  all: destruct Run as [i [Left Right]]; exists i; split;
       [eapply IHP1; [exact Left|lia|lia]|eapply IHP2; [exact Right|lia|lia]].
Qed.

Lemma paid_later : forall E h x i j, paid_push E h x i j -> i < j.
Proof.
  intros E h x i j [_ [_ Copy]]. destruct (owns_storage x); intuition lia.
Qed.

Lemma wp_paid_append : forall E t m (Q : state -> unit -> Prop) (X : state -> exception_kind -> Prop) M n,
  (fits_size m -> serve E n 0 [Append t m] = None -> Q (State M (S n)) tt) ->
  (forall x, only_allocation x -> X (State M (S n)) x) ->
  wp (acquire E [Append t m]) Q X (State M n).
Proof.
  intros E t m Q X M n K Fail. apply wp_acquire_exact.
  - intros Pay. apply K; [|exact Pay]. pose proof (Forall_inv (serve_held _ _ _ _ Pay)) as H.
    cbn [held] in H. apply existing_distance in H.
    unfold fits_size, difference_max, size_bits in *. change (2 ^ 63)%Z with (2 ^ (64 - 1))%Z. lia.
  - intros e Pay. exact (Fail _ (serve_kind _ _ _ _ _ Pay)).
Qed.

Lemma wp_paid_copy : forall E v (Q : state -> value -> Prop) (X : state -> exception_kind -> Prop) M n,
  copying v = CopyOk ->
  (forall m, n <= m -> copied_at E n v m -> Q (State M m) v) ->
  (forall x, only_allocation x -> X (State M (S n)) x) ->
  wp (copy E v) Q X (State M n).
Proof.
  intros E v Q X M n Ready K Fail. unfold copy, copied_at in *. rewrite Ready.
  destruct (owns_storage v).
  - apply wp_chain. apply wp_acquire_exact.
    + intros Pay. apply wp_ret, K; [lia|auto].
    + intros e Pay. exact (Fail _ (serve_kind _ _ _ _ _ Pay)).
  - apply wp_ret, K; [lia|auto].
Qed.

Definition stamped E G P g n m gl r :=
  (passed r /\ gl = g + binder_changes P /\ issued E P (length (G : list ty)) n m) \/ refused r.

Definition stamped_case (E : platform) (P : native_prop) : Prop :=
  forall ds L G c pl b d depth N n g,
  alone_state ds L G (RLoc c) (RLoc d) pl N n ->
  lookup pl N = Some (Cell g (locals_value G)) ->
  fetch N b = Some (enc_prop P) -> fits_prop P -> away (RLoc b) pl pl ->
  (Z.of_nat depth < 4294967296)%Z ->
  wp (kernel E (check_function "validate_proposition" 0)
        [RLoc c; RLoc (at_cell pl); RLoc b; RLoc d; RVal (VInt (KU 32) (Z.of_nat depth))])
    (fun s r => n <= next s /\ exists gl, memory s = update pl (Cell gl (locals_value G)) N /\
      stamped E G P g n (next s) gl r)
    (disturbed_post N n pl pl only_allocation) (State N n).

Definition stamped_below E j := forall P, native_prop_size P < j -> stamped_case E P.

Lemma call_stamped : forall E j, stamped_below E j ->
  forall ds L G c pl b d depth P N n g (Q : state -> rv -> Prop) (X : state -> exception_kind -> Prop),
  native_prop_size P < j ->
  alone_state ds L G (RLoc c) (RLoc d) pl N n ->
  lookup pl N = Some (Cell g (locals_value G)) ->
  fetch N b = Some (enc_prop P) -> fits_prop P -> away (RLoc b) pl pl ->
  (Z.of_nat depth < 4294967296)%Z ->
  (forall gl m r, n <= m -> stamped E G P g n m gl r -> Q (State (update pl (Cell gl (locals_value G)) N) m) r) ->
  (forall gl vl m x, n <= m -> only_allocation x -> X (State (update pl (Cell gl vl) N) m) x) ->
  wp (kernel E (check_function "validate_proposition" 0)
        [RLoc c; RLoc (at_cell pl); RLoc b; RLoc d; RVal (VInt (KU 32) (Z.of_nat depth))]) Q X (State N n).
Proof.
  intros E j V ds L G c pl b d depth P N n g Q X Z St Cell Gb Fb Ab D KQ KE.
  eapply wp_mono; [exact (V P Z ds L G c pl b d depth N n g St Cell Gb Fb Ab D) | |].
  - intros [M m] r [Hm [gl [EM R]]]. cbn [memory next] in *. subst M. auto.
  - intros [M m] x [Hm [(gl & vl & ga & va & EM) R]]. cbn [memory next] in *. subst M. rewrite update_update. auto.
Qed.
