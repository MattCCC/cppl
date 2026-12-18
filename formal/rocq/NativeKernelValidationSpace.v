From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions NativeKernelEvidence NativeTypeAdmission
  NativeKernelChecker NativeKernelSizes NativeKernelValidation NativeCxxPlatform NativeKernelFrameBufferContext.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

(* Maximum number of simultaneously live binders in the validator,
   measured over both branches rather than just an introduction prefix. *)
Fixpoint binder_peak (P : native_prop) : nat :=
  match P with
  | NAll _ Q | NEx _ Q => S (binder_peak Q)
  | NImp A B | NAnd A B | NOr A B => Nat.max (binder_peak A) (binder_peak B)
  | NFalse | NEq _ _ _ => 0
  end.

Definition room_for E (G : list ty) k :=
  fits_storage E binders (length G + k).

Lemma room_here : forall E G,
  fits_storage E binders (length G) -> room_for E G 0.
Proof. unfold room_for. intros. now rewrite Nat.add_0_r. Qed.

Lemma room_inside : forall E G T k, room_for E (T :: G) k -> room_for E G (S k).
Proof. unfold room_for. cbn. intros. now rewrite Nat.add_succ_r. Qed.

Lemma room_both : forall E G k j, room_for E G k -> room_for E G j -> room_for E G (Nat.max k j).
Proof. intros. destruct (Nat.max_dec k j) as [->| ->]; assumption. Qed.

Definition measured E G P r :=
  (passed r /\ room_for E G (binder_peak P)) \/ refused r.

Definition measured_case (E : platform) (P : native_prop) : Prop :=
  forall ds L G pc pl b pd depth N n,
  alone_state ds L G pc pd pl N n -> fits_storage E binders (length G) ->
  gives N b (enc_prop P) -> fits_prop P -> away b pl pl -> (Z.of_nat depth < 4294967296)%Z ->
  wp (kernel E (check_function "validate_proposition" 0)
        [pc; RLoc (at_cell pl); b; pd; RVal (VInt (KU 32) (Z.of_nat depth))])
    (framed_post N n pl pl (locals_value G) (locals_value G) (measured E G P))
    (disturbed_post N n pl pl only_allocation) (State N n).

Definition measured_below E j := forall P, native_prop_size P < j -> measured_case E P.

Lemma leaf_space : forall E P, binder_peak P = 0 ->
  alone_case E P -> measured_case E P.
Proof.
  intros E P Leaf Alone ds L G pc pl b pd depth N n St Fit Gb FP Ab Dp.
  eapply wp_mono; [exact (Alone ds L G pc pl b pd depth N n St Gb FP Ab Dp)| |auto].
  intros t r [Time [Frame [[Pass _]|Reject]]]; split; [exact Time| |exact Time|]; split; try exact Frame.
  - left. split; [exact Pass|]. rewrite Leaf. now apply room_here.
  - now right.
Qed.

Lemma call_measured : forall E j, measured_below E j ->
  forall ds L G pc pl b pd depth P N n (Q : state -> rv -> Prop) (X : state -> exception_kind -> Prop),
  native_prop_size P < j ->
  alone_state ds L G pc pd pl N n -> fits_storage E binders (length G) ->
  gives N b (enc_prop P) -> fits_prop P -> away b pl pl -> (Z.of_nat depth < 4294967296)%Z ->
  (forall gl m r, n <= m -> measured E G P r -> Q (State (update pl (Cell gl (locals_value G)) N) m) r) ->
  (forall gl vl m x, n <= m -> only_allocation x -> X (State (update pl (Cell gl vl) N) m) x) ->
  wp (kernel E (check_function "validate_proposition" 0)
        [pc; RLoc (at_cell pl); b; pd; RVal (VInt (KU 32) (Z.of_nat depth))]) Q X (State N n).
Proof.
  intros E j V ds L G pc pl b pd depth P N n Q X Z St Fit Gb Fb Ab D KQ KE.
  eapply wp_mono; [exact (V P Z ds L G pc pl b pd depth N n St Fit Gb Fb Ab D) | |].
  - intros [M m] r [Hm [(gl & ga & EM) R]]. cbn [memory next] in *. subst M. rewrite update_update. auto.
  - intros [M m] x [Hm [(gl & vl & ga & va & EM) R]]. cbn [memory next] in *. subst M. rewrite update_update. auto.
Qed.

Lemma wp_append_space : forall E t m (Q : state -> unit -> Prop) (X : state -> exception_kind -> Prop) M n,
  (fits_size m -> fits_storage E t m -> Q (State M (S n)) tt) ->
  (forall x, only_allocation x -> X (State M (S n)) x) ->
  wp (acquire E [Append t m]) Q X (State M n).
Proof.
  intros E t m Q X M n K. apply wp_acquire_held. intros H. apply Forall_inv in H.
  apply K; [|exact H]. cbn [held] in H. apply existing_distance in H.
  unfold fits_size, difference_max, size_bits in *. change (2 ^ 63)%Z with (2 ^ (64 - 1))%Z. lia.
Qed.
