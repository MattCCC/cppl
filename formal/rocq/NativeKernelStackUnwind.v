From Stdlib Require Import Permutation List ZArith Bool Lia.
From CppL Require Import Syntax NativeExecution NativeCxxPlatform NativeCxxSyntax NativeCxxSemantics NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeCxxRepresentation
  NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideFrame.
From CppL Require Import NativeKernelBufferPointers.
From CppL Require Import NativeKernelImageStorage NativeKernelSubscriptAllocation NativeKernelBufferIndex.
From CppL Require Import NativeKernelBufferSearch NativeKernelBufferSource NativeKernelProgram.
From CppL Require Import NativeKernelBufferRange NativeKernelBufferHeader.
From CppL Require Import NativeKernelBufferResident.
From CppL Require Import NativeKernelBufferAccess NativeKernelFrameBufferShared.
From CppL Require Import NativeKernelBufferMapped.
From CppL Require Import NativeKernelBufferLedger NativeKernelFrameBufferContext NativeKernelObjects NativeKernelEncoding NativeKernelChecker.
From CppL Require Import NativeKernelTrees NativeKernelInterface NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend.
From CppL Require Import NativeKernelFrameBufferHistory NativeKernelFrameBufferIsolation NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence.
From CppL Require Import NativeKernelFrameBufferCopy NativeKernelFrameBufferExternal NativeKernelFrameBufferBinder NativeKernelFrameBufferLayers.
From CppL Require Import NativeKernelFrameBufferDescent.
From CppL Require Import NativeKernelBufferStacks NativeKernelFrameBufferReturn NativeKernelBufferStackAccess NativeKernelBufferProjection.
From CppL Require Import NativeKernelStackBacking.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque frame_run.
Theorem pop_region : forall E G cl d inner M n,
  holds binders (object_size E binders) M 0 d (types_of (inner ++ G)) cl ->
  wp (pops (pop_source E) (length inner))
    (fun s _ =>
      next s = n /\
      holds binders (object_size E binders) (memory s) 0 d (types_of G) cl /\
      forall j, j <> 0 -> d <> Some j -> lookup j (memory s) = lookup j M)
    (fun _ _ => False) (State M n).
Proof.
  intros E G cl d inner. induction inner as [|T rest IH]; intros M n Live.
  - apply wp_ret. exact (conj eq_refl (conj Live (fun j _ _ => eq_refl))).
  - set (R := rest ++ G). change (holds binders (object_size E binders)
      M 0 d (types_of (T :: R)) cl) in Live.
    assert (Last : types_of (T :: R) = types_of R ++ [enc_ty T]) by (symmetry;apply locals_push).
    cbn [pops length]. apply wp_chain. eapply wp_mono;
      [exact (frame_pop_back_counted E _ _ M n _ _ _ _ (element_width E binders) Live)| |].
    + intros [N k] r [_ [_ [Time Update]]]. cbn [memory next] in Time, Update.
      rewrite Last, removelast_last in Update. subst k N.
      pose proof (holds_size _ _ _ _ _ _ _ Live) as Size.
      pose proof (holds_elements _ _ _ _ _ _ _ Live) as All.
      rewrite Last, length_app in Size. rewrite Last in All.
      apply Forall_app in All as [Prefix Tail].
      pose proof (stored_holds _ _ _ _ _ _ _ (types_of R) Live ltac:(lia) Prefix) as New.
      eapply wp_mono;[exact (IH _ n New)| |].
      * intros s v [Eq [H Frame]]. split;[exact Eq|]. split;[exact H|].
        intros j J Outside. rewrite (Frame _ J Outside). unfold stored.
        destruct d as [b|];[rewrite lookup_put_other by congruence|];apply lookup_put_other;assumption.
      * intros s e X. exact X.
    + intros s e (_ & _ & Empty). rewrite Last in Empty.
      apply app_eq_nil in Empty as [_ Bad]. discriminate Bad.
Qed.

Theorem popped_backing : forall E s u pl pa G H cl ca inner,
  stacks_at E s u pl pa (inner ++ G) H cl ca ->
  wp (pops (pop_source E) (length inner))
    (fun last _ => same_backing (memory s) (memory last))
    (fun _ _ => False) s.
Proof.
  intros E [M n] u pl pa G H cl ca inner Both.
  destruct (proj1 Both 0 (Buffer pl binders (types_of (inner ++ G)) cl) eq_refl) as [_ [[d Live] _]].
  destruct (proj1 Both 2 (Buffer pa hypotheses (assumptions_of H) ca) eq_refl) as [_ [[f Other] _]].
  change (holds binders (object_size E binders) M 0 d (types_of (inner ++ G)) cl) in Live.
  change (holds hypotheses (object_size E hypotheses) M 2 f (assumptions_of H) ca) in Other.
  assert (Away : d <> Some 2).
  { intros ->. destruct (holds_storage _ _ _ _ _ _ _ Live) as [_ [i Payload]].
    destruct (holds_object _ _ _ _ _ _ _ Other) as [g Head]. rewrite Head in Payload.
    discriminate Payload. }
  eapply wp_mono;[exact (pop_region E G cl d inner M n Live)| |].
  - intros last v [_ [Holds Frame]]. split.
    + exact (eq_trans (array_number_exact _ _ _ _ _ _ _ Holds)
        (eq_sym (array_number_exact _ _ _ _ _ _ _ Live))).
    + unfold array_number. rewrite (Frame 2 ltac:(discriminate) Away). reflexivity.
  - intros last ex X. exact X.
Qed.

(* Join two properties of the same execution at a common depth. *)
Theorem normal_postconditions : forall A (call : exec A) (s : state)
  (L R : state -> A -> Prop),
  wp call L (fun _ _ => False) s -> wp call R (fun _ _ => False) s ->
  wp call (fun t v => L t v /\ R t v) (fun _ _ => False) s.
Proof.
  intros * [a [[i First] Left]] [b [[j Second] Right]].
  assert (Eq : a = b).
  { pose proof (First (Nat.max i j) (Nat.le_max_l i j)) as X.
    rewrite (Second _ (Nat.le_max_r i j)) in X. now injection X. }
  subst b. exists a. split;[now exists i|]. destruct a;try exact Left. exact (conj Left Right).
Qed.
