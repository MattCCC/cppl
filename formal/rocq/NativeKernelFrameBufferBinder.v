(* Entering the body of a universal quantifier in check.cpp. The
   binder and the body are subobjects of the caller's proposition.
   A push reads the binder by reference and must leave the body live. *)
From Stdlib Require Import String List ZArith Lia.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelTrees NativeKernelInterface NativeKernelChecker
  NativeKernelFrameBuffer NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory
  NativeKernelFrameBufferIsolation NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence
  NativeKernelFrameBufferShared NativeKernelFrameBufferCopy NativeKernelFrameBufferContext
  NativeKernelFrameBufferExternal.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition binder_at z g := Place z (Some g) [PField F_node; PAlt 1; PField F_binder].
Definition body_at z g := Place z (Some g) [PField F_node; PAlt 1; PField F_body; PField F_own; POwn].

Lemma universal_fields : forall M z g T Q,
  lookup z M = Some (Cell g (enc_of_prop (PAll T Q))) ->
  fetch M (binder_at z g) = Some (enc_ty T) /\ fetch M (body_at z g) = Some (enc_of_prop Q).
Proof.
  intros M z g T Q L. unfold fetch, binder_at, body_at, current.
  cbn [root version]. rewrite L. cbn [generation]. rewrite Nat.eqb_refl. split; reflexivity.
Qed.

Lemma extend_stacks : forall E M n V m bs v,
  below n M -> together E (State M n) (State V m) bs ->
  together E (State ((n, Cell 0 v) :: M) (S n)) (State V m) bs.
Proof.
  intros E M n V m bs v B [Rep Apart].
  assert (Old : forall a b, bs a = Some b -> a < n).
  { intros a b A. destruct (Rep _ _ A) as [_ [[d H] _]].
    destruct (holds_object _ _ _ _ _ _ _ H) as [g L]. exact (B _ _ L). }
  split.
  - intros a b A. destruct (Rep _ _ A) as [Fit [[d H] L]].
    split; [exact Fit|]. split; [|exact L]. exists d. cbn [memory] in H |- *.
    eapply holds_moved; [exact H|apply lookup_cons_ne; specialize (Old _ _ A); lia|].
    intros z Eq. subst d. destruct (holds_storage _ _ _ _ _ _ _ H) as [_ [g F]].
    apply lookup_cons_ne. specialize (B _ _ F). lia.
  - intros a b i j A I Ne. destruct (Apart _ _ _ _ A I Ne) as [D S]. split; [exact D|].
    pose proof (Old _ _ A). pose proof (Old _ _ I).
    intros z P Q. unfold points in P, Q. cbn [memory] in P, Q.
    rewrite lookup_cons_ne in P, Q by lia. exact (S z P Q).
Qed.

Definition binder_heap T Q G H := (4, Cell 0 (enc_of_prop (PAll T Q))) :: stack_heap G H.
Definition pushed_stacks pl pa T G H := stacks pl pa (T :: G) H (S (length G)) (length H).

Lemma binder_context : forall E pl pa T G H s u,
  together E s u
    (extended (initial_stacks pl pa G H) 0 pl binders (types_of G) (length G) (enc_ty T)) ->
  together E s u (pushed_stacks pl pa T G H).
Proof.
  intros E pl pa T G H s u [Rep Sep].
  assert (Eq : forall i,
    extended (initial_stacks pl pa G H) 0 pl binders (types_of G) (length G) (enc_ty T) i =
    pushed_stacks pl pa T G H i).
  { intros [|i]; [|reflexivity].
    unfold extended, replace_buffer, pushed_stacks, stacks, types_of.
    rewrite locals_push, length_map, length_rev, Nat.max_r by lia. reflexivity. }
  split.
  - intros i v A. apply Rep. now rewrite Eq.
  - intros i v j w A B Ne. apply (Sep i v j w); [now rewrite Eq|now rewrite Eq|exact Ne].
Qed.

(* The call changes the binder stack. The implication stack, the parent
   proposition and its two projections survive, even when the new binder
   required relocation. The returned state meets the recursive call's
   stack, context, depth-limit and argument-lifetime conditions. *)
Theorem push_binder : forall E ds L G H pc pd pl pa V m z g T Q,
  proof_state ds L G H pc pd pl pa V m ->
  fits_storage E binders (length G) -> fits_storage E hypotheses (length H) ->
  lookup z V = Some (Cell g (enc_of_prop (PAll T Q))) -> z <> pl -> z <> pa ->
  ty_fits T ->
  wp (external_source E binders 0 (binder_at 4 0))
    (fun s r => below (next s) (memory s) /\
      fetch (memory s) (body_at 4 0) = Some (enc_of_prop Q) /\
      exists es, copy_schedule E binders (length G) (length G) 5 (next s) es /\
      forall f, covers f m es ->
        wp (external_checker (scheduled E f) pl (binder_at z g))
          (fun u w => w = r /\ next u = m + length es /\
            together E s u (pushed_stacks pl pa T G H) /\
            proof_state ds L (T :: G) H pc pd pl pa (memory u) (next u) /\
            preserved (initial_stacks pl pa G H) V (memory u) /\
            gives (memory u) (RLoc (body_at z g)) (enc_of_prop Q) /\
            away (RLoc (body_at z g)) pl pa)
          (fun _ _ => False) (State V m))
    (fun s d => memory s = binder_heap T Q G H /\
      exists es, copy_schedule E binders (length G) (length G) 5 (next s) es /\
      forall f, covers f m es ->
        wp (external_checker (scheduled E f) pl (binder_at z g)) (fun _ _ => False)
          (fun u e => u = State V (m + length es) /\ same_allocation (Some d) (Some e)) (State V m))
    (State (binder_heap T Q G H) 5).
Proof.
  intros E ds L G H pc pd pl pa V m z g T Q Start BL BA Input ZL ZA Fit.
  pose proof (stack_representation E _ _ _ _ _ _ _ _ _ _ Start BL BA) as Rep.
  pose proof (extend_stacks E _ _ _ _ _ (enc_of_prop (PAll T Q)) (stacks_below G H) Rep) as Live.
  assert (B : below 5 (binder_heap T Q G H)).
  { apply below_cons; [eapply below_later; [apply stacks_below|lia]|lia]. }
  assert (Parent : lookup 4 (binder_heap T Q G H) = Some (Cell 0 (enc_of_prop (PAll T Q)))) by reflexivity.
  destruct (universal_fields _ _ _ _ _ Parent) as [P _].
  destruct (universal_fields _ _ _ _ _ Input) as [R Body].
  pose proof (ty_copies T Fit) as Ok.
  assert (Sx : settled kernel_layout binders (enc_ty T)) by (repeat split; try discriminate; reflexivity).
  assert (Len : length (types_of G) = length G) by (unfold types_of; now rewrite length_map, length_rev).
  eapply wp_mono; [exact (push_lvalue E _ _ _ _ _ 0 pl binders (types_of G) (length G)
    _ _ _ B Live eq_refl P R ltac:(congruence) Sx)| |].
  - intros s r [_ [Bound [Cells [es [Order Run]]]]].
    destruct Cells as [old [current [Owner [_ [_ Keep]]]]].
    split; [exact Bound|]. split.
    + assert (O : points (binder_heap T Q G H) 0 (backing (types_of G) 1)).
      { exists 0, (length (types_of G)), (length (types_of G)). reflexivity. }
      assert (D : old <> Some 4).
      { rewrite (points_unique _ _ _ _ Owner O). unfold backing. destruct (types_of G); discriminate. }
      exact (proj2 (universal_fields _ _ _ _ _ (Keep _ _ Parent ltac:(discriminate) D))).
    + exists es. rewrite Len in Order. split; [exact Order|].
      intros f Cover. eapply wp_mono; [exact (Run f Cover)| |intros ? ? []].
      intros [W l] w [Eq [Time [Outside Both]]]. cbn [memory next] in Time, Outside.
      pose proof (binder_context E pl pa T G H _ _ Both) as New.
      split; [exact Eq|]. split; [exact Time|]. split; [exact New|].
      pose proof Start as [_ [_ [_ [_ [_ [_ [_ [TG [_ [TH _]]]]]]]]]].
      split.
      * eapply (resume_state E ds L G H pc pd pl pa V m s W l _ _ _ _); [exact Start|lia|exact Outside|exact New|exact (conj Fit TG)|exact TH].
      * split; [exact Outside|]. split; [|exact (conj ZL ZA)].
        exact (still_given _ _ _ _ _ _ Outside (RLoc (body_at z g)) _ (conj ZL ZA) Body).
  - intros s d [Keep [es [Order Run]]]. split; [exact Keep|].
    exists es. rewrite Len in Order. exact (conj Order Run).
Qed.
