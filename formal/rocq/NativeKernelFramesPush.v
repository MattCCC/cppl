(* A push of a value that is no element of the buffer, as a step of the
   invariant of NativeKernelFrames, and the push of a binder as a step of the
   proof state of NativeKernelFramesState.

   NativeKernelFrameBufferBinder.push_binder runs the push of a binder from
   one source store: the canonical one, whose buffers have no room, so that
   every push relocates. A run of `check` does not stay in such stores: after
   the first quantifier of a proposition has been left, the buffer keeps the
   room it grew to, and the next push is made in place. `proof_frames_push`
   is the same step from every source store that has frames for the checker's
   two sequences, with whatever room and wherever the arrays lie. It follows
   from NativeKernelFrameBufferExternal.push_recorded, which is general
   already, and from the reframe lemma of the proof state.

   The schedule is as in push_recorded: the source run fixes the requests,
   and for every schedule of the checker that covers them the checker's push
   ends in the store the frames speak of.

   `proof_frames_pop` is the step that leaves the quantifier: pop_back, which
   cannot fail and keeps the room.

   What is not here: the composition of the push, the validation of the body
   and the pop into the whole of a quantifier, for which the schedules of the
   three have to be joined, and so the run of frame_buffer.hpp for every
   proposition, are open. *)
From Stdlib Require Import String List ZArith Lia.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelTrees NativeKernelInterface
  NativeKernelChecker
  NativeKernelFrameBuffer NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory
  NativeKernelFrameBufferIsolation NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence
  NativeKernelFrameBufferShared NativeKernelFrameBufferCopy NativeKernelFrameBufferContext
  NativeKernelFrameBufferExternal NativeKernelFrames NativeKernelFramesState.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* ------------------------------------------------------------------------ *)
(* Any buffer, any value.                                                    *)

(* The push from any store with frames. The storage of the buffer is moved or
   written in place and nothing else of the source store changes; the frames
   stand again, for the table in which the buffer has one element more. *)
Theorem frames_push : forall E M n V m bs a c t xs cap p q x,
  frames E (State M n) (State V m) bs -> bs a = Some (Buffer c t xs cap) ->
  fetch M p = Some x -> fetch V q = Some x -> copying x <> CopyMoved -> settled kernel_layout t x ->
  wp (external_source E t a p)
    (fun s r => r = RVal VUnit /\ moved_storage n a M (memory s) /\
      exists es W, copy_schedule E t (length xs) cap n (next s) es /\
        preserved bs V W /\
        frames E s (State W (m + length es)) (extended bs a c t xs cap x) /\
        buffer_in (extended bs a c t xs cap x) a c t (xs ++ [x]) /\
        forall f, covers f m es -> wp (external_checker (scheduled E f) c q)
          (fun u w => u = State W (m + length es) /\ w = r)
          (fun _ _ => False) (State V m))
    (fun s d => memory s = M /\
      exists es, copy_schedule E t (length xs) cap n (next s) es /\
        forall f, covers f m es -> wp (external_checker (scheduled E f) c q)
          (fun _ _ => False)
          (fun u e => u = State V (m + length es) /\ same_allocation (Some d) (Some e)) (State V m))
    (State M n).
Proof.
  intros E M n V m bs a c t xs cap p q x [B All] A P Q Ok Sx. cbn [memory next] in B.
  eapply wp_mono;
    [exact (push_recorded E M n V m bs a c t xs cap p q x B All A P Q Ok Sx)| |intros s d X; exact X].
  intros s r [R [Bound [Cells [es [W [Order [Keep [Next Run]]]]]]]].
  split; [exact R|]. split; [exact Cells|]. exists es, W.
  split; [exact Order|]. split; [exact Keep|]. split; [exact (conj Bound Next)|]. split; [|exact Run].
  exact (reframe_called bs a (Buffer c t xs cap) (xs ++ [x]) (Nat.max cap (S (length xs)))).
Qed.

(* ------------------------------------------------------------------------ *)
(* The binders of the proof state.                                           *)

(* Two tables that are equal at every cell stand for the same. *)
Lemma together_table : forall E s u (bs ds : buffers), (forall i, bs i = ds i) ->
  together E s u bs -> together E s u ds.
Proof.
  intros E s u bs ds Eq [Rep Sep]. split.
  - intros a b A. apply Rep. rewrite Eq. exact A.
  - intros a b i j A B Ne. apply (Sep a b i j); [rewrite Eq; exact A | rewrite Eq; exact B | exact Ne].
Qed.

(* The table after a push of a binder, whatever room there was. *)
Lemma pushed_table : forall pl pa T G H cl ca i,
  extended (stacks pl pa G H cl ca) 0 pl binders (types_of G) cl (enc_ty T) i =
  stacks pl pa (T :: G) H (Nat.max cl (S (length (types_of G)))) ca i.
Proof.
  intros pl pa T G H cl ca [|i]; [|reflexivity].
  unfold extended, replace_buffer, stacks, types_of. rewrite locals_push. reflexivity.
Qed.

(* What a part left alone beside the two sequences does not depend on their
   room. *)
Lemma preserved_stacks : forall pl pa G H cl ca V W,
  preserved (stacks pl pa G H cl ca) V W -> preserved (initial_stacks pl pa G H) V W.
Proof.
  intros pl pa G H cl ca V W Keep z O. apply Keep.
  intros [|[|[|i]]] b Eq; try discriminate; injection Eq as <-.
  - exact (O 0 (Buffer pl binders (types_of G) (length G)) eq_refl).
  - exact (O 2 (Buffer pa hypotheses (assumptions_of H) (length H)) eq_refl).
Qed.

(* Entering a quantifier: the binder T, an object of the source store at p
   and of the checker's store at q, is pushed onto the binders. The proof
   state stands for T :: G in the stores the two pushes end in. *)
Theorem proof_frames_push : forall E ds L G H pc pd pl pa M n V m p q T,
  proof_frames E ds L G H pc pd pl pa (State M n) (State V m) ->
  fetch M p = Some (enc_ty T) -> fetch V q = Some (enc_ty T) -> ty_fits T ->
  wp (external_source E binders 0 p)
    (fun s r => r = RVal VUnit /\ moved_storage n 0 M (memory s) /\
      exists es W, preserved (initial_stacks pl pa G H) V W /\
        proof_frames E ds L (T :: G) H pc pd pl pa s (State W (m + length es)) /\
        forall f, covers f m es -> wp (external_checker (scheduled E f) pl q)
          (fun u w => u = State W (m + length es) /\ w = r)
          (fun _ _ => False) (State V m))
    (fun s d => memory s = M /\
      exists es, forall f, covers f m es -> wp (external_checker (scheduled E f) pl q)
        (fun _ _ => False)
        (fun u e => u = State V (m + length es) /\ same_allocation (Some d) (Some e)) (State V m))
    (State M n).
Proof.
  intros E ds L G H pc pd pl pa M n V m p q T [St [cl [ca Fr]]] P Q Fit. cbn [memory next] in St.
  pose proof (ty_copies T Fit) as Ok.
  assert (Copy : copying (enc_ty T) <> CopyMoved) by (rewrite Ok; discriminate).
  assert (Sx : settled kernel_layout binders (enc_ty T)) by (repeat split; try discriminate; reflexivity).
  pose proof St as (_ & _ & _ & _ & _ & _ & _ & TG & _ & TH & _).
  eapply wp_mono;
    [exact (frames_push E M n V m (stacks pl pa G H cl ca) 0 pl binders (types_of G) cl p q (enc_ty T)
              Fr eq_refl P Q Copy Sx)| |].
  - intros s r [R [Cells [es [W [_ [Keep [[Bound Next] [_ Run]]]]]]]].
    pose proof (preserved_stacks pl pa G H cl ca V W Keep) as Outside.
    pose proof (together_table E s (State W (m + length es))
                  (extended (stacks pl pa G H cl ca) 0 pl binders (types_of G) cl (enc_ty T))
                  (stacks pl pa (T :: G) H (Nat.max cl (S (length (types_of G)))) ca)
                  (pushed_table pl pa T G H cl ca) Next) as New.
    split; [exact R|]. split; [exact Cells|]. exists es, W.
    split; [exact Outside|]. split; [|exact Run]. split.
    + eapply (resume_state E ds L G H pc pd pl pa V m s W (m + length es) _ _ _ _);
        [exact St|lia|exact Outside|exact New|exact (conj Fit TG)|exact TH].
    + exists (Nat.max cl (S (length (types_of G)))), ca. exact (conj Bound New).
  - intros s d [Eq [es [_ Run]]]. split; [exact Eq|]. exists es. exact Run.
Qed.

(* The table after the pop of the last binder: the room stays. *)
Lemma popped_table : forall pl pa T G H cl ca i,
  replace_buffer (stacks pl pa (T :: G) H cl ca) 0 (Buffer pl binders (removelast (types_of (T :: G))) cl) i =
  stacks pl pa G H cl ca i.
Proof.
  intros pl pa T G H cl ca [|i]; [|reflexivity].
  unfold replace_buffer, stacks, types_of. rewrite <- (locals_push T G), removelast_last. reflexivity.
Qed.

(* Leaving a quantifier: pop_back on the binders, from any store with frames.
   It cannot fail, and the proof state stands for G again, with the room the
   buffer had. *)
Theorem proof_frames_pop : forall E ds L G H pc pd pl pa F V m T,
  proof_frames E ds L (T :: G) H pc pd pl pa F (State V m) ->
  wp (source_call E (CallBuffer 0 pl binders Pop))
    (fun s r => r = RVal VUnit /\
      exists es W, preserved (initial_stacks pl pa (T :: G) H) V W /\
        proof_frames E ds L G H pc pd pl pa s (State W (m + length es)) /\
        forall f, covers f m es -> wp (checker_call E f (CallBuffer 0 pl binders Pop))
          (fun u w => u = State W (m + length es) /\ w = r) (fun _ _ => False) (State V m))
    (fun _ _ => False) F.
Proof.
  intros E ds L G H pc pd pl pa F V m T [St [cl [ca Fr]]]. cbn [memory next] in St.
  pose proof St as (_ & _ & _ & _ & _ & _ & _ & [_ TG] & _ & TH & _).
  assert (D : dispatch (stacks pl pa (T :: G) H cl ca) (CallBuffer 0 pl binders Pop)
                (replace_buffer (stacks pl pa (T :: G) H cl ca) 0
                   (Buffer pl binders (removelast (types_of (T :: G))) cl))).
  { eapply issue with (b := Buffer pl binders (types_of (T :: G)) cl); [reflexivity|].
    apply pop. cbn [elements]. unfold types_of.
    rewrite <- locals_push. intros Eq. symmetry in Eq. now apply app_cons_not_nil in Eq. }
  eapply wp_mono;
    [exact (frames_step E F (State V m) (stacks pl pa (T :: G) H cl ca) (CallBuffer 0 pl binders Pop)
              (replace_buffer (stacks pl pa (T :: G) H cl ca) 0
                 (Buffer pl binders (removelast (types_of (T :: G))) cl)) Fr D)| |].
  - intros s r [R [es [W [_ [[Bound Next] [Keep Run]]]]]]. cbn [memory next] in Next, Keep, Run.
    pose proof (preserved_stacks pl pa (T :: G) H cl ca V W Keep) as Outside.
    pose proof (together_table E s (State W (m + length es))
                  (replace_buffer (stacks pl pa (T :: G) H cl ca) 0
                     (Buffer pl binders (removelast (types_of (T :: G))) cl))
                  (stacks pl pa G H cl ca) (popped_table pl pa T G H cl ca) Next) as New.
    split; [exact R|]. exists es, W. split; [exact Outside|]. split; [|exact Run]. split.
    + eapply (resume_state E ds L (T :: G) H pc pd pl pa V m s W (m + length es) _ _ _ _);
        [exact St|lia|exact Outside|exact New|exact TG|exact TH].
    + exists cl, ca. exact (conj Bound New).
  - intros s d [Bad _]. exact Bad.
Qed.
