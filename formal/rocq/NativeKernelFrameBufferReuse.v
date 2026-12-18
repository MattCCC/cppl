(* A second sequence of pushes into the retained array. Every array
   request has spare room, even in a prefix that ends in a throwing
   element copy. The element's own requests still use the allocator. *)
From Stdlib Require Import String List ZArith Lia.
From CppL Require Import Syntax Semantics Typing Certificate Checker Linear KernelFuel NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxFrames NativeCxxHeapLogic
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelTrees NativeKernelInterface NativeKernelChecker
  NativeKernelFrameBuffer NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory
  NativeKernelFrameBufferIsolation NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence
  NativeKernelFrameBufferShared NativeKernelFrameBufferCopy NativeKernelFrameBufferContext
  NativeKernelFrameBufferExternal NativeKernelFrameBufferBinder NativeKernelFrameBufferLayers NativeKernelFrameBufferDescent
  NativeKernelFrameBufferReturn NativeKernelFrameBufferCheck NativeKernelEvidence
  NativeKernelPropositions NativeKernelCheckRefinement NativeKernelFrameBufferNested NativeKernelFrameBufferStart
  NativeKernelFrameBufferValidation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition extend_schedule (past : schedule) m es : schedule :=
  fun i => if Nat.ltb i m then past i else prefix_schedule m es i.

Lemma covers_agree : forall es f g k,
  covers f k es -> (forall i, k <= i < k + length es -> g i = f i) ->
  covers g k es.
Proof.
  induction es as [|e es IH]; intros f g k H Agree; [exact I|].
  destruct H as [Head Tail]. cbn [length] in Agree.
  split; [rewrite Agree by lia; exact Head|]. eapply IH; [exact Tail|].
  intros i L. apply Agree. lia.
Qed.

Lemma extend_before : forall past m es i, i < m -> extend_schedule past m es i = past i.
Proof. intros. unfold extend_schedule. now rewrite (proj2 (Nat.ltb_lt _ _) H). Qed.

Lemma extend_covers : forall f m es, covers (extend_schedule f m es) m es.
Proof.
  intros f m es. eapply covers_agree; [apply prefix_covers|].
  intros i [L _]. unfold extend_schedule. now rewrite (proj2 (Nat.ltb_ge _ _) L).
Qed.

Lemma extend_later : forall E f m es i part ds, m + length es <= i ->
  serve (scheduled E (extend_schedule f m es)) i part ds = serve E i part ds.
Proof.
  intros E f m es i part ds Le. apply scheduled_copy.
  unfold extend_schedule, prefix_schedule. rewrite (proj2 (Nat.ltb_ge i m) ltac:(lia)),
    (proj2 (Nat.ltb_ge _ _) Le). destruct (Nat.leb m i); reflexivity.
Qed.

Lemma free_append : forall E f m i n cap,
  fits_storage E binders cap -> S n <= cap -> f m = (i, Some (cap - n)) ->
  serve (scheduled E f) m 0 [Append binders (S n)] = None.
Proof.
  intros E f m i n cap Fit Room Entry. unfold fits_storage in Fit.
  rewrite <- reserve_append, (scheduled_request _ _ _ _ _ _ _ _ Entry).
  cbn [serve demand_of max_size frame_view]. rewrite frame_room by (auto; lia).
  pose proof (existing_length E binders _ Fit).
  rewrite (proj2 (Z.ltb_ge _ _)) by lia. rewrite (proj2 (Z.leb_le _ _)) by lia. reflexivity.
Qed.

(* Each group starts with the vector's capacity check. The remaining
   entries, if any, are for the copied binder. *)
Inductive reused E f : nat -> nat -> nat -> nat -> list event -> Prop :=
| no_push m n cap : reused E f m n cap 0 []
| reuse_slot m n cap k i tail rest :
    S n <= cap ->
    f m = (i, Some (cap - n)) ->
    serve (scheduled E f) m 0 [Append binders (S n)] = None ->
    reused E f (m + S (length tail)) (S n) cap k rest ->
    reused E f m n cap (S k) ((i, Some (cap - n)) :: tail ++ rest).

Lemma retained_slots : forall E n cap k start stop es,
  layer_events E n cap k start stop es ->
  fits_storage E binders cap -> n + k <= cap ->
  forall f m, covers f m es -> reused E f m n cap k es.
Proof.
  intros E n cap k start stop es Trace. induction Trace as [|n cap k start mid stop es fs Copy Rest IH];
    intros Fit Room f m Plan; [constructor|].
  destruct (covers_app _ _ _ _ Plan) as [First Next].
  destruct Copy as [i [j [tail [Eq _]]]]. subst es.
  destruct First as [Entry _]. cbn [length] in Next.
  rewrite Nat.max_l in IH by lia. cbn [app].
  eapply reuse_slot; [lia|exact Entry|apply (free_append E f m i n cap); auto; lia|].
  apply IH; [exact Fit|lia|exact Next].
Qed.

Definition two_windows E past start old m fresh :=
  let f := extend_schedule past m fresh in
  start + length old <= m /\ covers f start old /\ covers f m fresh /\
  (forall i, i < m -> f i = past i) /\
  forall i part ds, m + length fresh <= i -> serve (scheduled E f) i part ds = serve E i part ds.

Theorem preserve_window : forall E past start old m fresh,
  covers past start old -> start + length old <= m ->
  two_windows E past start old m fresh.
Proof.
  intros E past start old m fresh First Bound. split; [exact Bound|].
  split.
  - eapply covers_agree; [exact First|]. intros i L. apply extend_before. lia.
  - split; [apply extend_covers|]. split; [apply extend_before|apply extend_later].
Qed.

Example retain_prior_entry :
  let a := [(5, Some 0)] in let b := [(7, Some 1); (7, None)] in
  let f := extend_schedule (prefix_schedule 6 a) 9 b in
  f 6 = (5, Some 0) /\ f 8 = (8, None) /\ f 9 = (7, Some 1) /\
  f 10 = (7, None) /\ f 11 = (11, None).
Proof. repeat split. Qed.
