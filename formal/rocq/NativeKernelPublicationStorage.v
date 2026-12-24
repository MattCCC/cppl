(* The locations below are the ones bound by the returning check. All
   projections use its capacity and evidence frame. A retained address
   across push/pop concerns one fixed reservation list and word bank. *)
From Stdlib Require Import String List Bool Arith.
From CppL Require Import Syntax NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelObjects NativeKernelTrees NativeKernelProgram
  NativeKernelEncoding NativeKernelRepresentation NativeKernelChecker NativeKernelInterface
  NativeKernelFrameBufferLayers NativeKernelFrameBufferNested NativeKernelFrameBufferPrefix
  NativeKernelGuardEntry NativeKernelPublicTrace NativeKernelPublicTicks NativeKernelPublicReuse NativeKernelPublicFrames NativeKernelBinderTraversal
  NativeKernelStackReused NativeKernelPublicationBuffers NativeKernelPublicationStages
  NativeKernelPublicationEntry NativeKernelPublicStack NativeKernelArgumentOwners
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelMemoryEntry
  NativeKernelUniversalPublication NativeKernelStackExecution NativeKernelInputPublication
  KernelEntry NativeObligations NativeKernelSoundness.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque kernel enc_of_prop enc_evid.

Definition stored_publication c :=
  exists ts Q e N l w ctx q k lim g m result gl ga last a,
    let E := machine c in let h := S m in
    let V := evidence_frame N w (S g) h 0 in let W := evidence_frame N w gl h ga in
    goal c = native_of_prop (quantified ts Q) /\
    evidence c = introductions ts e /\
    peel (quantified ts Q) (evidence c) (S (max_term_depth (limits c))) = (ts,Q,e) /\
    parameters (memory (before c)) (next (before c))
      (context_argument c) (goal_argument c) (evidence_argument c) (limits_argument c)
      (definitions c) (revision c) (goal c) (evidence c) (limits c) N l ctx q k lim /\
    inspected E N (S l) w ctx q k lim /\
    validation_call E N w ctx q lim g m result /\ passed result /\
    validation_projection E (quantified ts Q) N w q g m /\
    physical_reuse E (definitions c) (limits c) ctx w h q k lim V ts Q e /\
    ends (kernel E (check_function "check_under" 0) (under_args ctx w h q k lim))
      (State V (S h)) (Returned (State W last) a) /\ passed a /\
    construction c ctx q W last /\
    forall bs, disjoint bs -> buffered E w h q V ts Q bs.

Theorem stage_storage : forall c t r v,
  supplied c -> staged_publication c t r v -> stored_publication c.
Proof.
  intros c t r v (_ & _ & _ & _ & _ & _ & R & K & _)
    (_ & _ & _ & P & proof & ts & Q & e & _ & Goal & _ & _ & Peel & Eq & Ev & _ & Size & Steps).
  apply lies_representable, prop_fits' in R. apply lies_representable, evidence_fits in K.
  rewrite Eq in Goal,Peel. rewrite Goal in R,Size. rewrite Ev in K.
  apply prop_fits_iff in R.
  destruct (inner_fits _ _ _ R K) as [Types _].
  destruct Steps as (N & l & w & ctx & q & k & lim & m & result & gl & ga & last & a &
    Params & Inspected & _ & _ & Valid & Yes & Time & _ & Live & _ & Reuse & Check & Pass & _ & _ & Build & _).
  exists ts,Q,e,N,l,w,ctx,q,k,lim,(length (traversal (quantified ts Q) [])),m,result,gl,ga,last,a.
  split;[exact Goal|]. split;[exact Ev|]. split;[exact Peel|]. split;[exact Params|]. split;[exact Inspected|].
  split;[exact Valid|]. split;[exact Yes|]. split;[exact Time|].
  split;[exact Reuse|]. split;[exact Check|]. split;[exact Pass|]. split;[exact Build|].
  intros bs Good. exact (buffer_execution _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live Types Size Reuse Good).
Qed.

Definition backed_publication c bs :=
  exists l h q V ts Q, goal c = native_of_prop (quantified ts Q) /\
    buffered (machine c) l h q V ts Q bs.

Lemma reserve_call : forall c, stored_publication c ->
  forall bs, disjoint bs -> backed_publication c bs.
Proof.
  intros c (ts & Q & e & N & l & w & ctx & q & k & lim & g & m & result & gl & ga & last & a &
    Goal & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Reserve) bs Good.
  exists w,(S m),q,(evidence_frame N w (S g) (S m) 0),ts,Q. exact (conj Goal (Reserve bs Good)).
Qed.

Theorem image_storage_execution : forall c im t r v,
  entry_check c im = true ->
  ends (execute_from_bytes Captured c) (before c) (Returned t r) ->
  verdict_of r = Publishes v ->
  observed_publication c t r v true /\ stored_publication c /\
  backed_publication c (allocations im).
Proof.
  intros * Hit End Pub.
  pose proof (proj1 (proj1 (andb_true_iff _ _) Hit)) as Check.
  destruct (proj1 (caller_exact _ _) Check) as [_ [Read _]].
  destruct (image_storage _ _ _ _ _ Read) as [_ [Good _]].
  destruct (proj1 (proj2 (image_execution c im Hit Captured) _ End))
    as (_ & _ & _ & _ & _ & Publish).
  destruct (Publish t r v eq_refl Pub) as [Truth [_ Staged]].
  pose proof (stage_storage _ _ _ _ (caller_supplied _ _ Check) (Staged eq_refl)) as Storage.
  exact (conj Truth (conj Storage (reserve_call c Storage _ Good))).
Qed.
