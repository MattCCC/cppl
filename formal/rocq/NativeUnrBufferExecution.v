(* A source call on the concrete FrameBuffer machine has an answering
   label and a complete run. The same simulation applies to histories
   constructed on the concrete machine without labels. *)
From Stdlib Require Import List ZArith Bool Arith Lia Wellfounded.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelArgumentOwners NativeKernelPublicStack NativeKernelOpenCaller NativeKernelSourceDispatch
  NativeSourceOctets NativeUnrTarget
  NativeUnrMachine NativeUnrAdaptive NativeUnrPlatforms NativeUnrHost NativeUnrEveryPlatform
  NativeUnrScope NativeUnrAnswering NativeUnrBufferMachine NativeUnrBufferSource
  NativeUnrBufferHost NativeUnrBufferJoin NativeUnrKernelMembers NativeUnrBufferReply.
From CppL Require NativeCxxLogic NativeKernelReachedTokens NativeUnrOpaque NativeUnrBufferBound.
From CppL Require Import NativeUnrBufferTags.
From CppL Require Import NativeUnrBufferSteps NativeUnrBufferReturn NativeUnrBufferIndex NativeUnrBufferBuild
  NativeUnrBufferEnd NativeUnrBufferReserve NativeUnrBufferPush NativeUnrBufferClosures
  NativeUnrBufferClosed NativeUnrBufferEndpoint.
From CppL Require Import NativeUnrBufferSize NativeUnrBufferSimple NativeUnrBufferClient
  NativeUnrBufferAgreement NativeUnrBufferLogic NativeUnrBufferContracts.
From CppL Require NativeUnrBufferEvidence NativeUnrBufferDefinitions.
Import ListNotations.
Local Open Scope nat_scope.

Theorem buffer_member_frame : forall i sigma m G,
  owed i -> fit (environment i) -> tidy (allocator (environment i)) (p_held m) (p_store m) ->
  led i G (sigma,call_site m) -> accounts (p_held m) G ->
  tags (p_held m) (call_site m) -> join (p_held m) (p_index m) (p_args m) = JMember ->
  framed_member i sigma m.
Proof.
  intros i sigma [j args k K own h] G Owed Fit T Le A Tags J.
  cbn [p_held p_index p_args] in J.
  destruct (Pos.eq_dec j 89) as [->|Ne].
  { destruct (size_join own args J) as (p & -> & Wh).
    exact (size_frame i sigma p k K own h G T Le A Tags Wh). }
  destruct (classified own j args Ne J) as [Shape|(mk & d & p & D & -> & Wh)].
  2: { exact (simple_frame i sigma j mk d p k K own h G D T Le A Tags Wh). }
  pose proof Shape as Member. destruct Shape as [p Wh Free|p Wh|p n Wh|p n Wh|p q Wh Other|p v Wh].
  - exact (build_frame _ _ Member i sigma k K h G Owed Fit T Le A Tags).
  - exact (end_frame live_receivers _ _ Member i sigma k K h G Owed Fit T Le A Tags).
  - exact (index_frame i sigma p n k K own h G T Le A Tags Wh).
  - exact (reserve_frame _ _ Member i sigma k K h G Owed Fit T Le A Tags).
  - exact (push_frame i sigma _ _ _ p k K own h G (CopyArg q) T Le A Tags Wh
      (proj2 (negb_true_iff _) Other)).
  - exact (push_frame i sigma _ _ _ p k K own h G (MoveArg v) T Le A Tags Wh eq_refl).
Qed.

(* The policy at the call is the one carried through this very
   member. An undefined or wayward alternative is incompatible with
   the reachable source state of an observed client. *)
Theorem member_reply_at : forall i tau j args k K own h d,
  ready i ->
  observes i (allocator (environment i),(tau,PRunning (Invoke j args k) K own h)) d ->
  join own j args = JMember ->
  member_reply i (Pending j args k K own h).
Proof.
  intros i tau j args k K own h [rho x] Ready (_ & Ow & Fit & [Eq Seen] & G & Lead & Accounts & Tags) Join.
  cbn [fst snd] in Eq,Seen. subst rho. inversion Seen as [cmd stack holds st T| | |];subst.
  destruct (buffer_member_frame i tau (Pending j args k K own h) G
    Ow Fit T Lead Accounts Tags Join) as [(es & z & Course & Bad)|[[_ Reply] _]].
  - destruct (NativeUnrBufferEvidence.course_led _ _ _ _ _ Course G Lead) as [H At].
    destruct (NativeUnrBufferDefinitions.led_reaches i H z Ready At) as (sigma & pi & Prior).
    exfalso. destruct Bad as [Lost|(g & Le & Stray)].
    + exact (proj2 (call_paces i sigma Ready pi) z Prior Lost).
    + apply (buffer_stays i sigma pi z Ready Prior).
      exists i,g. exact (conj Ow (conj Fit (conj Le Stray))).
  - exact Reply.
Qed.

Theorem buffer_simulates : simulates.
Proof.
  apply all_steps. intros i sigma m G Owed Fit T Le A Tags J.
  exact (frame_certificate _ _ _ (buffer_member_frame i sigma m G Owed Fit T Le A Tags J)).
Qed.

Theorem buffer_starts :
  forall i sigma, owed i -> fit (environment i) ->
  made_plainly point stepP exitP initial fit (context_given i) ->
  exists pi, start host source_octets (symbol i) (Calling point i sigma pi).
Proof. exact (starts_from_steps buffer_simulates buffer_stays). Qed.

Theorem buffer_calls :
  forall i sigma, owed i -> fit (environment i) ->
  made_plainly point stepP exitP initial fit (context_given i) ->
  exists pi, represented (NativeUnrEveryPlatform.answered i pi) /\
    completes host (NativeUnrEveryPlatform.answered i pi) (Calling point i sigma pi).
Proof. exact (calls_from_steps buffer_simulates buffer_stays). Qed.
