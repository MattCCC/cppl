(* The active handler stack of the captured checker. A user's destructor
   in these frames can only be BuilderFuel::Scope. All other cleanups
   invoke the FrameBuffer destructor and resume the pending exception. *)
From Stdlib Require Import List Bool ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelEncoding NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrPlatforms
  NativeUnrScope NativeUnrBufferJoin NativeUnrBufferReview NativeUnrBufferStack
  NativeUnrBufferEndpoint NativeUnrBufferClosures.
Import ListNotations.
Local Open Scope list_scope.

Definition passes f :=
  match f with
  | Handler h => forall ex, storage_failure ex = true -> h ex = None
  | Destructor last => exists p, last = Invoke 88 [RLoc p] (fun _ => Cleaned)
  | _ => True
  end.

Definition fuel_cleanup p := Destructor (Invoke 25 [RLoc p] (fun _ => Cleaned)).
Definition no_fuel K := forall p, ~ In (fuel_cleanup p) K.

Definition handler_or_cleanup f :=
  match f with Destructor last => cleanup_call last | _ => passes f end.

Lemma saved_exit : forall K f, @saved with_closures with_exits K f -> handler_or_cleanup f.
Proof.
  intros K f Saved. destruct f; try exact I.
  - intros e Storage. specialize (Saved e). destruct (h e); [|reflexivity].
    rewrite (proj1 Saved) in Storage. discriminate.
  - exact (proj1 Saved).
Qed.

Theorem exit_frames : forall i G sigma c K s, owed i ->
  led i G (sigma,Running c K s) -> Forall handler_or_cleanup K.
Proof.
  intros i G sigma c K s Ow Run.
  destruct (@frames_from with_exits with_closures i Ow (include_all _ _) (@entry_reviewed with_exits)
    G _ Run) as [g [[Stack _] _]].
  clear - Stack. induction K as [|f K IH]; [constructor|].
  constructor; [exact (saved_exit _ _ (proj1 Stack))|exact (IH (proj2 Stack))].
Qed.

Theorem storage_passes : forall i G sigma c K s, owed i ->
  led i G (sigma,Running c K s) -> no_fuel K -> Forall passes K.
Proof.
  intros i G sigma c K s Ow Run None.
  pose proof (exit_frames _ _ _ _ _ _ Ow Run) as All.
  apply Forall_forall. intros f InK.
  pose proof (proj1 (Forall_forall _ _) All f InK) as Case.
  destruct f; try exact Case.
  destruct Case as (j & p & [-> | ->] & ->).
  - exists p. reflexivity.
  - exact (False_rect _ (None p InK)).
Qed.
