(* No-stray and refinement for the answering host of the captured
   FrameBuffer, including the callable and open-goal cases. *)
From Stdlib Require Import List Bool Arith ZArith.
From CppL Require Import NativeKernelProgram NativeUnrTarget NativeUnrScope
  NativeUnrBufferDirect NativeUnrBufferJoin NativeUnrBufferEndpoint NativeUnrBufferGuarded
  NativeUnrBufferClosures NativeUnrBufferCounts NativeUnrBufferPermissions
  NativeUnrBufferAccessInvocations NativeUnrBufferAccessEvaluation NativeUnrBufferAccessSections
  NativeUnrBufferAccessInduction NativeUnrBufferAccessPayloadDescent NativeUnrBufferAccessReader
  NativeUnrBufferAccessValidatorFlow NativeUnrBufferAccessPublicFlow NativeUnrBufferAccessUnderFlow.
Local Open Scope nat_scope.

(* Distance decreases at an invocation, including a call inside a
   declaration or a lambda. The original source argument is carried
   only where the callee actually needs to select from it. *)
Theorem buffer_stays : stays.
Proof.
  apply (proj2 (@stays_input SeparateMembers)).
  intros z i a path NoMap Linear n Check Owed Fit Fresh.
  apply (checked_public z path i a Linear NoMap n).
  apply (invocation_induction z path i a Linear NoMap).
  intros m Less Calls j f Found.
  destruct (is_accumulate j) eqn:Other.
  - apply named_invocation. unfold is_accumulate in Other.
    apply orb_prop in Other as [Code|Code]; apply Pos.eqb_eq in Code; subst j.
    + exact (reader_body false z path i a f Found Linear NoMap m Calls).
    + exact (reader_body true z path i a f Found Linear NoMap m Calls).
  - destruct (Pos.eqb_spec j 320) as [->|Plain].
    + exact (validate_body z path i a f Found Linear NoMap m Calls).
    + destruct (Pos.eqb_spec j 323) as [->|Entry].
      * exact (checking_body z path i a Linear NoMap m Calls f Found).
      * destruct (Pos.eqb_spec j 321) as [->|Under].
        -- exact (under_body z path i a f Found Linear NoMap m Calls).
        -- apply named_invocation. apply (ordinary_body z path i a Linear NoMap m Calls j f Found).
           unfold separate_body, goal_client, goal_entry.
           rewrite Other, (proj2 (Pos.eqb_neq _ _) Plain),
             (proj2 (Pos.eqb_neq _ _) Entry), (proj2 (Pos.eqb_neq _ _) Under). reflexivity.
Qed.

Theorem buffer_client_access : client_access.
Proof. exact (proj1 stays_access buffer_stays). Qed.

Theorem buffer_refined : m7 NativeUnrBufferEndpoint.host.
Proof. exact (after_closures buffer_stays). Qed.
