(* A finite check for all four entry arguments against one caller
   image. The stack is traversed in address-stack order, followed by
   temporaries in argument order. The logical context is not inspected. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelObjects NativeKernelEncoding NativeKernelRepresentation
  NativeObligations NativeKernelObjectMatch NativeKernelImageStorage NativeKernelArgumentImage
  NativeKernelObservedInputs NativeKernelArgumentOwners NativeKernelCallerLifetime
  NativeKernelSubtractionInputs NativeKernelStackOwners.
Import ListNotations.
Local Open Scope nat_scope.

Definition public_arguments c :=
  [context_argument c;goal_argument c;evidence_argument c;limits_argument c].

Definition stack_objects c s := owners_of (memory s) (public_arguments c).

Definition check_slots c M :=
  matches_argument M (context_argument c) (enc_context (definitions c) (revision c)) &&
  matches_argument M (goal_argument c) (enc_prop (goal c)) &&
  matches_argument M (evidence_argument c) (enc_evid (evidence c)) &&
  matches_argument M (limits_argument c) (enc_limits (limits c)).

Definition check_caller c im s :=
  live_check (next s) (memory s) && check_slots c (memory s) &&
  read_image (machine c) (low_byte_first c) kernel_underlying (stack_objects c s) im.

Lemma slots_exact : forall c s,
  check_slots c (memory s) = true <-> inputs_at c (stack_objects c s) (memory s).
Proof.
  intros c s. unfold check_slots, inputs_at, stack_objects. rewrite !andb_true_iff.
  repeat rewrite <- argument_slot by (cbn [public_arguments In]; auto).
  tauto.
Qed.

Lemma checked_object_read : forall s r tag fields,
  matches_argument (memory s) r (VObj tag fields) = true <-> argument_is s (VObj tag fields) r.
Proof.
  intros. rewrite <- check_read_exact. destruct r; reflexivity.
Qed.

Theorem slots_are_reads : forall c s,
  check_slots c (memory s) = true <->
  argument_is s (enc_context (definitions c) (revision c)) (context_argument c) /\
  argument_is s (enc_prop (goal c)) (goal_argument c) /\
  argument_is s (enc_evid (evidence c)) (evidence_argument c) /\
  argument_is s (enc_limits (limits c)) (limits_argument c).
Proof.
  intros c s. unfold check_slots, enc_context, enc_prop, enc_evid, enc_limits.
  rewrite !andb_true_iff, !checked_object_read. tauto.
Qed.

Theorem caller_exact : forall c im,
  check_caller c im (before c) = true <->
  live (before c) /\ observed_inputs c (stack_objects c (before c)) im.
Proof.
  intros c im. unfold check_caller, observed_inputs.
  rewrite !andb_true_iff, slots_exact, live_check_exact. unfold live. cbn [next memory]. tauto.
Qed.

Theorem caller_supplied : forall c im, check_caller c im (before c) = true -> supplied c.
Proof.
  intros c im Check. apply caller_exact in Check as [Live View].
  apply (from_owners c (stack_objects c (before c)) Live).
  apply inputs_exact. now exists im.
Qed.

Theorem caller_complete : forall c,
  (exists im, check_caller c im (before c) = true) <->
  live (before c) /\ backed c (stack_objects c (before c)).
Proof.
  intros c. rewrite <- inputs_exact. split.
  - intros [im Good]. apply caller_exact in Good as [L View]. split; [exact L|now exists im].
  - intros [L [im View]]. exists im. apply caller_exact. auto.
Qed.

Theorem check_after_clock : forall c im s t,
  check_caller c im s = true -> memory t = memory s -> next s <= next t ->
  check_caller c im t = true.
Proof.
  intros c im s t Check Same Later. unfold check_caller, stack_objects in Check |- *.
  rewrite !andb_true_iff, live_check_exact in Check |- *. rewrite Same.
  destruct Check as [[Stack Slots] Image].
  exact (conj (conj (stacked_later _ _ _ Stack Later) Slots) Image).
Qed.

Lemma checked_slot : forall c im s r, check_caller c im s = true -> In r (public_arguments c) ->
  exists tag fields, argument_value (memory s) r = Some (VObj tag fields).
Proof.
  intros c im s r Check Member. unfold check_caller, check_slots in Check.
  rewrite !andb_true_iff, !exact_argument in Check.
  destruct Check as [[_ [[[A B] D] E]] _].
  destruct Member as [<-|[<-|[<-|[<-|[]]]]]; eexists _,_; eassumption.
Qed.

Theorem dangling_slot_refused : forall c im s r p,
  In r (public_arguments c) -> (r = RLoc p \/ r = RMove p) -> fetch (memory s) p = None ->
  check_caller c im s = false.
Proof.
  intros * Member Ref Missing. destruct (check_caller _ _ _) eqn:Test; [|reflexivity].
  destruct (checked_slot _ _ _ _ Test Member) as (k & fields & Read).
  destruct Ref as [-> | ->]; cbn [argument_value] in Read; congruence.
Qed.

Corollary expired_slot_refused : forall c im s r p,
  In r (public_arguments c) -> (r = RLoc p \/ r = RMove p) -> expired s p ->
  check_caller c im s = false.
Proof.
  intros * Member Ref Old.
  exact (dangling_slot_refused c im s r p Member Ref (proj1 (expired_unreadable _ _ Old))).
Qed.
