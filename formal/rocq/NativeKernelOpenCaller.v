(* What a caller of check hands over when the goal and the evidence are any
   objects of their classes: NativeKernelPublicStack at an `open_call`. One
   image holds the store and the four arguments, whatever has a gap in it. On
   whole objects it is the check of NativeKernelPublicStack itself
   (`caller_of_whole`). It gives everything the statements about gaps ask of a
   caller except the logical context (`open_caller_supplied`). *)
From Stdlib Require Import List Bool Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic NativeCxxRepresentation NativeKernelObjects
  NativeKernelEncoding NativeKernelRepresentation KernelEntry NativeObligations NativeKernelObjectMatch NativeKernelImageStorage
  NativeKernelArgumentImage NativeKernelObservedInputs NativeKernelArgumentOwners NativeKernelCallerLifetime NativeKernelSubtractionInputs
  NativeKernelPublicStack NativeKernelOpenObjects NativeKernelOpenCoverage NativeKernelOpenRefusal.
Import ListNotations.
Local Open Scope nat_scope.

Definition open_slots c M :=
  matches_argument M (open_context_argument c) (enc_context (open_definitions c) (open_revision c)) &&
  matches_argument M (open_goal_argument c) (enc_any_prop (open_goal c)) &&
  matches_argument M (open_evidence_argument c) (enc_any_evid (open_evidence c)) &&
  matches_argument M (open_limits_argument c) (enc_limits (open_limits c)).
Definition open_caller c im s :=
  live_check (next s) (memory s) && open_slots c (memory s) &&
  read_image (open_machine c) (open_low_byte_first c) kernel_underlying (owners_of (memory s) (open_arguments c)) im.

(* There is an image as soon as the stack is in order, the arguments are there
   and all of it lies in memory. *)
Theorem open_caller_complete : forall c, (exists im, open_caller c im (open_before c) = true) <->
  live (open_before c) /\ open_slots c (memory (open_before c)) = true /\
  native (open_machine c) (open_low_byte_first c) kernel_underlying (owners_of (memory (open_before c)) (open_arguments c)).
Proof.
  intros c. rewrite <- image_exact. unfold open_caller, live. split.
  - intros [im Image]. rewrite !andb_true_iff, live_check_exact in Image. destruct Image as [[Stack Slots] Image].
    exact (conj Stack (conj Slots (ex_intro _ im Image))).
  - intros (Stack & Slots & im & Image). exists im. rewrite !andb_true_iff, live_check_exact. exact (conj (conj Stack Slots) Image).
Qed.

Theorem caller_of_whole : forall c im s, walk_prop (open_goal c) = true -> walk_evid (open_evidence c) = true ->
  open_caller c im s = check_caller (whole_call c) im s.
Proof.
  intros c im s P E. unfold open_caller, open_slots, check_caller, check_slots, stack_objects, public_arguments, open_arguments, whole_call.
  cbn [machine low_byte_first before definitions revision goal evidence limits context_argument goal_argument evidence_argument limits_argument].
  rewrite (walked_prop_object _ P), (walked_evid_object _ E). reflexivity.
Qed.

(* `open_callable` without the logical context. *)
Definition open_supplied c :=
  below (next (open_before c)) (memory (open_before c)) /\
  argument_is (open_before c) (enc_context (open_definitions c) (open_revision c)) (open_context_argument c) /\
  argument_is (open_before c) (enc_any_prop (open_goal c)) (open_goal_argument c) /\
  argument_is (open_before c) (enc_any_evid (open_evidence c)) (open_evidence_argument c) /\
  argument_is (open_before c) (enc_limits (open_limits c)) (open_limits_argument c) /\
  open_lies c (enc_context (open_definitions c) (open_revision c)) /\ open_lies c (enc_any_prop (open_goal c)) /\
  open_lies c (enc_any_evid (open_evidence c)) /\ open_lies c (enc_limits (open_limits c)).
Lemma split_open_call : forall c, open_callable c <-> open_supplied c /\ context_of (open_definitions c) (open_model c).
Proof.
  intros c. split.
  - intros (B & Of & Rest). exact (conj (conj B Rest) Of).
  - intros [(B & Rest) Of]. exact (conj B (conj Of Rest)).
Qed.

Lemma open_slot : forall c im s r w, open_caller c im s = true -> In r (open_arguments c) -> matches_argument (memory s) r w = true ->
  argument_is s w r /\ open_lies c w.
Proof.
  intros c im s r w Image Here Read. unfold open_caller in Image. rewrite !andb_true_iff in Image. destruct Image as [_ Image].
  pose proof (proj1 (image_exact _ _ _ _) (ex_intro _ im Image)) as Lies.
  apply (argument_slot _ (open_arguments c) _ _ Here), inspect_exact in Read.
  exact (conj (read_exposed _ _ _ _ _ _ _ Lies Read) (exposed_native _ _ _ _ _ _ _ Lies Read)).
Qed.
Theorem open_caller_live : forall c im s, open_caller c im s = true -> stacked (next s) (memory s) /\ open_slots c (memory s) = true.
Proof. intros c im s Image. unfold open_caller in Image. rewrite !andb_true_iff, live_check_exact in Image. exact (proj1 Image). Qed.
Theorem open_caller_supplied : forall c im, open_caller c im (open_before c) = true -> open_supplied c.
Proof.
  intros c im Image. pose proof (fun r w => open_slot c im (open_before c) r w Image) as Slot.
  destruct (open_caller_live _ _ _ Image) as [Live Slots]. unfold open_slots in Slots. rewrite !andb_true_iff in Slots.
  destruct Slots as [[[A B] D] L]. unfold open_arguments in Slot.
  destruct (Slot _ _ (or_introl eq_refl) A) as [A1 R1]. destruct (Slot _ _ (or_intror (or_introl eq_refl)) B) as [A2 R2].
  destruct (Slot _ _ (or_intror (or_intror (or_introl eq_refl))) D) as [A3 R3].
  destruct (Slot _ _ (or_intror (or_intror (or_intror (or_introl eq_refl)))) L) as [A4 R4].
  exact (conj (stacked_below _ _ Live) (conj A1 (conj A2 (conj A3 (conj A4 (conj R1 (conj R2 (conj R3 R4)))))))).
Qed.

(* A call that leaves the memory as it was leaves the caller as it was. *)
Theorem open_caller_later : forall c im s t, open_caller c im s = true -> memory t = memory s -> next s <= next t -> open_caller c im t = true.
Proof.
  intros c im s t Image Same Later. unfold open_caller in Image |- *. rewrite !andb_true_iff, live_check_exact in Image |- *. rewrite Same.
  destruct Image as [[Stack Slots] Image]. exact (conj (conj (stacked_later _ _ _ Stack Later) Slots) Image).
Qed.
