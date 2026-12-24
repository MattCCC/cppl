(* The assumptions of the machine that runs the kernel's FrameBuffer from
   its parsed text, of the inventory of what the kernel's text does with a
   buffer, of the contract of every member function of the class, of each
   contract the kernel's text reaches as a statement about the library
   operation, of the order in which the steps of a member function go
   down, of the platform and the new buffer that meet the premises of
   those statements, of the two limits of a count, and of the host's store
   under the steps of client code. Every answer must be "Closed under the
   global context". *)
From CppL Require Import NativeUnrBufferMachine NativeUnrBufferSource NativeUnrBufferCode
  NativeUnrBufferLogic NativeUnrBufferContracts NativeUnrBufferAgreement NativeUnrBufferBound
  NativeUnrBufferGetters NativeUnrBufferAnswers NativeUnrBufferClient.

(* The machine: it never sticks, a Fault stops it, its run is the only one,
   and its notes carry the allocator's questions in source order. *)
Print Assumptions NativeUnrBufferMachine.bprogress.
Print Assumptions NativeUnrBufferMachine.bfault_stops.
Print Assumptions NativeUnrBufferMachine.bruns_defined.
Print Assumptions NativeUnrBufferMachine.bruns_split.
Print Assumptions NativeUnrBufferMachine.bruns_questions.
Print Assumptions NativeUnrBufferMachine.bruns_answered.

(* The parsed text: the class, its members and every use the kernel makes
   of a buffer, found by computation. *)
Print Assumptions NativeUnrBufferSource.kernel_anatomy_found.
Print Assumptions NativeUnrBufferCode.kernel_members_covered.
Print Assumptions NativeUnrBufferCode.kernel_uses_covered.
Print Assumptions NativeUnrBufferCode.kernel_arguments_covered.

(* One contract per member function client code reaches, with construction
   and destruction. *)
Print Assumptions NativeUnrBufferContracts.constructor_body.
Print Assumptions NativeUnrBufferContracts.destructor_contract.
Print Assumptions NativeUnrBufferContracts.size_contract.
Print Assumptions NativeUnrBufferContracts.span_contract.
Print Assumptions NativeUnrBufferContracts.index_contract.
Print Assumptions NativeUnrBufferContracts.pop_back_contract.
Print Assumptions NativeUnrBufferContracts.clear_contract.
Print Assumptions NativeUnrBufferContracts.reserve_contract.
Print Assumptions NativeUnrBufferContracts.push_back_copy_contract.
Print Assumptions NativeUnrBufferContracts.push_back_move_contract.

(* The premise of push_back about its argument, met by a copy from any
   older object and by the temporary of push_back(T&&). *)
Print Assumptions NativeUnrBufferContracts.argument_copy.
Print Assumptions NativeUnrBufferContracts.argument_move.
(* The object a copy is made of need not be settled: what a conversion gives
   for an element type is. *)
Print Assumptions NativeUnrBufferLogic.coerce_elemental.
Print Assumptions NativeUnrBufferLogic.initialize_elemental.
Print Assumptions NativeUnrBufferLogic.converted_settled.
Print Assumptions NativeUnrBufferLogic.converted_class.

(* The allocator is asked what the library operation asks it, under every
   platform that answers as the buffer's state says. *)
Print Assumptions NativeUnrBufferContracts.append_asks_alike.
Print Assumptions NativeUnrBufferContracts.append_room_alike.
Print Assumptions NativeUnrBufferContracts.reserve_asks_alike.
Print Assumptions NativeUnrBufferContracts.reserve_room_alike.
Print Assumptions NativeUnrBufferContracts.append_refusal_unreached.

(* The same runs against the library operation of source_host, on the store
   client code sees. *)
Print Assumptions NativeUnrBufferAgreement.view_buffer.
Print Assumptions NativeUnrBufferAgreement.others_apart_intro.
Print Assumptions NativeUnrBufferAgreement.kept_apart.
Print Assumptions NativeUnrBufferAgreement.kept_renewed.
Print Assumptions NativeUnrBufferAgreement.kept_later.
Print Assumptions NativeUnrBufferAgreement.kept_seen.
Print Assumptions NativeUnrBufferAgreement.kept_within.
Print Assumptions NativeUnrBufferAgreement.kept_push_fits.
Print Assumptions NativeUnrBufferAgreement.constructor_agrees.
Print Assumptions NativeUnrBufferAgreement.destructor_agrees.
Print Assumptions NativeUnrBufferAgreement.size_agrees.
Print Assumptions NativeUnrBufferAgreement.index_agrees.
Print Assumptions NativeUnrBufferAgreement.span_agrees.
Print Assumptions NativeUnrBufferAgreement.pop_back_agrees.
Print Assumptions NativeUnrBufferAgreement.clear_agrees.
Print Assumptions NativeUnrBufferAgreement.reserve_agrees.
Print Assumptions NativeUnrBufferAgreement.reserve_count_agrees.
Print Assumptions NativeUnrBufferAgreement.push_back_copy_agrees.
Print Assumptions NativeUnrBufferAgreement.library_copy_wrong.
Print Assumptions NativeUnrBufferAgreement.push_back_copy_wrong.
Print Assumptions NativeUnrBufferAgreement.push_back_move_agrees.

(* The steps left to the end of a run are a well-founded order, and a
   contract gives the complete run of a call with their number. *)
Print Assumptions NativeUnrBufferBound.ends_in_unique.
Print Assumptions NativeUnrBufferBound.ends_now.
Print Assumptions NativeUnrBufferBound.ends_before.
Print Assumptions NativeUnrBufferBound.ends_after.
Print Assumptions NativeUnrBufferBound.nearer_ends.
Print Assumptions NativeUnrBufferBound.nearer_step.
Print Assumptions NativeUnrBufferBound.ends.
Print Assumptions NativeUnrBufferBound.bounded.
Print Assumptions NativeUnrBufferBound.ends_along.
(* The order carried to the configurations of a host: well-founded on all of
   them, and a step inside a member call that stops goes down. *)
Print Assumptions NativeUnrBufferBound.below_ends.
Print Assumptions NativeUnrBufferBound.below_step.
Print Assumptions NativeUnrBufferBound.below_outside.

(* The two member functions the kernel's text never calls. *)
Print Assumptions NativeUnrBufferGetters.capacity_contract.
Print Assumptions NativeUnrBufferGetters.data_contract.

(* The premises about the platform of the library operation are met by a
   platform, for every platform of the text, every clock and every room. *)
Print Assumptions NativeUnrBufferAnswers.answers_as_met.
Print Assumptions NativeUnrBufferAnswers.answering_elsewhere.
Print Assumptions NativeUnrBufferAnswers.answers_met.

(* The premise about the buffer is met where a buffer begins: by a cell that
   holds what the default constructor returns. *)
Print Assumptions NativeUnrBufferAnswers.buffer_at_fresh.

(* The allocator's own request under such a platform, and the two limits of
   a count: a platform whose limit is that of the text, that the libraries
   and the platform of the witnesses of M7 are not such platforms, what
   goes wrong on them without a bound on the count, and the premise about
   the count read on the request of the library operation. *)
Print Assumptions NativeUnrBufferAnswers.answers_slots.
Print Assumptions NativeUnrBufferAnswers.fit_limit.
Print Assumptions NativeUnrBufferAnswers.fit_reserve.
Print Assumptions NativeUnrBufferAnswers.fit_push.
Print Assumptions NativeUnrBufferAnswers.fitted_fit.
Print Assumptions NativeUnrBufferAnswers.fit_met.
Print Assumptions NativeUnrBufferAnswers.library_unfit.
Print Assumptions NativeUnrBufferAnswers.plain_unfit.
Print Assumptions NativeUnrBufferAnswers.unfit_differs.
Print Assumptions NativeUnrBufferAnswers.full_differs.
Print Assumptions NativeUnrBufferAnswers.valid_count_frame.
Print Assumptions NativeUnrBufferAnswers.reserve_count_valid.
Print Assumptions NativeUnrBufferAnswers.append_count_valid.

(* The host's store under a step of client code: what a read, a write, the
   clock, the beginning and the end of a cell do to the store client code
   sees, and that each keeps the invariant of the member calls. *)
Print Assumptions NativeUnrBufferClient.view_plain.
Print Assumptions NativeUnrBufferClient.view_current.
Print Assumptions NativeUnrBufferClient.fetch_plain.
Print Assumptions NativeUnrBufferClient.resolve_none.
Print Assumptions NativeUnrBufferClient.resolve_reads.
Print Assumptions NativeUnrBufferClient.resolve_whole.
Print Assumptions NativeUnrBufferClient.resolve_old.
Print Assumptions NativeUnrBufferClient.resolve_argument.
Print Assumptions NativeUnrBufferClient.assigned_plain.
Print Assumptions NativeUnrBufferClient.assigned_view.
Print Assumptions NativeUnrBufferClient.assigned_resolved.
Print Assumptions NativeUnrBufferClient.assigned_whole.
Print Assumptions NativeUnrBufferClient.assigned_kept.
Print Assumptions NativeUnrBufferClient.kept_settled.
Print Assumptions NativeUnrBufferClient.assigned_inside.
Print Assumptions NativeUnrBufferClient.assigned_shows.
Print Assumptions NativeUnrBufferClient.ticked_view.
Print Assumptions NativeUnrBufferClient.ticked_kept.
Print Assumptions NativeUnrBufferClient.view_owned.
Print Assumptions NativeUnrBufferClient.kept_owned.
Print Assumptions NativeUnrBufferClient.kept_none.
Print Assumptions NativeUnrBufferClient.declared_view.
Print Assumptions NativeUnrBufferClient.declared_kept.
Print Assumptions NativeUnrBufferClient.buffer_declared_view.
Print Assumptions NativeUnrBufferClient.buffer_declared_kept.
Print Assumptions NativeUnrBufferClient.retired_view.
Print Assumptions NativeUnrBufferClient.retired_kept.
Print Assumptions NativeUnrBufferClient.destructor_ends.
