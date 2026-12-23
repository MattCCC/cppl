(* The assumptions of the machine that runs the kernel's FrameBuffer from
   its parsed text, of the inventory of what the kernel's text does with a
   buffer, and of the contract of every member function that text reaches.
   Every answer must be "Closed under the global context". *)
From CppL Require Import NativeUnrBufferMachine NativeUnrBufferSource NativeUnrBufferCode
  NativeUnrBufferLogic NativeUnrBufferContracts.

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

(* The allocator is asked what the library operation asks it, under every
   platform that answers as the buffer's state says. *)
Print Assumptions NativeUnrBufferContracts.append_asks_alike.
Print Assumptions NativeUnrBufferContracts.append_room_alike.
Print Assumptions NativeUnrBufferContracts.reserve_asks_alike.
Print Assumptions NativeUnrBufferContracts.reserve_room_alike.
Print Assumptions NativeUnrBufferContracts.append_refusal_unreached.
