(* Supply the typing and value theorems of the captured implementation.
   The choices apply to both Builder members, with ordinary interpreter
   dispatch for the nested queries of value and type_of. *)
From CppL Require Import NativeKernelCheckRefinement NativeKernelUnboundedOrder NativeKernelOrderedConversion.

Theorem selected_linear_operands : forall ds L G E pick,
  ordered_unbounded ds L G E pick /\ forall r, ordered_conversion ds L G E pick r.
Proof.
  intros ds L G E pick. split.
  - apply unbounded_order_from_values. exact (values_at_all_levels ds L G E).
  - intros r. apply conversion_order_from_values; [exact type_of_ok|].
    intros r' _. exact (values_at_all_levels ds L G E r').
Qed.
