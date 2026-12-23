(* Instantiate all logical and captured-callee premises. The host
   simulation, including its initial states, is deliberately still open. *)
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeKernelEncoding
  KernelEntry NativeObligations NativeKernelAdmittedContexts NativeKernelCheckRefinement
  NativeKernelDefinitionRefinement NativeUnrTarget NativeUnrCompose NativeUnrCheck
  NativeUnrWitness.

Theorem refinement_from_steps : forall H, native_host_simulation H -> universal_native_refinement H.
Proof.
  exact (compose built_admitted source_definition_refinement).
Qed.
(* A host that exposes the cut of NativeUnrCheck meets the boundary. *)
Theorem cut_reaches_boundary : forall c im es o, represented (Check c im) ->
  check_cut c es o -> boundary (Check c im) es o.
Proof.
  intros c im es o Ready. exact (check_effects type_of_ok describe_kind_holds check_under_holds c es o
    (NativeKernelPublicStack.caller_supplied c im (proj1 Ready))).
Qed.

Theorem checked_boundary : forall c im es o, represented (Check c im) ->
  check_cut c es o -> post (Check c im) es o.
Proof.
  exact (check_cut_sound type_of_ok describe_kind_holds check_under_holds).
Qed.

(* A real witness for the antecedent of the check rule, including the
   published result. This exercises the rule without a host premise. *)
Theorem component_publication :
  exists im t r, represented (Check sample im) /\
    check_cut sample load_trace (Returned t r) /\
    post (Check sample im) load_trace (Returned t r) /\
    publication sample r (enc_prop (goal sample)).
Proof.
  destruct possible_cut as (im & t & r & Ready & Cut & Publishes).
  pose proof (checked_boundary _ _ _ _ Ready Cut) as Out.
  exists im,t,r. split;[exact Ready|]. split;[exact Cut|]. split;[exact Out|].
  destruct Out as [_ [_ (_ & _ & _ & _ & Truth)]]. exact (Truth _ Publishes).
Qed.
