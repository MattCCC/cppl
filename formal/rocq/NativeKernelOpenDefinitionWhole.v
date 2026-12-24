(* `Context::define` on whole Definitions, the last statement of
   NativeKernelOpenDefinition, and on every Definition a caller can build.

   A Definition that passes the walks makes a registered extension, the one with
   the gaps of its body closed (NativeKernelOpenDefinition.
   whole_extension_extendable), and that extension runs the same function on the
   same objects. So `define` ends as the registered statements have it end: it
   appends the definition the object is, admitted under a new revision, or
   refuses it, or gets no storage, and the Context changes in the first case only
   (`definition_keeps_whole`).

   With the refusal of gaps every call ends, whatever Definition the caller
   built (`every_definition_terminates`), and a Context that held admitted
   definitions still does (`every_definition_keeps_admitted`): no gap gets into
   a Context. *)
From Stdlib Require Import List.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeKernelEncoding ContextAdmission NativeObligations
  NativeKernelSoundness NativeKernelDefinitionRefinement NativeKernelOpenDefinition NativeKernelOpenDefinitionRefusal.
Import ListNotations.

Theorem definition_keeps_whole : native_definition_keeps_whole.
Proof. intros x Hx W. exact (source_definition_refinement (whole_extension x) (whole_extension_extendable x Hx W)). Qed.

Theorem every_definition_terminates : forall x, open_extendable x -> exists d, forall more,
  kernel (open_host x) define_point [RLoc (open_context_place x); open_definition_argument x] (d + more) (open_store x) <> None.
Proof.
  intros x Hx. destruct (walk_definition (open_given x)) eqn:W; [|exact (definition_terminates_on_gaps x Hx W)].
  exact (source_definition_terminates (whole_extension x) (whole_extension_extendable x Hx W)).
Qed.
(* What the Context holds after a call that returned is admitted. *)
Theorem every_definition_keeps_admitted : forall x after r, open_extendable x -> open_run_define x = Some (Returned after r) ->
  exists ds revision, fetch (memory after) (open_context_place x) = Some (enc_context ds revision) /\ admitted (rows_of ds).
Proof.
  intros x after r Hx Run. pose proof Hx as (_ & _ & Ad & _). destruct (walk_definition (open_given x)) eqn:W.
  - pose proof (definition_keeps_whole x Hx W) as H. rewrite Run in H. cbn [extends_well] in H.
    destruct H as [_ [M [_ [(d & revision & g & v & g' & v' & _ & _ & A & _ & _ & _ & F & _) | (e & _ & _ & F)]]]].
    + exists (open_held x ++ [d])%list, (Some revision). split; [exact F|]. unfold rows_of. rewrite map_app. cbn [map]. apply admitted_more; [exact Ad | exact A].
    + exists (open_held x), (open_held_revision x). exact (conj F Ad).
  - pose proof (definition_refuses_gaps x Hx W) as H. rewrite Run in H. destruct H as (_ & _ & F).
    exists (open_held x), (open_held_revision x). exact (conj F Ad).
Qed.
