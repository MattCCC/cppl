(* Select the second window once, including when a binder copy throws.
   Move the selection out through the clearing and popping operations
   which neither query the allocator nor advance its clock. *)
From Stdlib Require Import String List ZArith Lia.
From CppL Require Import Syntax Semantics Typing Certificate Checker Linear KernelFuel NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxFrames NativeCxxHeapLogic
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelTrees NativeKernelInterface NativeKernelChecker
  NativeKernelFrameBuffer NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory
  NativeKernelFrameBufferIsolation NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence
  NativeKernelFrameBufferShared NativeKernelFrameBufferCopy NativeKernelFrameBufferContext
  NativeKernelFrameBufferExternal NativeKernelFrameBufferBinder NativeKernelFrameBufferLayers NativeKernelFrameBufferDescent
  NativeKernelFrameBufferReturn NativeKernelFrameBufferCheck NativeKernelEvidence
  NativeKernelPropositions NativeKernelCheckRefinement NativeKernelFrameBufferNested NativeKernelFrameBufferStart
  NativeKernelFrameBufferValidation NativeKernelFrameBufferPrefix NativeKernelRepresentation
  NativeKernelDepth KernelEntry NativeObligations NativeKernelSoundness NativeKernelAcceptance
  NativeKernelFrameBufferPublication NativeKernelFrameBufferPasses NativeKernelFrameBufferReuse NativeKernelFrameBufferSecond
  NativeKernelFrameBufferJoined NativeKernelAllocationAgreement.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Opaque kernel next_check checker_layers source_layers
  enc_of_prop enc_evid checked_under checks signature_of.

Lemma choose_schedule : forall A (m : exec A) s (P : schedule -> Prop)
  (Q : schedule -> state -> A -> Prop) (X : schedule -> state -> exception_kind -> Prop),
  wp m (fun u a => exists f, P f /\ Q f u a)
       (fun u x => exists f, P f /\ X f u x) s ->
  exists f, P f /\ wp m (Q f) (X f) s.
Proof.
  intros A m s P Q X [o [Run Answer]]. destruct o; try contradiction;
    destruct Answer as [f [Policy Found]]; exists f; split; [exact Policy | eexists; split; eassumption | exact Policy | eexists; split; eassumption].
Qed.

Local Opaque wp.

Definition second_window E f (ts : list ty) old t k s last u :=
  let m := next t in
  exists es, f = extend_schedule (prefix_schedule 6 old) m es /\
    layer_events E 0 (length ts) k (next s) (next last) es /\
    two_windows E (prefix_schedule 6 old) 6 old m es /\
    reused E f m 0 (length ts) k es /\ next u = m + length es.

Definition second_run E ds L ts Q e old f s t :=
  let p := input_slot 4 in
  let G := scope_after ts [] in
  let policy := scheduled E f in
  let check := checker_layers E f 0 ts p in
  wp (source_layers E ts p)
    (fun last _ =>
      wp check
        (fun u _ => second_window E f ts old t (length ts) s last u /\
          stacks_at E last u 0 1 G [] (length ts) 0 /\
          wp (next_check policy (input_ref 2) 0 1 (RLoc (innermost ts p)) (RLoc (innermost ts (input_slot 5)))
              (input_ref 3) (length ts))
            (fun v a => checked_under ds L [] [] (quantified ts Q) (introductions ts e) a /\
              resume_calls E policy ds L [] [] (input_ref 2) (input_ref 3) 0 1 (memory t) (next t) ts (length ts) 0 last v)
            (fun v x => next u <= next v /\ disturbed (memory u) 0 1 v /\ substitution_fails x) u)
        (fun _ _ => False) t)
    (fun last x => exists before T rest,
      ts = before ++ T :: rest /\
      fetch (memory last) (innermost before p) = Some (enc_of_prop (PAll T (quantified rest Q))) /\
      wp check (fun _ _ => False)
        (fun u y => second_window E f ts old t (S (length before)) s last u /\
          same_allocation (Some x) (Some y) /\
          stacks_at E last u 0 1 (scope_after before []) [] (capacity_after before [] (length ts)) 0)
        t) s.

Lemma choose_repeat : forall E ds L V ts old W Q e s t,
  repeat_pass E ds L V ts old W Q e s t ->
  exists f, covers f 6 old /\ second_run E ds L ts Q e old f s t.
Proof.
  intros E ds L V ts old W Q e s t Run.
  unfold second_run. apply choose_schedule. eapply wp_mono; [exact Run| |].
  - intros last _ [es [Trace [[Pair [_ Reuse]] Push]]].
    exists (extend_schedule (prefix_schedule 6 old) (next t) es).
    split; [exact (proj1 (proj2 Pair))|]. eapply wp_mono; [exact Push| |auto].
    intros u r [Time Done]. split; [|exact Done]. exists es.
    split; [reflexivity|]. exact (conj Trace (conj Pair (conj Reuse Time))).
  - intros last x (before & T & rest & es & Cut & Trace & [Pair [_ Reuse]] & Fetch & Push).
    exists (extend_schedule (prefix_schedule 6 old) (next t) es).
    split; [exact (proj1 (proj2 Pair))|]. exists before, T, rest. split; [exact Cut|].
    split; [exact Fetch|]. eapply wp_mono; [exact Push|auto|].
    intros u y [Time Done]. split; [|exact Done]. exists es.
    split; [reflexivity|]. exact (conj Trace (conj Pair (conj Reuse Time))).
Qed.

Definition after_validation E ds rev L ts Q e old s t a f :=
  let policy := scheduled E f in
  wp (pops (pop_source E) (length ts))
    (fun s' _ => next s' = next s /\
      wp (pops (pop_checker policy 0) (length ts))
        (fun t' _ => next t' = next t /\
          (refused a \/ (passed a /\
            wp (clear_source E)
              (fun v _ => v = s' /\ wp (clear_checker policy 0)
                (fun u _ => next u = next t' /\
                  ready_goal E ds rev L (quantified ts Q) (introductions ts e) (capacity_after ts [] 0) v u /\
                  second_run E ds L ts Q e old f v u)
                (fun _ _ => False) t')
              (fun _ _ => False) s')))
        (fun _ _ => False) t)
    (fun _ _ => False) s.

Local Transparent wp.

Lemma choose_after_validation : forall E ds rev L ts Q e old W s t a,
  continue_validation E ds rev L ts Q e old W s t a ->
  exists f, covers f 6 old /\ after_validation E ds rev L ts Q e old s t a f.
Proof.
  intros E ds rev L ts Q e old W s t a Return.
  unfold continue_validation in Return. unfold after_validation.
  destruct Return as [o [Source H]]. destruct o as [s' p| | |]; try contradiction.
  destruct H as [Count [o [Checker H]]]. destruct o as [t' q| | |]; try contradiction.
  destruct H as [Clock [No|[Yes [o [Clear H]]]]].
  - exists (prefix_schedule 6 old). split; [apply prefix_covers|].
    exists (Returned s' p). split; [exact Source|]. split; [exact Count|].
    exists (Returned t' q). split; [exact Checker|]. split; [exact Clock|now left].
  - destruct o as [v a'| | |]; try contradiction.
    destruct H as [Eq [o [Reset H]]]. destruct o as [u b| | |]; try contradiction.
    destruct H as [Time [Ready Run]].
    destruct (choose_repeat _ _ _ _ _ _ _ _ _ _ _ Run) as [f [Plan Push]].
    exists f. split; [exact Plan|].
    exists (Returned s' p). split; [exact Source|]. split; [exact Count|].
    exists (Returned t' q). split; [exact Checker|]. split; [exact Clock|].
    right. split; [exact Yes|]. exists (Returned v a'). split; [exact Clear|].
    split; [exact Eq|]. exists (Returned u b). split; [exact Reset|].
    exact (conj Time (conj Ready Push)).
Qed.
