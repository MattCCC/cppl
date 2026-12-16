(* Connect the constructed input execution to immutable Context revisions
   and the existing post-publication capability trace. This endpoint starts
   with an empty Context, derives the admitted semantic context, runs the
   existing physical-source interpreter, then permits copying/moving the
   resulting Acceptance. A later read derives its context from the revision
   bound to the capability. No logical validity is inferred from a status bit.
   The result is a theorem for the represented execution, not arbitrary C++
   shared_ptr, STL, ABI, or machine-code execution. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import Syntax Semantics Linear Checker Certificate KernelFuel
  NativeExecution NativeRecursiveLifetime NativeRecursiveValue NativeLayoutInjectivity
  NativeConfiguredCheck NativePhysicalFrames NativeAcceptanceHandles NativeContextRevision
  NativePublicInputExecution NativeBoundedContext NativeContextAdmission ReplayExecution EvidenceReplay.
Import ListNotations.
Import PublicInputExecution.
Local Open Scope nat_scope.
Module PreparedPublication.

Definition context_from_history earlier slot :=
  context_rows (context_trace earlier empty_revision_state) slot.
Theorem constructed_context_wf : forall earlier,
  revision_wf (context_trace earlier empty_revision_state).
Proof. intro earlier. apply context_trace_wf. apply empty_revision_wf. Qed.
Theorem constructed_context_slot_exists : forall earlier slot,
  exists rows, context_from_history earlier slot = Some rows.
Proof.
  intros earlier slot. unfold context_from_history,context_rows.
  pose proof (constructed_context_wf earlier) as [_ W].
  destruct (nth_error (revision_rows (context_trace earlier empty_revision_state))
    (revision_slots (context_trace earlier empty_revision_state) slot)) as [rows|] eqn:E.
  - eauto.
  - apply nth_error_None in E. specialize (W slot). lia.
Qed.
Theorem constructed_context_define_no_undefined : forall earlier slot row tf vf,
  revision_define slot row tf vf (context_trace earlier empty_revision_state) <> Undefined.
Proof. intros. apply revision_define_never_undefined. apply constructed_context_wf. Qed.
Theorem context_define_never_terminated : forall slot row tf vf s,
  revision_define slot row tf vf s <> Terminated.
Proof.
  intros. unfold revision_define. destruct (context_rows s slot); [|discriminate].
  destruct (bounded_define l row); [destruct (tf || vf)|]; discriminate.
Qed.

(* Publish only after the actual restricted interpreter returns a fresh
   accepted root and the physical frame retirement witness. None, exceptions,
   syntax refusal, undefined and termination cannot seed the handle trace. *)
Definition seed_acceptance (P : prop) revision (r : prepared_result) : option contextual_handles :=
  match r with
  | PreparedExecution _ _ _ _ (PhysicalExecuted (Some (Returned _ (Some _)),Some _)) =>
      Some (singleton_acceptance_handle (revision,P))
  | _ => None end.
Theorem seed_requires_acceptance : forall P revision r hs,
  seed_acceptance P revision r = Some hs ->
  exists L heap goal ev after copy retired,
    r = PreparedExecution L heap goal ev (PhysicalExecuted (Some (Returned after (Some copy)),Some retired)) /\
    hs = singleton_acceptance_handle (revision,P).
Proof.
  intros P revision r hs E. destruct r as [|heap ex|L heap goal ev run| |]; try discriminate.
  destruct run as [|[result frames]]; [discriminate|].
  destruct result as [[after [copy|]|after ex| |]|]; try discriminate.
  destruct frames as [retired|]; [|discriminate]. inversion E; subst.
  exists L,heap,goal,ev,after,copy,retired. split; reflexivity.
Qed.
Theorem seed_refusal_not_published : forall P revision L heap g e,
  seed_acceptance P revision (PreparedExecution L heap g e
    (PhysicalExecuted (Some (Returned heap None),None))) = None.
Proof. reflexivity. Qed.
Theorem seed_undefined_not_published : forall P revision L heap g e r,
  seed_acceptance P revision (PreparedExecution L heap g e (PhysicalExecuted (Some Undefined,r))) = None.
Proof. reflexivity. Qed.

Definition run_contextual ctxsrc handlesrc ps vs cs earlier input_slot later output_slot hops output_handle
    w index size_limit cf pf allowed l h place gb eb budget P e : option (context * prop) :=
  if recognize_revision_context ctxsrc then
    let initial := context_trace earlier empty_revision_state in
    match context_rows initial input_slot with
    | Some rows => match bounded_context rows with
      | Some C =>
          let run := run_prepared ps vs cs C w index size_limit cf pf allowed l h place gb eb budget P e in
          match seed_acceptance P (revision_slots initial input_slot) run with
          | Some seed => match execute_acceptance_trace handlesrc hops seed with
            | Some handles =>
                let final := context_trace later initial in
                match contextual_read final output_slot handles output_handle, context_rows final output_slot with
                | Some Q,Some final_rows => match bounded_context final_rows with
                  | Some C' => Some (C',Q) | None => None end
                | _,_ => None end
            | None => None end
          | None => None end
      | None => None end
    | None => None end
  else None.

Theorem contextual_prepared_sound : forall ctxsrc handlesrc ps vs cs earlier input_slot later output_slot hops output_handle
    w index size_limit cf pf allowed l h place gb eb budget P e C' Q,
  run_contextual ctxsrc handlesrc ps vs cs earlier input_slot later output_slot hops output_handle
    w index size_limit cf pf allowed l h place gb eb budget P e = Some (C',Q) ->
  forall M : model C', Q = P /\ holds (m_carrier C' M) (m_interp C' M) [] Q.
Proof.
  intros ctxsrc handlesrc ps vs cs earlier input_slot later output_slot hops output_handle
    w index size_limit cf pf allowed l h place gb eb budget P e C' Q E M.
  unfold run_contextual in E. destruct (recognize_revision_context ctxsrc) eqn:S; [|discriminate].
  set (initial := context_trace earlier empty_revision_state) in *.
  destruct (context_rows initial input_slot) as [rows|] eqn:R; [|discriminate].
  destruct (bounded_context rows) as [C|] eqn:C0; [|discriminate].
  set (run := run_prepared ps vs cs C w index size_limit cf pf allowed l h place gb eb budget P e) in *.
  destruct (seed_acceptance P (revision_slots initial input_slot) run) as [seed|] eqn:Seed; [|discriminate].
  destruct (execute_acceptance_trace handlesrc hops seed) as [handles|] eqn:H; [|discriminate].
  destruct (contextual_read (context_trace later initial) output_slot handles output_handle) as [q|] eqn:Read; [|discriminate].
  destruct (context_rows (context_trace later initial) output_slot) as [rs|] eqn:Rows; [|discriminate].
  destruct (bounded_context rs) as [C1|] eqn:C1'; [|discriminate]. inversion E; subst C1 q.
  apply seed_requires_acceptance in Seed as [L [heap [goal [ev [after [copy [retired [Run ->]]]]]]]].
  unfold execute_acceptance_trace in H. destruct (compile_acceptance_handles handlesrc) eqn:HS; [|discriminate].
  inversion H; subst handles.
  unfold context_rows in R.
  pose proof (contextual_read_same_rows (revision_slots initial input_slot) P hops later initial output_slot output_handle Q rows R Read)
    as [Same Equal].
  assert (rs = rows) by congruence. subst rs. assert (C = C') by congruence. subst C.
  unfold run in Run. pose proof (prepared_acceptance_refines ps vs cs C' M w index size_limit cf pf allowed l h place gb eb budget P e
    L heap goal ev after copy retired Run) as [_ [_ [_ [_ [_ [_ [_ [Sound _]]]]]]]].
  split; [exact Equal|now rewrite Equal].
Qed.

Theorem changed_context_header_refused : forall ctxsrc handlesrc ps vs cs earlier input_slot later output_slot hops output_handle
    w index size_limit cf pf allowed l h place gb eb budget P e,
  ctxsrc <> revision_context_source ->
  run_contextual ctxsrc handlesrc ps vs cs earlier input_slot later output_slot hops output_handle
    w index size_limit cf pf allowed l h place gb eb budget P e = None.
Proof.
  intros. unfold run_contextual. destruct (recognize_revision_context ctxsrc) eqn:R; [|reflexivity].
  apply revision_context_source_exact in R. contradiction.
Qed.
Theorem changed_handle_header_refused : forall ctxsrc handlesrc ps vs cs earlier input_slot later output_slot hops output_handle
    w index size_limit cf pf allowed l h place gb eb budget P e,
  handlesrc <> acceptance_handle_source ->
  run_contextual ctxsrc handlesrc ps vs cs earlier input_slot later output_slot hops output_handle
    w index size_limit cf pf allowed l h place gb eb budget P e = None.
Proof.
  intros. unfold run_contextual. destruct (recognize_revision_context ctxsrc); [|reflexivity].
  destruct (context_rows (context_trace earlier empty_revision_state) input_slot) as [rows|]; [|reflexivity].
  destruct (bounded_context rows) as [C|]; [|reflexivity].
  destruct (seed_acceptance P _ _) as [hs|]; [|reflexivity].
  unfold execute_acceptance_trace. destruct (compile_acceptance_handles handlesrc) eqn:R; [|reflexivity].
  apply acceptance_handle_source_exact in R. contradiction.
Qed.
End PreparedPublication.
