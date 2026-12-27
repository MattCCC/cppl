(* A location supplied by an input projection retains its payload up to
   the actual Invoke, independently of the evaluation order of callers. *)
From Stdlib Require Import List String Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxSyntax NativeCxxLogic
  NativeCxxOperands NativeCxxParser NativeCxxTyping NativeCxxSemantics NativeKernelProgram NativeKernelEncoding
  NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrMarks
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferEndpoint NativeUnrBufferReview NativeUnrBufferStack
  NativeUnrBufferDefinitions NativeUnrBufferActive NativeUnrBufferVisible NativeUnrBufferLinks
  NativeUnrBufferPermissions NativeUnrBufferDistance NativeUnrBufferDirect
  NativeUnrBufferAccessSteps NativeUnrBufferAccessControl NativeUnrBufferAccessPrograms
  NativeUnrBufferAccessPlans NativeUnrBufferAccessPayload NativeUnrBufferAccessPayloadSites
  NativeUnrBufferAccessDispatch NativeUnrBufferAccessGrant NativeUnrBufferAccessMembers
  NativeUnrBufferAccessPayloadAssembly NativeUnrBufferAccessPayloadParent NativeUnrBufferAccessRange
  NativeUnrBufferAccessPayloadRows
  NativeUnrBufferLexical NativeUnrBufferOperandOrigin NativeUnrBufferCountOrigin.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrRun NativeUnrBufferWholeUses NativeUnrMarksSurvey.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Module W := NativeUnrBufferWholeUses.
Local Abbreviation marks := NativeUnrRun.kernel_marks.

Lemma only_argument : forall e still m (k : list rv -> L.prog rv),
  L.operands false [Text.operand_of e still m] k = L.sequel m (fun r => k [r]).
Proof. intros. unfold Text.operand_of. destruct (role_of e); reflexivity. Qed.

Section Push.
Context {refs : reference_policy}.
Variable z : O.ghost * drawing.
Variable path : path_edge.
#[local] Instance this_prefix : prefix_kind := FirstOn (Via path) z.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation runs := (delivers i a n).
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation known := (locals z i a check_scope).
Local Abbreviation input := (borrowed (slot i a)).

Lemma fact_binding : forall p env ls, slot i a p -> range_binding i a fact_type ["fact"] p env ls ->
  input_reference i ls "fact".
Proof.
  intros * [_ Part] (l & -> & Bound). destruct l as [t q|t q| | |]; try contradiction.
  - discriminate (proj1 Bound).
  - destruct Bound as [_ [_ [_ Eq]]]. subst q. exists p,t. exact (conj Part eq_refl).
Qed.

Lemma fact_operand : forall env, input_reference i env "fact" ->
  runs (evaluated check_scope env fact_term) input.
Proof.
  intros * (q & t & Part & At).
  assert (Bound : source_binding env "fact" q) by (exists t; now right).
  rewrite (proj1 (fact_argument _ _ _ Bound Part)). apply done_result.
  exact (slot_field _ _ q F_proposition Part).
Qed.

Lemma push_location : forall p q, handle i z p -> slot i a q ->
  runs (Text.marked_method kernel_layout kernel_tables marks
    "FrameBuffer" "push_back" (RLoc p) [RLoc q]) gives.
Proof.
  intros * Handle [Read Part] K k Catch Next s G sigma Try.
  change (NativeUnrBufferDistance.pending i a n G sigma (Running (Invoke 96 [RLoc p; RLoc q] k) K s)) in Try.
  pose proof Try as (Check & Ow & _ & _ & Run & _).
  refine (member_push (track:=Via path) z i a n 96 p (RLoc q) K k s (or_introl eq_refl)
    Handle Read _ Catch Next G sigma Try).
  exact (fun v Get => argument_payload _ _ _ _ _ _ _ _ Check Ow Run Part Get).
Qed.

Lemma push_selected : forall (P : place -> Prop) env obj e, known env ->
  W.direct check_scope obj = true -> W.member_use "push_back" [e] = true ->
  runs (evaluated check_scope env e) (borrowed P) ->
  (forall p q, handle i z p -> P q ->
    runs (Text.marked_method kernel_layout kernel_tables marks
      "FrameBuffer" "push_back" (RLoc p) [RLoc q]) gives) ->
  runs (evaluated check_scope env (ECall (EMember obj "push_back") [e])) gives.
Proof.
  intros * Known Direct Use Eval Push K k Catch Next.
  destruct (W.direct_value _ env _ Direct) as [Bad|(x & p & -> & Bound & Class & Get)].
  - unfold evaluated in Bad |- *. cbn [Text.eval]. unfold L.sequel. rewrite Bad. apply protect_fault.
  - unfold evaluated in Get |- *.
    rewrite (NativeUnrMarksSurvey.method_text _ _ _ _ _ _ _ _ _ _ _ _ Class),Get.
    unfold NativeUnrMarksSurvey.call_arguments.
    rewrite (W.stable_roles env [e] _ _ (W.member_kept _ _ env Use)).
    cbn [map]. rewrite only_argument. apply Eval; [exact Catch|].
    intros [v|q|q] Arg; try contradiction.
    exact (Push p q (local_handle _ _ _ _ _ _ _ Known Direct Bound) Arg K k Catch Next).
Qed.

Theorem input_push : forall env obj e, known env ->
  W.direct check_scope obj = true -> W.member_use "push_back" [e] = true ->
  runs (evaluated check_scope env e) input ->
  runs (evaluated check_scope env (ECall (EMember obj "push_back") [e])) gives.
Proof.
  intros * Known Direct Use Eval.
  exact (push_selected _ _ _ _ Known Direct Use Eval push_location).
Qed.
End Push.
