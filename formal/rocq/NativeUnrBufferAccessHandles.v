(* The marked object is bracketed by the actual constructor and
   destructor. References preserve its identity. A span parameter
   obtains a distinct cell for the result of the conversion. *)
From Stdlib Require Import List Bool Arith ZArith Relations String.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelProgram NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrHost
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferEndpoint
  NativeUnrBufferSteps NativeUnrBufferDefinitions NativeUnrBufferActive
  NativeUnrBufferGuarded NativeUnrBufferUnwind NativeUnrBufferVisible
  NativeUnrBufferOrigins NativeUnrBufferWorld NativeUnrBufferDirect
  NativeUnrBufferLinks NativeUnrBufferPermissions NativeUnrBufferDistance NativeUnrBufferAccessSteps NativeUnrBufferAccessControl
  NativeUnrBufferAccessPrograms NativeUnrBufferAccessGrant
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxTyping NativeKernelEncoding NativeUnrBufferReview NativeUnrBufferProtection NativeUnrMarks NativeUnrBufferInput NativeUnrBufferCalls
  NativeUnrBufferAgreement NativeUnrBufferClosures NativeUnrBufferStructural NativeUnrBufferWholeStore
  NativeUnrBufferDecl NativeUnrBufferAccessMembers.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrRun NativeCxxLogic NativeUnrBufferWholeUses NativeUnrMarksSurvey.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Module W := NativeUnrBufferWholeUses.
Module Survey := NativeUnrMarksSurvey.

Section Handles.
Context {refs : reference_policy}.
Variable z : O.ghost * drawing.
Context {track : route}.
#[local] Instance this_prefix : prefix_kind := FirstPrefix z.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation safe := (protects i a n).
Local Abbreviation results := (permitted_value i a).
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation writes := (write_place i a).
Local Abbreviation runs := (delivers i a n).
Local Abbreviation caught := (NativeUnrBufferDistance.catches i a n).
Local Abbreviation held := (handle i z).

Lemma materialize : forall A v (body : place -> L.prog A) Q, results v ->
  (forall b k, ~ builds b v (body (at_cell b) (fun u => Leave (k u)))) ->
  (forall b, writes (at_cell b) -> runs (body (at_cell b)) Q) ->
  runs (L.with_cell v body) Q.
Proof.
  intros * Value Plain Body K k Catch Next. apply protect_ordinary; [exact Value|intro b; exact (Plain b k)|].
  intros b Right. apply Body; [exact Right|now apply catch_automatic|].
  intros u Good. apply protect_leave. exact (Next u Good).
Qed.

Lemma cleanup_result : forall p, held p ->
  runs (L.sequel (Text.call 88 [RLoc p]) (fun _ => L.done tt)) (fun _ => True).
Proof.
  intros p Object. eapply bind_result.
  - exact (member_result z i a n 88 p [] eq_refl Object (Forall_nil _) eq_refl).
  - intros. apply done_result. exact I.
Qed.

Lemma with_buffer : forall A cl (body : place -> L.prog A) Q,
  (forall b, held (at_cell b) -> runs (body (at_cell b)) Q) ->
  runs (Text.with_object kernel_tables marks (Some "FrameBuffer") (RVec (RClass cl))
    (VVec (RClass cl) []) body) Q.
Proof.
  intros * Body K k Catch Next. unfold Text.with_object.
  assert (Ctor : Text.constructor_of marks (Some "FrameBuffer") = Some 83%positive) by reflexivity.
  assert (Dtor : Text.destructor_of marks (Some "FrameBuffer") = Some 88%positive) by reflexivity.
  rewrite Ctor,Dtor. apply protect_begin; [apply O.every_leaf; [reflexivity|exact I]|].
  intros b Fresh.
  apply (constructor_result z i a n 83 (at_cell b) eq_refl eq_refl (or_introl Fresh));
    [now apply catch_automatic|].
  intros r [_ Handle]. apply destroying_result with (Q:=Q).
  - exact (cleanup_result _ Handle).
  - exact (Body b Handle).
  - now apply catch_automatic.
  - intros u Good. apply protect_leave. exact (Next u Good).
Qed.

Lemma buffer_declaration : forall sc env kind current x t init name k Q,
  named_class (mk_classes marks) t = Some name ->
  (name = "FrameBuffer" /\ exists cl, local_type kernel_names sc (Text.declared env) t = Some (RVec (RClass cl))) ->
  is_reference t = false -> init = INone \/ init = IBrace [] ->
  (forall b u, held (at_cell b) -> runs (k ((x,LObj u (at_cell b))::env)) Q) ->
  runs (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks
    sc kind current env (SDecl t x init) k) Q.
Proof.
  intros * Mark [-> [cl Ty]] Ref Init Body K ret Catch Next.
  rewrite (Survey.declaration_text _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mark Ref Init Ty).
  destruct Init as [->| ->]; apply with_buffer with (Q:=Q);
    [intros; now apply Body|exact Catch|exact Next|intros; now apply Body|exact Catch|exact Next].
Qed.

Lemma reference_parameter : forall sc code pos x tag formal p env k Q,
  W.matches_parameter sc code pos (W.Reference x tag) formal = true -> held p ->
  (held p -> runs (k ((x,LRef (RVec (RClass tag)) p)::env)) Q) ->
  runs (W.bind_at sc code pos formal p env k) Q.
Proof.
  intros * Form Handle Body K ret Catch Next. rewrite (W.reference_entry _ _ _ _ _ _ Form).
  apply protect_anchor. intro g. exact (Body Handle K ret Catch Next).
Qed.

Lemma span_parameter : forall sc code pos x formal p env k Q,
  W.matches_parameter sc code pos (W.Span x) formal = true -> held p ->
  (forall b, writes (at_cell b) -> runs (k ((x,LObj RSpan (at_cell b))::env)) Q) ->
  runs (W.bind_at sc code pos formal p env k) Q.
Proof.
  intros * Form Handle Body K ret Catch Next. rewrite (W.span_entry _ _ _ _ _ Form).
  apply (member_return z i a n 92 p [] eq_refl Handle (Forall_nil _) eq_refl); [exact Catch|].
  intros [v|q|q] [Value Plain]; [|apply protect_fault|apply protect_fault].
  apply materialize with (Q:=Q); [exact Value| |exact Body|exact Catch|exact Next].
  intros b k0 (cl & j & h & -> & _). exact Plain.
Qed.

Lemma direct_method : forall p m es args, held p -> W.member_use m es = true ->
  m <> "push_back" -> List.length args = List.length es -> Forall gives args ->
  runs (Text.marked_method kernel_layout kernel_tables marks "FrameBuffer" m (RLoc p) args) gives.
Proof.
  intros * Handle Use Plain Length Args.
  destruct (W.member_choice _ _ _ Use Length) as (j & Choices & Choose).
  unfold Text.marked_method. rewrite Choose. apply member_result; [|exact Handle|exact Args|].
  - destruct Choices as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]; reflexivity.
  - destruct (chosen_found _ _ _ _ _ Choose) as (mk & Mark & _ & Role).
    unfold pushing. rewrite Mark,Role. now apply String.eqb_neq.
Qed.

Lemma direct_index : forall p r, held p -> gives r ->
  runs (Text.marked_index kernel_layout kernel_tables marks "FrameBuffer" (RLoc p) r) gives.
Proof.
  intros * Handle R K k Catch Next. rewrite W.index_choice.
  exact (member_result z i a n 93 p [r] eq_refl Handle
    (Forall_cons r R (Forall_nil _)) eq_refl K k Catch Next).
Qed.
End Handles.
