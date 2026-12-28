(* The stack alone suffices to locate a destructor. For this argument
   there is no need to identify the evaluator's callers with any grants:
   keep a witness to the stack discipline, and check every Apply against
   the closures in the actual links. Access permissions always use the
   original ghost of led. *)
From Stdlib Require Import List String Bool ZArith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxMachine NativeCxxSemantics NativeCxxInduction NativeKernelSourceDispatch NativeKernelProgram NativeUnrTarget
  NativeUnrMachine NativeUnrMarks NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform
  NativeUnrBufferJoin NativeUnrBufferEndpoint NativeUnrBufferStack NativeUnrBufferEnd NativeUnrBufferPush
  NativeUnrBufferInput NativeUnrBufferPrograms NativeUnrBufferTableScope NativeUnrBufferBindings
  NativeUnrBufferStatements NativeUnrBufferAccess NativeUnrBufferFactSource NativeUnrScope.
From CppL Require NativeUnrRun NativeUnrLibrary.
Import ListNotations.
Local Open Scope list_scope.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).

(* Project the stronger check back to the original interface as well. *)
Lemma list_test : forall A (p q : A -> bool) xs,
  Forall (fun x => p x = true -> q x = true) xs ->
  forallb p xs = true -> forallb q xs = true.
Proof.
  intros A p q xs Each Pass. apply forallb_forall. intros x I.
  exact (proj1 (Forall_forall _ _) Each x I (proj1 (forallb_forall _ _) Pass x I)).
Qed.

Lemma projected_number : forall i, @call_number with_closures unobserved i = true -> @call_number stack_only unobserved i = true.
Proof.
  intro i. unfold call_number. rewrite !include_all, !andb_true_r. cbn [inspect_code inspect_bodies with_closures stack_only].
  unfold tracing. cbn [records record_sizes unobserved]. rewrite !andb_false_r. intro H.
  apply andb_prop in H as [H _]. apply andb_prop in H as [N _]. rewrite N. reflexivity.
Qed.

Lemma checked_instructions : forall s, @instructions with_closures unobserved s = true ->
  @instructions stack_only unobserved s = true.
Proof.
  apply (stmt_cases
    (fun e => @numbers with_closures unobserved e = true -> @numbers stack_only unobserved e = true)
    (fun s => @instructions with_closures unobserved s = true -> @instructions stack_only unobserved s = true)
    (fun i => @init_ok with_closures unobserved i = true -> @init_ok stack_only unobserved i = true)
    (fun c => @condition_ok with_closures unobserved c = true -> @condition_ok stack_only unobserved c = true)).
  all: try solve [intros [o|] H; [exact H|reflexivity]].
  all: cbn [numbers instructions init_ok condition_ok tracking_updates proof_call_site reviewing_arguments paired unobserved exits record_exits andb]; intros;
    repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H as [? ?] end;
    repeat lazymatch goal with |- _ && _ = true => apply andb_true_intro; split end;
    first [reflexivity | assumption | apply projected_number; assumption | match goal with H : ?p -> ?q |- ?q => apply H; assumption end
      | match goal with H : forallb ?p ?xs = true |- forallb ?q ?xs = true =>
          apply (list_test _ p q xs); assumption end].
Qed.

Section Tracking.
Context {watch : monitor}.

Lemma closure_program : forall (r : traversal) sc s, @valid_scope r sc -> unmarked_locals s = true ->
  @instructions r watch s = true -> @block_scope r watch sc s.
Proof.
  intros r sc s Scope Plain Test.
  assert (LocalType : forall x t n env, In (x,t) (stmt_binders s) ->
    named_class (mk_classes marks) t = Some n ->
    match r with
    | Inspect _ | SelectProof _ | TraceAt _ _ _ | TraceExchange _ | TraceUpdates _ _ => sc = check_scope /\ n = "FrameBuffer"%string /\ exists c, local_type kernel_names sc env t = Some (RVec (RClass c))
    | WithoutCheck | ClientRegion => False end).
  { intros x t n env B Class.
    pose proof (proj1 (forallb_forall _ _) Plain (x,t) B) as E.
    cbn [snd] in E. rewrite Class in E. discriminate. }
  intros kind env Env.
  apply (@statements_scope r watch sc Scope (stmt_binders s) LocalType s (incl_refl _) Test); [exact Env|].
  intros. apply done_scope.
Qed.

End Tracking.

Lemma closure_block : forall (r : inspection) sc s, @checked_text with_closures unobserved s = true ->
  @block_scope r unobserved sc s.
Proof.
  intros r sc s Pass.
  change (unmarked_locals s && @instructions with_closures unobserved s = true) in Pass.
  apply andb_prop in Pass as [Plain Deep].
  assert (Test : @instructions r unobserved s = true).
  { destruct r as [[]]; [exact Deep|exact (checked_instructions _ Deep)]. }
  exact (closure_program r sc s ltac:(discriminate 1) Plain Test).
Qed.

Section Tracking.
Context {watch : monitor}.
Definition in_frames (r : traversal) x := exists G, @ordered r watch G x.
End Tracking.
Definition framed := in_frames with_closures.

Theorem applied : forall x, framed x ->
  @lambda_checked with_closures unobserved x /\ @lambda_checked stack_only unobserved x.
Proof.
  intros [c K s| |] [G H]; try exact (conj I I). destruct c; try exact (conj I I).
  destruct f as [self sc kind ps body env].
  destruct H as (_ & fresh & [A _] & _).
  inversion A as [self' sc' kind' ps' body' env' Test Links]; subst.
  exact (conj (conj A (closure_block with_closures sc body Test))
    (closure_block stack_only sc body Test)).
Qed.

Section Tracking.
Context {watch : monitor}.

Lemma entry_reviewed : forall x, in_frames with_closures x ->
  @scoped_body with_closures watch x.
Proof.
  intros x H. apply (@body_checked with_closures watch), (@libraries_checked with_closures watch).
  apply (@source_checked with_closures watch eq_refl (@captured_functions with_closures watch)).
  destruct x as [c K s| |]; try exact I. destruct c; try exact I.
  destruct f as [self sc kind ps body env].
  destruct H as (G & _ & fresh & [A _] & _).
  inversion A as [self' sc' kind' ps' body' env' Test Links]; subst.
  change (unmarked_locals body && @instructions with_closures watch body = true) in Test.
  apply andb_prop in Test as [Plain Deep].
  exact (conj A (closure_program with_closures sc body ltac:(discriminate 1) Plain Deep)).
Qed.

End Tracking.

Lemma entered_scoped : forall x, framed x -> @scoped_body with_closures unobserved x.
Proof. exact (@entry_reviewed unobserved). Qed.

(* The only entry premise that depends on a value is the bound on a
   receiver's grant. An Invoke pushes a Caller without touching the
   memory. Its frame proof needs just the continuation and the body. *)
Section Tracking.
Context {watch : monitor}.
Lemma in_frames_if : forall r E pick x e y, @reviewed_at r watch x -> in_frames r x -> @scoped_body r watch x ->
  NativeUnrMachine.step E enter open pick x = Some (e,y) -> in_frames r y.
Proof.
  intros r E pick x e y Clear H Body Step.
  destruct H as [G H].
  destruct x as [c K s|ex K s|o]; [destruct c| |discriminate].
  all: try solve [eexists;
    eapply (@forget_birth r watch _); eapply (@birth_if r watch); [exact Clear|exact H|first [exact I|exact Body]|exact Step]].
  cbn [NativeUnrMachine.step perform] in Step. injection Step as _ <-.
  destruct H as ((Stack & Rest) & fresh & (_ & _ & Call) & _).
  pose proof (@calling_rest r _ _ _ Call) as [_ Ret].
  exists G. apply (@running_closed r); [exact (conj (conj Ret Stack) Rest)|exact Body].
Qed.

End Tracking.

Section Ordinary.
Context {watch : observation}.
Lemma in_frames_step : forall r E pick x e y, in_frames r x -> @scoped_body r watch x ->
  NativeUnrMachine.step E enter open pick x = Some (e,y) -> in_frames r y.
Proof.
  intros r E pick x e y H Body Step.
  exact (@in_frames_if watch r E pick x e y (fun _ _ _ _ _ => I) H Body Step).
Qed.
End Ordinary.

Lemma framed_step : forall E pick x e y, framed x ->
  NativeUnrMachine.step E enter open pick x = Some (e,y) -> framed y.
Proof.
  intros E pick x e y H. exact (in_frames_step with_closures E pick x e y H (entered_scoped _ H)).
Qed.

Section Tracking.
Context {watch : observation}.
Theorem frames_from : forall r i, owed i -> @included r (symbol i) = true ->
  (forall x, in_frames r x -> @scoped_body r watch x) ->
  forall G d, led i G d -> in_frames r (snd d).
Proof.
  intros r i Ow InScope Body G d Run. induction Run as [sigma|G d a e d' Run IH Step].
  - eexists. exact (@begun_in r watch startable i Ow InScope).
  - unfold stepping, pace in Step.
    destruct (NativeUnrMachine.step _ _ _ _ _) as [[ev y]|] eqn:One; [|discriminate].
    injection Step as <- <-. exact (in_frames_step r _ _ _ _ _ IH (Body _ IH) One).
Qed.

End Tracking.

Theorem frames_along : forall i G d, owed i -> led i G d -> framed (snd d).
Proof. intros i G d Ow. exact (frames_from with_closures i Ow (include_all _ _) entered_scoped G d). Qed.

(* The argument comes from the current heap, even if an overloaded
   arrow was evaluated on the way to the field. Only a Load can
   produce the observation and the intervening stack is unchanged. *)
Theorem reserve_observed : forall i G sigma args k K s, owed i ->
  led i G (sigma, Running (Invoke 95 args k) K s) -> observed_in s args.
Proof.
  intros i G sigma args k K s Ow Run.
  destruct (@frames_from with_sizes with_closures i Ow (include_all _ _)
    (@entry_reviewed with_sizes) G _ Run) as (H & _ & src & (_ & _ & Call) & _ & Stored).
  pose proof (@calling_rest with_closures _ _ _ Call) as [Size _].
  exact (proj1 Stored args (proj1 (Size eq_refl eq_refl))).
Qed.

Theorem applied_along : forall i G d, owed i -> led i G d -> lambda_checked (snd d).
Proof. intros i G d Ow Run. exact (proj2 (applied _ (frames_along _ _ _ Ow Run))). Qed.

Theorem destructor_slot : forall i sigma G p k K s,
  owed i -> led i G (sigma, Running (Invoke 88 [RLoc p] k) K s) ->
  exists cl, lookup (root p) (memory s) = Some cl.
Proof.
  intros i sigma G p k K s Ow Run.
  destruct (frames_along _ _ _ Ow Run) as (H & (_ & A & _) & fresh & (_ & End & _) & _).
  exact (live_slot _ _ _ A (End eq_refl p eq_refl)).
Qed.

Theorem live_receivers : live_at_end.
Proof. intros i sigma G p k K s Ow _ Run _. exact (destructor_slot i sigma G p k K s Ow Run). Qed.

Theorem after_closures : stays -> m7 host.
Proof. exact (after_push live_receivers). Qed.

Definition data_sites := forall i G d, owed i -> NativeUnrKernelMembers.fit (environment i) ->
  led i G d -> history (next (store_at i)) G (snd d) ->
  client_check (next (store_at i)) G (snd d).

Theorem clients_from_data : data_sites -> client_sites.
Proof.
  intros Data i G d Ow Fit Run Prefix.
  exact (conj (applied_along i G d Ow Run) (Data i G d Ow Fit Run Prefix)).
Qed.

Theorem data_stays : data_sites -> reserve_origin -> stays.
Proof. intro Data. exact (clients_stay (clients_from_data Data)). Qed.

Theorem after_data : data_sites -> reserve_origin -> m7 host.
Proof. intros Data Origin. exact (after_closures (data_stays Data Origin)). Qed.

Theorem after_data_source : data_sites -> reserve_sites -> m7 host.
Proof. intro Data. exact (after_fact_source (clients_from_data Data)). Qed.
