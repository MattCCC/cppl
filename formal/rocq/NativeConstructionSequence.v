(* Construction of an aggregate proceeds in its semantic initialization
   order (virtual bases, direct bases, members). Each successfully constructed
   subobject is registered for cleanup before the next constructor runs.
   The operations are computations, so constructor arguments and destructors
   may modify state or throw. Physical layout and actual implicit calls are
   supplied by a separate source correspondence. *)
From Stdlib Require Import List Bool Arith.
From CppL Require Import NativeExecution.
Import ListNotations.

Module ConstructionSequence.
Section Sequence.
Context {S : Type}.
Record component := Component {
  component_id : nat;
  initialize : computation S unit;
  finalize : computation S unit
}.

(* Each nested scope is entered only on a successful constructor return.
   A failed constructor never invokes its own destructor. Any subobjects it
   constructed internally must be unwound by that constructor's computation. *)
Fixpoint construct_scoped {A} (cs : list component) (body : computation S A)
    : computation S A :=
  match cs with
  | [] => body
  | c::rest => bind (initialize c) (fun _ => scoped (construct_scoped rest body) (finalize c))
  end.
Fixpoint initialize_all (cs : list component) : computation S unit :=
  match cs with
  | [] => pure tt
  | c::rest => bind (initialize c) (fun _ => initialize_all rest)
  end.
Fixpoint finalize_all (cs : list component) : computation S unit :=
  match cs with
  | [] => pure tt
  | c::rest => bind (finalize c) (fun _ => finalize_all rest)
  end.
(* For normal destructors, a relational trace records every invocation in
   order and binds it to the actual intermediate state. No skipped call can
   occur in this relation. *)
Inductive init_trace : list component -> S -> S -> Prop :=
| InitNil : forall s, init_trace [] s s
| InitCons : forall c cs s t u,
    initialize c s = Returned t tt -> init_trace cs t u -> init_trace (c::cs) s u.
Inductive fini_trace : list component -> S -> S -> Prop :=
| FiniNil : forall s, fini_trace [] s s
| FiniCons : forall c cs s t u,
    finalize c s = Returned t tt -> fini_trace cs t u -> fini_trace (c::cs) s u.

Theorem initialization_exact : forall cs s t,
  initialize_all cs s = Returned t tt <-> init_trace cs s t.
Proof.
  induction cs as [|c cs IH]; intros s t; split; intro H.
  - cbn [initialize_all pure] in H. inversion H; constructor.
  - inversion H; reflexivity.
  - cbn [initialize_all] in H. unfold bind in H.
    destruct (initialize c s) as [u []|u ex| |] eqn:E; try discriminate.
    econstructor; [exact E|apply IH; exact H].
  - inversion H as [|c' cs' s' u t' E R]; subst.
    cbn [initialize_all]; unfold bind. rewrite E. now apply IH.
Qed.
Theorem finalization_exact : forall cs s t,
  finalize_all cs s = Returned t tt <-> fini_trace cs s t.
Proof.
  induction cs as [|c cs IH]; intros s t; split; intro H.
  - cbn [finalize_all pure] in H. inversion H; constructor.
  - inversion H; reflexivity.
  - cbn [finalize_all] in H. unfold bind in H.
    destruct (finalize c s) as [u []|u ex| |] eqn:E; try discriminate.
    econstructor; [exact E|apply IH; exact H].
  - inversion H as [|c' cs' s' u t' E R]; subst.
    cbn [finalize_all]; unfold bind. rewrite E. now apply IH.
Qed.
Lemma fini_append : forall xs ys s t u,
  fini_trace xs s t -> fini_trace ys t u -> fini_trace (xs++ys) s u.
Proof.
  intros xs ys s t u R. induction R; intro Tail; simpl; [exact Tail|].
  econstructor; eauto.
Qed.
Lemma fini_split : forall xs ys s u,
  fini_trace (xs++ys) s u -> exists t, fini_trace xs s t /\ fini_trace ys t u.
Proof.
  induction xs as [|c xs IH]; intros ys s u R; simpl in R.
  - exists s. split; [constructor|exact R].
  - inversion R as [|c' rest s' t u' E Tail]; subst.
    destruct (IH _ _ _ Tail) as [v [First Last]]. exists v. split; [econstructor; eauto|exact Last].
Qed.
Lemma init_append : forall xs ys s t u,
  init_trace xs s t -> init_trace ys t u -> init_trace (xs++ys) s u.
Proof.
  intros xs ys s t u R. induction R; intro Tail; simpl; [exact Tail|].
  econstructor; eauto.
Qed.
Lemma init_split : forall xs ys s u,
  init_trace (xs++ys) s u -> exists t, init_trace xs s t /\ init_trace ys t u.
Proof.
  induction xs as [|c xs IH]; intros ys s u R; simpl in R.
  - exists s. split; [constructor|exact R].
  - inversion R as [|c' rest s' t u' E Tail]; subst.
    destruct (IH _ _ _ Tail) as [v [First Last]]. exists v. split; [econstructor; eauto|exact Last].
Qed.
Lemma fini_singleton : forall c s t,
  fini_trace [c] s t -> finalize c s = Returned t tt.
Proof.
  intros c s t R. apply finalization_exact in R.
  cbn [finalize_all] in R. unfold bind, pure in R.
  destruct (finalize c s) as [u []|u ex| |] eqn:E; try discriminate.
  inversion R; subst. reflexivity.
Qed.
Theorem nested_scope_composition : forall A xs ys (body : computation S A) s,
  construct_scoped (xs++ys) body s = construct_scoped xs (construct_scoped ys body) s.
Proof.
  intros A xs. induction xs as [|c xs IH]; intros ys body s; [reflexivity|].
  cbn [app construct_scoped]. unfold bind. destruct (initialize c s) as [t []|t ex| |]; try reflexivity.
  unfold scoped. now rewrite IH.
Qed.
Theorem constructor_failure_no_own_destructor : forall A c cs (body : computation S A) s t ex,
  initialize c s = Raised t ex -> construct_scoped (c::cs) body s = Raised t ex.
Proof. intros. cbn [construct_scoped]. unfold bind. now rewrite H. Qed.
Theorem constructor_undefined_not_refusal : forall A c cs (body : computation S A) s,
  initialize c s = Undefined -> construct_scoped (c::cs) body s = Undefined.
Proof. intros. cbn [construct_scoped]. unfold bind. now rewrite H. Qed.
Theorem body_runs_only_after_initialization : forall A cs (body : computation S A) s u v,
  construct_scoped cs body s = Returned u v -> exists t,
  init_trace cs s t /\ exists w, body t = Returned w v /\ fini_trace (rev cs) w u.
Proof.
  intros A cs. induction cs as [|c cs IH]; intros body s u v E.
  - exists s. split; [constructor|]. exists u. split; [exact E|constructor].
  - cbn [construct_scoped] in E. unfold bind in E. destruct (initialize c s) as [t []|t ex| |] eqn:C; try discriminate.
    apply scoped_returned in E as [w [Inner Last]].
    destruct (IH _ _ _ _ Inner) as [entry [Init [exit [Body Fini]]]].
    exists entry. split; [econstructor; eauto|]. exists exit. split; [exact Body|].
    simpl. eapply fini_append; [exact Fini|]. econstructor; [exact Last|constructor].
Qed.
Theorem normal_cleanup_reverse : forall A cs (body : computation S A) s t w u v,
  init_trace cs s t -> body t = Returned w v -> fini_trace (rev cs) w u ->
  construct_scoped cs body s = Returned u v.
Proof.
  intros A cs. induction cs as [|c cs IH]; intros body s t w u v Init Body Fini.
  - inversion Init; subst. inversion Fini; subst. exact Body.
  - inversion Init as [|c' cs' s' next t' First Rest]; subst.
    simpl in Fini. apply fini_split in Fini as [middle [Inner Last]].
    pose proof (fini_singleton _ _ _ Last) as D.
    cbn [construct_scoped]. unfold bind. rewrite First. unfold scoped.
    rewrite (IH body next t w middle v Rest Body Inner), D. reflexivity.
Qed.
Theorem exceptional_cleanup_reverse : forall A cs (body : computation S A) s t w u ex,
  init_trace cs s t -> body t = Raised w ex -> fini_trace (rev cs) w u ->
  construct_scoped cs body s = Raised u ex.
Proof.
  intros A cs. induction cs as [|c cs IH]; intros body s t w u ex Init Body Fini.
  - inversion Init; subst. inversion Fini; subst. exact Body.
  - inversion Init as [|c' cs' s' next t' First Rest]; subst.
    simpl in Fini. apply fini_split in Fini as [middle [Inner Last]].
    pose proof (fini_singleton _ _ _ Last) as D.
    cbn [construct_scoped]. unfold bind. rewrite First. unfold scoped.
    rewrite (IH body next t w middle ex Rest Body Inner), D. reflexivity.
Qed.
Theorem partial_construction_unwinds_prefix : forall A prefix c suffix (body : computation S A) s t w u ex,
  init_trace prefix s t -> initialize c t = Raised w ex -> fini_trace (rev prefix) w u ->
  construct_scoped (prefix++c::suffix) body s = Raised u ex.
Proof.
  intros. rewrite nested_scope_composition.
  eapply exceptional_cleanup_reverse; [exact H|eapply constructor_failure_no_own_destructor; exact H0|exact H1].
Qed.
Theorem double_exception_terminates : forall A c cs (body : computation S A) s t u w ex destructor_ex,
  initialize c s = Returned t tt -> construct_scoped cs body t = Raised u ex ->
  finalize c u = Raised w destructor_ex -> construct_scoped (c::cs) body s = Terminated.
Proof. intros. cbn [construct_scoped]. unfold bind. rewrite H. unfold scoped. now rewrite H0,H1. Qed.
Theorem destructor_failure_after_return : forall A c cs (body : computation S A) s t u w v ex,
  initialize c s = Returned t tt -> construct_scoped cs body t = Returned u v ->
  finalize c u = Raised w ex -> construct_scoped (c::cs) body s = Raised w ex.
Proof. intros. cbn [construct_scoped]. unfold bind. rewrite H. unfold scoped. now rewrite H0,H1. Qed.
End Sequence.
End ConstructionSequence.
