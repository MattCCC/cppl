(* Complete-object automatic storage scopes. Construction is ordered and only
   successfully constructed objects are destroyed, in reverse order. The
   existing native outcome and ownership algebras define every operation. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeOwnedStorage NativeMemoryAccess
  NativeMemoryOperations NativeScopeCleanup.
Import ListNotations.

Module ObjectScopes.
Section Scope.
Context {A B : Type}.
Record construction := Construct {
  destination : nat;
  payload : A;
  layout : object_layout;
  allocation_failure : option exception_kind
}.
Definition construct (c : construction) : computation (laid_memory A) unit :=
  laid_make (destination c) (payload c) (layout c) (allocation_failure c).
Definition occupied (s : laid_memory A) i := slots (laid_heap s) i <> None.
Definition absent (s : laid_memory A) i := slots (laid_heap s) i = None.
Definition preserve_slot (i : nat) (s : laid_memory A) (o : outcome (laid_memory A) B) :=
  match o with Returned t _ | Raised t _ => slots (laid_heap t) i = slots (laid_heap s) i
  | _ => True end.
Definition preserve_value (i : nat) (s : laid_memory A) (o : outcome (laid_memory A) B) :=
  match o with Returned t _ | Raised t _ => read_owned (laid_heap t) i = read_owned (laid_heap s) i
  | _ => True end.
Definition finished_absent i (o : outcome (laid_memory A) B) :=
  match o with Returned t _ | Raised t _ => absent t i | _ => True end.
Definition safe (o : outcome (laid_memory A) B) :=
  match o with Returned t _ | Raised t _ => laid_wf t | Undefined => False | Terminated => True end.

Fixpoint with_objects (cs : list construction) (body : computation (laid_memory A) B)
    : computation (laid_memory A) B :=
  match cs with
  | [] => body
  | c::rest => bind (construct c)
      (fun _ => scoped (with_objects rest body) (laid_destroy (destination c)))
  end.

Lemma construct_returned_exact : forall c s t,
  construct c s = Returned t tt -> absent s (destination c) /\
  allocation_failure c = None /\ layout_fresh s (layout c) = true /\
  t = laid_allocate s (destination c) (payload c) (layout c).
Proof.
  intros c s t E. unfold construct, laid_make in E.
  destruct (slots (laid_heap s) (destination c)) eqn:S0; [discriminate|].
  destruct (allocation_failure c) eqn:F; [discriminate|].
  destruct (layout_fresh s (layout c)) eqn:L; [|discriminate].
  inversion E; subst t. repeat split; assumption || reflexivity.
Qed.
Lemma construct_raised_unchanged : forall c s t ex,
  construct c s = Raised t ex -> t = s /\ absent s (destination c) /\ allocation_failure c = Some ex.
Proof.
  intros c s t ex E. unfold construct, laid_make in E.
  destruct (slots (laid_heap s) (destination c)) eqn:S0; [discriminate|].
  destruct (allocation_failure c) as [e|] eqn:F.
  - inversion E; subst. repeat split; assumption || reflexivity.
  - destruct (layout_fresh s (layout c)); discriminate.
Qed.
Lemma construct_owns : forall c s t,
  construct c s = Returned t tt -> owns (laid_heap t) (destination c) (next_address (laid_heap s)).
Proof.
  intros c s t E. apply construct_returned_exact in E as [_ [_ [_ ->]]].
  apply allocate_owns.
Qed.
Lemma construct_other_slot : forall c s t i,
  construct c s = Returned t tt -> i <> destination c ->
  slots (laid_heap t) i = slots (laid_heap s) i.
Proof.
  intros c s t i E N. apply construct_returned_exact in E as [_ [_ [_ ->]]].
  cbn [laid_allocate laid_heap allocate slots]. now apply update_other.
Qed.
Lemma construct_other_value : forall c s t i,
  laid_wf s -> construct c s = Returned t tt -> i <> destination c ->
  read_owned (laid_heap t) i = read_owned (laid_heap s) i.
Proof.
  intros c s t i W E N. apply construct_returned_exact in E as [_ [_ [_ ->]]].
  cbn [laid_allocate laid_heap]. apply allocate_preserves_other_value; [exact (proj1 W)|exact N].
Qed.
Lemma construct_wf : forall c s t,
  laid_wf s -> construct c s = Returned t tt -> laid_wf t.
Proof.
  intros c s t W E. apply construct_returned_exact in E as [D [_ [F ->]]].
  apply laid_allocate_wf; assumption.
Qed.
Lemma destroy_slot_exact : forall s i t,
  laid_destroy i s = Returned t tt -> absent t i /\ t = laid_drop s i.
Proof.
  intros s i t E. unfold laid_destroy in E.
  destruct (slots (laid_heap s) i); [|discriminate]. inversion E; subst t.
  split; [apply drop_slot_same|reflexivity].
Qed.
Lemma destroy_other_slot : forall (s : laid_memory A) i j,
  j <> i -> slots (laid_heap (laid_drop s i)) j = slots (laid_heap s) j.
Proof. intros. apply ScopeCleanup.drop_other; assumption. Qed.
Lemma construct_refused_when_live : forall c s,
  occupied s (destination c) -> construct c s = Undefined.
Proof.
  intros c s H. unfold construct, laid_make, occupied in *.
  destruct (slots (laid_heap s) (destination c)); [reflexivity|contradiction].
Qed.
Lemma scope_construct_failure : forall c cs body s ex,
  construct c s = Raised s ex -> with_objects (c::cs) body s = Raised s ex.
Proof. intros. cbn [with_objects]; unfold bind. now rewrite H. Qed.
Lemma scope_construct_undefined : forall c cs body s,
  construct c s = Undefined -> with_objects (c::cs) body s = Undefined.
Proof. intros. cbn [with_objects]; unfold bind. now rewrite H. Qed.
Lemma scope_construct_success : forall c cs body s t,
  construct c s = Returned t tt ->
  with_objects (c::cs) body s = scoped (with_objects cs body) (laid_destroy (destination c)) t.
Proof. intros. cbn [with_objects]; unfold bind. now rewrite H. Qed.

(* This invariant is local to the body: every normally or exceptionally
   completed body retains the automatic owner in its slot. A body may mutate
   the payload. It cannot transfer or prematurely destroy that owner. *)
Definition body_retains (body : computation (laid_memory A) B) :=
  forall s i, preserve_slot i s (body s).
Definition body_safe (body : computation (laid_memory A) B) :=
  forall s, laid_wf s -> safe (body s).
Fixpoint construction_ready (cs : list construction) (s : laid_memory A) : Prop :=
  match cs with
  | [] => True
  | c::rest => absent s (destination c) /\
      (allocation_failure c = None -> layout_fresh s (layout c) = true /\
        construction_ready rest (laid_allocate s (destination c) (payload c) (layout c)))
  end.

Theorem untouched_slot_preserved : forall cs body s i,
  ~ In i (map destination cs) -> body_retains body ->
  preserve_slot i s (with_objects cs body s).
Proof.
  induction cs as [|c cs IH]; intros body s i N Body; [apply Body|].
  assert (Ne : i <> destination c) by (intro E; apply N; simpl; auto).
  assert (Rest : ~ In i (map destination cs)) by (intro I; apply N; simpl; auto).
  cbn [with_objects]; unfold bind. destruct (construct c s) as [t []|t ex| |] eqn:C; try exact I.
  - pose proof (IH body t i Rest Body) as P.
    pose proof (construct_other_slot c s t i C Ne) as Old.
    unfold scoped. destruct (with_objects cs body t) as [u v|u e| |] eqn:R; try exact I;
      cbn [preserve_slot] in P; unfold laid_destroy;
      destruct (slots (laid_heap u) (destination c)); try exact I;
      cbn [preserve_slot]; rewrite destroy_other_slot by exact Ne; congruence.
  - apply construct_raised_unchanged in C as [-> _]. reflexivity.
Qed.

Theorem scope_safe : forall cs body s,
  NoDup (map destination cs) -> body_retains body -> body_safe body ->
  laid_wf s -> construction_ready cs s -> safe (with_objects cs body s).
Proof.
  induction cs as [|c cs IH]; intros body s Unique Retains Safe W Ready.
  - apply Safe, W.
  - inversion Unique as [|? ? Fresh Rest]; subst. cbn [construction_ready] in Ready.
    destruct Ready as [Empty Ready]. cbn [with_objects]; unfold bind.
    unfold construct, laid_make. unfold absent in Empty. rewrite Empty.
    destruct (allocation_failure c) as [ex|] eqn:F; [exact W|].
    destruct (Ready eq_refl) as [Layout Next]. rewrite Layout.
    set (t := laid_allocate s (destination c) (payload c) (layout c)) in *.
    assert (WT : laid_wf t) by (unfold t; apply laid_allocate_wf; assumption).
    pose proof (IH body t Rest Retains Safe WT Next) as S0.
    pose proof (untouched_slot_preserved cs body t (destination c) Fresh Retains) as Slot.
    assert (Own : owns (laid_heap t) (destination c) (next_address (laid_heap s))) by (unfold t; apply allocate_owns).
    unfold scoped. destruct (with_objects cs body t) as [u v|u e| |] eqn:R;
      cbn [safe preserve_slot] in *; try exact S0.
    all: unfold laid_destroy; rewrite Slot; unfold owns in Own; rewrite Own;
      cbn [safe]; now apply laid_drop_wf.
Qed.

Theorem scope_releases_constructed : forall cs body s i,
  NoDup (map destination cs) -> In i (map destination cs) ->
  (forall j, In j (map destination cs) -> absent s j) -> body_retains body ->
  finished_absent i (with_objects cs body s).
Proof.
  induction cs as [|c cs IH]; intros body s i Unique Member Empty Retains; [contradiction|].
  inversion Unique as [|? ? Fresh Rest]; subst. simpl in Member.
  cbn [with_objects]; unfold bind. destruct (construct c s) as [t []|t ex| |] eqn:C; try exact I.
  - unfold scoped. destruct Member as [Same|Member].
    + subst i. destruct (with_objects cs body t) as [u v|u e| |]; try exact I;
      unfold laid_destroy; destruct (slots (laid_heap u) (destination c)); try exact I;
      cbn [finished_absent absent]; apply drop_slot_same.
    + assert (Ne : i <> destination c) by (intro E; subst i; contradiction).
      assert (EmptyT : forall j, In j (map destination cs) -> absent t j).
      { intros j J. unfold absent. rewrite (construct_other_slot c s t j C) by (intro E; subst j; contradiction).
        apply Empty. simpl. auto. }
      pose proof (IH body t i Rest Member EmptyT Retains) as Released.
      destruct (with_objects cs body t) as [u v|u e| |]; try exact I;
        unfold laid_destroy; destruct (slots (laid_heap u) (destination c)); try exact I;
        cbn [finished_absent] in *; unfold absent in *;
        rewrite destroy_other_slot by exact Ne; exact Released.
  - apply construct_raised_unchanged in C as [-> _]. cbn [finished_absent].
    apply Empty. simpl. exact Member.
Qed.

(* A constructor failing after prior successes is handled by the enclosing
   scope, so destruction is performed even during exception propagation. *)
Theorem inner_exception_unwinds_outer : forall c cs body s t u ex,
  construct c s = Returned t tt -> with_objects cs body t = Raised u ex ->
  occupied u (destination c) ->
  with_objects (c::cs) body s = Raised (laid_drop u (destination c)) ex.
Proof.
  intros c cs body s t u ex C E O. rewrite (scope_construct_success _ _ _ _ _ C).
  unfold scoped. rewrite E. unfold laid_destroy, occupied in *.
  destruct (slots (laid_heap u) (destination c)); [reflexivity|contradiction].
Qed.
(* The owner token of a successfully constructed outer object is invalidated
   after every normal or exceptional scope exit. Reusing the numerical byte
   address later does not give a new object the same provenance token. *)
Theorem scope_normal_invalidates_pointer : forall c cs body s t u final v p access,
  ~ In (destination c) (map destination cs) -> body_retains body ->
  construct c s = Returned t tt -> with_objects cs body t = Returned u v ->
  pointer_token p = next_address (laid_heap s) ->
  with_objects (c::cs) body s = Returned final v ->
  laid_read p access final = Undefined.
Proof.
  intros c cs body s t u final v p access Fresh Retains C E Token Run.
  pose proof (construct_owns _ _ _ C) as Own.
  pose proof (untouched_slot_preserved cs body t (destination c) Fresh Retains) as Slot.
  rewrite E in Slot. cbn [preserve_slot] in Slot.
  unfold owns in Own. rewrite Own in Slot.
  rewrite (scope_construct_success _ _ _ _ _ C) in Run. unfold scoped in Run.
  rewrite E in Run. unfold laid_destroy in Run. rewrite Slot in Run. inversion Run; subst final.
  apply laid_read_after_destroy_undefined. unfold owns. now rewrite Token.
Qed.
Theorem scope_exception_invalidates_pointer : forall c cs body s t u final ex p access,
  ~ In (destination c) (map destination cs) -> body_retains body ->
  construct c s = Returned t tt -> with_objects cs body t = Raised u ex ->
  pointer_token p = next_address (laid_heap s) ->
  with_objects (c::cs) body s = Raised final ex ->
  laid_read p access final = Undefined.
Proof.
  intros c cs body s t u final ex p access Fresh Retains C E Token Run.
  pose proof (construct_owns _ _ _ C) as Own.
  pose proof (untouched_slot_preserved cs body t (destination c) Fresh Retains) as Slot.
  rewrite E in Slot. cbn [preserve_slot] in Slot.
  unfold owns in Own. rewrite Own in Slot.
  rewrite (scope_construct_success _ _ _ _ _ C) in Run. unfold scoped in Run.
  rewrite E in Run. unfold laid_destroy in Run. rewrite Slot in Run. inversion Run; subst final.
  apply laid_read_after_destroy_undefined. unfold owns. now rewrite Token.
Qed.
End Scope.
End ObjectScopes.
