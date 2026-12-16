(* Compose the pinned Box header's admitted method semantics with ownership
   and lifetime invariants over arbitrary invocation histories. Allocation
   and payload operations retain the external realization boundary documented
   in NativeBoxSource: no theorem below proves a host std::unique_ptr or T
   implementation. Logical tokens are never reused; a stale token cannot be
   made live again by a different allocation. *)
From Stdlib Require Import List Bool Arith Lia String.
From CppL Require Import NativeExecution NativeOwnedStorage NativeBoxSource.
Import ListNotations.
Local Open Scope nat_scope.
Module BoxHistory.

Definition live_slot {A} (s : memory A) i := exists p, slots s i = Some p.
Definition vacant_slot {A} (s : memory A) i := slots s i = None.
Definition invocation_domain {A} (s : memory A) (call : invocation A) : Prop :=
  match call with
  | CallMake i _ _ => vacant_slot s i
  | CallCopy i j _ | CallMove i j => live_slot s i /\ vacant_slot s j
  | CallCopyAssign i j _ | CallMoveAssign i j | CallEqual i j => live_slot s i /\ live_slot s j
  | CallDestroy i | CallDeref i | CallArrow i | CallGet i | CallPeek i => live_slot s i
  end.
Lemma owned_read_exists : forall A (s : memory A) i a,
  memory_wf s -> slots s i = Some (Some a) ->
  exists x, cells s a = Some x /\ read_owned s i = Some x.
Proof.
  intros A s i a W O. destruct (owner_has_cell W i a O) as [x X].
  exists x. split; [exact X|]. unfold read_owned. now rewrite O.
Qed.
Lemma live_vacant_distinct : forall A (s : memory A) i j,
  live_slot s i -> vacant_slot s j -> i <> j.
Proof. intros A s i j [p P] V E. subst j. unfold vacant_slot in V. congruence. Qed.

Definition normal_or_raised {S A} (r : outcome S A) : Prop :=
  (exists t x, r = Returned t x) \/ (exists t e, r = Raised t e).
Lemma returned_is_defined : forall S A (s : S) (x : A), normal_or_raised (Returned s x).
Proof. intros. left. eauto. Qed.
Lemma raised_is_defined : forall S A (s : S) (e : exception_kind),
  @normal_or_raised S A (Raised s e).
Proof. intros. right. eauto. Qed.
Lemma defined_not_undefined : forall S A (r : outcome S A),
  normal_or_raised r -> r <> Undefined /\ r <> Terminated.
Proof. intros S A r [[s [x ->]]|[s [e ->]]]; split; discriminate. Qed.

(* The admissible calling domain is about object lifetime, not success of
   execute_method. In particular reading a moved-from Box is in the domain
   and yields a checked exception rather than an invented payload. *)
Theorem domain_execution_defined : forall A eqb (s : memory A) call,
  memory_wf s -> invocation_domain s call -> normal_or_raised (execute_method eqb call s).
Proof.
  intros A eqb s call W D.
  destruct call as [i x f|i j f|i j f|i j|i j|i|i|i|i|i j|i];
    cbn [invocation_domain] in D.
  - unfold vacant_slot in D. unfold execute_method, empty_value_call, execute_method_raw,
      result_map, box_make, bind, pure. rewrite D. destruct f;
      [apply raised_is_defined|apply returned_is_defined].
  - destruct D as [[p P] V]. unfold vacant_slot in V.
    destruct p as [a|].
    + destruct (owned_read_exists A s i a W P) as [x [X R]].
      unfold execute_method, empty_value_call, slot_emptyb, slot_liveb.
      rewrite P,V. cbn [andb negb]. unfold execute_method_raw, result_map, box_copy, box_make, bind, pure.
      rewrite R,V. destruct f; [apply raised_is_defined|apply returned_is_defined].
    + rewrite (checked_box_copy_empty A eqb s i j f P V). apply raised_is_defined.
  - destruct D as [[p P] [q Q]]. destruct (Nat.eq_dec i j) as [E|N].
    + subst j. unfold execute_method, empty_value_call, slot_emptyb, slot_liveb.
      rewrite Nat.eqb_refl. cbn [negb andb]. unfold execute_method_raw, result_map, box_copy_assign, bind, pure.
      rewrite P,Nat.eqb_refl. apply returned_is_defined.
    + assert (B : Nat.eqb i j = false) by (apply Nat.eqb_neq; exact N).
      destruct p as [a|].
      * destruct (owned_read_exists A s i a W P) as [x [X R]].
        unfold execute_method, empty_value_call, slot_emptyb, slot_liveb.
        rewrite B,P,Q. cbn [negb andb]. unfold execute_method_raw, result_map, box_copy_assign, bind, pure.
        rewrite P,Q,B,R. destruct f; [apply raised_is_defined|apply returned_is_defined].
      * rewrite (checked_box_assign_empty A eqb s i j q f N P Q). apply raised_is_defined.
  - assert (N : i <> j) by exact (live_vacant_distinct A s i j (proj1 D) (proj2 D)).
    apply Nat.eqb_neq in N. destruct D as [[p P] V]. unfold vacant_slot in V.
    unfold execute_method, empty_value_call, execute_method_raw, result_map, no_throw, box_move, bind, pure.
    rewrite P,V,N. apply returned_is_defined.
  - destruct D as [[p P] [q Q]].
    unfold execute_method, empty_value_call, execute_method_raw, result_map, no_throw, box_move_assign, bind, pure.
    rewrite P,Q. destruct (Nat.eqb i j); apply returned_is_defined.
  - destruct D as [p P]. unfold execute_method, empty_value_call, execute_method_raw, result_map,
      no_throw, box_destroy, bind, pure. rewrite P. apply returned_is_defined.
  - destruct D as [[a|] P].
    + destruct (owned_read_exists A s i a W P) as [x [X R]].
      unfold execute_method, empty_value_call, slot_emptyb. rewrite P.
      unfold execute_method_raw, result_map, no_throw, reference_to, bind, pure.
      rewrite P,X. apply returned_is_defined.
    + rewrite (checked_box_deref_empty A eqb s i P). apply raised_is_defined.
  - destruct D as [[a|] P].
    + unfold execute_method, empty_value_call, slot_emptyb. rewrite P.
      unfold execute_method_raw, result_map, no_throw, box_arrow, bind, pure.
      rewrite P. apply returned_is_defined.
    + rewrite (checked_box_arrow_empty A eqb s i P). apply raised_is_defined.
  - destruct D as [[a|] P].
    + destruct (owned_read_exists A s i a W P) as [x [X R]].
      unfold execute_method, empty_value_call, slot_emptyb. rewrite P.
      unfold execute_method_raw, result_map, no_throw, reference_to, bind, pure.
      rewrite P,X. apply returned_is_defined.
    + rewrite (checked_box_get_empty A eqb s i P). apply raised_is_defined.
  - destruct D as [[[a|] P] [[b|] Q]].
    + destruct (owned_read_exists A s i a W P) as [x [X R]].
      destruct (owned_read_exists A s j b W Q) as [y [Y S]].
      unfold execute_method, empty_value_call, slot_emptyb, slot_liveb.
      rewrite P,Q. cbn [andb orb]. unfold execute_method_raw, result_map, box_equal, box_deref, bind, pure.
      rewrite R,S. apply returned_is_defined.
    + rewrite (checked_box_equal_empty_right A eqb s i j (Some a) P Q). apply raised_is_defined.
    + rewrite (checked_box_equal_empty_left A eqb s i j (Some b) P Q). apply raised_is_defined.
    + rewrite (checked_box_equal_empty_left A eqb s i j None P Q). apply raised_is_defined.
  - destruct D as [p P]. unfold execute_method, empty_value_call, execute_method_raw,
      result_map, no_throw, box_arrow, bind, pure. rewrite P. apply returned_is_defined.
Qed.

Lemma map_raised : forall S A B (f : A -> B) (c : computation S A) s t e,
  result_map f c s = Raised t e -> c s = Raised t e.
Proof.
  intros S A B f c s t e E. unfold result_map,bind,pure in E.
  destruct (c s); try discriminate. inversion E; reflexivity.
Qed.
Lemma noexcept_never_raised : forall S A (c : computation S A) s t e,
  no_throw c s <> Raised t e.
Proof. intros. unfold no_throw. destruct (c s); discriminate. Qed.
Lemma make_exception_atomic : forall A (s t : memory A) i x f e,
  box_make i x f s = Raised t e -> t = s.
Proof.
  intros A s t i x f e E. unfold box_make in E. destruct (slots s i); [discriminate|].
  destruct f; inversion E; reflexivity.
Qed.
Lemma copy_exception_atomic : forall A (s t : memory A) i j f e,
  box_copy i j f s = Raised t e -> t = s.
Proof.
  intros A s t i j f e E. unfold box_copy in E. destruct (read_owned s i); [|discriminate].
  eapply make_exception_atomic; eauto.
Qed.
Lemma equal_never_raised : forall A eqb (s t : memory A) i j e,
  box_equal eqb i j s <> Raised t e.
Proof.
  intros A eqb s t i j e. unfold box_equal,box_deref,bind,pure.
  destruct (read_owned s i), (read_owned s j); discriminate.
Qed.
Theorem method_exception_atomic : forall A eqb (s t : memory A) call e,
  execute_method eqb call s = Raised t e -> t = s.
Proof.
  intros A eqb s t call e E. unfold execute_method in E.
  destruct (empty_value_call s call); [inversion E; reflexivity|].
  destruct call; cbn [execute_method_raw] in E;
    try solve [exfalso; eapply noexcept_never_raised; exact E];
    apply map_raised in E.
  - eapply make_exception_atomic; eauto.
  - eapply copy_exception_atomic; eauto.
  - symmetry. eapply copy_assign_exception_unchanged; eauto.
  - exfalso. eapply equal_never_raised; exact E.
Qed.

(* A step may return or raise; the latter records an exception caught by the
   caller before the next invocation. Undefined behavior and termination
   have no following state and never become a successful history. *)
Inductive event := MethodReturned : method_result -> event | MethodRaised : exception_kind -> event.
Definition next {A} eqb (s : memory A) call : option (memory A * event) :=
  match execute_method eqb call s with
  | Returned t r => Some (t,MethodReturned r)
  | Raised t e => Some (t,MethodRaised e)
  | Undefined | Terminated => None end.
Fixpoint history {A} eqb (calls : list (invocation A)) (s : memory A) : option (memory A * list event) :=
  match calls with
  | [] => Some (s,[])
  | call::rest => match next eqb s call with
      | Some (t,e) => match history eqb rest t with
          | Some (u,es) => Some (u,e::es) | None => None end
      | None => None end
  end.
Theorem next_wf : forall A eqb (s t : memory A) call e,
  memory_wf s -> next eqb s call = Some (t,e) -> memory_wf t.
Proof.
  intros A eqb s t call e W E. unfold next in E.
  destruct (execute_method eqb call s) as [u r|u ex| |] eqn:R; try discriminate.
  - inversion E; subst. eapply every_box_method_preserves_wf; eauto.
  - inversion E; subst. apply method_exception_atomic in R. subst. exact W.
Qed.
Theorem domain_next : forall A eqb (s : memory A) call,
  memory_wf s -> invocation_domain s call -> exists t e, next eqb s call = Some (t,e).
Proof.
  intros A eqb s call W D. destruct (domain_execution_defined A eqb s call W D) as [[t [r R]]|[t [e R]]];
    unfold next; rewrite R; eauto.
Qed.
Theorem history_wf : forall A eqb calls (s t : memory A) es,
  memory_wf s -> history eqb calls s = Some (t,es) -> memory_wf t.
Proof.
  intros A eqb calls. induction calls as [|call rest IH]; intros s t es W E; cbn [history] in E.
  - inversion E; subst; exact W.
  - destruct (next eqb s call) as [[u e]|] eqn:N; [|discriminate].
    destruct (history eqb rest u) as [[v vs]|] eqn:H; [|discriminate].
    inversion E; subst. eapply IH; [eapply next_wf; eauto|exact H].
Qed.
Theorem history_append : forall A eqb (calls more : list (invocation A)) s,
  history eqb (calls++more) s =
  match history eqb calls s with
  | Some (t,es) => match history eqb more t with
      | Some (u,vs) => Some (u,es++vs) | None => None end
  | None => None end.
Proof.
  intros A eqb calls. induction calls as [|call rest IH]; intros more s; simpl.
  - destruct (history eqb more s) as [[t es]|]; reflexivity.
  - destruct (next eqb s call) as [[t e]|]; [|reflexivity]. rewrite IH.
    destruct (history eqb rest t) as [[u es]|]; [|reflexivity].
    destruct (history eqb more u) as [[v vs]|]; reflexivity.
Qed.
Theorem history_prefix : forall A eqb (prefix suffix : list (invocation A)) s t es,
  memory_wf s -> history eqb (prefix++suffix) s = Some (t,es) ->
  exists u xs ys, history eqb prefix s = Some (u,xs) /\ history eqb suffix u = Some (t,ys) /\
    es = xs++ys /\ memory_wf u.
Proof.
  intros A eqb prefix suffix s t es W E. rewrite history_append in E.
  destruct (history eqb prefix s) as [[u xs]|] eqn:P; [|discriminate].
  destruct (history eqb suffix u) as [[v ys]|] eqn:S; [|discriminate].
  inversion E; subst. exists u,xs,ys. split; [reflexivity|]. split; [exact S|].
  split; [reflexivity|]. eapply history_wf; eauto.
Qed.
Theorem history_count : forall A eqb (calls : list (invocation A)) s t es,
  history eqb calls s = Some (t,es) -> List.length es = List.length calls.
Proof.
  intros A eqb calls. induction calls as [|c rest IH]; intros s t es E; cbn [history] in E.
  - inversion E; reflexivity.
  - destruct (next eqb s c) as [[u e]|]; [|discriminate].
    destruct (history eqb rest u) as [[v vs]|] eqn:H; [|discriminate].
    inversion E; subst. simpl. f_equal. eapply IH; eauto.
Qed.

(* A logical allocation address cannot be recycled. This is the temporal
   part of the ownership contract: proving merely memory_wf at both ends
   would not rule out resurrection of a destroyed payload. *)
Definition advances {A} (s t : memory A) : Prop :=
  next_address s <= next_address t /\
  forall a, a < next_address s -> cells s a = None -> cells t a = None.
Lemma advances_refl : forall A (s : memory A), advances s s.
Proof. intros. split; auto. Qed.
Lemma advances_trans : forall A (s t u : memory A),
  advances s t -> advances t u -> advances s u.
Proof. intros A s t u [N D] [M E]. split; [lia|]. intros a B R. apply E; [lia|now apply D]. Qed.
Lemma drop_advances : forall A (s : memory A) i, advances s (drop s i).
Proof.
  intros A s i. split; [reflexivity|]. intros a B E.
  destruct (cells (drop s i) a) eqn:X; [|reflexivity].
  apply drop_cell_old in X. congruence.
Qed.
Lemma allocate_advances : forall A (s : memory A) i x, advances s (allocate s i x).
Proof.
  intros A s i x. split; [cbn [allocate next_address]; lia|]. intros a B E.
  rewrite allocate_cell_other; [exact E|lia].
Qed.
Lemma transfer_advances : forall A (s : memory A) i j p, advances s (transfer s i j p).
Proof. intros. split; [reflexivity|]. intros; assumption. Qed.
Lemma make_advances : forall A (s t : memory A) i x f,
  box_make i x f s = Returned t tt -> advances s t.
Proof.
  intros A s t i x f E. unfold box_make in E. destruct (slots s i),f; try discriminate.
  inversion E; subst. apply allocate_advances.
Qed.
Lemma copy_advances : forall A (s t : memory A) i j f,
  box_copy i j f s = Returned t tt -> advances s t.
Proof.
  intros A s t i j f E. unfold box_copy in E. destruct (read_owned s i); [|discriminate].
  eapply make_advances; eauto.
Qed.
Lemma copy_assign_advances : forall A (s t : memory A) i j f,
  box_copy_assign i j f s = Returned t tt -> advances s t.
Proof.
  intros A s t i j f E. unfold box_copy_assign in E.
  destruct (slots s i), (slots s j); try discriminate.
  destruct (Nat.eqb i j); [inversion E; subst; apply advances_refl|].
  destruct (read_owned s i),f; try discriminate. inversion E; subst.
  eapply advances_trans; [apply drop_advances|apply allocate_advances].
Qed.
Lemma move_advances : forall A (s t : memory A) i j,
  box_move i j s = Returned t tt -> advances s t.
Proof.
  intros A s t i j E. unfold box_move in E.
  destruct (slots s i), (slots s j); try discriminate.
  destruct (Nat.eqb i j); [discriminate|]. inversion E; subst. apply transfer_advances.
Qed.
Lemma move_assign_advances : forall A (s t : memory A) i j,
  box_move_assign i j s = Returned t tt -> advances s t.
Proof.
  intros A s t i j E. unfold box_move_assign in E.
  destruct (slots s i), (slots s j); try discriminate.
  destruct (Nat.eqb i j); [inversion E; subst; apply advances_refl|].
  inversion E; subst. eapply advances_trans; [apply drop_advances|apply transfer_advances].
Qed.
Lemma destroy_advances : forall A (s t : memory A) i,
  box_destroy i s = Returned t tt -> advances s t.
Proof. intros A s t i E. unfold box_destroy in E. destruct (slots s i); inversion E; subst; apply drop_advances. Qed.
Theorem method_advances : forall A eqb (s t : memory A) call r,
  execute_method eqb call s = Returned t r -> advances s t.
Proof.
  intros A eqb s t call r E. apply checked_box_success_refines_raw in E as [_ E].
  destruct call; cbn [execute_method_raw] in E;
    try (apply noexcept_returned in E); apply result_map_returned in E as [x [E _]].
  - destruct x. eapply make_advances; eauto.
  - destruct x. eapply copy_advances; eauto.
  - destruct x. eapply copy_assign_advances; eauto.
  - destruct x. eapply move_advances; eauto.
  - destruct x. eapply move_assign_advances; eauto.
  - destruct x. eapply destroy_advances; eauto.
  - apply reference_read_only in E. subst. apply advances_refl.
  - apply arrow_read_only in E. subst. apply advances_refl.
  - apply reference_read_only in E. subst. apply advances_refl.
  - apply box_equality_value in E as [a [b [_ [_ [S _]]]]]. subst. apply advances_refl.
  - apply arrow_read_only in E. subst. apply advances_refl.
Qed.
Theorem next_advances : forall A eqb (s t : memory A) call e,
  next eqb s call = Some (t,e) -> advances s t.
Proof.
  intros A eqb s t call e E. unfold next in E.
  destruct (execute_method eqb call s) as [u r|u ex| |] eqn:R; try discriminate.
  - inversion E; subst. eapply method_advances; eauto.
  - inversion E; subst. apply method_exception_atomic in R. subst. apply advances_refl.
Qed.
Theorem history_advances : forall A eqb (calls : list (invocation A)) s t es,
  history eqb calls s = Some (t,es) -> advances s t.
Proof.
  intros A eqb calls. induction calls as [|c rest IH]; intros s t es E; cbn [history] in E.
  - inversion E; subst. apply advances_refl.
  - destruct (next eqb s c) as [[u e]|] eqn:N; [|discriminate].
    destruct (history eqb rest u) as [[v vs]|] eqn:H; [|discriminate].
    inversion E; subst. eapply advances_trans; [eapply next_advances; eauto|eapply IH; eauto].
Qed.
Theorem destroyed_payload_never_returns : forall A eqb (s t : memory A) i a calls es,
  memory_wf s -> owns s i a ->
  history eqb calls (drop s i) = Some (t,es) ->
  dereference_pointer (Some a) t = Undefined.
Proof.
  intros A eqb s t i a calls es W O E.
  pose proof (owner_below_next A s i a W O) as B.
  pose proof (drop_cell_dead A s i a O) as D.
  destruct (history_advances A eqb calls (drop s i) t es E) as [_ T].
  unfold dereference_pointer. rewrite (T a B D). reflexivity.
Qed.

Definition execute_source_history {A} source eqb (calls : list (invocation A)) :=
  if admits_box_source source then history eqb calls empty_memory else None.
Theorem source_history_derived_invariants : forall A source eqb (calls : list (invocation A)) t es,
  execute_source_history source eqb calls = Some (t,es) ->
  source = box_header /\ memory_wf t /\ List.length es = List.length calls.
Proof.
  intros A source eqb calls t es E. unfold execute_source_history in E.
  destruct (admits_box_source source) eqn:S; [|discriminate].
  split; [now apply admitted_box_source_exact|]. split.
  - eapply history_wf; [apply empty_memory_wf|exact E].
  - eapply history_count; eauto.
Qed.
Theorem source_history_changed_refused : forall A source eqb (calls : list (invocation A)),
  source <> box_header -> execute_source_history source eqb calls = None.
Proof.
  intros A source eqb calls N. unfold execute_source_history.
  destruct (admits_box_source source) eqn:S; [|reflexivity].
  apply admitted_box_source_exact in S. contradiction.
Qed.

Example move_read_exception_then_reuse :
  match execute_source_history box_header Nat.eqb
    [CallMake 0 42 None;CallMove 0 1;CallGet 0;CallCopyAssign 1 0 None;CallGet 0] with
  | Some (_,es) => es = [MethodReturned VoidResult;MethodReturned VoidResult;
        MethodRaised InvalidBoxFailure;MethodReturned (OwnerReference 0);MethodReturned (ValueReference 1)]
  | None => False end.
Proof. reflexivity. Qed.
Example dead_slot_not_a_catchable_exception :
  execute_source_history box_header Nat.eqb [CallGet 0] = None.
Proof. reflexivity. Qed.
End BoxHistory.
