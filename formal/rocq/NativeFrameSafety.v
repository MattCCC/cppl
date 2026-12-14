(* Safety of the actual represented checker-frame evaluator, including all
   nineteen evidence constructors. Unlike frame_contract, which concerns
   successful/normal returns, this invariant also excludes Undefined and
   preserves the live vectors on exceptional exits. Allocation policies
   must choose a large enough capacity on successful growth; a failure is
   still an exception, not an undefined write. This is not a theorem about
   physical C++ storage or the compiler implementation. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import Syntax Typing Checker Certificate NativeExecution
  NativeContainers NativeStackExecution NativeCheckerFrames NativeConfiguredCheck
  NativeAcceptance NativeRecursiveLifetime NativePublicSource NativeRecursiveValue NativeLayoutInjectivity.
From CppL Require Import NativeFrameProgram.
Import ListNotations.
Local Open Scope nat_scope.

Definition frame_policy_valid (pol : frame_policy) : Prop :=
  (forall v, local_failure pol v = None -> vector_capacity v <= vector_size v ->
       S (vector_size v) <= local_capacity pol v) /\
  (forall v, assumption_failure pol v = None -> vector_capacity v <= vector_size v ->
       S (vector_size v) <= assumption_capacity pol v).
Theorem exact_growth_valid : frame_policy_valid exact_growth.
Proof. split; intros; apply Nat.le_refl. Qed.

Definition safe_frame_result s (r : option (outcome checker_stacks bool)) : Prop :=
  match r with
  | Some (Returned t _) => frames_wf t /\ same_frames s t
  | Some (Raised t _) => frames_wf t
  | Some Undefined => False
  | Some Terminated | None => True
  end.
Definition frame_safe (f : frame_action) := forall s, frames_wf s -> safe_frame_result s (f s).
Lemma safe_frame_no_undefined : forall f s,
  frame_safe f -> frames_wf s -> f s <> Some Undefined.
Proof. intros f s F W E. specialize (F s W). now rewrite E in F. Qed.
Lemma safe_frame_guard : forall p, frame_safe (frame_guard p).
Proof. intros p s W. unfold frame_guard. simpl. split; [exact W|split; reflexivity]. Qed.
Lemma safe_frame_const : forall b, frame_safe (frame_const b).
Proof. intros; apply safe_frame_guard. Qed.
Lemma safe_frame_exhausted : frame_safe frame_exhausted.
Proof. intros s W. exact I. Qed.
Lemma safe_frame_then : forall f g, frame_safe f -> frame_safe g -> frame_safe (frame_then f g).
Proof.
  intros f g F G s W. specialize (F s W). unfold frame_then.
  destruct (f s) as [[u [|]|u ex| |]|] eqn:E; simpl in F |- *; try exact F.
  destruct F as [Wu Same]. specialize (G u Wu).
  destruct (g u) as [[t b|t ex| |]|]; simpl in G |- *; try exact G.
  destruct G as [Wt Same']. split; [exact Wt|eapply same_frames_trans; eauto].
Qed.
Lemma safe_frame_option : forall A (x : option A) f,
  (forall a, frame_safe (f a)) -> frame_safe (frame_option x f).
Proof. intros A [a|] f F; [apply F|apply safe_frame_const]. Qed.

Lemma safe_frame_substitution : forall A (x : option A) f,
  (forall a, frame_safe (f a)) -> frame_safe (frame_substitution x f).
Proof. intros A [a|] f F; [apply F|]. intros s W. exact W. Qed.

Lemma vector_push_defined : forall A (v : vector_state A) x capacity failure,
  (failure = None -> vector_capacity v <= vector_size v -> S (vector_size v) <= capacity) ->
  vector_push x capacity failure v <> Undefined.
Proof.
  intros A v x capacity [ex|] H; unfold vector_push; [discriminate|].
  destruct (vector_size v <? vector_capacity v) eqn:B; [discriminate|].
  apply Nat.ltb_ge in B. specialize (H eq_refl B). apply Nat.leb_le in H.
  rewrite H. discriminate.
Qed.
Lemma vector_pop_nonempty : forall A (v : vector_state A),
  vector_values v <> [] -> exists u, vector_pop v = Returned u tt.
Proof.
  intros A v N. unfold vector_pop, vector_values in *.
  destruct (vector_entries v); [contradiction|eexists; reflexivity].
Qed.
Lemma vector_lookup_defined : forall A (v : vector_state A) i,
  i < vector_size v -> exists x, stack_lookup i v = Returned v x.
Proof.
  intros A v i B. unfold stack_lookup. assert (G : (i <? vector_size v) = true) by (apply Nat.ltb_lt; exact B).
  rewrite G. unfold vector_subscript.
  assert (L : vector_size v - 1 - i < length (vector_entries v)) by (unfold vector_size in *; lia).
  destruct (nth_error (vector_entries v) (vector_size v - 1 - i)) as [[stamp x]|] eqn:E.
  - exists x. reflexivity.
  - apply nth_error_None in E. lia.
Qed.

Lemma safe_frame_local : forall pol T body,
  frame_policy_valid pol -> frame_safe body -> frame_safe (frame_with_local pol T body).
Proof.
  intros pol T body [Policy _] Safe [L H] [WL WH].
  unfold frame_with_local. cbn [frame_locals frame_assumptions] in *.
  pose proof (@vector_push_defined ty L T (local_capacity pol L) (local_failure pol L) (Policy L)) as Def.
  destruct (vector_push T (local_capacity pol L) (local_failure pol L) L)
    as [next []|next ex| |] eqn:Push; try contradiction; try exact I.
  - assert (Wnext : vector_wf next) by (eapply vector_push_wf; eauto).
    specialize (Safe (mkStacks next H) ltac:(split; assumption)).
    destruct (body (mkStacks next H)) as [[after b|after ex| |]|] eqn:Run;
      cbn [safe_frame_result] in Safe |- *; try exact Safe.
    destruct Safe as [[WL' WH'] [LV HV]].
    unfold local_values, assumption_values in LV,HV. cbn [frame_locals frame_assumptions] in LV,HV,WL',WH'.
    pose proof (vector_push_values _ _ _ _ _ _ Push) as V.
    assert (E : vector_values (frame_locals after) = vector_values L ++ [T]) by congruence.
    destruct (vector_pop_snoc_total _ _ _ _ E) as [last Pop]. rewrite Pop.
    cbn [safe_frame_result]. split.
    + split; cbn [frame_locals frame_assumptions]; [exact (vector_pop_wf _ _ _ WL' Pop)|exact WH'].
    + unfold same_frames, local_values, assumption_values. cbn [frame_locals frame_assumptions].
      split; [rewrite (vector_pop_values _ _ _ Pop), E, stack_removelast_snoc; reflexivity|exact HV].
  - apply vector_push_exception_unchanged in Push. subst next. split; assumption.
Qed.
Lemma safe_frame_assumption : forall pol A body,
  frame_policy_valid pol -> frame_safe body -> frame_safe (frame_with_assumption pol A body).
Proof.
  intros pol A body [_ Policy] Safe [L H] [WL WH].
  unfold frame_with_assumption. cbn [frame_locals frame_assumptions] in *.
  pose proof (@vector_push_defined (prop * nat) H (A,vector_size L)
    (assumption_capacity pol H) (assumption_failure pol H) (Policy H)) as Def.
  destruct (vector_push (A,vector_size L) (assumption_capacity pol H) (assumption_failure pol H) H)
    as [next []|next ex| |] eqn:Push; try contradiction; try exact I.
  - assert (Wnext : vector_wf next) by (eapply vector_push_wf; eauto).
    specialize (Safe (mkStacks L next) ltac:(split; assumption)).
    destruct (body (mkStacks L next)) as [[after b|after ex| |]|] eqn:Run;
      cbn [safe_frame_result] in Safe |- *; try exact Safe.
    destruct Safe as [[WL' WH'] [LV HV]].
    unfold local_values, assumption_values in LV,HV. cbn [frame_locals frame_assumptions] in LV,HV,WL',WH'.
    pose proof (vector_push_values _ _ _ _ _ _ Push) as V.
    assert (E : vector_values (frame_assumptions after) = vector_values H ++ [(A,vector_size L)]) by congruence.
    destruct (vector_pop_snoc_total _ _ _ _ E) as [last Pop]. rewrite Pop.
    cbn [safe_frame_result]. split.
    + split; cbn [frame_locals frame_assumptions]; [exact WL'|exact (vector_pop_wf _ _ _ WH' Pop)].
    + unfold same_frames, local_values, assumption_values. cbn [frame_locals frame_assumptions].
      split; [exact LV|rewrite (vector_pop_values _ _ _ Pop), E, stack_removelast_snoc; reflexivity].
  - apply vector_push_exception_unchanged in Push. subst next. split; assumption.
Qed.
Lemma safe_frame_hypothesis : forall m i P, frame_safe (frame_hypothesis m i P).
Proof.
  intros m i P s W. unfold frame_hypothesis.
  destruct (i <? vector_size (frame_assumptions s)) eqn:B.
  - apply Nat.ltb_lt in B. destruct (vector_lookup_defined _ _ _ B) as [[A n] E]. rewrite E.
    unfold hypothesis_outcome. destruct (checked_hypothesis m (vector_size (frame_locals s)) n A P);
      cbn [safe_frame_result]; [split; [exact W|split; reflexivity]|exact W].
  - simpl. split; [exact W|split; reflexivity].
Qed.

Section FrameSafety.
Variable sig : nat -> option (list ty * ty).
Variable depth : nat.
Variable normal : term -> option term.
Variable arith_accept : list ty -> list prop -> prop -> certificate -> bool.
Variable m facts : nat.
Variable pol : frame_policy.
Hypothesis Policy : frame_policy_valid pol.

Lemma safe_frame_type : forall t T, frame_safe (frame_type sig depth t T).
Proof. intros; apply safe_frame_guard. Qed.
Theorem safe_frame_validate : forall fuel P, frame_safe (frame_validate sig depth pol fuel P).
Proof.
  induction fuel as [|k IH]; intros P; [apply safe_frame_exhausted|].
  destruct P; cbn [frame_validate]; repeat first
    [apply safe_frame_then | apply safe_frame_local; [exact Policy|]
    | apply safe_frame_type | apply safe_frame_const | apply IH].
Qed.
Lemma safe_frame_motive : forall fuel T P, frame_safe (frame_motive sig depth pol fuel T P).
Proof. intros. unfold frame_motive. apply safe_frame_local; [exact Policy|apply safe_frame_validate]. Qed.
Lemma safe_frame_facts_with : forall validate rec,
  (forall P, frame_safe (validate P)) -> (forall P e, frame_safe (rec P e)) ->
  forall fs, frame_safe (frame_facts_with validate rec fs).
Proof.
  intros validate rec V R fs. induction fs as [|[P e] fs IH]; cbn [frame_facts_with].
  - apply safe_frame_const.
  - repeat first [apply safe_frame_then | apply V | apply safe_frame_const | apply R | apply IH].
Qed.
Lemma safe_frame_facts : forall fuel rec,
  (forall P e, frame_safe (rec P e)) -> forall fs, frame_safe (frame_facts sig depth pol fuel rec fs).
Proof. intros. unfold frame_facts. apply safe_frame_facts_with; [apply safe_frame_validate|assumption]. Qed.
Lemma safe_frame_motive_with : forall validate T P,
  (forall Q, frame_safe (validate Q)) -> frame_safe (frame_motive_with pol validate T P).
Proof. intros. unfold frame_motive_with. apply safe_frame_local; [exact Policy|apply H]. Qed.
Local Ltac solve_dispatch_safe IH V := repeat first
  [apply safe_frame_then | apply safe_frame_option; intro | apply safe_frame_substitution; intro
  | apply safe_frame_motive_with; [exact V]
  | apply safe_frame_local; [exact Policy|] | apply safe_frame_assumption; [exact Policy|]
  | apply safe_frame_facts_with; [exact V|intros; apply IH]
  | apply safe_frame_hypothesis | apply safe_frame_const | apply safe_frame_type
  | apply safe_frame_guard | apply safe_frame_exhausted | apply V | apply IH].
Theorem safe_frame_dispatch : forall validate rec,
  (forall P, frame_safe (validate P)) -> (forall P e, frame_safe (rec P e)) ->
  forall P e, frame_safe (frame_dispatch sig depth normal arith_accept m facts pol validate rec P e).
Proof.
  intros validate rec V IH P e.
  destruct e as [|T e1|Q e1 t|i|A e1|Q e1 e2|T a b M e1 e2|T c t f M e1 e2|fs cert|
                 e1 e2|Q e1 side|e1 side|Q e0 e1 e2|e1|T e1 e2|T t B e1|Q e1 e2|row ts|row ts];
    cbn [frame_dispatch dispatch_rules logical_frame_ops guard_constant guard_predicate guard_type guard_option guard_substitution guard_hypothesis scope_local scope_assumption scope_motive scope_facts sequence_action].
  - destruct P; solve_dispatch_safe IH V.
  - destruct P; solve_dispatch_safe IH V.
  - destruct Q; solve_dispatch_safe IH V.
  - solve_dispatch_safe IH V.
  - destruct P; solve_dispatch_safe IH V.
  - destruct Q; solve_dispatch_safe IH V.
  - solve_dispatch_safe IH V.
  - destruct T; solve_dispatch_safe IH V.
  - solve_dispatch_safe IH V.
  - destruct P; solve_dispatch_safe IH V.
  - destruct Q; solve_dispatch_safe IH V.
  - destruct P; solve_dispatch_safe IH V.
  - destruct Q; solve_dispatch_safe IH V.
  - solve_dispatch_safe IH V.
  - destruct P as [U a b|U Q|U Q|A B|A B|A B|]; try (solve [solve_dispatch_safe IH V]).
    destruct U as [w s|id obs|U n|F]; try (solve [solve_dispatch_safe IH V]). destruct s; solve_dispatch_safe IH V.
  - solve_dispatch_safe IH V.
  - destruct Q; solve_dispatch_safe IH V.
  - solve_dispatch_safe IH V.
  - solve_dispatch_safe IH V.
Qed.
Theorem safe_frame_under : forall fuel P e,
  frame_safe (frame_under sig depth normal arith_accept m facts pol fuel P e).
Proof.
  induction fuel as [|k IH]; intros P e; [apply safe_frame_exhausted|].
  cbn [frame_under]. apply safe_frame_dispatch; [apply safe_frame_validate|exact IH].
Qed.
Theorem safe_frame_public : forall fuel P e,
  safe_frame_result empty_frames (frame_public sig depth normal arith_accept m facts pol fuel P e).
Proof.
  intros fuel P e. unfold frame_public. apply safe_frame_then; [apply safe_frame_validate|apply safe_frame_under|apply empty_frames_wf].
Qed.
End FrameSafety.

Theorem configured_frame_safe : forall C L system_allowed pol P e,
  frame_policy_valid pol -> safe_frame_result empty_frames (configured_frame_check C L system_allowed pol P e).
Proof.
  intros C L system_allowed pol P e V. unfold configured_frame_check.
  destruct (configured_depth_admitted L); [apply safe_frame_public; exact V|].
  simpl. split; [apply empty_frames_wf|split; reflexivity].
Qed.
Theorem configured_frame_no_undefined : forall C L system_allowed pol P e,
  frame_policy_valid pol -> configured_frame_check C L system_allowed pol P e <> Some Undefined.
Proof.
  intros C L system_allowed pol P e V E.
  pose proof (configured_frame_safe C L system_allowed pol P e V) as S. now rewrite E in S.
Qed.

(* Finite source execution in the represented checker, with the original
   catch and publication boundary. This theorem concerns admitted live
   caller objects and a valid allocation policy, not arbitrary C++ traces. *)
Lemma publish_acceptance_defined : forall budget goal h checked v,
  read_live_tree h goal = Some v -> checked <> Some Undefined ->
  publish_acceptance budget goal h checked <> Some Undefined.
Proof.
  intros budget goal h [[frames [|]|frames ex| |]|] v Live Safe;
    cbn [publish_acceptance]; try discriminate; try contradiction.
  - unfold publish_copy, checked_recursive_copy.
    apply live_read_exact in Live as [Root Tree].
    (* The checked copy starts from a present root and a readable tree. *)
    apply root_present_spec in Root.
    rewrite Root. unfold recursive_copy. rewrite Tree.
    destruct (bounded_allocate (recursive_next h) budget v); discriminate.
  - destruct ex; discriminate.
Qed.
Theorem configured_owned_no_undefined : forall C L system_allowed pol budget h goal evidence P e,
  frame_policy_valid pol -> read_live_tree h goal = Some (prop_layout P) ->
  read_live_tree h evidence = Some (evid_layout e) ->
  configured_owned_check C L system_allowed pol budget h goal evidence P e <> Some Undefined.
Proof.
  intros C L system_allowed pol budget h goal evidence P e V G E.
  unfold configured_owned_check. destruct (configured_depth_admitted L); [|discriminate].
  assert (B : live_matches h goal (prop_layout P) = true) by (apply live_matches_exact; exact G).
  assert (D : live_matches h evidence (evid_layout e) = true) by (apply live_matches_exact; exact E).
  rewrite B,D. simpl. eapply publish_acceptance_defined; [exact G|apply configured_frame_no_undefined; exact V].
Qed.
Theorem public_source_no_undefined : forall src C L system_allowed pol budget h goal evidence P e,
  frame_policy_valid pol -> read_live_tree h goal = Some (prop_layout P) ->
  read_live_tree h evidence = Some (evid_layout e) ->
  execute_public_source src C L system_allowed pol budget h goal evidence P e <> PublicExecuted (Some Undefined).
Proof.
  intros src C L system_allowed pol budget h goal evidence P e V G E Run.
  apply public_source_execution_exact in Run. symmetry in Run.
  eapply configured_owned_no_undefined; eauto.
Qed.
