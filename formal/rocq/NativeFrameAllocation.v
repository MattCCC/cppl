(* Feed byte-size and ptrdiff constraints into the shared checker dispatch.
   No new logical rule: only the policy selecting storage for the two local
   vectors changes. The safety result includes resource refusal and exception
   paths. Actual platform allocator behavior remains a separate obligation. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear
  NativeBudget NativeExecution NativeContainers NativeStackExecution NativeCheckerFrames
  NativeAllocatorBridge NativeFrameSafety NativeValidatorSource NativeDepthChecker
  NativeConfiguredCheck NativeAcceptance NativeRecursiveLifetime NativePublicLifecycle
  NativeRecursiveValue.
From CppL Require Import NativeFrameProgram.
Import ListNotations.
Local Open Scope nat_scope.

Definition capacity_for {A} (v : vector_state A) := S (vector_size v).
Definition capacity_failure {A} abi (v : vector_state A) : option exception_kind :=
  if allocation_fitsb abi (capacity_for v) then None else Some AllocationFailure.
Definition abi_frame_policy locals_abi assumptions_abi :=
  mkPolicy (@capacity_for ty) (@capacity_failure ty locals_abi)
           (@capacity_for (prop*nat)) (@capacity_failure (prop*nat) assumptions_abi).
Theorem abi_frame_policy_valid : forall l h, frame_policy_valid (abi_frame_policy l h).
Proof. intros; split; intros; apply Nat.le_refl. Qed.
Lemma capacity_failure_success : forall A abi (v : vector_state A),
  capacity_failure abi v = None -> allocation_fits abi (capacity_for v).
Proof.
  intros A abi v E. unfold capacity_failure in E.
  destruct (allocation_fitsb abi (capacity_for v)) eqn:B; [now apply allocation_fits_exact|discriminate].
Qed.
Lemma abi_push_capacity : forall A abi (v w : vector_state A) x,
  allocation_fits abi (vector_capacity v) ->
  vector_push x (capacity_for v) (capacity_failure abi v) v = Returned w tt ->
  allocation_fits abi (vector_capacity w).
Proof.
  intros A abi v w x B E. unfold vector_push in E.
  destruct (capacity_failure abi v) eqn:F; [discriminate|].
  destruct (vector_size v <? vector_capacity v) eqn:C.
  - inversion E; subst w. exact B.
  - destruct (S (vector_size v) <=? capacity_for v); [|discriminate].
    inversion E; subst w. cbn [vector_append vector_capacity]. now apply capacity_failure_success.
Qed.
Lemma pop_capacity_unchanged : forall A (v w : vector_state A),
  vector_pop v = Returned w tt -> vector_capacity w = vector_capacity v.
Proof.
  intros A v w E. unfold vector_pop in E. destruct (vector_entries v); [discriminate|]. inversion E; reflexivity.
Qed.
Definition frame_bytes_ok l h s :=
  allocation_fits l (vector_capacity (frame_locals s)) /\
  allocation_fits h (vector_capacity (frame_assumptions s)).
Definition byte_outcome l h (r : option (outcome checker_stacks bool)) :=
  match r with Some (Returned s _) | Some (Raised s _) => frame_bytes_ok l h s | _ => True end.
Definition byte_action l h (f : frame_action) := forall s, frame_bytes_ok l h s -> byte_outcome l h (f s).
Lemma allocation_zero : forall abi, abi_valid abi -> allocation_fits abi 0.
Proof.
  intros a [_ [_ [_ [L U]]]]. unfold allocation_fits, allocation_bytes. simpl. repeat split; lia.
Qed.
Lemma empty_frame_bytes : forall l h, abi_valid l -> abi_valid h -> frame_bytes_ok l h empty_frames.
Proof. intros. split; apply allocation_zero; assumption. Qed.
Lemma bytes_guard : forall l h p, byte_action l h (frame_guard p).
Proof. intros l h p s B; exact B. Qed.
Lemma bytes_const : forall l h b, byte_action l h (frame_const b).
Proof. intros; apply bytes_guard. Qed.
Lemma bytes_exhausted : forall l h, byte_action l h frame_exhausted.
Proof. intros l h s B; exact I. Qed.
Lemma bytes_then : forall l h f g, byte_action l h f -> byte_action l h g -> byte_action l h (frame_then f g).
Proof.
  intros l h f g F G s B. specialize (F s B). unfold frame_then.
  destruct (f s) as [[t [|]|t ex| |]|]; simpl in F |- *; try exact F. now apply G.
Qed.
Lemma bytes_option : forall l h A (x : option A) f,
  (forall a, byte_action l h (f a)) -> byte_action l h (frame_option x f).
Proof. intros l h A [a|] f F; [apply F|apply bytes_const]. Qed.
Lemma bytes_local : forall l h T body, byte_action l h body ->
  byte_action l h (frame_with_local (abi_frame_policy l h) T body).
Proof.
  intros l h T body Safe [L H] [LB HB]. unfold frame_with_local.
  cbn [frame_locals frame_assumptions abi_frame_policy local_capacity local_failure] in *.
  destruct (vector_push T (capacity_for L) (capacity_failure l L) L) as [next []|next ex| |] eqn:P;
    try exact I.
  - assert (B : frame_bytes_ok l h (mkStacks next H)).
    { split; [eapply abi_push_capacity; eauto|exact HB]. }
    specialize (Safe _ B). destruct (body (mkStacks next H)) as [[after b|after ex| |]|];
      cbn [byte_outcome] in Safe |- *; try exact Safe.
    destruct Safe as [L' H']. destruct (vector_pop (frame_locals after)) as [last []|last ex| |] eqn:R;
      try exact I.
    + split; [cbn [frame_locals]; rewrite (pop_capacity_unchanged _ _ _ R); exact L'|exact H'].
    + unfold vector_pop in R. destruct (vector_entries (frame_locals after)); discriminate.
  - apply vector_push_exception_unchanged in P. subst next. split; assumption.
Qed.
Lemma bytes_assumption : forall l h A body, byte_action l h body ->
  byte_action l h (frame_with_assumption (abi_frame_policy l h) A body).
Proof.
  intros l h A body Safe [L H] [LB HB]. unfold frame_with_assumption.
  cbn [frame_locals frame_assumptions abi_frame_policy assumption_capacity assumption_failure] in *.
  destruct (vector_push (A,vector_size L) (capacity_for H) (capacity_failure h H) H)
    as [next []|next ex| |] eqn:P; try exact I.
  - assert (B : frame_bytes_ok l h (mkStacks L next)).
    { split; [exact LB|eapply abi_push_capacity; eauto]. }
    specialize (Safe _ B). destruct (body (mkStacks L next)) as [[after b|after ex| |]|];
      cbn [byte_outcome] in Safe |- *; try exact Safe.
    destruct Safe as [L' H']. destruct (vector_pop (frame_assumptions after)) as [last []|last ex| |] eqn:R;
      try exact I.
    + split; [exact L'|cbn [frame_assumptions]; rewrite (pop_capacity_unchanged _ _ _ R); exact H'].
    + unfold vector_pop in R. destruct (vector_entries (frame_assumptions after)); discriminate.
  - apply vector_push_exception_unchanged in P. subst next. split; assumption.
Qed.
Lemma bytes_hypothesis : forall l h m i P, byte_action l h (frame_hypothesis m i P).
Proof.
  intros l h m i P s B. unfold frame_hypothesis.
  destruct (i <? vector_size (frame_assumptions s)) eqn:E; [|exact B].
  apply Nat.ltb_lt in E. destruct (vector_lookup_defined _ _ _ E) as [[A n] R]. rewrite R.
  unfold hypothesis_outcome. destruct (checked_hypothesis m (vector_size (frame_locals s)) n A P); exact B.
Qed.
Lemma bytes_substitution : forall l h A (x : option A) f,
  (forall a, byte_action l h (f a)) -> byte_action l h (frame_substitution x f).
Proof. intros l h A [a|] f F; [apply F|intros s B; exact B]. Qed.
Lemma bytes_motive : forall l h validate T P,
  (forall Q, byte_action l h (validate Q)) ->
  byte_action l h (frame_motive_with (abi_frame_policy l h) validate T P).
Proof. intros. unfold frame_motive_with. apply bytes_local, H. Qed.
Lemma bytes_facts : forall l h validate rec,
  (forall P, byte_action l h (validate P)) -> (forall P e, byte_action l h (rec P e)) ->
  forall fs, byte_action l h (frame_facts_with validate rec fs).
Proof.
  intros l h validate rec V R fs. induction fs as [|[P e] fs IH]; cbn [frame_facts_with];
    repeat first [apply bytes_then | apply bytes_const | apply V | apply R | apply IH].
Qed.

Section BoundedDispatch.
Variables l h : allocation_abi.
Variable sig : nat -> option (list ty * ty).
Variable limit : nat.
Variable normal : term -> option term.
Variable arith_accept : list ty -> list prop -> prop -> certificate -> bool.
Variables m facts : nat.
Local Abbreviation policy := (abi_frame_policy l h).
Local Ltac solve_bytes IH V := repeat first
  [apply bytes_then | apply bytes_option; intro | apply bytes_substitution; intro | apply bytes_motive; [exact V]
  | apply bytes_local | apply bytes_assumption | apply bytes_facts; [exact V|intros; apply IH]
  | apply bytes_hypothesis | apply bytes_const | apply bytes_guard | apply V | apply IH].
Theorem dispatch_bytes : forall validate rec,
  (forall P, byte_action l h (validate P)) -> (forall P e, byte_action l h (rec P e)) ->
  forall P e, byte_action l h (frame_dispatch sig limit normal arith_accept m facts policy validate rec P e).
Proof.
  intros validate rec V IH P e.
  destruct e as [|T e1|Q e1 t|i|A e1|Q e1 e2|T a b M e1 e2|T c t f M e1 e2|fs cert|
                 e1 e2|Q e1 side|e1 side|Q e0 e1 e2|e1|T e1 e2|T t B e1|Q e1 e2|row ts|row ts];
    cbn [frame_dispatch dispatch_rules logical_frame_ops guard_constant guard_predicate guard_type guard_option guard_substitution guard_hypothesis scope_local scope_assumption scope_motive scope_facts sequence_action].
  - destruct P; solve_bytes IH V.
  - destruct P; solve_bytes IH V.
  - destruct Q; solve_bytes IH V.
  - solve_bytes IH V.
  - destruct P; solve_bytes IH V.
  - destruct Q; solve_bytes IH V.
  - solve_bytes IH V.
  - destruct T; solve_bytes IH V.
  - solve_bytes IH V.
  - destruct P; solve_bytes IH V.
  - destruct Q; solve_bytes IH V.
  - destruct P; solve_bytes IH V.
  - destruct Q; solve_bytes IH V.
  - solve_bytes IH V.
  - destruct P as [U a b|U Q|U Q|A B|A B|A B|]; try (solve [solve_bytes IH V]).
    destruct U as [w s|id obs|U n|F]; try (solve [solve_bytes IH V]). destruct s; solve_bytes IH V.
  - solve_bytes IH V.
  - destruct Q; solve_bytes IH V.
  - solve_bytes IH V.
  - solve_bytes IH V.
Qed.
Lemma validator_bytes : forall fuel P, byte_action l h (validator_run sig limit policy fuel P).
Proof.
  induction fuel as [|k IH]; intros P; [apply bytes_const|].
  destruct P; cbn [validator_run validate_rules logical_frame_ops guard_constant guard_predicate guard_type guard_option guard_substitution guard_hypothesis scope_local scope_assumption scope_motive scope_facts sequence_action]; repeat first [apply bytes_then | apply bytes_local | apply bytes_const | apply bytes_guard | apply IH].
Qed.
Theorem depth_bytes : forall fuel depth P e,
  byte_action l h (depth_under sig limit normal arith_accept m facts policy fuel depth P e).
Proof.
  induction fuel as [|k IH]; intros depth P e; cbn [depth_under]; destruct (depth <=? limit);
    try apply bytes_const.
  - apply bytes_exhausted.
  - apply dispatch_bytes; [intros Q; unfold validator_at; apply validator_bytes|intros Q proof; apply IH].
Qed.
Theorem public_bytes : forall fuel P e,
  abi_valid l -> abi_valid h -> byte_outcome l h (depth_public sig limit normal arith_accept m facts policy fuel P e).
Proof.
  intros fuel P e L H. unfold depth_public. apply bytes_then;
    [unfold validator_at; apply validator_bytes|apply depth_bytes|now apply empty_frame_bytes].
Qed.
End BoundedDispatch.

Definition resource_checked C L system_allowed l h P e :=
  configured_depth_check C L system_allowed (abi_frame_policy l h) P e.
Theorem resource_checked_safe : forall C L system_allowed l h P e,
  abi_valid l -> abi_valid h ->
  safe_frame_result empty_frames (resource_checked C L system_allowed l h P e) /\
  byte_outcome l h (resource_checked C L system_allowed l h P e).
Proof.
  intros C L system_allowed l h P e LV HV. split.
  - unfold resource_checked. apply configured_depth_check_safe, abi_frame_policy_valid.
  - unfold resource_checked,configured_depth_check. destruct (configured_depth_admitted L).
    + apply public_bytes; assumption.
    + apply empty_frame_bytes; assumption.
Qed.
Theorem resource_checked_sound : forall (C : context) (M : model C) L system_allowed l h P e after,
  abi_valid l -> abi_valid h -> (0 <= configured_steps L <= uint64_max)%Z ->
  resource_checked C L system_allowed l h P e = Some (Returned after true) ->
  holds (m_carrier C M) (m_interp C M) [] P /\ frame_bytes_ok l h after.
Proof.
  intros C M L system_allowed l h P e after LV HV B E. split.
  - eapply configured_depth_check_sound; [exact B|exact E].
  - pose proof (resource_checked_safe C L system_allowed l h P e LV HV) as [_ R]. now rewrite E in R.
Qed.
