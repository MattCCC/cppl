(* The caller's clock at a commit. Retired objects and copies kept by
   earlier callers are covered too, even if they no longer occur in the
   current store. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeTypeAdmission NativeCxxSyntax NativeCxxValue
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeKernelObjects NativeKernelProgram
  NativeKernelEncoding KernelEntry NativeObligations NativeCxxTokens NativeKernelReachedTokens
  NativeKernelCallPoints NativeKernelLent NativeKernelLentPlaces NativeKernelLentCalls
  NativeKernelLentDefine NativeKernelLentCallers NativeUnrTarget NativeUnrMachine NativeUnrRun
  NativeUnrLentMachine NativeUnrContextPlace NativeSourceOctets NativeUnrHost NativeUnrScope NativeUnrHistory.
From CppL Require NativeKernelDefine NativeCxxCallPoints NativeKernelTokens NativeUnrCompose NativeKernelAdmittedContexts NativeUnrClosed.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* No token can be smuggled in a by-value Definition. *)
Local Ltac token_parts :=
  repeat first [assumption | apply under_free; intros; reflexivity
    | match goal with
      | |- value_under _ (VObj _ _) => apply under_obj
      | |- value_under _ (VAlt _ ?v) => change (value_under 0 v)
      | |- value_under _ (VVec _ (map _ _)) => apply under_vec; unfold values_under; rewrite Forall_map
      | |- Forall _ (_ :: _) => constructor
      | |- Forall _ [] => constructor
      | |- value_under _ (snd _) => cbn [snd]
      end].

Lemma type_free : forall T, value_under 0 (enc_type T).
Proof.
  induction T using raw_type_ind'; unfold enc_type; cbn [enc_type_node]; token_parts.
Qed.
Lemma term_free : forall t, value_under 0 (enc_term t).
Proof.
  induction t using native_term_ind'; unfold enc_term; cbn [enc_term_node];
    token_parts; apply type_free.
Qed.
Lemma definition_passes : forall x,
  argument_is (store_before x) (given_definition x) (definition_argument x) ->
  rv_under (next (store_before x)) (definition_argument x).
Proof.
  intros x A. destruct (definition_argument x) as [v|p|p]; [|exact I|exact I].
  specialize (A 0). cbn [read] in A. injection A as ->. apply under_zero.
  unfold given_definition, definition_object. token_parts.
  - apply Forall_forall. intros. apply type_free.
  - apply type_free.
  - apply term_free.
Qed.

(* The same step for a whole function, a kernel call and a call through
   the machine's Context adapter. No next-store premise. *)
Section ImportedTokens.
Context {basis : token_basis}.
Lemma resumes_from : forall run i args s d o t, initial_tokens basis <= next s ->
  keep_tokens run -> reached s ->
  rvs_under (next s) args -> run i args d s = Some o -> ends_on o t ->
  (reached t /\ @later no_imports s t) /\
  forall v, o = Returned t v -> @rv_under no_imports (next t) v.
Proof.
  intros run i args s d o t Bound Keeps R Args Eval End.
  pose proof (stores_at_clock _ Bound) as Stores.
  pose proof (conj R (le_n (next s))) as Start.
  pose proof (Keeps _ _ _ Args d s o (le_n _) (NativeCxxCallPoints.kept_under _ Stores s Start) Eval) as Keep.
  assert (Frame : later s t).
  { destruct o; try contradiction End; cbn [ends_on] in End; subst t; [exact (proj1 Keep)|exact Keep]. }
  pose proof (Nat.le_trans _ _ _ Bound (proj1 (proj2 Frame))) as Limit.
  split.
  - split; [exact (proj1 (NativeCxxCallPoints.kept_on _ Stores _ _ Start Frame))|].
    exact (conj (proj1 (state_at_clock t Limit) (proj1 Frame)) (proj2 Frame)).
  - intros v ->. assert (One : rvs_under (next t) [v]) by (constructor; [exact (proj2 Keep)|constructor]).
    exact (Forall_inv (proj1 (arguments_at_clock _ [v] Limit) One)).
Qed.
End ImportedTokens.

Lemma resumes : forall run i args s d o t, keep_tokens run -> reached s ->
  rvs_under (next s) args -> run i args d s = Some o -> ends_on o t ->
  reached t /\ later s t.
Proof.
  intros * Safe R Args Run End.
  exact (proj1 (@resumes_from no_imports _ _ _ _ _ _ _ (Nat.le_0_l _) Safe R Args Run End)).
Qed.

Definition fresh_for_history s t token :=
  next s <= token < next t /\
  forall earlier, reached earlier -> next earlier <= next s ->
    (forall a c, lookup a (memory earlier) = Some c -> carries token (contents c) = false) /\
    (forall p v, fetch (memory earlier) p = Some v -> carries token v = false).

Lemma under_interval : forall s t p h ds token, state_under t ->
  fetch (memory t) p = Some (under h (enc_context ds (Some token))) ->
  next s <= token -> fresh_for_history s t token.
Proof.
  intros s t p h ds token R F Lo. split.
  - split; [exact Lo|].
    pose proof (fetch_under _ _ _ _ F R) as C.
    apply (proj1 (@under_shared no_imports (next t) token)).
    apply under_obj in C. exact (Forall_inv (Forall_inv_tail C)).
  - intros u Ru Le.
    pose proof (proj1 (NativeKernelTokens.tokens_below_under _) (reached_below _ Ru)) as U.
    assert (No : forall v, value_under (next u) v -> carries token v = false).
    { intros v V. rewrite NativeKernelTokens.carries_same. destruct (mentions token v) eqn:Eq;
        [exact (False_rect _ (proj1 (Nat.lt_nge _ _) (V token Eq) (Nat.le_trans _ _ _ Le Lo)))|reflexivity]. }
    split; [intros a c L; exact (No _ (U _ _ L))|].
    intros q v Q. exact (No _ (fetch_under _ _ _ _ Q U)).
Qed.

Lemma history_interval : forall s t p h ds token, reached t ->
  fetch (memory t) p = Some (under h (enc_context ds (Some token))) ->
  next s <= token -> fresh_for_history s t token.
Proof.
  intros s t p h ds token R.
  exact (under_interval s t p h ds token
    (proj1 (NativeKernelTokens.tokens_below_under _) (reached_below _ R))).
Qed.

(* Lending does not change the depth at which the entry is called. *)
Lemma lent_level : forall beyond E i args d s,
  lent beyond (kernel E) i args d s = lent_kernel beyond E d i args d s.
Proof.
  intros beyond E i args d s. unfold lent_kernel, lent.
  generalize (loans (memory s) args), (map first_named args). clear args.
  intros ls. revert s. induction ls as [|[p v] ls IH]; intros s args; [reflexivity|].
  cbn [lend_all]. unfold lend. destruct (kept_under v); [|reflexivity].
  unfold with_cell. now rewrite IH.
Qed.

Definition revision_exit x g t :=
  reached t /\ next (store_before x) <= next t /\
  (forall h d token, fetch (memory t) (reached_by x g) =
     Some (under h (enc_context (context_definitions x ++ [d]) (Some token))) ->
     fresh_for_history (store_before x) t token) /\
  (forall h ds r, define_builds (context_definitions x) ->
     fetch (memory t) (reached_by x g) = Some (under h (enc_context ds r)) ->
     define_builds ds).

Lemma defined_history : forall beyond x g f k o t,
  reached (store_before x) -> lendable x g f -> f <> F_revision ->
  lent_define beyond x g k = Some o -> ends_on o t -> revision_exit x g t.
Proof.
  intros beyond x g f k o t R H Name Eval End.
  assert (Args : rvs_under (next (store_before x)) [RLoc (reached_by x g);definition_argument x]).
  { constructor; [exact I|]. constructor; [apply definition_passes; exact (proj1 (proj2 (proj2 (proj2 H))))|constructor]. }
  destruct (resumes _ define_point _ _ _ _ _ (lent_kernel_keeps beyond (host x) k) R Args Eval End) as [Rt (_ & Le & _)].
  split; [exact Rt|]. split; [exact Le|].
  destruct o as [u a|u e| |]; try contradiction End; cbn [ends_on] in End; subst u.
  - split.
    + intros h d token F. exact (history_interval _ _ _ _ _ _ Rt F
        (lent_revision_bound beyond x g f h k t a d token H Name Eval F)).
    + intros h ds r B F. destruct (lent_or_plain beyond x g f Name) as [L|(P & -> & Plain)].
      * exact (lent_define_builds beyond x g f k t a h ds r H L B Eval F).
      * destruct (Plain H) as [Ready Run]. rewrite Run in Eval. rewrite P in F.
        pose proof (kernel_at_level _ _ _ _ _ _ _ (Nat.max k (host_depth x)) Eval
          (Nat.le_max_l _ _) (Nat.le_max_r _ _)) as Deep.
        pose proof (plain_ends x k _ Ready Eval) as W.
        assert (First : h = F_definitions).
        { destruct W as (_ & M & _ & [(d & token & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Read & _)|(v & _ & _ & Read)]);
            rewrite F in Read; unfold context_before, under, enc_context in Read; congruence. }
        subst h. destruct x as [E low depth s b path cs rev id name Ps Result body arg].
        exact (builds_more (Extension E low (Nat.max k depth) s b path cs rev id name Ps Result body arg)
          t a ds r B (fun _ => Ready) Deep F).
  - assert (Unchanged : fetch (memory t) (reached_by x g) = Some (under f (context_before x))).
    { destruct (lent_or_plain beyond x g f Name) as [L|(P & -> & Plain)].
      - pose proof (lent_define_refines beyond x g f k H L) as W. rewrite Eval in W.
        exact (proj2 (proj2 (proj2 (proj2 W)))).
      - destruct (Plain H) as [Ready Run]. rewrite Run in Eval. rewrite P.
        exact (proj2 (proj2 (proj2 (proj2 (plain_ends x k _ Ready Eval))))). }
    split.
    + intros h d token F. rewrite Unchanged in F. apply some_same, same_revision in F as [_ Len].
      destruct (one_more _ _ Len).
    + intros h ds r B F. rewrite Unchanged in F. apply some_same, same_context in F.
      rewrite <- (NativeKernelAdmittedContexts.context_definitions_unique _ _ _ _ F). exact B.
Qed.

(* This is about the outer execution, after the automatic cell has
   been released. Refusal and unwinding also leave a reached store. *)
Theorem define_run_history : forall beyond x g f es o t,
  reached (store_before x) -> lendable x g f -> f <> F_revision ->
  runs (host x) kernel_enter kernel_open (define_start beyond x g) es (Stopped o) ->
  ends_on o t -> revision_exit x g t.
Proof.
  intros beyond x g f es o t R H Name Run End.
  destruct (define_evaluated beyond x g f H Name) as (d & a & Eval & W).
  assert (Good : match a with Returned _ _ => True | Raised _ e => storage_failure e = true | _ => False end).
  { unfold define_result in W. destruct (is_lent _ _), a; try exact I; try exact W; exact (proj1 W). }
  pose proof (lent_ends _ _ _ _ _ _ _ Eval Good) as Steps.
  destruct (leads_ends _ _ _ _ _ _ Steps _ _ Run) as [-> _].
  rewrite lent_level in Eval.
  exact (defined_history beyond (NativeUnrCompose.with_choice x (turn (choosing_as (host x))) d)
    g f d a t R H Name Eval End).
Qed.

(* The public entry and exit, on the host's own path. In particular,
   a caller need not supply any fact about the clock at an inner call. *)
Definition history_after i t :=
  match i with
  | Define x => revision_exit x None t
  | _ => reached t /\ next (store_at i) <= next t
  end.

(* The address stack, including the contents of every hidden cell,
   survives both return and unwind. A later bound may be needed for
   imported objects when the caller reset its clock. *)
Definition kept_frame s t :=
  next s <= next t /\ NativeCxxTokens.frame (memory t) = NativeCxxTokens.frame (memory s) /\
  forall n, next t <= n -> heap_under n (memory s) -> heap_under n (memory t).

Lemma passed_frame : forall s t arg,
  NativeKernelDefine.passed (memory s) arg (memory t) -> next s <= next t -> kept_frame s t.
Proof.
  intros s t arg Pass Time. split; [exact Time|].
  destruct arg; cbn [NativeKernelDefine.passed] in Pass; try (rewrite Pass; now split).
  split; [exact (frame_assign _ _ _ _ _ Pass)|].
  intros n _ B. eapply heap_assign; [exact Pass|exact B|apply under_free; reflexivity].
Qed.

Lemma resume_frame : forall s t, reached s -> kept_frame s t -> reached t /\ next s <= next t.
Proof.
  intros s t R (Time & Cells & B).
  pose proof (reached_stores (next s)) as Stores.
  pose proof (conj R (le_n (next s))) as Start.
  apply (NativeCxxCallPoints.kept_on _ Stores s t Start). split; [|exact (conj Time Cells)].
  exact (B _ (le_n _) (heap_mono _ _ _ Time (NativeCxxCallPoints.kept_under _ Stores s Start))).
Qed.

Lemma resume_unchanged : forall s t, reached s -> memory t = memory s -> next s <= next t ->
  reached t /\ next s <= next t.
Proof.
  intros * R Same Le. exact (resume_frame _ _ R (passed_frame _ _ (RVal VUnit) Same Le)).
Qed.

Local Lemma gap_frame : forall x t,
  open_handed_over x (memory t) -> next (open_store x) <= next t -> kept_frame (open_store x) t.
Proof.
  intros * Pass Time. apply (passed_frame _ _ (open_definition_argument x)); [|exact Time].
  unfold open_handed_over in Pass. now destruct (open_definition_argument x).
Qed.

Lemma resume_gap : forall x t, reached (open_store x) ->
  open_handed_over x (memory t) -> next (open_store x) <= next t ->
  reached t /\ next (open_store x) <= next t.
Proof.
  intros * R Pass Le. exact (resume_frame _ _ R (gap_frame _ _ Pass Le)).
Qed.

Lemma nondefining_frame : forall i es o t, post i es o -> ends_on o t ->
  match i with Define _ => True | _ => kept_frame (store_at i) t end.
Proof.
  intros i es o t [_ Post] End.
  destruct i as [c im|x|c im|x]; [|exact I| |];
    destruct o; try contradiction End; cbn [ends_on] in End; subst t.
  - exact (passed_frame _ _ (RVal VUnit) (proj1 (proj2 (proj1 Post))) (proj1 (proj2 (proj2 (proj1 Post))))).
  - exact (passed_frame _ _ (RVal VUnit) (proj1 (proj1 (proj1 Post))) (proj1 (proj2 (proj1 (proj1 Post))))).
  - destruct Post as [Refused (_ & [Time _] & _)]. exact (passed_frame _ _ (RVal VUnit) (proj2 Refused) Time).
  - destruct Post as [Refused (_ & [Time _] & _)]. exact (passed_frame _ _ (RVal VUnit) (proj1 Refused) Time).
  - exact (gap_frame _ _ (proj1 (proj2 (proj1 Post))) (proj2 Post)).
  - exact (gap_frame _ _ (proj1 (proj2 (proj2 (proj1 Post)))) (proj2 Post)).
Qed.

Theorem observed_history : forall H, native_entry_contract H -> native_transition_simulation H ->
  forall i s es u o t, start H source_octets (symbol i) s -> observe_arguments H s = Some i ->
  NativeUnrTarget.path H s es u -> observe_exit H u = Some o -> ends_on o t ->
  reached (store_at i) -> history_after i t.
Proof.
  intros H Entries Steps i s es u o t Start Args Walk Exit End R.
  assert (Pub : symbol i = entry_point \/ symbol i = define_point) by (destruct i; cbn; auto).
  destruct (proj2 (proj1 (m7_from_local_rules H Entries Steps) _ Pub) s Start)
    as (j & Read & _ & _ & _ & Done). rewrite Args in Read. injection Read as <-.
  destruct (Done _ _ Walk) as [_ Post]. rewrite Exit in Post.
  pose proof (nondefining_frame _ _ _ _ (proj2 Post) End) as Preserved.
  destruct i as [c im|x|c im|x]; try exact (resume_frame _ _ R Preserved).
  destruct (proj2 (Entries _ Pub) _ Start) as (j & Read & _ & _ & Prior).
  rewrite Args in Read. injection Read as <-.
  destruct (finish_definition H Entries Steps x s es u o Start Args
    (from_ancestry H Entries Steps _ _ Prior) Walk Exit) as [Ready (turns & d & Eval)].
  set (y := NativeUnrCompose.with_choice x turns d) in *.
  assert (Run : lent_define kernel_beyond y None d = Some o).
  { change (lent kernel_beyond (kernel_at (host y) d) define_point
      [RLoc (context_place y);definition_argument y] d (store_before y) = Some o).
    rewrite (plain_define_is y _ _ _ Ready). exact Eval. }
  exact (defined_history kernel_beyond y None F_definitions d _ _ R Ready ltac:(discriminate) Run End).
Qed.

Corollary source_history : forall i s es u o t,
  start source_host source_octets (symbol i) s -> observe_arguments source_host s = Some i ->
  NativeUnrTarget.path source_host s es u -> observe_exit source_host u = Some o -> ends_on o t ->
  reached (store_at i) -> history_after i t.
Proof. exact (observed_history source_host NativeUnrClosed.entered_from_callers NativeUnrClosed.simulated). Qed.

Theorem middle_history : forall beyond x g f N global layout T functions above i args d s k e es o t,
  tables_at (next s) N global layout -> reached s -> Forall (passes_below (next s)) args ->
  calls_lent_define beyond x g N global layout T functions above i args d s k e ->
  define_builds (context_definitions x) ->
  fetch (memory (store_before x)) (reached_by x g) = Some (under f (context_before x)) ->
  argument_is (store_before x) (given_definition x) (definition_argument x) ->
  (forall p, definition_argument x = RMove p -> apart p (context_place x)) ->
  hosted x (context_before x) -> hosted x (given_definition x) -> f <> F_revision ->
  runs (host x) kernel_enter kernel_open (define_start beyond x g) es (Stopped o) ->
  ends_on o t -> revision_exit x g t.
Proof.
  intros beyond x g f N global layout T functions above i args d s k e es o t Free R A Call B F Arg Ap C D Name.
  exact (define_run_history beyond x g f es o t
    (proj1 (lent_middle_reached _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Free R A Call))
    (lent_middle_lendable _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Free R A Call B F Arg Ap C D) Name).
Qed.
