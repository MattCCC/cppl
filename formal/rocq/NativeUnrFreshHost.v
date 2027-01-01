(* The public entry observes the caller's original arguments. Before
   launching define, reserve the identities already held by the caller.
   After launch the captured machine runs unchanged, including the
   allocator, operand orders and unwinding. *)
From Stdlib Require Import List ZArith Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxLogic NativeCxxTokens NativeKernelEncoding NativeKernelReachedTokens
  NativeSourceOctets KernelEntry NativeObligations NativeUnrTarget NativeUnrMachine
  NativeKernelLent NativeKernelLentPlaces NativeKernelLentDefine NativeKernelLentCalls
  NativeUnrInPlace NativeUnrInPlaceHost NativeUnrScope NativeUnrHost NativeUnrClosed NativeUnrImportedHistory NativeUnrPublicationHistory.
From CppL Require NativeUnrHistory NativeUnrCompose NativeUnrRevisionHistory NativeKernelTokens
  NativeKernelDefinitionRefinement NativeKernelStackOwners NativeUnrBoundPublication NativeUnrInPlaceCalls.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Section Launch.
Variable H : semantics.
Variable starts : list (list N * list N) -> positive -> configuration H -> Prop.
Variable reserve : configuration H -> configuration H.
Definition at_launch : semantics :=
  Machine (configuration H) starts (observe_arguments H)
    (fun s => transition H (reserve s)) (observe_exit H).

Hypothesis fixed : forall s e u, transition H s e u -> reserve u = u.
Hypothesis exits : forall s, observe_exit H (reserve s) = observe_exit H s.

Lemma launch_paths : forall s es t, NativeUnrTarget.path at_launch s es t ->
  NativeUnrTarget.path H (reserve s) es (reserve t).
Proof.
  intros s es t Walk. induction Walk as [s|s u t e es Move Tail IH].
  - constructor.
  - rewrite (fixed (reserve s) _ _ Move) in IH. exact (More H (reserve s) u (reserve t) e es Move IH).
Qed.

(* Transfer the full universal path obligation, including progress on
   every prefix. The same argument applies to the two callable cuts. *)
Definition finishes G s (P : list event -> outcome state rv -> Prop) :=
  Acc (successor G) s /\
  forall es t, NativeUnrTarget.path G s es t ->
    Forall defined es /\
    match observe_exit G t with
    | None => exists u, successor G u t
    | Some o => (forall u, ~ successor G u t) /\ P es o
    end.

Lemma launch_transfer : forall s P (Q : list event -> outcome state rv -> Prop),
  finishes H (reserve s) P ->
  (forall es o, P es o -> Q es o) -> finishes at_launch s Q.
Proof.
  intros s P Q [Finite All] Post. split.
  - clear All. remember (reserve s) as u in Finite. revert s Hequ.
    induction Finite as [u Before IH]. intros s ->. constructor. intros t [e Move].
    exact (IH t (ex_intro _ e Move) t (eq_sym (fixed (reserve s) _ _ Move))).
  - intros es t Walk. destruct (All _ _ (launch_paths _ _ _ Walk)) as [Safe End]. split; [exact Safe|].
    assert (Exit : observe_exit H (reserve t) = observe_exit at_launch t)
      by exact (exits t).
    rewrite Exit in End. destruct (observe_exit at_launch t) as [o|]; [|exact End].
    exact (conj (proj1 End) (Post _ _ (proj2 End))).
Qed.

End Launch.

Section Entry.
Variable prior : list value.

Definition prepare i :=
  match i with Define x => Define (imported x prior) | _ => i end.

Definition ready (s : situation) :=
  match s with Entry d f i sigma => Entry d f (prepare i) sigma | _ => s end.

Definition fresh_host : semantics :=
  at_launch source_host begins ready.

Lemma prepare_owed : forall i, owed i -> owed (prepare i).
Proof.
  intros [|x| |] O; try exact O.
  split; [|exact (proj2 O)].
  exact (below_later _ _ _ (proj1 O) (proj1 (includes_tokens (store_before x) prior))).
Qed.

Lemma launch : forall f s, start source_host source_octets f s ->
  start source_host source_octets f (ready s).
Proof.
  intros f s S. destruct (beginnings _ _ S) as (i & sigma & -> & -> & O & M).
  pose proof (may_begin (prepare i) sigma (prepare_owed i O) ltac:(destruct i; exact M)) as Begin.
  destruct i; exact Begin.
Qed.

Lemma after_launch : forall s e u, moves s e u -> ready u = u.
Proof.
  intros [d f i sigma|d E sigma n x] e u Step.
  - destruct Step as [_ ->]. reflexivity.
  - destruct Step as (y & _ & ->). reflexivity.
Qed.

Lemma paths : forall s es t, NativeUnrTarget.path fresh_host s es t ->
  NativeUnrTarget.path source_host (ready s) es (ready t).
Proof. exact (launch_paths source_host begins ready after_launch). Qed.

Lemma transfer : forall s P (Q : list event -> outcome state rv -> Prop),
  finishes source_host (ready s) P ->
  (forall es o, P es o -> Q es o) -> finishes fresh_host s Q.
Proof.
  apply (launch_transfer source_host begins ready after_launch). intros []; reflexivity.
Qed.

Lemma post_original : forall i es o, post (prepare i) es o -> post i es o.
Proof.
  intros [c im|x|c im|z] es o P; try exact P.
  split; [exact (proj1 P)|]. destruct P as [_ W].
  pose proof (proj1 (includes_tokens (store_before x) prior)) as Le.
  destruct o as [t r|t e| |]; try contradiction W.
  - destruct W as [Time (M & Given & Result)].
    split; [exact (Nat.le_trans _ _ _ Le Time)|]. exists M. split; [exact Given|].
    destruct Result as [Good|Bad]; [|right; exact Bad].
    destruct Good as (d & rev & g & v & j & w & R & D & A & L & V & Mem & F & Bound).
    left. exists d, rev, g, v, j, w.
    exact (conj R (conj D (conj A (conj L (conj V (conj Mem (conj F (Nat.le_trans _ _ _ Le Bound)))))))).
  - destruct W as (Storage & Failure & Time & Rest).
    exact (conj Storage (conj Failure (conj (Nat.le_trans _ _ _ Le Time) Rest))).
Qed.

Theorem fresh_refined : m7 fresh_host.
Proof.
  destruct kernel_refined as (Ref & Checks & Gaps).
  split.
  - intros f Public. split; [exact (proj1 (Ref f Public))|].
    intros s Start. destruct (proj2 (Ref f Public) _ Start) as (i & Args & Sym & Rep & _).
    exists i. split; [exact Args|]. split; [exact Sym|]. split; [exact Rep|].
    destruct (proj2 (Ref f Public) _ (launch _ _ Start)) as (j & Read & _ & _ & Done).
    assert (Eq : j = prepare i).
    { destruct s; [injection Args as <-; now injection Read|discriminate]. }
    subst j. exact (transfer s _ _ Done (post_original i)).
  - split.
    + intros c im s Start Args Call.
      assert (Eq : ready s = s) by (destruct s; [injection Args as ->; reflexivity|discriminate]).
      apply (transfer s (callable_post c) _); [now rewrite Eq; apply (Checks c im s Start Args Call)|auto].
    + intros c im s Start Args Call.
      assert (Eq : ready s = s) by (destruct s; [injection Args as ->; reflexivity|discriminate]).
      eapply transfer; [rewrite Eq; exact (Gaps c im s Start Args Call)|auto].
Qed.

Lemma body_paths : forall s, ready s = s ->
  forall es t, NativeUnrTarget.path fresh_host s es t <-> NativeUnrTarget.path source_host s es t.
Proof.
  intros s Same. intros es t. split; intro Walk; revert Same.
  - induction Walk as [s|s u t e es Move Tail IH]; intros Equal; [constructor|].
    change (moves (ready s) e u) in Move. rewrite Equal in Move.
    eapply More; [exact Move|exact (IH (after_launch _ _ _ Move))].
  - induction Walk as [s|s u t e es Move Tail IH]; intros Equal; [constructor|].
    eapply More; [|exact (IH (after_launch _ _ _ Move))].
    change (moves (ready s) e u). now rewrite Equal.
Qed.

(* In particular no request index changes in a reached execution
   whose outstanding values are already accounted for. *)
Theorem unchanged : forall x s,
  observe_arguments source_host s = Some (Define x) ->
  reached (store_before x) -> values_under (next (store_before x)) prior ->
  forall es t, NativeUnrTarget.path fresh_host s es t <-> NativeUnrTarget.path source_host s es t.
Proof.
  intros x s Args R B.
  assert (Same : ready s = s).
  { destruct s as [d f i sigma|]; [injection Args as ->|discriminate].
    cbn [ready prepare]. unfold imported. rewrite (clock_unchanged _ _ R B).
    destruct x. reflexivity. }
  exact (body_paths s Same).
Qed.

Lemma live_exit : forall x s es u o t,
  start fresh_host source_octets define_point s ->
  observe_arguments fresh_host s = Some (Define x) ->
  NativeUnrTarget.path fresh_host s es u -> observe_exit fresh_host u = Some o -> ends_on o t ->
  later (bring_in (store_before x) prior) t /\ extends_well (imported x prior) (Some o).
Proof.
  intros x s es u o t Start Args Walk Exit At.
  pose (y := imported x prior).
  pose proof (launch _ _ Start) as Begin.
  assert (A : observe_arguments source_host (ready s) = Some (Define y)).
  { destruct s; [injection Args as ->; reflexivity|discriminate]. }
  assert (End : observe_exit source_host (ready u) = Some o).
  { destruct u; exact Exit. }
  destruct (proj2 (entered_from_callers _ (or_intror eq_refl)) _ Begin) as (i & Read & _ & _ & Prior).
  rewrite A in Read. injection Read as <-.
  destruct (NativeUnrHistory.finish_definition _ entered_from_callers simulated _ _ _ _ _ Begin A
    (NativeUnrHistory.from_ancestry _ entered_from_callers simulated _ _ Prior)
    (paths _ _ _ Walk) End) as [Ready (turns & k & Run)].
  set (z := NativeUnrCompose.with_choice y turns k) in *.
  destruct (includes_tokens (store_before x) prior) as (_ & Bound & _).
  assert (Pass : rvs_under (next (store_before z)) [RLoc (context_place z);definition_argument z]).
  { constructor; [exact I|]. constructor; [exact (NativeUnrRevisionHistory.definition_passes y
      (proj1 (proj2 (proj2 (proj2 Ready)))))|constructor]. }
  pose proof (kernel_keeps (host z) k _ _ _ Pass k (store_before z) _ (le_n _)
    (proj1 (NativeKernelTokens.tokens_below_under _) Bound) Run) as Kept.
  split.
  - destruct o; try contradiction At; cbn [ends_on] in At; subst t; [exact (proj1 Kept)|exact Kept].
  - pose proof (NativeKernelDefinitionRefinement.source_definition_refinement z Ready) as Result.
    now rewrite Run in Result.
Qed.

(* This includes heaps with shadowed cells. No age ordering of their
   addresses, provenance of the caller or bound on prior is needed. *)
Theorem issued_fresh : forall x s es u t,
  start fresh_host source_octets define_point s ->
  observe_arguments fresh_host s = Some (Define x) ->
  NativeUnrTarget.path fresh_host s es u -> observe_exit fresh_host u = Some (Returned t success) ->
  tokens_below t /\ store_objects t = store_objects (store_before x) /\
  exists d token, denoted x d /\
    fetch (memory t) (context_place x) = Some (enc_context (context_definitions x ++ [d]) (Some token)) /\
    next (bring_in (store_before x) prior) <= token < next t /\ earlier_than (store_before x) prior token.
Proof.
  intros x s es u t Start Args Walk Exit.
  destruct (live_exit x s es u _ t Start Args Walk Exit eq_refl) as [(Below & _ & Frame) Result].
  split; [exact (proj2 (NativeKernelTokens.tokens_below_under _) Below)|].
  split; [exact (NativeKernelTokens.frame_objects (bring_in (store_before x) prior) t Frame)|].
  destruct Result as (_ & M & _ & [(d & token & _ & _ & _ & _ & _ & D & _ & _ & _ & _ & F & Lo)|(e & Bad & _)]);
    [|discriminate].
  exists d, token. split; [exact D|]. split; [exact F|]. split; [|exact (reserved _ _ _ Lo)].
  split; [exact Lo|].
  pose proof (fetch_under _ _ _ _ F Below) as U. apply under_obj in U.
  exact (proj1 (under_shared _ _) (Forall_inv (Forall_inv_tail U))).
Qed.

(* The same reservation is computed on either side of the private
   field rename. Count every cell, including shadowed bindings. *)
Lemma renamed_clock : forall M N n p v f, fetch M p = Some v ->
  assign false M p (under f v) = Some N ->
  next (bring_in (State N n) prior) <= next (bring_in (State M n) prior).
Proof.
  intros M N n p v f Read Put.
  set (j := next (bring_in (State M n) prior)).
  apply least_clock.
  destruct (proj1 (least_clock (State M n) prior j) (le_n j)) as [Le All].
  split; [exact Le|].
  unfold incoming, values_under in *. apply Forall_app in All as [Heap Old].
  apply Forall_app. split; [|exact Old]. cbn [memory] in *.
  unfold fetch in Read. unfold assign in Put.
  destruct (lookup (root p) M) as [c|] eqn:L; [|discriminate].
  destruct (current p c); [|discriminate].
  destruct (path_set _ _ _) as [w|] eqn:W; [|discriminate]. injection Put as <-.
  pose proof (proj1 (Forall_forall _ _) Heap _ (NativeKernelStackOwners.present_owner _ _ _ L)) as Bound.
  pose proof (under_path_set _ _ _ _ _ W Bound (under_named _ f _ (under_path_get _ _ _ _ Read Bound))) as New.
  clearbody j. clear - Heap New. induction M as [|[a old] M IH]; [constructor|].
  cbn [update]. destruct (Nat.eqb (root p) a); constructor.
  - exact New.
  - exact (Forall_inv_tail Heap).
  - exact (Forall_inv Heap).
  - exact (IH (Forall_inv_tail Heap)).
Qed.

Lemma prepared_cell : forall x g f N, lendable x g f ->
  assign false (memory (store_before x)) (reached_by x g) (context_before x) = Some N ->
  imported (in_cell x g f N) prior = in_cell (imported x prior) g f N.
Proof.
  intros x g f N H Put.
  pose proof (proj1 (proj2 H)) as Read.
  set (p := reached_by x g) in *.
  set (M := memory (store_before x)) in *.
  assert (Clock : next (bring_in (State N (next (store_before x))) prior) =
                  next (bring_in (store_before x) prior)).
  { assert (Eq : State M (next (store_before x)) = store_before x)
      by (unfold M; now destruct (store_before x)).
    rewrite <- Eq at 2. apply Nat.le_antisymm.
    - exact (renamed_clock _ _ _ _ _ F_definitions Read Put).
    - pose proof (written_place _ _ _ _ _ Read (context_differs x f) Put) as Written.
      apply (renamed_clock _ _ _ _ _ f Written).
      rewrite (NativeUnrBoundPublication.overwrite _ _ _ _ _ Read (context_differs x f) Put).
      exact (same_write _ _ _ Read). }
  unfold imported, in_cell. cbn [store_before host host_low_byte_first host_depth context_cell
    context_path context_definitions context_revision given_id given_name given_parameters
    given_result given_body definition_argument next].
  destruct (bring_in (State N (next (store_before x))) prior) as [B n] eqn:E.
  cbn [next] in Clock. subst n.
  assert (B = N) by exact (f_equal memory (eq_sym E)). subst B. reflexivity.
Qed.

(* The resumed store includes both the temporary field rename and the
   write back. Neither operation exposes shadowed objects. *)
Lemma resumed_store : forall M p f o t,
  ends_on (resume kernel_beyond M p f o) t ->
  exists v h, ends_on o v /\ next t = next v /\ expose_field M p h (memory v) = Some (memory t).
Proof.
  intros M p f [v r|v e| |] t At; try contradiction At;
    unfold resume, finish_at in At; cbn zeta in At;
    destruct (expose_field _ _ _ _) as [B|] eqn:Write; try contradiction At;
    cbn [ends_on] in At; subst t; exists v; eexists;
    repeat first [split | reflexivity | exact Write].
Qed.

Lemma resumed_frame : forall x g f N s es u o t,
  lendable x g f ->
  assign false (memory (store_before x)) (reached_by x g) (context_before x) = Some N ->
  start fresh_host source_octets define_point s ->
  observe_arguments fresh_host s = Some (Define (in_cell x g f N)) ->
  NativeUnrTarget.path fresh_host s es u -> observe_exit fresh_host u = Some o ->
  ends_on (resume kernel_beyond (memory (store_before x)) (reached_by x g) f o) t ->
  later (bring_in (store_before x) prior) t /\ exists v, ends_on o v /\ next t = next v.
Proof.
  intros x g f N s es u o t H Put Begin Read Run End At.
  destruct (resumed_store _ _ _ _ _ At) as (v & h & Result & Clock & Write).
  split; [|exists v; now split].
  pose proof (proj1 (live_exit _ _ _ _ _ _ Begin Read Run End Result)) as Body.
  change (later (store_before (imported (in_cell x g f N) prior)) v) in Body.
  rewrite (prepared_cell _ _ _ _ H Put) in Body.
  destruct t as [B n]. cbn [memory next] in Clock, Write. subst n.
  refine (later_trans _ v _ _ (NativeUnrInPlaceCalls.field_later _ _ _ _ _ (proj1 Body) Write)).
  destruct Body as (Bound & Time & Frame).
  exact (conj Bound (conj Time (eq_trans Frame (frame_assign _ _ _ _ _ Put)))).
Qed.

(* Execute a versioned start with the original caller clock. All
   allocator failures and successful commits come from the very
   path observed on fresh_host. *)
Theorem fresh_in_cell : forall x g f N s es u o,
  lendable x g f ->
  assign false (memory (store_before x)) (reached_by x g) (context_before x) = Some N ->
  start fresh_host source_octets define_point s ->
  observe_arguments fresh_host s = Some (Define (in_cell x g f N)) ->
  NativeUnrTarget.path fresh_host s es u -> observe_exit fresh_host u = Some o ->
  in_place_exit (imported x prior) g f es o /\
  forall t, resume kernel_beyond (memory (store_before x)) (reached_by x g) f o = Returned t success ->
    exists d token, denoted x d /\
      fetch (memory t) (reached_by x g) =
        Some (under (renewed kernel_beyond f) (enc_context (context_definitions x ++ [d]) (Some token))) /\
      earlier_than (store_before x) prior token.
Proof.
  intros x g f N s es u o H Put Start Args Walk Exit.
  set (p := reached_by x g) in *.
  set (M := memory (store_before x)) in *.
  pose proof (prepared_cell _ _ _ _ H Put) as Eq.
  assert (A : observe_arguments source_host (ready s) = Some (Define (in_cell (imported x prior) g f N))).
  { rewrite <- Eq. destruct s; [injection Args as ->; reflexivity|discriminate]. }
  assert (End : observe_exit source_host (ready u) = Some o) by (destruct u; exact Exit).
  pose proof (observed_in_cell _ _ _ _ _ _ _ _ (imported_ready _ _ _ prior H) Put
    (launch _ _ Start) A (paths _ _ _ Walk) End) as Post.
  split; [exact Post|]. intros t Done. destruct Post as [W _].
  change (extends_in_place kernel_beyond (imported x prior) g f
    (Some (resume kernel_beyond M p f o))) in W. rewrite Done in W.
  destruct W as (_ & L & _ & [(d & token & _ & D & _ & _ & F & Lo)|(e & Bad & _)]); [|discriminate].
  exists d, token. exact (conj D (conj F (reserved _ _ _ Lo))).
Qed.

End Entry.

(* The next call need retain just one number. The external program
   can replace its heap, abandon old objects and supply arbitrary new
   ones, even on a clock that has gone backwards. Only the proof
   remembers the earlier values. *)
Definition watermark n := VShared (match n with O => None | S k => Some k end).
Definition session n extra := fresh_host (watermark n :: extra).

Definition exit_context x t :=
  match fetch (memory t) (context_place x) with Some v => [v] | None => [] end.

Inductive history : nat -> list value -> Prop :=
| Initial : history 0 []
| After n past extra x s es u o t :
    history n past ->
    start (session n extra) source_octets define_point s ->
    observe_arguments (session n extra) s = Some (Define x) ->
    NativeUnrTarget.path (session n extra) s es u -> observe_exit (session n extra) u = Some o ->
    ends_on o t ->
    history (next t) (exit_context x t ++ incoming (store_before x) extra ++ past).

Lemma remembers : forall s n past extra m,
  values_under n past -> next (bring_in s (watermark n :: extra)) <= m ->
  n <= m /\ next (bring_in s (extra ++ past)) <= m.
Proof.
  intros s n past extra m H Lo. apply least_clock in Lo as [Time All].
  unfold incoming, values_under in All. apply Forall_app in All as [Heap Old].
  pose proof (proj2 (exact_limit _ _) (Forall_inv Old)) as L.
  assert (Le : n <= m) by (destruct n; exact L).
  split; [exact Le|]. apply least_clock. split; [exact Time|]. unfold incoming, values_under.
  apply Forall_app. split; [exact Heap|]. apply Forall_app.
  exact (conj (Forall_inv_tail Old) (values_mono _ _ _ Le H)).
Qed.

Lemma history_bound : forall n past, history n past -> values_under n past.
Proof.
  intros n past H. induction H as [|n past extra x s es u o t H IH Start Args Walk Exit At].
  - constructor.
  - destruct (live_exit _ _ _ _ _ _ _ Start Args Walk Exit At) as [(Below & Time & _) _].
    destruct (remembers _ _ _ _ _ IH Time) as [_ B].
    apply least_clock in B as [_ Bound].
    unfold values_under. apply Forall_app. split.
    + unfold exit_context. destruct (fetch _ _) as [v|] eqn:F; [|constructor].
      constructor; [exact (fetch_under _ _ _ _ F Below)|constructor].
    + unfold incoming in *. now rewrite app_assoc in Bound.
Qed.

(* This includes every issued revision, recorded in its actual
   returned Context, and every previously supplied Acceptance. *)
Theorem session_fresh : forall n past extra x s es u t, history n past ->
  start (session n extra) source_octets define_point s ->
  observe_arguments (session n extra) s = Some (Define x) ->
  NativeUnrTarget.path (session n extra) s es u ->
  observe_exit (session n extra) u = Some (Returned t success) ->
  exists d token, denoted x d /\
    fetch (memory t) (context_place x) = Some (enc_context (context_definitions x ++ [d]) (Some token)) /\
    n <= token < next t /\ earlier_than (store_before x) (extra ++ past) token.
Proof.
  intros n past extra x s es u t H Start Args Walk Exit.
  destruct (issued_fresh _ _ _ _ _ _ Start Args Walk Exit) as (_ & _ & d & token & D & Read & [Lo Hi] & _).
  destruct (remembers _ _ _ _ _ (history_bound _ _ H) Lo) as [Le B].
  exists d, token. exact (conj D (conj Read (conj (conj Le Hi) (reserved _ _ _ B)))).
Qed.
