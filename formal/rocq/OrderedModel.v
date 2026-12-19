(* A model for every ordered admission, including bodies which call earlier
   definitions. No fixed point is needed. Extend the interpretation exactly
   once per definition and prove earlier equations survive each extension. *)
From Stdlib Require Import List Bool Arith ZArith.
From CppL Require Import Syntax Semantics Typing Checker Normalize Certificate
  Linear Consistency EvidenceReplay NativeContextAdmission.
Import ListNotations.

Definition calls := nat -> list (val unit) -> val unit.
Definition zero_calls : calls := fun _ _ => VZ 0%Z.
Definition observations := trivial_interp (fun _ => None).
Definition interpret (f : calls) : interp unit := {|
  i_call := f;
  i_proj := i_proj unit observations;
  i_elem := i_elem unit observations;
  i_dom := i_dom unit observations
|}.

Lemma projection_closed : forall f id obs i v T,
  ty_ok (TValue id obs) = true -> dom unit (interpret f) (TValue id obs) v ->
  nth_error obs i = Some T -> dom unit (interpret f) T (i_proj unit (interpret f) (TValue id obs) i v).
Proof.
  intros f id obs i v T O _ N. cbn [interpret observations trivial_interp i_proj].
  rewrite N. change (dom unit observations T (inhabitant T)).
  apply inhabits. eapply ty_ok_observation; eauto.
Qed.

Lemma element_closed : forall f D X U v x,
  ty_ok D = true -> element_result D X = Some U -> dom unit (interpret f) D v ->
  dom unit (interpret f) X x -> dom unit (interpret f) U (i_elem unit (interpret f) D v x).
Proof.
  intros f D X U v x O E _ _. cbn [interpret observations trivial_interp i_elem].
  rewrite (element_result_output D X U E). change (dom unit observations U (inhabitant U)).
  apply inhabits. eapply element_result_ok; eauto.
Qed.

Lemma eval_dependencies : forall t rho f g,
  (forall d, In d (call_ids t) -> f d = g d) ->
  eval unit (interpret f) rho t = eval unit (interpret g) rho t.
Proof.
  induction t as [i|w s v|d ts IH|o w s ts IH|D i u IH|D u x IHu IHx|F b|o T ts IH]
    using term_ind'; intros rho f g A; cbn [eval call_ids interpret i_call i_proj i_elem] in *;
    try reflexivity.
  - rewrite (A d (or_introl eq_refl)). f_equal.
    apply map_ext_in. rewrite Forall_forall in IH. intros u M. apply IH; [exact M|].
    intros j J. apply A. right. apply in_flat_map. eauto.
  - f_equal. apply map_ext_in. rewrite Forall_forall in IH. intros u M. apply IH; [exact M|].
    intros j J. apply A. apply in_flat_map. eauto.
  (* The chosen observations return a fixed inhabitant. *)
  - f_equal. apply map_ext_in. rewrite Forall_forall in IH. intros u M. apply IH; [exact M|].
    intros j J. apply A. apply in_flat_map. eauto.
Qed.

Definition realizes ds (f : calls) :=
  forall d ps R b args, replay_sig ds d = Some (ps,R) -> replay_body ds d = Some b ->
    Forall2 (dom unit observations) ps args ->
    dom unit observations R (f d args) /\ f d args = eval unit (interpret f) (rev args) b.

Lemma call_closed : forall ds f, realizes ds f ->
  forall d ps R args, replay_sig ds d = Some (ps,R) ->
  Forall2 (dom unit (interpret f)) ps args -> dom unit (interpret f) R (f d args).
Proof.
  intros ds f H d ps R args S A.
  assert (exists b, replay_body ds d = Some b) as [b B].
  { unfold replay_body. unfold replay_sig in S.
    destruct (replay_lookup ds d) as [[key qs T b]|]; [eauto|discriminate]. }
  exact (proj1 (H d ps R b args S B A)).
Qed.

Definition extend_calls (f : calls) (key : nat) (body : term) : calls :=
  fun d args => if Nat.eqb d key then eval unit (interpret f) (rev args) body else f d args.

Lemma eval_earlier : forall ds key f b u G T rho,
  replay_lookup ds key = None -> type_of (replay_sig ds) G u = Some T ->
  eval unit (interpret f) rho u = eval unit (interpret (extend_calls f key b)) rho u.
Proof.
  intros ds key f b u G T rho Fresh Typed. apply eval_dependencies.
  intros d M. unfold extend_calls. destruct (Nat.eqb d key) eqn:E; [|reflexivity].
  apply Nat.eqb_eq in E. subst d.
  destruct (typed_call_resolved _ _ _ _ _ Typed M) as [ps [R S]].
  unfold replay_sig in S. rewrite Fresh in S. discriminate.
Qed.

Lemma realizes_step : forall ds key ps R b f,
  forallb (replay_def_ok ds) ds = true -> realizes ds f ->
  replay_lookup ds key = None -> replay_def_ok ds (ReplayDefinition key ps R b) = true ->
  realizes (ReplayDefinition key ps R b :: ds) (extend_calls f key b).
Proof.
  intros ds key ps R b f Valid H Fresh Good d qs T u args S B V.
  pose proof (context_define_success ds key ps R b (ds ++ [ReplayDefinition key ps R b])) as D.
  assert (type_of (replay_sig ds) (rev ps) b = Some R) as Typed.
  { unfold context_define in D. cbn [definition_id] in D. rewrite Fresh, Good in D.
    destruct (D eq_refl) as [_ [_ [_ [E _]]]]. exact E. }
  unfold replay_sig in S. unfold replay_body in B. cbn [replay_lookup] in S,B.
  unfold extend_calls at 1 2. destruct (Nat.eqb d key) eqn:E.
  - inversion S; inversion B; subst qs T u. split.
    + exact (type_sound (replay_sig ds) unit (interpret f) (projection_closed f)
        (element_closed f) (call_closed ds f H) b (rev ps) (rev args) R
        (forall2_rev _ _ _ _ _ V) Typed).
    + eapply eval_earlier; eauto.
  - change (replay_sig ds d = Some (qs,T)) in S.
    change (replay_body ds d = Some u) in B.
    destruct (H _ _ _ _ _ S B V) as [Ok Eq]. split; [exact Ok|].
    rewrite Eq. eapply eval_earlier; [exact Fresh|]. eapply replay_body_typed; eauto.
Qed.

Fixpoint meaning (ds : list replay_definition) : calls :=
  match ds with
  | [] => zero_calls
  | ReplayDefinition key _ _ b :: rest => extend_calls (meaning rest) key b
  end.

Theorem ordered_meaning : forall pending ds result,
  forallb (replay_def_ok ds) ds = true -> realizes ds (meaning ds) ->
  replay_admit ds pending = Some result -> realizes result (meaning result).
Proof.
  induction pending as [|[key ps R b] rest IH]; intros ds result V H A; cbn [replay_admit] in A.
  - rewrite V in A. inversion A; subst result. exact H.
  - destruct (replay_lookup ds key) eqn:F; [discriminate|].
    destruct (replay_def_ok ds (ReplayDefinition key ps R b)) eqn:G; [|discriminate].
    eapply IH; [| |exact A].
    + eapply fresh_admission_preserves_valid; eauto.
    + apply realizes_step; assumption.
Qed.

Definition admitted_context pending ds (A : replay_admit [] pending = Some ds) : context :=
  {| c_sig := replay_sig ds; c_body := replay_body ds;
     c_sig_ok := replay_signature_ok ds (replay_admit_valid _ _ _ A);
     c_body_typed := replay_body_typed ds (replay_admit_valid _ _ _ A) |}.

Definition ordered_model pending ds (A : replay_admit [] pending = Some ds) :
  model (admitted_context pending ds A).
Proof.
  assert (realizes ds (meaning ds)) as H.
  { apply (ordered_meaning pending [] ds); [reflexivity| |exact A]. intros d ps R b args S. discriminate S. }
  refine {| m_carrier := unit; m_interp := interpret (meaning ds);
            m_proj_ok := projection_closed _; m_elem_ok := element_closed _;
            m_call_ok := _ |}.
  - exact (call_closed ds _ H).
  - intros d ps R b args S B V. exact (proj2 (H d ps R b args S B V)).
Defined.

(* The full checker, on the actual admitted signature and bodies. *)
Theorem ordered_consistency : forall pending ds,
  replay_admit [] pending = Some ds -> forall e,
  check (replay_sig ds) (nf (replay_sig ds) (replay_body ds))
    certificate (lin_ok (replay_sig ds) (replay_body ds)) PFalse e = false.
Proof.
  intros pending ds A. exact (kernel_consistent _ (ordered_model pending ds A)).
Qed.

(* The native admission model stores its definitions in forward order. *)
Corollary native_ordered_consistency : forall pending ds,
  native_admit_sequence [] pending = Some ds -> forall e,
  check (replay_sig (rev ds)) (nf (replay_sig (rev ds)) (replay_body (rev ds)))
    certificate (lin_ok (replay_sig (rev ds)) (replay_body (rev ds))) PFalse e = false.
Proof.
  intros pending ds A.
  exact (ordered_consistency pending (rev ds) (native_empty_admission_refines_replay _ _ A)).
Qed.

Theorem ordered_literal_equality : forall pending ds,
  replay_admit [] pending = Some ds -> forall e w s x y,
  check (replay_sig ds) (nf (replay_sig ds) (replay_body ds))
    certificate (lin_ok (replay_sig ds) (replay_body ds))
    (PEq (TInt w s) (Lit w s x) (Lit w s y)) e = true -> x = y.
Proof.
  intros pending ds A e w s x y E.
  pose proof (kernel_sound _ (ordered_model pending ds A)
    (PEq (TInt w s) (Lit w s x) (Lit w s y)) e E) as H.
  cbn [holds eval] in H. now injection H.
Qed.

Theorem ordered_replay_consistency : forall pending ds,
  replay_admit [] pending = Some ds -> forall e, replay_check ds PFalse e = false.
Proof.
  intros pending ds A e. destruct (replay_check ds PFalse e) eqn:E; [|reflexivity].
  pose (M := ordered_model pending ds A). exfalso.
  exact (replay_check_sound ds (replay_admit_valid _ _ _ A) (m_carrier _ M) (m_interp _ M)
    (m_proj_ok _ M) (m_elem_ok _ M) (m_call_ok _ M) (m_call_body _ M) PFalse e E).
Qed.

(* A single interpretation witnesses all results in a document. Relative
   results keep their premises and trusted entries retain their names. *)
Theorem ordered_document_valid : forall k c pending os results,
  replay_run (ReplayDocument k c pending os) = Some results ->
  exists ds, replay_admit [] pending = Some ds /\
    Forall2 (replay_result_valid unit (interpret (meaning ds))) os results.
Proof.
  intros k c pending os results E.
  apply replay_run_checked in E as [ds [A [V ->]]]. exists ds. split; [exact A|].
  pose (M := ordered_model pending ds A).
  exact (replay_all_valid ds V (m_carrier _ M) (m_interp _ M)
    (m_proj_ok _ M) (m_elem_ok _ M) (m_call_ok _ M) (m_call_body _ M) os).
Qed.

Corollary no_proven_false_entry : forall k c pending os results i id ps payload,
  replay_run (ReplayDocument k c pending os) = Some results ->
  nth_error os i = Some (ReplayObligation id ps PFalse payload) ->
  nth_error results i <> Some ReplayProven.
Proof.
  intros k c pending os results i id ps payload Run At Proven.
  destruct (replay_run_nth k c pending os results i
    (ReplayObligation id ps PFalse payload) Run At) as [ds [A Entry]].
  rewrite Entry in Proven. injection Proven as E.
  destruct (replay_proven_exact ds id ps PFalse payload E) as [_ [p [_ H]]].
  rewrite (ordered_replay_consistency pending ds A p) in H. discriminate.
Qed.
