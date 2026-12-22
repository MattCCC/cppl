(* Every context Context::define can build has a model, so soundness of the
   kernel says something about each of them and the kernel accepts no
   evidence for False in any of them. The model has one point in every
   abstract type and gives each definition the meaning of its body over the
   definitions before it; no fixed point is needed, because a body calls only
   earlier definitions. *)
From Stdlib Require Import List.
From CppL Require Import Syntax Semantics Typing Checker Linear EvidenceReplay ContextAdmission.
From CppL Require NativeContextAdmission OrderedModel Normalize.
Import ListNotations.

(* A lookup after appending a definition finds an earlier one first, and the
   appended one only at its own identifier. *)
Lemma lookup_snoc : forall ds key ps R b d,
  replay_lookup (ds ++ [ReplayDefinition key ps R b]) d =
  match replay_lookup ds d with
  | Some x => Some x
  | None => if Nat.eqb d key then Some (ReplayDefinition key ps R b) else None
  end.
Proof.
  intros. rewrite NativeContextAdmission.lookup_append. reflexivity.
Qed.

(* Every admitted result type is supported. *)
Lemma signatures_ok : forall ds, admitted ds ->
  forall id ps R, replay_sig ds id = Some (ps, R) -> ty_ok R = true.
Proof.
  intros ds A. induction A as [|ds [key qs T b] A IH Adm]; intros id ps R S.
  - discriminate S.
  - destruct Adm as [_ [_ [Ok _]]]. unfold replay_sig in S. rewrite lookup_snoc in S.
    destruct (replay_lookup ds id) as [[k ps' R' b']|] eqn:L.
    + inversion S; subst. eapply IH. unfold replay_sig. rewrite L. reflexivity.
    + destruct (Nat.eqb id key); inversion S; subst. exact Ok.
Qed.

(* Every admitted body keeps its type over the whole list: a later
   definition only adds signatures. *)
Lemma bodies_typed : forall ds, admitted ds ->
  forall id ps R b, replay_sig ds id = Some (ps, R) -> replay_body ds id = Some b ->
    type_of (replay_sig ds) (rev ps) b = Some R.
Proof.
  intros ds A. induction A as [|ds [key qs T c] A IH Adm]; intros id ps R b S B.
  - discriminate S.
  - destruct Adm as [_ [_ [_ Typed]]].
    apply (NativeContextAdmission.accepted_type_extension _ _ _ (replay_sig ds));
      [apply NativeContextAdmission.append_signature_extension|].
    unfold replay_sig in S. unfold replay_body in B. rewrite lookup_snoc in S, B.
    destruct (replay_lookup ds id) as [[k ps' R' b']|] eqn:L.
    + inversion S; inversion B; subst. eapply IH;
        [unfold replay_sig|unfold replay_body]; rewrite L; reflexivity.
    + destruct (Nat.eqb id key); inversion S; inversion B; subst. exact Typed.
Qed.

(* Appending a fresh definition whose body is typed over the earlier ones
   extends a meaning of the earlier ones by the meaning of that body. *)
Lemma realizes_snoc : forall ds key ps R b f,
  admitted ds -> OrderedModel.realizes ds f ->
  replay_lookup ds key = None -> type_of (replay_sig ds) (rev ps) b = Some R ->
  OrderedModel.realizes (ds ++ [ReplayDefinition key ps R b]) (OrderedModel.extend_calls f key b).
Proof.
  intros ds key ps R b f A H Fresh Typed d qs T u args S B V.
  unfold replay_sig in S. unfold replay_body in B. rewrite lookup_snoc in S, B.
  destruct (replay_lookup ds d) as [[k qs' T' u']|] eqn:L.
  - inversion S; inversion B; subst qs' T' u'.
    assert (S' : replay_sig ds d = Some (qs, T)) by (unfold replay_sig; rewrite L; reflexivity).
    assert (B' : replay_body ds d = Some u) by (unfold replay_body; rewrite L; reflexivity).
    assert (N : Nat.eqb d key = false).
    { destruct (Nat.eqb d key) eqn:E; [|reflexivity].
      apply PeanoNat.Nat.eqb_eq in E. subst d. congruence. }
    unfold OrderedModel.extend_calls at 1 2. rewrite N.
    destruct (H _ _ _ _ _ S' B' V) as [Ok Eq]. split; [exact Ok|].
    rewrite Eq. eapply OrderedModel.eval_earlier; [exact Fresh|].
    eapply bodies_typed; eauto.
  - destruct (Nat.eqb d key) eqn:E; [|discriminate S].
    apply PeanoNat.Nat.eqb_eq in E. subst d.
    inversion S; inversion B; subst qs T u.
    unfold OrderedModel.extend_calls at 1 2. rewrite PeanoNat.Nat.eqb_refl. split.
    + exact (type_sound (replay_sig ds) unit (OrderedModel.interpret f)
        (OrderedModel.projection_closed f) (OrderedModel.element_closed f)
        (OrderedModel.call_closed ds f H) b (rev ps) (rev args) R
        (Normalize.forall2_rev _ _ _ _ _ V) Typed).
    + eapply OrderedModel.eval_earlier; eauto.
Qed.

(* The meaning of an admitted list: each definition, the newest outermost,
   is its body over the meanings of the definitions before it. *)
Lemma admitted_meaning : forall ds, admitted ds ->
  OrderedModel.realizes ds (OrderedModel.meaning (rev ds)).
Proof.
  intros ds A. induction A as [|ds [key ps R b] A IH Adm].
  - intros d ps R b args S. discriminate S.
  - destruct Adm as [Fresh [_ [_ Typed]]].
    rewrite rev_app_distr. cbn [rev app OrderedModel.meaning].
    apply realizes_snoc; assumption.
Qed.

Theorem admitted_signatures : forall ds, admitted ds ->
  forall id ps R, replay_sig ds id = Some (ps, R) -> ty_ok R = true.
Proof. exact signatures_ok. Qed.

Theorem admitted_bodies : forall ds, admitted ds ->
  forall id ps R b, replay_sig ds id = Some (ps, R) -> replay_body ds id = Some b ->
    type_of (replay_sig ds) (rev ps) b = Some R.
Proof. exact bodies_typed. Qed.

(* The context Context::define holds after admitting ds. *)
Definition admitted_context (ds : list replay_definition) (H : admitted ds) : context :=
  Build_context (replay_sig ds) (replay_body ds) (admitted_signatures ds H) (admitted_bodies ds H).

(* Every such context has a model. *)
Theorem admitted_models : forall ds (C : context), admitted ds ->
  (forall d, c_sig C d = replay_sig ds d) -> (forall d, c_body C d = replay_body ds d) ->
  inhabited (model C).
Proof.
  intros ds C A Sig Body. pose proof (admitted_meaning ds A) as H.
  constructor.
  refine {| m_carrier := unit; m_interp := OrderedModel.interpret (OrderedModel.meaning (rev ds));
            m_proj_ok := OrderedModel.projection_closed _; m_elem_ok := OrderedModel.element_closed _ |}.
  - intros d ps R args S V. rewrite Sig in S. exact (OrderedModel.call_closed ds _ H d ps R args S V).
  - intros d ps R b args S B V. rewrite Sig in S. rewrite Body in B.
    exact (proj2 (H d ps R b args S B V)).
Qed.

(* So the kernel accepts no evidence for False in any of them. *)
Corollary admitted_consistent : forall ds (C : context), admitted ds ->
  (forall d, c_sig C d = replay_sig ds d) -> (forall d, c_body C d = replay_body ds d) ->
  forall e, kernel_check C PFalse e = false.
Proof.
  intros ds C A Sig Body e. destruct (admitted_models ds C A Sig Body) as [M].
  exact (kernel_consistent C M e).
Qed.
