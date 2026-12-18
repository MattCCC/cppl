(* M5/M6: executable document replay over the existing formal core.
   No rule is implemented here. Definitions are admitted in source order and
   every proof is submitted to Checker.check with the model's normalizer,
   arithmetic translation and certificate checker.
   The transport is not an authority on proof acceptance. *)
From Stdlib Require Import ZArith List Bool String.
Import ListNotations.
From CppL Require Import Syntax Semantics Typing Checker Normalize Certificate Linear ReplayLimits
  NativeTypingExecution CheckedSubstitution.

Definition replay_kernel_version : string := "cppl-kernel-0.17.0"%string.

Inductive replay_definition : Type :=
| ReplayDefinition : nat -> list ty -> ty -> term -> replay_definition.
Inductive replay_payload : Type :=
| ReplayProof : evid certificate -> replay_payload
| ReplayAssumption : string -> replay_payload.
Inductive replay_obligation : Type :=
| ReplayObligation : string -> list (string * prop) -> prop ->
    replay_payload -> replay_obligation.
Inductive replay_document : Type :=
| ReplayDocument : string -> string -> list replay_definition ->
    list replay_obligation -> replay_document.
Inductive replay_status : Type :=
| ReplayProven | ReplayRelative | ReplayTrusted | ReplayRejected.

Fixpoint replay_lookup (ds : list replay_definition) (id : nat)
    : option replay_definition :=
  match ds with
  | [] => None
  | (ReplayDefinition d _ _ _ as def) :: rest =>
      if Nat.eqb id d then Some def else replay_lookup rest id
  end.
Definition replay_sig ds id : option (list ty * ty) :=
  match replay_lookup ds id with
  | Some (ReplayDefinition _ ps R _) => Some (ps, R)
  | None => None
  end.
Definition replay_body ds id : option term :=
  match replay_lookup ds id with
  | Some (ReplayDefinition _ _ _ b) => Some b
  | None => None
  end.
Definition replay_def_ok (ds : list replay_definition) (d : replay_definition) : bool :=
  match d with
  | ReplayDefinition _ ps R b =>
      forallb native_type_supported ps && native_type_supported R && replay_term_budget b &&
      teq (infer_native_public (replay_sig ds) ps 512 b) R
  end.

(* Checking against the prefix excludes forward references, cycles and self
   calls. Duplicate IDs are rejected; the environment is never supplied as a
   function by the producer. The final pass supplies the context obligations
   of the existing soundness theorem, without assuming weakening. *)
Fixpoint replay_admit (ds pending : list replay_definition) {struct pending}
    : option (list replay_definition) :=
  match pending with
  | [] => if forallb (replay_def_ok ds) ds then Some ds else None
  | (ReplayDefinition id _ _ _ as d) :: rest =>
      match replay_lookup ds id with
      | Some _ => None
      | None => if replay_def_ok ds d then replay_admit (d :: ds) rest else None
      end
  end.

Definition replay_goal (ps : list (string * prop)) (P : prop) : prop :=
  fold_right (fun p Q => PImp (snd p) Q) P ps.
Definition replay_named (ps : list (string * prop)) : bool :=
  forallb (fun p => negb (String.eqb (fst p) EmptyString)) ps.
Definition replay_max_facts : nat := 256.
Definition replay_facts_budget (Fs : list prop) : bool := Nat.leb (List.length Fs) replay_max_facts.

Definition replay_linear ds G Fs P k : bool :=
  if replay_facts_budget Fs then
    match arithmetic_system (replay_sig ds) (replay_body ds) G max_linear_depth Fs P with
    | Some sys => replay_system_budget sys && bounded_certificate sys k
    | None => false
    end
  else false.

Lemma replay_linear_checked : forall ds G Fs P k,
  replay_linear ds G Fs P k = true ->
  lin_ok (replay_sig ds) (replay_body ds) G Fs P k = true.
Proof.
  intros ds G Fs P k. unfold replay_linear, lin_ok.
  destruct (replay_facts_budget Fs); [|intros H; discriminate H].
  destruct (arithmetic_system _ _ _ _ _ _); [|auto].
  intros H. apply andb_true_iff in H as [_ H]. apply bounded_certificate_checked. exact H.
Qed.

Definition replay_check ds P e : bool :=
  replay_prop_budget P && replay_evidence_budget e &&
  check (replay_sig ds) (nf (replay_sig ds) (replay_body ds)) certificate
    (replay_linear ds) P e.
(* Reason about classification independently of the concrete recursion
   budgets. Unfolding the checker here expands the entire budget tree. *)
Local Opaque replay_check.
(* TRUSTED-001, TRUSTED-005. As in native recheck, checking the identity
   validates a closed, well-typed statement without establishing P. *)
Definition replay_assumption_checked (decide : prop -> evid certificate -> bool) name P :=
  negb (String.eqb name EmptyString) &&
  decide (PImp P P) (EImpI P (EHyp 0)).
Definition replay_one_with (decide : prop -> evid certificate -> bool) (o : replay_obligation) : replay_status :=
  match o with
  | ReplayObligation _ ps P (ReplayAssumption name) =>
      match ps with
      | [] => if replay_assumption_checked decide name P then ReplayTrusted else ReplayRejected
      | _ => ReplayRejected
      end
  | ReplayObligation _ ps P (ReplayProof e) =>
      if replay_named ps && decide (replay_goal ps P) e then
        match ps with [] => ReplayProven | _ => ReplayRelative end
      else ReplayRejected
  end.
Definition replay_one ds := replay_one_with (replay_check ds).
Definition replay_prepare k c ds :=
  if String.eqb k replay_kernel_version && String.eqb c core_version
  then replay_admit [] ds else None.

Definition replay_run (doc : replay_document) : option (list replay_status) :=
  match doc with
  | ReplayDocument kernel core ds os =>
      match replay_prepare kernel core ds with
      | Some admitted => Some (map (replay_one admitted) os)
      | None => None
      end
  end.

(* The wrapper preserves the premises and the precise proposition checked.
   These theorems are audited alongside the existing kernel theorems. *)
Lemma replay_lookup_in : forall ds id d,
  replay_lookup ds id = Some d -> In d ds.
Proof.
  induction ds as [|[key ps R b] ds IH]; intros id d E; simpl in E.
  - discriminate.
  - destruct (Nat.eqb id key) eqn:K.
    + inversion E; subst. left. reflexivity.
    + right. eapply IH. exact E.
Qed.

Lemma replay_admit_valid : forall pending ds result,
  replay_admit ds pending = Some result -> forallb (replay_def_ok result) result = true.
Proof.
  induction pending as [|[id ps R b] rest IH]; intros ds result E; cbn [replay_admit] in E.
  - destruct (forallb (replay_def_ok ds) ds) eqn:K; [|discriminate].
    inversion E; subst. exact K.
  - destruct (replay_lookup ds id); [discriminate|].
    destruct (replay_def_ok ds (ReplayDefinition id ps R b)) eqn:K; [|discriminate].
    eapply IH. exact E.
Qed.

Definition replay_definition_id (d : replay_definition) : nat :=
  match d with ReplayDefinition id _ _ _ => id end.

Lemma replay_lookup_missing : forall ds id,
  replay_lookup ds id = None -> ~ In id (map replay_definition_id ds).
Proof.
  induction ds as [|[key ps R b] rest IH]; intros id E; simpl in *.
  - tauto.
  - destruct (Nat.eqb id key) eqn:K; [discriminate|].
    apply Nat.eqb_neq in K. intros [H|H].
    + apply K. symmetry. exact H.
    + exact (IH id E H).
Qed.

(* Accepted definitions are precisely the input prefix, reversed for lookup.
   No successful admission can silently add, lose or replace a definition. *)
Theorem replay_admit_order : forall pending ds result,
  replay_admit ds pending = Some result -> result = rev pending ++ ds.
Proof.
  induction pending as [|[id ps R b] rest IH]; intros ds result E;
    cbn [replay_admit] in E.
  - destruct (forallb (replay_def_ok ds) ds); [|discriminate].
    inversion E; reflexivity.
  - destruct (replay_lookup ds id); [discriminate|].
    destruct (replay_def_ok ds (ReplayDefinition id ps R b)); [|discriminate].
    rewrite (IH _ _ E). simpl. rewrite <- app_assoc. reflexivity.
Qed.

Theorem replay_admit_unique : forall pending ds result,
  NoDup (map replay_definition_id ds) ->
  replay_admit ds pending = Some result -> NoDup (map replay_definition_id result).
Proof.
  induction pending as [|[id ps R b] rest IH]; intros ds result H E;
    cbn [replay_admit] in E.
  - destruct (forallb (replay_def_ok ds) ds); [|discriminate].
    inversion E; subst. exact H.
  - destruct (replay_lookup ds id) eqn:K; [discriminate|].
    destruct (replay_def_ok ds (ReplayDefinition id ps R b)); [|discriminate].
    eapply IH; [|exact E]. simpl. constructor.
    + apply replay_lookup_missing. exact K.
    + exact H.
Qed.

Lemma replay_signature_ok : forall ds,
  forallb (replay_def_ok ds) ds = true ->
  forall id ps R, replay_sig ds id = Some (ps, R) -> ty_ok R = true.
Proof.
  intros ds H id ps R E. unfold replay_sig in E.
  destruct (replay_lookup ds id) as [[key ps' R' b]|] eqn:K; [|discriminate].
  apply replay_lookup_in in K. rewrite forallb_forall in H.
  specialize (H _ K). inversion E; subst.
  unfold replay_def_ok in H. repeat rewrite andb_true_iff in H.
  apply native_type_supported_sound. tauto.
Qed.

Lemma replay_body_typed : forall ds,
  forallb (replay_def_ok ds) ds = true ->
  forall id ps R b, replay_sig ds id = Some (ps, R) -> replay_body ds id = Some b ->
    type_of (replay_sig ds) (rev ps) b = Some R.
Proof.
  intros ds H id ps R b S B. unfold replay_sig in S. unfold replay_body in B.
  destruct (replay_lookup ds id) as [[key ps' R' b']|] eqn:K; [|discriminate].
  apply replay_lookup_in in K. rewrite forallb_forall in H.
  specialize (H _ K). inversion S; inversion B; subst.
  unfold replay_def_ok in H. apply andb_true_iff in H as [_ H].
  apply teq_true in H. exact (proj2 (infer_native_public_refines _ _ _ _ _ H)).
Qed.

Theorem replay_proven_exact : forall ds id ps P e,
  replay_one ds (ReplayObligation id ps P e) = ReplayProven ->
  ps = [] /\ exists p, e = ReplayProof p /\ replay_check ds P p = true.
Proof.
  intros ds id ps P [p|name] H; destruct ps as [|a ps].
  - change ((if replay_check ds P p then ReplayProven else ReplayRejected) = ReplayProven) in H.
    destruct (replay_check ds P p) eqn:K; [|discriminate].
    split; [reflexivity|]. exists p. auto.
  - change ((if replay_named (a :: ps) && replay_check ds (replay_goal (a :: ps) P) p
             then ReplayRelative else ReplayRejected) = ReplayProven) in H.
    destruct (replay_named (a :: ps) && replay_check ds (replay_goal (a :: ps) P) p); discriminate.
  - unfold replay_one, replay_one_with in H.
    destruct (replay_assumption_checked (replay_check ds) name P); discriminate.
  - discriminate.
Qed.

Theorem replay_relative_exact : forall ds id ps P e,
  replay_one ds (ReplayObligation id ps P e) = ReplayRelative ->
  ps <> [] /\ replay_named ps = true /\
  exists p, e = ReplayProof p /\ replay_check ds (replay_goal ps P) p = true.
Proof.
  intros ds id ps P [p|name] H; destruct ps as [|a ps].
  - change ((if replay_check ds P p then ReplayProven else ReplayRejected) = ReplayRelative) in H.
    destruct (replay_check ds P p); discriminate.
  - change ((if replay_named (a :: ps) && replay_check ds (replay_goal (a :: ps) P) p
             then ReplayRelative else ReplayRejected) = ReplayRelative) in H.
    destruct (replay_named (a :: ps) && replay_check ds (replay_goal (a :: ps) P) p) eqn:E;
      [|discriminate]. apply andb_true_iff in E as [N C].
    split; [discriminate|]. split; [exact N|]. exists p. auto.
  - unfold replay_one, replay_one_with in H.
    destruct (replay_assumption_checked (replay_check ds) name P); discriminate.
  - discriminate.
Qed.

Lemma replay_one_with_trusted_exact : forall decide id ps P e,
  replay_one_with decide (ReplayObligation id ps P e) = ReplayTrusted <->
  ps = [] /\ exists name, e = ReplayAssumption name /\ replay_assumption_checked decide name P = true.
Proof.
  intros decide id ps P [p|name]; unfold replay_one_with.
  - destruct (replay_named ps && decide (replay_goal ps P) p); destruct ps.
    all: split; [discriminate|intros [_ [n [H _]]]; discriminate].
  - destruct ps.
    + destruct (replay_assumption_checked decide name P) eqn:E.
      * split; [intros _; split; [reflexivity|exists name; auto]|reflexivity].
      * split; [discriminate|]. intros [_ [n [H K]]]. inversion H; subst. congruence.
    + split; [discriminate|intros [H _]; discriminate].
Qed.

Theorem replay_trusted_exact : forall ds id ps P e,
  replay_one ds (ReplayObligation id ps P e) = ReplayTrusted <->
  ps = [] /\ exists name, e = ReplayAssumption name /\ replay_assumption_checked (replay_check ds) name P = true.
Proof. intros. apply replay_one_with_trusted_exact. Qed.

Theorem replay_run_checked : forall k c ds os results,
  replay_run (ReplayDocument k c ds os) = Some results ->
  exists admitted, replay_admit [] ds = Some admitted /\
    forallb (replay_def_ok admitted) admitted = true /\
    results = map (replay_one admitted) os.
Proof.
  intros k c ds os results E. unfold replay_run, replay_prepare in E.
  destruct (String.eqb k replay_kernel_version && String.eqb c core_version); [|discriminate].
  destruct (replay_admit [] ds) as [admitted|] eqn:A; [|discriminate].
  inversion E; subst. exists admitted. split; [first [exact A | reflexivity]|].
  split; [eapply replay_admit_valid; exact A|reflexivity].
Qed.

(* Total classification of the four possible results, in both directions. *)
Theorem replay_proven_iff : forall ds id ps P e,
  replay_one ds (ReplayObligation id ps P e) = ReplayProven <->
  ps = [] /\ exists p, e = ReplayProof p /\ replay_check ds P p = true.
Proof.
  intros ds id ps P e. split; [apply replay_proven_exact|].
  intros [E [p [F C]]]. subst ps e.
  change ((if replay_check ds P p then ReplayProven else ReplayRejected) = ReplayProven).
  rewrite C. reflexivity.
Qed.

Theorem replay_relative_iff : forall ds id ps P e,
  replay_one ds (ReplayObligation id ps P e) = ReplayRelative <->
  ps <> [] /\ replay_named ps = true /\
  exists p, e = ReplayProof p /\ replay_check ds (replay_goal ps P) p = true.
Proof.
  intros ds id ps P e. split; [apply replay_relative_exact|].
  intros [N [Names [p [E C]]]]. subst e. destruct ps as [|a rest].
  - exfalso. apply N. reflexivity.
  - change ((if replay_named (a :: rest) && replay_check ds (replay_goal (a :: rest) P) p
             then ReplayRelative else ReplayRejected) = ReplayRelative).
    rewrite Names, C. reflexivity.
Qed.

Theorem replay_rejected_iff : forall ds id ps P e,
  replay_one ds (ReplayObligation id ps P e) = ReplayRejected <->
  match e with
  | ReplayAssumption name => ps <> [] \/ replay_assumption_checked (replay_check ds) name P = false
  | ReplayProof p => replay_named ps && replay_check ds (replay_goal ps P) p = false
  end.
Proof.
  intros ds id ps P [p|name]; destruct ps as [|a rest].
  - change ((if replay_check ds P p then ReplayProven else ReplayRejected) = ReplayRejected
             <-> replay_check ds P p = false).
    destruct (replay_check ds P p); split; intro H; try discriminate; reflexivity.
  - change ((if replay_named (a :: rest) && replay_check ds (replay_goal (a :: rest) P) p
             then ReplayRelative else ReplayRejected) = ReplayRejected <->
             replay_named (a :: rest) && replay_check ds (replay_goal (a :: rest) P) p = false).
    destruct (replay_named (a :: rest) && replay_check ds (replay_goal (a :: rest) P) p);
      split; intro H; try discriminate; reflexivity.
  - unfold replay_one, replay_one_with.
    destruct (replay_assumption_checked (replay_check ds) name P).
    + split; [discriminate|intros [H|H]; [contradiction|discriminate]].
    + split; auto.
  - split; [left; discriminate|reflexivity].
Qed.

(* Completeness here is about the document supplied, not whether a compiler
   generated every source obligation. A successful replay gives exactly one
   judgment per supplied entry, including rejected and trusted entries. *)
Theorem replay_run_iff : forall k c ds os results,
  replay_run (ReplayDocument k c ds os) = Some results <->
  k = replay_kernel_version /\ c = core_version /\
  exists admitted, replay_admit [] ds = Some admitted /\
    results = map (replay_one admitted) os.
Proof.
  intros k c ds os results. unfold replay_run, replay_prepare.
  split.
  - destruct (String.eqb k replay_kernel_version && String.eqb c core_version) eqn:V;
      [|discriminate].
    destruct (replay_admit [] ds) as [admitted|] eqn:A; [|discriminate].
    intro E. inversion E; subst. apply andb_true_iff in V as [K C].
    apply String.eqb_eq in K. apply String.eqb_eq in C.
    split; [exact K|]. split; [exact C|]. exists admitted. split; [first [exact A | reflexivity]|reflexivity].
  - intros [K [C [admitted [A R]]]]. subst k c results.
    rewrite !String.eqb_refl, A. reflexivity.
Qed.

Theorem replay_run_length : forall k c ds os results,
  replay_run (ReplayDocument k c ds os) = Some results ->
  List.length results = List.length os.
Proof.
  intros k c ds os results H. apply replay_run_checked in H as [admitted [_ [_ R]]].
  rewrite R, length_map. reflexivity.
Qed.

Theorem replay_run_nth : forall k c ds os results i o,
  replay_run (ReplayDocument k c ds os) = Some results ->
  nth_error os i = Some o ->
  exists admitted, replay_admit [] ds = Some admitted /\
    nth_error results i = Some (replay_one admitted o).
Proof.
  intros k c ds os results i o H O.
  apply replay_run_checked in H as [admitted [A [_ R]]].
  exists admitted. split; [exact A|]. rewrite R, nth_error_map, O. reflexivity.
Qed.

(* Soundness of the acceptance procedure, relative only to the same model
   interpretation obligations as Linear.kernel_sound. Context admission is
   checked here, rather than a new hypothesis supplied by the producer. *)
Local Transparent replay_check.
Lemma replay_check_checked : forall ds P e,
  replay_check ds P e = true ->
  check (replay_sig ds) (nf (replay_sig ds) (replay_body ds)) certificate
    (replay_linear ds) P e = true.
Proof.
  intros ds P e. unfold replay_check.
  generalize (replay_prop_budget P && replay_evidence_budget e)
    (check (replay_sig ds) (nf (replay_sig ds) (replay_body ds)) certificate (replay_linear ds) P e).
  intros [] b E; [exact E|discriminate].
Qed.
Local Opaque replay_check replay_linear.
Section ReplaySound.
Variable ds : list replay_definition.
Hypothesis Hds : forallb (replay_def_ok ds) ds = true.
Variable Abs : Type.
Variable I : interp Abs.
Hypothesis proj_ok : forall id obs i v T,
  ty_ok (TValue id obs) = true -> dom Abs I (TValue id obs) v ->
  nth_error obs i = Some T -> dom Abs I T (i_proj Abs I (TValue id obs) i v).
Hypothesis elem_ok : forall D X U v x,
  ty_ok D = true -> element_result D X = Some U -> dom Abs I D v ->
  dom Abs I X x -> dom Abs I U (i_elem Abs I D v x).
Hypothesis call_ok : forall d ps R args,
  replay_sig ds d = Some (ps, R) -> Forall2 (dom Abs I) ps args ->
  dom Abs I R (i_call Abs I d args).
Hypothesis call_body : forall d ps R b args,
  replay_sig ds d = Some (ps, R) -> replay_body ds d = Some b -> Forall2 (dom Abs I) ps args ->
  i_call Abs I d args = eval Abs I (rev args) b.

Theorem replay_check_sound : forall P e,
  replay_check ds P e = true -> holds Abs I [] P.
Proof.
  intros P e E. apply replay_check_checked in E.
  pose proof (replay_signature_ok ds Hds) as S.
  pose proof (replay_body_typed ds Hds) as B.
  apply (check_sound (replay_sig ds) S (nf (replay_sig ds) (replay_body ds))
    certificate (replay_linear ds) Abs I proj_ok elem_ok call_ok) with (e := e); [| |exact E].
  - intros G rho t T Henv Ht. eapply nf_sound; eauto.
  - intros G Fs Q k rho Ek VF VQ Henv HF. apply replay_linear_checked in Ek.
    eapply lin_sound_model with (G := G) (rho := rho); eauto.
Qed.

Theorem replay_proven_sound : forall id ps P e,
  replay_one ds (ReplayObligation id ps P e) = ReplayProven -> holds Abs I [] P.
Proof.
  intros id ps P e H. apply replay_proven_exact in H as [_ [p [_ K]]].
  eapply replay_check_sound. exact K.
Qed.

Theorem replay_relative_sound : forall id ps P e,
  replay_one ds (ReplayObligation id ps P e) = ReplayRelative -> holds Abs I [] (replay_goal ps P).
Proof.
  intros id ps P e H. apply replay_relative_exact in H as [_ [_ [p [_ K]]]].
  eapply replay_check_sound. exact K.
Qed.
(* A relative verdict asserts the ordered implication, never an unconditional
   theorem. Eliminating the implication requires every named premise. *)
Lemma replay_goal_entailment : forall ps P,
  holds Abs I [] (replay_goal ps P) <->
  (Forall (fun p => holds Abs I [] (snd p)) ps -> holds Abs I [] P).
Proof.
  induction ps as [|a rest IH]; intros P; simpl.
  - split; intros H; [intro; exact H|apply H; constructor].
  - change ((holds Abs I [] (snd a) -> holds Abs I [] (replay_goal rest P)) <->
            (Forall (fun p => holds Abs I [] (snd p)) (a :: rest) -> holds Abs I [] P)).
    split.
    + intros H F. inversion F as [|a' rest' Ha Hrest]; subst.
      apply (proj1 (IH P) (H Ha)). exact Hrest.
    + intros H Ha. apply (proj2 (IH P)). intro F. apply H. constructor; assumption.
Qed.

Theorem replay_relative_entails : forall id ps P e,
  replay_one ds (ReplayObligation id ps P e) = ReplayRelative ->
  Forall (fun p => holds Abs I [] (snd p)) ps -> holds Abs I [] P.
Proof.
  intros id ps P e H F.
  apply (proj1 (replay_goal_entailment ps P)); [eapply replay_relative_sound; exact H|exact F].
Qed.

(* Trusted is deliberately NOT a semantic assertion. A rejected entry has
   no semantic guarantee either. This predicate describes every result. *)
Definition replay_result_valid (o : replay_obligation) (r : replay_status) : Prop :=
  match o with ReplayObligation _ ps P e =>
    match r with
    | ReplayProven => ps = [] /\ holds Abs I [] P
    | ReplayRelative => ps <> [] /\ replay_named ps = true /\
        (Forall (fun p => holds Abs I [] (snd p)) ps -> holds Abs I [] P)
    | ReplayTrusted => ps = [] /\ exists name, e = ReplayAssumption name /\ name <> EmptyString
    | ReplayRejected => True
    end
  end.

Theorem replay_one_valid : forall o, replay_result_valid o (replay_one ds o).
Proof.
  intros [id ps P e].
  destruct (replay_one ds (ReplayObligation id ps P e)) eqn:R; simpl.
  - split.
    + apply replay_proven_exact in R as [N _]. exact N.
    + eapply replay_proven_sound. exact R.
  - pose proof R as E. apply replay_relative_exact in E as [N [Names _]].
    split; [exact N|]. split; [exact Names|].
    eapply replay_relative_entails. exact R.
  - apply replay_trusted_exact in R as [-> [name [-> A]]].
    split; [reflexivity|]. exists name. split; [reflexivity|].
    intro E. subst name. discriminate.
  - constructor.
Qed.

Theorem replay_all_valid : forall os,
  Forall2 replay_result_valid os (map (replay_one ds) os).
Proof.
  induction os as [|o rest IH]; simpl; constructor; auto using replay_one_valid.
Qed.

Theorem replay_document_valid : forall k c input os results,
  replay_prepare k c input = Some ds ->
  replay_run (ReplayDocument k c input os) = Some results ->
  Forall2 replay_result_valid os results.
Proof.
  intros k c input os results A E. cbn [replay_run] in E.
  rewrite A in E. inversion E; subst. apply replay_all_valid.
Qed.

End ReplaySound.

Definition replay_certificate (variables : nat) (cs : list constraint)
    (ds : list (constraint * constraint)) (k : certificate) : bool :=
  bounded_certificate {| nvars := variables; constraints := cs; disjunctions := ds |} k.

Definition replay_constraint (ts : list (nat * Z)) (c : Z) : constraint :=
  {| terms := ts; constant := c |}.

(* Equality of optional typing results includes genuine typing refusals.
   The substitutions must still be compared, independently of that outcome. *)
Definition replay_type_matches (actual expected : option ty) : bool :=
  match expected with
  | Some T => teq actual T
  | None => match actual with None => true | Some _ => false end
  end.

Lemma replay_type_matches_exact : forall actual expected,
  replay_type_matches actual expected = true <-> actual = expected.
Proof.
  intros actual [T|]; unfold replay_type_matches.
  - split; [apply teq_true|]. intro E. rewrite E. apply teq_some.
  - destruct actual; split; intro H; try discriminate; reflexivity.
Qed.

(* Compute the normal form last. A normalization refusal must never mask
   a mismatch in typing, instantiation or lifting. *)
Definition replay_terms_inputs (ds : list replay_definition) (G : list ty)
    (t : term) (P : prop) (a : term) (cutoff : nat)
    (T : option ty) (inst_t : term) (inst_p : prop)
    (shift_t : term) (shift_p : prop) : option (list replay_definition) :=
  match replay_admit [] ds with
  | Some admitted =>
      let m := Z.to_nat (2^32)%Z in
      if replay_type_matches (infer_native_public (replay_sig admitted) G 512 t) T &&
         (match checked_inst m a 0 t, checked_pinst m a 0 P,
                checked_shift m 1 cutoff t, checked_pshift m 1 cutoff P with
          | Some it, Some ip, Some st, Some sp =>
              term_eqb it inst_t && prop_eqb ip inst_p && term_eqb st shift_t && prop_eqb sp shift_p
          | _, _, _, _ => false end)
      then Some admitted else None
  | None => None
  end.

Definition replay_terms_normal (admitted : list replay_definition) (t : term) : term :=
  nf (replay_sig admitted) (replay_body admitted) t.

Definition replay_terms ds G t P a cutoff T inst_t inst_p shift_t shift_p : option term :=
  match replay_terms_inputs ds G t P a cutoff T inst_t inst_p shift_t shift_p with
  | Some admitted => Some (replay_terms_normal admitted t)
  | None => None
  end.

Local Transparent replay_check replay_linear.
Theorem replay_check_structural : forall ds P e,
  replay_check ds P e = true ->
  replay_prop_budget P = true /\ replay_evidence_budget e = true.
Proof.
  intros ds P e. unfold replay_check. generalize (replay_prop_budget P) (replay_evidence_budget e).
  intros [] [] H; try discriminate; auto.
Qed.

Theorem replay_linear_system_bounded : forall ds G Fs P k sys,
  replay_linear ds G Fs P k = true ->
  arithmetic_system (replay_sig ds) (replay_body ds) G max_linear_depth Fs P = Some sys ->
  replay_system_budget sys = true.
Proof.
  intros ds G Fs P k sys H E. unfold replay_linear in H.
  destruct (replay_facts_budget Fs); [|discriminate]. rewrite E in H.
  apply andb_true_iff in H. tauto.
Qed.

(* These endpoints are only differential test observations, not proof
   judgments. In particular term order and builder execution must come from
   the shared model (M7), not be reimplemented by this transport. *)
Definition replay_type_supported (T : ty) : bool := native_type_supported T.
Definition replay_context_observe := replay_admit [].
Definition replay_order_code (a b : term) : nat :=
  match tcmp a b with Lt => 0%nat | Eq => 1%nat | Gt => 2%nat end.

(* Constraints may have repeated variable indices in the mathematical
   representation. Compare their coefficient functions and constant, while
   preserving the exact order of rows and of disjunction members. *)
Definition replay_coefficient_at (i : nat) (ts : list (nat * Z)) : Z :=
  fold_right (fun p acc => if Nat.eqb i (fst p) then (snd p + acc)%Z else acc) 0%Z ts.
Definition replay_row_matches (a b : constraint) : bool :=
  Z.eqb (constant a) (constant b) &&
  forallb (fun i => Z.eqb (replay_coefficient_at i (terms a))
                          (replay_coefficient_at i (terms b)))
          (map fst (List.app (terms a) (terms b))).

Fixpoint replay_list_matches {A : Type} (eq : A -> A -> bool) (xs ys : list A) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: rest, y :: tail => eq x y && replay_list_matches eq rest tail
  | _, _ => false
  end.
Definition replay_system_matches (a b : system) : bool :=
  Nat.eqb (nvars a) (nvars b) && replay_list_matches replay_row_matches (constraints a) (constraints b) &&
  replay_list_matches (fun x y => replay_row_matches (fst x) (fst y) && replay_row_matches (snd x) (snd y))
                      (disjunctions a) (disjunctions b).
Definition replay_system_observe ds G Fs P : option system :=
  match replay_admit [] ds with
  | None => None
  | Some context =>
      if replay_facts_budget Fs then
        match arithmetic_system (replay_sig context) (replay_body context) (rev G) max_linear_depth Fs P with
        | Some sys => if replay_system_budget sys then Some sys else None
        | None => None
        end
      else None
  end.

Lemma replay_list_matches_length : forall A eq (xs ys : list A),
  replay_list_matches eq xs ys = true -> List.length xs = List.length ys.
Proof.
  intros A eq xs. induction xs as [|x rest IH]; intros [|y tail] H;
    simpl in H; try discriminate.
  - reflexivity.
  - apply andb_true_iff in H as [_ H]. simpl. f_equal. apply IH. exact H.
Qed.

Theorem replay_row_matches_coefficients : forall a b i,
  replay_row_matches a b = true -> In i (map fst (List.app (terms a) (terms b))) ->
  constant a = constant b /\ replay_coefficient_at i (terms a) = replay_coefficient_at i (terms b).
Proof.
  intros a b i H M. unfold replay_row_matches in H. apply andb_true_iff in H as [C H].
  apply Z.eqb_eq in C. rewrite forallb_forall in H. specialize (H i M).
  apply Z.eqb_eq in H. auto.
Qed.

Theorem replay_system_matches_shape : forall a b,
  replay_system_matches a b = true -> nvars a = nvars b /\
  List.length (constraints a) = List.length (constraints b) /\
  List.length (disjunctions a) = List.length (disjunctions b).
Proof.
  intros a b H. unfold replay_system_matches in H.
  apply andb_true_iff in H as [H D]. apply andb_true_iff in H as [N C].
  apply Nat.eqb_eq in N. apply replay_list_matches_length in C.
  apply replay_list_matches_length in D. auto.
Qed.
