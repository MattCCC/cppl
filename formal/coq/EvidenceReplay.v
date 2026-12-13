(* M5/M6: executable document replay over the existing formal core.
   No rule is implemented here. Definitions are admitted in source order and
   every proof is submitted to Checker.check with the model's normalizer,
   arithmetic translation and certificate checker.
   The transport is not an authority on proof acceptance. *)
From Coq Require Import ZArith List Bool String.
Import ListNotations.
From CppL Require Import Syntax Semantics Typing Checker Normalize Certificate Linear ReplayLimits.

Definition replay_kernel_version : string := "cppl-kernel-0.14.0"%string.

Inductive replay_definition : Type :=
| ReplayDefinition : nat -> list ty -> ty -> term -> replay_definition.
Inductive replay_obligation : Type :=
| ReplayObligation : string -> list (string * prop) -> prop ->
    option (evid certificate) -> replay_obligation.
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
      forallb ty_ok ps && ty_ok R && teq (type_of (replay_sig ds) (rev ps) b) R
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
Definition replay_facts_budget (Fs : list prop) : bool := Nat.leb (List.length Fs) 256.

Definition replay_linear ds G Fs P k : bool :=
  if replay_facts_budget Fs then
    match arithmetic_system (replay_sig ds) (replay_body ds) G max_linear_depth Fs P with
    | Some sys => bounded_certificate sys k
    | None => false
    end
  else false.

Lemma replay_linear_checked : forall ds G Fs P k,
  replay_linear ds G Fs P k = true ->
  lin_ok (replay_sig ds) (replay_body ds) G Fs P k = true.
Proof.
  intros ds G Fs P k. unfold replay_linear, lin_ok.
  destruct (replay_facts_budget Fs); [|intros H; discriminate H].
  destruct (arithmetic_system _ _ _ _ _ _); [apply bounded_certificate_checked|auto].
Qed.

Definition replay_check ds P e : bool :=
  check (replay_sig ds) (nf (replay_sig ds) (replay_body ds)) certificate
    (replay_linear ds) P e.
Definition replay_one ds (o : replay_obligation) : replay_status :=
  match o with
  | ReplayObligation _ ps P None =>
      match ps with [] => ReplayTrusted | _ => ReplayRejected end
  | ReplayObligation _ ps P (Some e) =>
      if replay_named ps && replay_check ds (replay_goal ps P) e then
        match ps with [] => ReplayProven | _ => ReplayRelative end
      else ReplayRejected
  end.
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

Lemma replay_signature_ok : forall ds,
  forallb (replay_def_ok ds) ds = true ->
  forall id ps R, replay_sig ds id = Some (ps, R) -> ty_ok R = true.
Proof.
  intros ds H id ps R E. unfold replay_sig in E.
  destruct (replay_lookup ds id) as [[key ps' R' b]|] eqn:K; [|discriminate].
  apply replay_lookup_in in K. rewrite forallb_forall in H.
  specialize (H _ K). inversion E; subst.
  unfold replay_def_ok in H. repeat rewrite andb_true_iff in H. tauto.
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
  apply teq_true in H. exact H.
Qed.

Theorem replay_proven_exact : forall ds id ps P e,
  replay_one ds (ReplayObligation id ps P e) = ReplayProven ->
  ps = [] /\ exists p, e = Some p /\ replay_check ds P p = true.
Proof.
  intros ds id ps P [p|] H; destruct ps as [|a ps].
  - change ((if replay_check ds P p then ReplayProven else ReplayRejected) = ReplayProven) in H.
    destruct (replay_check ds P p) eqn:K; [|discriminate].
    split; [reflexivity|]. exists p. auto.
  - change ((if replay_named (a :: ps) && replay_check ds (replay_goal (a :: ps) P) p
             then ReplayRelative else ReplayRejected) = ReplayProven) in H.
    destruct (replay_named (a :: ps) && replay_check ds (replay_goal (a :: ps) P) p); discriminate.
  - discriminate.
  - discriminate.
Qed.

Theorem replay_relative_exact : forall ds id ps P e,
  replay_one ds (ReplayObligation id ps P e) = ReplayRelative ->
  ps <> [] /\ replay_named ps = true /\
  exists p, e = Some p /\ replay_check ds (replay_goal ps P) p = true.
Proof.
  intros ds id ps P [p|] H; destruct ps as [|a ps].
  - change ((if replay_check ds P p then ReplayProven else ReplayRejected) = ReplayRelative) in H.
    destruct (replay_check ds P p); discriminate.
  - change ((if replay_named (a :: ps) && replay_check ds (replay_goal (a :: ps) P) p
             then ReplayRelative else ReplayRejected) = ReplayRelative) in H.
    destruct (replay_named (a :: ps) && replay_check ds (replay_goal (a :: ps) P) p) eqn:E;
      [|discriminate]. apply andb_true_iff in E as [N C].
    split; [discriminate|]. split; [exact N|]. exists p. auto.
  - discriminate.
  - discriminate.
Qed.

Theorem replay_trusted_exact : forall ds id ps P e,
  replay_one ds (ReplayObligation id ps P e) = ReplayTrusted <-> ps = [] /\ e = None.
Proof.
  intros ds id ps P [p|]; destruct ps as [|a ps].
  - change ((if replay_check ds P p then ReplayProven else ReplayRejected) = ReplayTrusted <-> (@nil (string * prop)) = [] /\ Some p = None).
    destruct (replay_check ds P p); split; intros H; try discriminate; destruct H as [_ H]; discriminate.
  - change ((if replay_named (a :: ps) && replay_check ds (replay_goal (a :: ps) P) p
             then ReplayRelative else ReplayRejected) = ReplayTrusted <-> (a :: ps) = [] /\ Some p = None).
    destruct (replay_named (a :: ps) && replay_check ds (replay_goal (a :: ps) P) p);
      split; intros H; try discriminate; destruct H as [H _]; discriminate.
  - split; intros H; auto.
  - split; intros H; [discriminate|destruct H as [H _]; discriminate].
Qed.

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

(* Soundness of the acceptance procedure, relative only to the same model
   interpretation obligations as Linear.kernel_sound. Context admission is
   checked here, rather than a new hypothesis supplied by the producer. *)
Section ReplaySound.
Variable ds : list replay_definition.
Hypothesis Hds : forallb (replay_def_ok ds) ds = true.
Variable Abs : Type.
Variable I : interp Abs.
Hypothesis proj_ok : forall id obs i v T,
  ty_ok (TValue id obs) = true -> dom Abs I (TValue id obs) v ->
  nth_error obs i = Some T -> dom Abs I T (i_proj Abs I (TValue id obs) i v).
Hypothesis elem_ok : forall U k v X x,
  ty_ok (TIndexed U k) = true -> dom Abs I (TIndexed U k) v ->
  is_int X = true -> dom Abs I X x -> dom Abs I U (i_elem Abs I (TIndexed U k) v x).
Hypothesis call_ok : forall d ps R args,
  replay_sig ds d = Some (ps, R) -> Forall2 (dom Abs I) ps args ->
  dom Abs I R (i_call Abs I d args).
Hypothesis call_body : forall d ps R b args,
  replay_sig ds d = Some (ps, R) -> replay_body ds d = Some b -> Forall2 (dom Abs I) ps args ->
  i_call Abs I d args = eval Abs I (rev args) b.

Theorem replay_check_sound : forall P e,
  replay_check ds P e = true -> holds Abs I [] P.
Proof.
  intros P e E. unfold replay_check in E.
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
End ReplaySound.

Definition replay_certificate (variables : nat) (cs : list constraint)
    (ds : list (constraint * constraint)) (k : certificate) : bool :=
  bounded_certificate {| nvars := variables; constraints := cs; disjunctions := ds |} k.

Definition replay_constraint (ts : list (nat * Z)) (c : Z) : constraint :=
  {| terms := ts; constant := c |}.

(* Compute the normal form last. A normalization refusal must never mask
   a mismatch in typing, instantiation or lifting. *)
Definition replay_terms_inputs (ds : list replay_definition) (G : list ty)
    (t : term) (P : prop) (a : term) (cutoff : nat)
    (T : option ty) (inst_t : term) (inst_p : prop)
    (shift_t : term) (shift_p : prop) : option (list replay_definition) :=
  match replay_admit [] ds, T with
  | Some admitted, Some U =>
      if teq (type_of (replay_sig admitted) (rev G) t) U &&
      term_eqb (inst a 0 t) inst_t && prop_eqb (pinst a 0 P) inst_p &&
      term_eqb (shift 1 cutoff t) shift_t && prop_eqb (pshift 1 cutoff P) shift_p
      then Some admitted else None
  | _, _ => None
  end.

Definition replay_terms_normal (admitted : list replay_definition) (t : term) : term :=
  nf (replay_sig admitted) (replay_body admitted) t.

Definition replay_terms ds G t P a cutoff T inst_t inst_p shift_t shift_p : option term :=
  match replay_terms_inputs ds G t P a cutoff T inst_t inst_p shift_t shift_p with
  | Some admitted => Some (replay_terms_normal admitted t)
  | None => None
  end.
