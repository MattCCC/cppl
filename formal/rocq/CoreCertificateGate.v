(* C++L 1.2.0: an executable, fail-closed certificate admission model.
   The producer is untrusted.  This gate enumerates every obligation by its
   canonical position, and refuses duplicate, omitted, substituted and cyclic
   evidence references.  The byte-identical link from source -> obligations
   and the native checker implementation are independent required steps. *)
From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.

Record obligation : Type := {
  obligation_scope : nat;
  obligation_statement : nat;
  obligation_parent : option nat;
}.

Record proof_entry : Type := {
  entry_index : nat;
  entry_statement : nat;
  entry_references : list nat;
  entry_payload : nat;
}.

Record certificate : Type := {
  certificate_source : nat;
  certificate_program : nat;
  certificate_obligations : list obligation;
  certificate_entries : list proof_entry;
}.

Fixpoint all_previous (bound : nat) (references : list nat) : bool :=
  match references with
  | [] => true
  | previous :: rest => (previous <? bound) && all_previous bound rest
  end.

(* A kernel-owned checker decision. The untrusted producer cannot choose this
   callback, and its payload alone never authorizes proof publication. *)
Definition evidence_checker := nat -> obligation -> proof_entry -> bool.

Definition valid_entry (check : evidence_checker)
           (ob : obligation) (index : nat) (entry : proof_entry) : bool :=
  Nat.eqb (entry_index entry) index &&
  Nat.eqb (entry_statement entry) (obligation_statement ob) &&
  all_previous index (entry_references entry) &&
  check index ob entry.

Fixpoint validate_entries (check : evidence_checker)
         (index : nat) (expected : list obligation)
         (submitted : list proof_entry) : bool :=
  match expected, submitted with
  | [], [] => true
  | ob :: remaining, entry :: rest =>
      valid_entry check ob index entry && validate_entries check (S index) remaining rest
  | _, _ => false
  end.

Definition valid_certificate (check : evidence_checker)
           (source program : nat) (expected : list obligation)
           (submitted : certificate) : bool :=
  Nat.eqb source (certificate_source submitted) &&
  Nat.eqb program (certificate_program submitted) &&
  (* Importantly, the validator uses the caller's independent expected list,
     not a list that arrives inside the untrusted certificate. *)
  validate_entries check 0 expected (certificate_entries submitted) &&
  Nat.eqb (length expected) (length (certificate_obligations submitted)) &&
  (* The submitted inventory is checked element by element as well: the
     statement match does not authorize rewriting scope or call position. *)
  forallb (fun pair =>
    let '(expected_ob, actual_ob) := pair in
    Nat.eqb (obligation_scope expected_ob) (obligation_scope actual_ob) &&
    Nat.eqb (obligation_statement expected_ob) (obligation_statement actual_ob) &&
    match obligation_parent expected_ob, obligation_parent actual_ob with
    | None, None => true
    | Some a, Some b => Nat.eqb a b
    | _, _ => false
    end) (combine expected (certificate_obligations submitted)).

Definition publish (check : evidence_checker)
           (source program : nat) (expected : list obligation)
           (submitted : certificate) : option certificate :=
  if valid_certificate check source program expected submitted
  then Some submitted else None.

Theorem no_unchecked_publication : forall check source program expected submitted result,
    publish check source program expected submitted = Some result ->
    valid_certificate check source program expected submitted = true /\ result = submitted.
Proof.
  intros check source program expected submitted result H.
  unfold publish in H.
  destruct (valid_certificate check source program expected submitted) eqn:Valid;
    [|discriminate].
  inversion H; subst. auto.
Qed.

Theorem source_identity_required : forall check source program expected cert,
    valid_certificate check source program expected cert = true ->
    certificate_source cert = source.
Proof.
  intros check source program expected cert H.
  unfold valid_certificate in H.
  apply andb_true_iff in H as [Prefix _].
  apply andb_true_iff in Prefix as [Prefix _].
  apply andb_true_iff in Prefix as [Prefix _].
  apply andb_true_iff in Prefix as [Source _].
  now apply Nat.eqb_eq in Source.
Qed.

Theorem program_identity_required : forall check source program expected cert,
    valid_certificate check source program expected cert = true ->
    certificate_program cert = program.
Proof.
  intros check source program expected cert H.
  unfold valid_certificate in H.
  apply andb_true_iff in H as [Prefix _].
  apply andb_true_iff in Prefix as [Prefix _].
  apply andb_true_iff in Prefix as [Prefix _].
  apply andb_true_iff in Prefix as [_ Program].
  now apply Nat.eqb_eq in Program.
Qed.

Theorem validate_requires_exact_length : forall check index expected submitted,
    validate_entries check index expected submitted = true ->
    length expected = length submitted.
Proof.
  intros check index expected. revert index.
  induction expected as [|ob rest IH]; intros index submitted H;
    destruct submitted as [|entry entries]; simpl in H; try discriminate; auto.
  apply andb_true_iff in H as [_ Remaining].
  simpl. now rewrite (IH (S index) entries Remaining).
Qed.

Theorem no_missing_evidence : forall check source program expected cert,
    valid_certificate check source program expected cert = true ->
    length expected = length (certificate_entries cert).
Proof.
  intros check source program expected cert H.
  unfold valid_certificate in H.
  apply andb_true_iff in H as [Prefix _].
  apply andb_true_iff in Prefix as [Prefix _].
  apply andb_true_iff in Prefix as [_ Entries].
  now apply validate_requires_exact_length in Entries.
Qed.

Theorem every_reference_precedes_entry : forall bound refs,
    all_previous bound refs = true ->
    forall ref, In ref refs -> ref < bound.
Proof.
  intros bound refs. induction refs as [|ref rest IH]; simpl; intros H x InX.
  - contradiction.
  - apply andb_true_iff in H as [Head Tail].
    destruct InX as [Here|There].
    + subst. now apply Nat.ltb_lt.
    + now apply IH.
Qed.

Theorem accepted_entry_references_acyclic : forall check ob index entry,
    valid_entry check ob index entry = true ->
    forall earlier, In earlier (entry_references entry) -> earlier < index.
Proof.
  intros check ob index entry H earlier InRef.
  unfold valid_entry in H.
  apply andb_true_iff in H as [Prefix _].
  apply andb_true_iff in Prefix as [_ Refs].
  eapply every_reference_precedes_entry; eauto.
Qed.

Theorem admitted_entry_runs_checker : forall check ob index entry,
    valid_entry check ob index entry = true -> check index ob entry = true.
Proof.
  intros check ob index entry H. unfold valid_entry in H.
  now apply andb_true_iff in H as [_ Checked].
Qed.

Theorem no_checker_no_evidence : forall check ob index entry,
    check index ob entry = false -> valid_entry check ob index entry = false.
Proof.
  intros check ob index entry Refused. unfold valid_entry.
  rewrite Refused. now rewrite andb_false_r.
Qed.

Theorem invalid_empty_evidence : forall check index (ob : obligation) rest,
    validate_entries check index (ob :: rest) [] = false.
Proof. reflexivity. Qed.

Theorem extra_evidence_refused : forall check index (entry : proof_entry) rest,
    validate_entries check index [] (entry :: rest) = false.
Proof. reflexivity. Qed.

Theorem duplicate_or_wrong_index_refused : forall check ob index entry rest entries,
    entry_index entry <> index ->
    validate_entries check index (ob :: rest) (entry :: entries) = false.
Proof.
  intros check ob index entry rest entries NE.
  simpl. unfold valid_entry.
  destruct (Nat.eqb (entry_index entry) index) eqn:E.
  - apply Nat.eqb_eq in E. contradiction.
  - reflexivity.
Qed.

(* The callback is provided by the trusted verifier and is independent of
   untrusted certificate bytes. This ensures rejection cannot be bypassed by
   a producer-side valid flag. Whether the callback implements the native
   kernel correctly remains a separate proof obligation. *)
Lemma valid_entry_exact_statement : forall check ob index entry,
  valid_entry check ob index entry = true ->
  entry_index entry = index /\ entry_statement entry = obligation_statement ob.
Proof.
  intros check ob index entry H. unfold valid_entry in H.
  apply andb_true_iff in H as [H _].
  apply andb_true_iff in H as [H _].
  apply andb_true_iff in H as [I S].
  split; now apply Nat.eqb_eq.
Qed.
Theorem validate_entry_at : forall check expected submitted start offset ob,
  validate_entries check start expected submitted = true ->
  nth_error expected offset = Some ob ->
  exists entry, nth_error submitted offset = Some entry /\
                valid_entry check ob (start + offset) entry = true.
Proof.
  intros check expected. induction expected as [|head rest IH];
    intros submitted start offset ob Valid At;
    destruct submitted as [|entry entries]; try discriminate.
  - destruct offset; discriminate.
  - simpl in Valid. apply andb_true_iff in Valid as [First Tail].
    destruct offset as [|offset].
    + simpl in At. inversion At; subst ob. exists entry. split; [reflexivity|].
      replace (start + 0) with start by lia. exact First.
    + simpl in At. destruct (IH entries (S start) offset ob Tail At) as [e [E V]].
      exists e. split; [exact E|]. replace (start + S offset) with (S start + offset) by lia. exact V.
Qed.
Theorem certificate_entry_at : forall check source program expected cert index ob,
  valid_certificate check source program expected cert = true ->
  nth_error expected index = Some ob ->
  exists entry, nth_error (certificate_entries cert) index = Some entry /\
    entry_index entry = index /\ entry_statement entry = obligation_statement ob /\
    check index ob entry = true /\
    (forall ref, In ref (entry_references entry) -> ref < index).
Proof.
  intros check source program expected cert index ob Valid At.
  unfold valid_certificate in Valid.
  apply andb_true_iff in Valid as [Prefix _].
  apply andb_true_iff in Prefix as [Prefix _].
  apply andb_true_iff in Prefix as [_ Entries].
  destruct (validate_entry_at check expected (certificate_entries cert) 0 index ob Entries At)
    as [entry [Found Accepted]].
  simpl in Accepted. exists entry. split; [exact Found|].
  destruct (valid_entry_exact_statement check ob index entry Accepted) as [I S].
  split; [exact I|]. split; [exact S|]. split.
  - eapply admitted_entry_runs_checker; exact Accepted.
  - eapply accepted_entry_references_acyclic; exact Accepted.
Qed.

(* The semantic theorem exposes the one necessary assumption about the
   concrete checker; a producer cannot supply this implication as evidence.
   Instantiating it with the production checker remains a refinement task. *)
Section SemanticGate.
Variable check : evidence_checker.
Variable valid_obligation : obligation -> Prop.
Hypothesis check_sound : forall i ob entry, check i ob entry = true -> valid_obligation ob.
Theorem admitted_inventory_sound : forall source program expected cert,
  valid_certificate check source program expected cert = true ->
  Forall valid_obligation expected.
Proof.
  intros source program expected cert Valid. apply Forall_forall.
  intros ob InOb. apply In_nth_error in InOb as [i At].
  destruct (certificate_entry_at check source program expected cert i ob Valid At)
    as [entry [_ [_ [_ [Checked _]]]]].
  eapply check_sound; eauto.
Qed.
End SemanticGate.
