(* C++L 1.2.0: explicit trust provenance and mutation invalidation.
   Native reporting must enumerate each dependency and rebuild these results;
   a mathematical model cannot certify that reporting code never drops one. *)
From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.

Inductive source_kind : Type :=
| KernelChecked | ImportedContract | TrustedLaw | UnsafeEscape | RuntimeValidation.

Definition source_trusted (source : source_kind) : bool :=
  match source with KernelChecked => true | _ => false end.

Record claim : Type := {
  claim_id : nat;
  claim_sources : list source_kind;
  claim_proved : bool;
}.

Definition closure_checked (item : claim) : bool :=
  claim_proved item && forallb source_trusted (claim_sources item).

Theorem trusted_not_silent : forall c,
    In TrustedLaw (claim_sources c) -> closure_checked c = false.
Proof.
  intros c InTrust. unfold closure_checked.
  destruct (claim_proved c); simpl; auto.
  destruct (forallb source_trusted (claim_sources c)) eqn:B; [|reflexivity].
  rewrite forallb_forall in B.
  specialize (B TrustedLaw InTrust). discriminate.
Qed.

Theorem unsafe_not_silent : forall c,
    In UnsafeEscape (claim_sources c) -> closure_checked c = false.
Proof.
  intros c InUnsafe. unfold closure_checked.
  destruct (claim_proved c); simpl; auto.
  destruct (forallb source_trusted (claim_sources c)) eqn:B; [|reflexivity].
  rewrite forallb_forall in B.
  specialize (B UnsafeEscape InUnsafe). discriminate.
Qed.

Theorem runtime_validation_not_proof : forall c,
    In RuntimeValidation (claim_sources c) -> closure_checked c = false.
Proof.
  intros c InRuntime. unfold closure_checked.
  destruct (claim_proved c); simpl; auto.
  destruct (forallb source_trusted (claim_sources c)) eqn:B; [|reflexivity].
  rewrite forallb_forall in B.
  specialize (B RuntimeValidation InRuntime). discriminate.
Qed.

Theorem closure_implies_evidence : forall c,
    closure_checked c = true -> claim_proved c = true.
Proof.
  intros c H. unfold closure_checked in H.
  now apply andb_true_iff in H as [Proved _].
Qed.

Theorem closure_has_only_kernel_sources : forall c source,
    closure_checked c = true -> In source (claim_sources c) ->
    source = KernelChecked.
Proof.
  intros c source H InSource. unfold closure_checked in H.
  apply andb_true_iff in H as [_ Trusted].
  rewrite forallb_forall in Trusted. specialize (Trusted source InSource).
  destruct source; simpl in Trusted; try discriminate; reflexivity.
Qed.

Record store : Type := {
  store_generation : nat;
  store_facts : list nat;
}.

Definition unsafe_mutation (state : store) : store :=
  {| store_generation := S (store_generation state);
     store_facts := [] |}.

Definition fact_valid (state : store) (generation fact : nat) : bool :=
  Nat.eqb generation (store_generation state) &&
  existsb (Nat.eqb fact) (store_facts state).

Theorem unsafe_drops_all_facts : forall state,
    store_facts (unsafe_mutation state) = [].
Proof. reflexivity. Qed.

Theorem unsafe_invalidates_old_generation : forall state fact,
    fact_valid (unsafe_mutation state) (store_generation state) fact = false.
Proof.
  intros state fact. unfold fact_valid, unsafe_mutation. simpl.
  destruct (Nat.eqb (store_generation state) (S (store_generation state))) eqn:E.
  - apply Nat.eqb_eq in E. lia.
  - reflexivity.
Qed.

Theorem unsafe_cannot_fabricate_fact : forall state generation fact,
    fact_valid (unsafe_mutation state) generation fact = false.
Proof.
  intros. unfold fact_valid, unsafe_mutation. simpl.
  destruct (Nat.eqb generation (S (store_generation state))); reflexivity.
Qed.
