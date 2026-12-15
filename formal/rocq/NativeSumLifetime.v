(* Lifetime and exception contracts for optional-like and variant-like value
   containers. The abstract payload is not a storage address. Failure policy
   records whether construction is in-place or prepared before publication. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeContainers.
Import ListNotations.
Local Open Scope nat_scope.
Module NativeSumLifetime.
Inductive payload (A : Type) := Empty : payload A | Active : nat -> A -> payload A.
Arguments Empty {A}.
Arguments Active {A} _ _.
Record state (A : Type) := State { identity : nat; generation : nat; contents : payload A }.
Arguments identity {A} _.
Arguments generation {A} _.
Arguments contents {A} _.
Arguments State {A} _ _ _.
Definition initial {A} id : state A := State id 0 Empty.
Definition destroy {A} (s : state A) : state A := State (identity s) (S (generation s)) Empty.
Definition publish {A} (s : state A) tag (x : A) := State (identity s) (S (generation s)) (Active tag x).
Definition active_tag {A} (s : state A) := match contents s with Empty => None | Active k _ => Some k end.
Definition has_value {A} (s : state A) := match contents s with Empty => false | Active _ _ => true end.
Definition active_value {A} (s : state A) tag : option A := match contents s with
  | Active k x => if Nat.eqb k tag then Some x else None | Empty => None end.
Lemma has_value_exact : forall A (s : state A), has_value s = true <-> exists k x, contents s = Active k x.
Proof. intros. unfold has_value. destruct (contents s); split; intros; try discriminate; try reflexivity; eauto; destruct H as [? [? H]]; discriminate. Qed.
Lemma active_value_exact : forall A (s : state A) tag x,
  active_value s tag = Some x <-> contents s = Active tag x.
Proof.
  intros. unfold active_value. destruct (contents s) as [|k a] eqn:C; [split; discriminate|].
  destruct (Nat.eqb k tag) eqn:B; [apply Nat.eqb_eq in B; subst; split; congruence|].
  apply Nat.eqb_neq in B. split; [discriminate|congruence].
Qed.
Definition reset {A} (s : state A) : outcome (state A) unit := Returned (destroy s) tt.
Definition read {A} tag (s : state A) : outcome (state A) A :=
  match active_value s tag with Some x => Returned s x | None => Undefined end.
Definition checked_read {A} tag ex (s : state A) : outcome (state A) A :=
  match active_value s tag with Some x => Returned s x | None => Raised s ex end.
Theorem reset_empty : forall A (s t : state A), reset s = Returned t tt -> contents t = Empty /\ generation t = S (generation s).
Proof. intros. inversion H; subst. auto. Qed.
Theorem read_exact : forall A (s t : state A) tag x, read tag s = Returned t x -> s = t /\ contents s = Active tag x.
Proof.
  intros. unfold read in H. destruct (active_value s tag) eqn:V; [|discriminate]. inversion H; subst.
  apply active_value_exact in V. auto.
Qed.
Theorem checked_read_failure : forall A (s t : state A) tag ex e,
  checked_read tag ex s = Raised t e -> s = t /\ e = ex /\ active_value s tag = None.
Proof. intros. unfold checked_read in H. destruct (active_value s tag) eqn:V; [discriminate|]. inversion H; auto. Qed.
Theorem checked_read_success : forall A (s t : state A) tag ex x,
  checked_read tag ex s = Returned t x <-> read tag s = Returned t x.
Proof. intros. unfold checked_read,read. destruct (active_value s tag); split; congruence. Qed.
Record reference := Reference { owner : nat; epoch : nat; member : nat }.
Definition borrow {A} (s : state A) tag := match active_value s tag with
  | Some _ => Some (Reference (identity s) (generation s) tag) | None => None end.
Definition read_reference {A} (r : reference) (s : state A) : outcome (state A) A :=
  if Nat.eqb (owner r) (identity s) && Nat.eqb (epoch r) (generation s) then read (member r) s else Undefined.
Theorem borrow_exact : forall A (s : state A) tag r,
  borrow s tag = Some r -> owner r = identity s /\ epoch r = generation s /\ member r = tag /\ exists x, contents s = Active tag x.
Proof.
  intros. unfold borrow in H. destruct (active_value s tag) as [x|] eqn:V; [|discriminate].
  inversion H; subst. apply active_value_exact in V. repeat split; eauto.
Qed.
Theorem borrow_read : forall A (s : state A) tag r x,
  borrow s tag = Some r -> contents s = Active tag x -> read_reference r s = Returned s x.
Proof.
  intros. apply borrow_exact in H as [O [E [M _]]]. unfold read_reference. rewrite O,E,M,!Nat.eqb_refl. simpl.
  unfold read. apply active_value_exact in H0. now rewrite H0.
Qed.
Theorem old_reference_invalid : forall A (s t : state A) tag r,
  borrow s tag = Some r -> generation s <> generation t -> read_reference r t = Undefined.
Proof.
  intros. apply borrow_exact in H as [_ [E _]]. unfold read_reference. rewrite E. apply Nat.eqb_neq in H0.
  now rewrite H0,andb_false_r.
Qed.
Theorem reset_reference_invalid : forall A (s t : state A) tag r,
  borrow s tag = Some r -> reset s = Returned t tt -> read_reference r t = Undefined.
Proof. intros. apply reset_empty in H0 as [_ E]. eapply old_reference_invalid; [exact H|lia]. Qed.
Inductive construction_policy := InPlace | PrepareThenPublish.
Definition emplace {A} policy tag (constructed : option (A + exception_kind)) (s : state A) : outcome (state A) unit :=
  match constructed with
  | None => Undefined
  | Some (inl x) => Returned (publish s tag x) tt
  | Some (inr e) => match policy with InPlace => Raised (destroy s) e | PrepareThenPublish => Raised s e end end.
Theorem emplace_success : forall A policy tag constructed (s t : state A),
  emplace policy tag constructed s = Returned t tt -> exists x,
  constructed = Some (inl x) /\ contents t = Active tag x /\ generation t = S (generation s) /\ identity t = identity s.
Proof.
  intros. destruct constructed as [[x|e]|]; cbn [emplace] in H; try discriminate.
  - inversion H; subst. exists x. auto.
  - destruct policy; discriminate.
Qed.
Theorem emplace_inplace_failure : forall A tag constructed (s t : state A) e,
  emplace InPlace tag constructed s = Raised t e -> contents t = Empty /\ generation t = S (generation s).
Proof. intros. destruct constructed as [[x|ex]|]; simpl in H; try discriminate. inversion H; auto. Qed.
Theorem emplace_prepared_failure : forall A tag constructed (s t : state A) e,
  emplace PrepareThenPublish tag constructed s = Raised t e -> s = t.
Proof. intros. destruct constructed as [[x|ex]|]; simpl in H; congruence. Qed.
Theorem emplace_invalidates : forall A policy tag old_tag constructed (s t : state A) r,
  borrow s old_tag = Some r -> emplace policy tag constructed s = Returned t tt -> read_reference r t = Undefined.
Proof. intros. apply emplace_success in H0 as [x [_ [_ [E _]]]]. eapply old_reference_invalid; [exact H|lia]. Qed.
(* In-place assignment of a live payload is intentionally a different
   operation from replacing its lifetime. *)
Definition assign_active {A} tag x (s : state A) : outcome (state A) unit :=
  match active_value s tag with
  | Some _ => Returned (State (identity s) (generation s) (Active tag x)) tt
  | None => Undefined end.
Theorem assign_active_exact : forall A (s t : state A) tag x,
  assign_active tag x s = Returned t tt ->
  identity t = identity s /\ generation t = generation s /\ contents t = Active tag x.
Proof. intros. unfold assign_active in H. destruct (active_value s tag); [|discriminate]. inversion H; auto. Qed.
Theorem assignment_preserves_reference : forall A (s t : state A) tag x r,
  borrow s tag = Some r -> assign_active tag x s = Returned t tt -> read_reference r t = Returned t x.
Proof.
  intros. apply borrow_exact in H as [O [E [M _]]]. apply assign_active_exact in H0 as [I [G C]].
  unfold read_reference. rewrite O,E,M,I,G,!Nat.eqb_refl. simpl. unfold read. now apply active_value_exact in C; rewrite C.
Qed.
Definition visit {A B} (f : nat -> A -> outcome (state A) B) empty_exception (s : state A) :=
  match contents s with Active k x => f k x | Empty => Raised s empty_exception end.
Theorem visit_active : forall A B (f : nat -> A -> outcome (state A) B) ex s k x,
  contents s = Active k x -> visit f ex s = f k x.
Proof. intros. unfold visit. now rewrite H. Qed.
Theorem visit_empty : forall A B (f : nat -> A -> outcome (state A) B) ex s,
  contents s = Empty -> visit f ex s = Raised s ex.
Proof. intros. unfold visit. now rewrite H. Qed.
Definition optional_view {A} (s : state A) := active_value s 0.
Definition optional_emplace {A} (x : option (A + exception_kind)) (s : state A) := emplace InPlace 0 x s.
Definition optional_wf {A} (s : state A) := contents s = Empty \/ exists x, contents s = Active 0 x.
Theorem optional_reset_wf : forall A (s t : state A), reset s = Returned t tt -> optional_wf t.
Proof. intros. apply reset_empty in H as [E _]. now left. Qed.
Theorem optional_emplace_wf : forall A x (s t : state A), optional_emplace x s = Returned t tt -> optional_wf t.
Proof. intros. apply emplace_success in H as [v [_ [V _]]]. right. eauto. Qed.
Theorem optional_emplace_value : forall A (s t : state A) x,
  optional_emplace (Some (inl x)) s = Returned t tt -> optional_view t = Some x.
Proof. intros. inversion H; subst. reflexivity. Qed.
Theorem optional_failed_constructor_empty : forall A (s t : state A) e,
  optional_emplace (Some (inr e)) s = Raised t e -> optional_view t = None.
Proof. intros. inversion H; subst. reflexivity. Qed.
Definition variant_wf {A} alternatives (s : state A) := contents s = Empty \/ exists k x, k < alternatives /\ contents s = Active k x.
Definition variant_emplace {A} alternatives policy tag constructed (s : state A) :=
  if tag <? alternatives then emplace policy tag constructed s else Undefined.
Theorem variant_emplace_checked : forall A alternatives policy tag constructed (s t : state A),
  variant_emplace alternatives policy tag constructed s = Returned t tt -> variant_wf alternatives t.
Proof.
  intros. unfold variant_emplace in H. destruct (tag <? alternatives) eqn:B; [|discriminate].
  apply Nat.ltb_lt in B. apply emplace_success in H as [x [_ [C _]]]. right. eauto.
Qed.
Theorem variant_inplace_failure_wf : forall A alternatives tag constructed (s t : state A) e,
  variant_emplace alternatives InPlace tag constructed s = Raised t e -> variant_wf alternatives t.
Proof.
  intros. unfold variant_emplace in H. destruct (tag <? alternatives); [|discriminate].
  apply emplace_inplace_failure in H as [E _]. now left.
Qed.
Theorem variant_prepared_failure_wf : forall A alternatives tag constructed (s t : state A) e,
  variant_wf alternatives s -> variant_emplace alternatives PrepareThenPublish tag constructed s = Raised t e -> variant_wf alternatives t.
Proof.
  intros. unfold variant_emplace in H0. destruct (tag <? alternatives); [|discriminate].
  apply emplace_prepared_failure in H0. congruence.
Qed.
End NativeSumLifetime.
