(* The same value can occur in two slots or at two cuts. Count pairs
   without duplication and certify when a unique witness is available. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxRepresentation NativeCxxLogic NativeCxxFrames NativeKernelObjects NativeKernelEncoding
  NativeKernelRepresentation KernelEntry NativeObligations NativeKernelSoundness NativeKernelOwnerStorage
  NativeKernelCallerLifetime NativeKernelCallerHistory NativeKernelArgumentOwners
  NativeKernelMemoryImage NativeKernelImageStorage.
From CppL Require Import NativeCxxOperands NativeKernelObservedInputs.
From CppL Require Import NativeKernelOwnerCuts.
From CppL Require Import NativeKernelOwnerCandidates.
Import ListNotations.
Local Open Scope nat_scope.


Lemma candidate_row : forall (n : nat) (xs : list nat),
  NoDup xs -> NoDup (map (fun i => (n,i)) xs).
Proof.
  intros n xs D. induction D as [|i rest Fresh _ IH]; simpl; constructor; [|exact IH].
  intro Hit. apply in_map_iff in Hit as (j & Eq & At). injection Eq as ->. contradiction.
Qed.

Lemma candidate_matrix : forall (cuts : list nat) (slots : nat -> list nat),
  NoDup cuts -> (forall n, NoDup (slots n)) ->
  NoDup (flat_map (fun n => map (fun i => (n,i)) (slots n)) cuts).
Proof.
  intros cuts slots D Rows. induction D as [|n rest Fresh _ IH]; [constructor|].
  cbn [flat_map]. apply NoDup_app.
  - now apply candidate_row.
  - exact IH.
  - intros [m i] InRow InRest.
    apply in_map_iff in InRow as (j & Eq & _). injection Eq as <- <-.
    apply in_flat_map in InRest as (k & Member & Hit).
    apply in_map_iff in Hit as (x & Eq & _). injection Eq as -> ->. contradiction.
Qed.

Theorem candidates_distinct : forall M owners r w,
  NoDup (owner_candidates M owners r w).
Proof.
  intros. apply candidate_matrix; [apply seq_NoDup|intro;apply matching_slots_distinct].
Qed.

Theorem candidates_bound : forall M owners r w,
  length (owner_candidates M owners r w) <= S (cut_limit r) * length owners.
Proof.
  intros. assert (Bound : incl (owner_candidates M owners r w)
    (list_prod (allowed_cuts r) (seq 0 (length owners)))).
  { intros [n i] Hit. apply owner_candidates_exact in Hit as [Size [v [_ At]]].
    apply in_prod; apply in_seq; [lia|].
    assert (i < length owners) by (apply nth_error_Some;congruence). lia. }
  pose proof (NoDup_incl_length (candidates_distinct _ _ _ _) Bound) as Len.
  unfold allowed_cuts in Len. now rewrite length_prod,!length_seq in Len.
Qed.

Definition sole_candidate M owners r w :=
  match owner_candidates M owners r w with [candidate] => Some candidate | _ => None end.

Theorem sole_candidate_exact : forall M owners r w n i,
  sole_candidate M owners r w = Some (n,i) <->
  n <= cut_limit r /\ slot_at M owners r w n i /\
    forall m j, m <= cut_limit r -> slot_at M owners r w m j -> (m,j) = (n,i).
Proof.
  intros. unfold sole_candidate. split.
  - destruct (owner_candidates M owners r w) as [|[a b] [|x rest]] eqn:Found;
      try discriminate. intro Eq. injection Eq as -> ->.
    assert (Hit : In (n,i) (owner_candidates M owners r w)) by (rewrite Found;now left).
    apply owner_candidates_exact in Hit as [Size Match].
    split; [exact Size|]. split; [exact Match|].
    intros m j Bound Slot. assert (Other : In (m,j) (owner_candidates M owners r w)).
    { apply owner_candidates_exact. now split. }
    rewrite Found in Other. destruct Other as [<-|[]]. reflexivity.
  - intros [Size [Slot Only]].
    assert (Hit : In (n,i) (owner_candidates M owners r w)).
    { apply owner_candidates_exact. now split. }
    pose proof (candidates_distinct M owners r w) as Distinct.
    assert (Unique : forall x, In x (owner_candidates M owners r w) -> x = (n,i)).
    { intros [a b] H. apply owner_candidates_exact in H as [Le At]. now apply Only. }
    destruct (owner_candidates M owners r w) as [|x rest]; [contradiction|].
    assert (Eq : x = (n,i)) by (apply Unique;now left). subst x.
    destruct rest as [|y ys]; [reflexivity|]. exfalso.
    assert (Eq : y = (n,i)) by (apply Unique;right;now left). subst y.
    inversion Distinct as [|? ? Fresh _]. apply Fresh. now left.
Qed.

Theorem different_slots_ambiguous : forall M owners r w n i m j,
  n <= cut_limit r -> m <= cut_limit r ->
  slot_at M owners r w n i -> slot_at M owners r w m j -> i <> j ->
  locate_argument M owners r w = true /\ sole_candidate M owners r w = None.
Proof.
  intros * A B X Y Ne. split.
  - apply locate_exact. exists n,i. exact X.
  - destruct (sole_candidate M owners r w) as [[p q]|] eqn:Unique; [|reflexivity].
    apply sole_candidate_exact in Unique as [_ [_ Only]].
    pose proof (Only n i A X). pose proof (Only m j B Y). congruence.
Qed.

Example equal_slots_ambiguous : forall M v,
  locate_argument M [v;v] (RVal v) v = true /\
  sole_candidate M [v;v] (RVal v) v = None.
Proof.
  intros. apply (different_slots_ambiguous _ _ _ _ 0 0 0 1);
    try (now exists v); try discriminate; reflexivity.
Qed.
