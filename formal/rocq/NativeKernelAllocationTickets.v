From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources
  NativeKernelMemoryImage NativeKernelImageStorage.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.

(* An allocation number identifies a lifetime, even when two blocks
   have the same base and extent. The host address is not the key. *)
Definition grants := list (nat * block).

Fixpoint take_grant id (xs : grants) : option (block * grants) :=
  match xs with
  | [] => None
  | (key,b)::tail =>
      if Nat.eqb id key then Some (b,tail) else
      match take_grant id tail with
      | None => None
      | Some (found,rest) => Some (found,(key,b)::rest)
      end
  end.

Lemma take_split : forall id xs b rest, take_grant id xs = Some (b,rest) ->
  exists left right, xs = left ++ (id,b)::right /\ rest = left ++ right /\
    ~ In id (map fst left).
Proof.
  intros id xs. induction xs as [|[key c] xs IH]; intros b rest Found; [discriminate|].
  cbn [take_grant] in Found. destruct (Nat.eqb_spec id key) as [->|Diff].
  - injection Found as -> ->. exists [],rest. cbn. tauto.
  - destruct (take_grant id xs) as [[d ys]|] eqn:Step; [|discriminate].
    injection Found as -> <-. destruct (IH _ _ eq_refl) as [l [r [-> [-> Absent]]]].
    exists ((key,c)::l),r. cbn. intuition congruence.
Qed.

Lemma take_perm : forall id xs b rest, take_grant id xs = Some (b,rest) ->
  Permutation xs ((id,b)::rest).
Proof.
  intros * Step. destruct (take_split _ _ _ _ Step) as [l [r [-> [-> _]]]].
  symmetry. apply Permutation_middle.
Qed.

Lemma take_missing : forall id xs,
  take_grant id xs = None <-> ~ In id (map fst xs).
Proof.
  intros id xs. induction xs as [|[key b] xs IH]; [cbn; tauto|].
  cbn [take_grant map fst In]. destruct (Nat.eqb_spec id key) as [->|Diff]; [intuition congruence|].
  destruct (take_grant id xs) as [[c rest]|]; intuition congruence.
Qed.

Lemma take_origin : forall id xs b rest, take_grant id xs = Some (b,rest) -> In (id,b) xs.
Proof.
  intros * Step. eapply Permutation_in; [apply Permutation_sym; apply take_perm; eassumption|].
  now left.
Qed.

Lemma take_member : forall id b xs, NoDup (map fst xs) -> In (id,b) xs ->
  exists rest, take_grant id xs = Some (b,rest).
Proof.
  intros id b xs. induction xs as [|[key c] xs IH]; intros Unique Member; [contradiction|].
  cbn [map fst] in Unique. inversion Unique as [|? ? Fresh Nd]; subst.
  cbn [take_grant]. destruct Member as [Same|Later].
  - injection Same as -> ->. rewrite Nat.eqb_refl. eauto.
  - assert (Diff : id <> key).
    { intros ->. apply Fresh. exact (in_map fst _ _ Later). }
    rewrite (proj2 (Nat.eqb_neq _ _) Diff).
    destruct (IH Nd Later) as [rest Found]. rewrite Found. eauto.
Qed.

Theorem take_unique : forall id xs b rest, NoDup (map fst xs) ->
  take_grant id xs = Some (b,rest) ->
  ~ In id (map fst rest) /\ NoDup (map fst rest).
Proof.
  intros * Unique Step.
  pose proof (Permutation_NoDup (Permutation_map fst (take_perm _ _ _ _ Step)) Unique) as Tail.
  inversion Tail. auto.
Qed.

Theorem take_twice : forall id xs b rest, NoDup (map fst xs) ->
  take_grant id xs = Some (b,rest) -> take_grant id rest = None.
Proof.
  intros * Unique Step. apply take_missing. exact (proj1 (take_unique _ _ _ _ Unique Step)).
Qed.
