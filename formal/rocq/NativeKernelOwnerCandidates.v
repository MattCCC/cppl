(* Retain all matching slot indices. Equal-valued objects may denote
   different owners, so selecting the first match can lose provenance. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxRepresentation NativeCxxLogic NativeCxxFrames NativeKernelObjects NativeKernelEncoding
  NativeKernelRepresentation KernelEntry NativeObligations NativeKernelSoundness NativeKernelOwnerStorage
  NativeKernelCallerLifetime NativeKernelCallerHistory NativeKernelArgumentOwners
  NativeKernelMemoryImage NativeKernelImageStorage.
From CppL Require Import NativeCxxOperands NativeKernelObservedInputs.
From CppL Require Import NativeKernelOwnerCuts.
Import ListNotations.
Local Open Scope nat_scope.


Definition slot_at M owners r w n i :=
  exists v, inspect_argument M r n = Some (v,w) /\ nth_error owners i = Some v.

Definition slot_test M owners r w n i :=
  match inspect_argument M r n, nth_error owners i with
  | Some (v,a),Some u => value_same a w && value_same v u
  | _,_ => false
  end.

Lemma slot_test_exact : forall M owners r w n i,
  slot_test M owners r w n i = true <-> slot_at M owners r w n i.
Proof.
  intros. unfold slot_test,slot_at.
  destruct (inspect_argument M r n) as [[v a]|], (nth_error owners i) as [u|];
    try (split; [discriminate|intros [b [A B]]; discriminate]).
  rewrite andb_true_iff,!value_same_iff. split.
  - intros [-> ->]. now exists u.
  - intros [b [A B]]. split; congruence.
Qed.

Definition matching_slots M owners r w n :=
  filter (slot_test M owners r w n) (seq 0 (length owners)).

Theorem matching_slots_exact : forall M owners r w n i,
  In i (matching_slots M owners r w n) <-> slot_at M owners r w n i.
Proof.
  intros. unfold matching_slots. rewrite filter_In,slot_test_exact,in_seq. split.
  - tauto.
  - intro Hit. split; [|exact Hit]. destruct Hit as [v [_ At]].
    split; [lia|]. cbn [Nat.add]. apply nth_error_Some. congruence.
Qed.

Theorem matching_slots_distinct : forall M owners r w n,
  NoDup (matching_slots M owners r w n).
Proof. intros. apply NoDup_filter,seq_NoDup. Qed.

Theorem matching_slots_empty : forall M owners r w n,
  matching_slots M owners r w n = [] <-> owner_cut M owners r w n = false.
Proof.
  intros. rewrite <- not_true_iff_false,owner_cut_exact. split.
  - intros Empty (i & v & Read & At).
    assert (Hit : In i (matching_slots M owners r w n)).
    { apply matching_slots_exact. now exists v. }
    now rewrite Empty in Hit.
  - intro Miss. destruct (matching_slots M owners r w n) as [|i rest] eqn:Found;
      [reflexivity|]. exfalso. apply Miss. exists i.
    apply matching_slots_exact. rewrite Found. now left.
Qed.

Definition candidate_cuts M owners r w :=
  filter (owner_cut M owners r w) (allowed_cuts r).

Definition owner_candidates M owners r w :=
  flat_map (fun n => map (fun i => (n,i)) (matching_slots M owners r w n)) (allowed_cuts r).

Theorem candidate_cuts_exact : forall M owners r w n,
  In n (candidate_cuts M owners r w) <->
  n <= cut_limit r /\ exists i, slot_at M owners r w n i.
Proof.
  intros. unfold candidate_cuts,allowed_cuts,slot_at.
  rewrite filter_In,in_seq,owner_cut_exact. split; intros [Bound Hit]; (split; [lia|exact Hit]).
Qed.

Theorem owner_candidates_exact : forall M owners r w n i,
  In (n,i) (owner_candidates M owners r w) <->
  n <= cut_limit r /\ slot_at M owners r w n i.
Proof.
  intros. unfold owner_candidates,allowed_cuts. rewrite in_flat_map. split.
  - intros (k & Bound & Hit). apply in_map_iff in Hit as (j & Eq & At).
    injection Eq as -> ->. apply in_seq in Bound. split; [lia|now apply matching_slots_exact].
  - intros [Bound Hit]. exists n. split; [apply in_seq;lia|].
    apply in_map_iff. exists i. split; [reflexivity|now apply matching_slots_exact].
Qed.

Theorem candidates_iff : forall M owners r w, located_in M owners r w <->
  exists pair, In pair (owner_candidates M owners r w).
Proof.
  intros. rewrite bounded_location. split.
  - intros (n & Bound & Found). apply owner_cut_exact in Found as (i & At).
    exists (n,i). apply owner_candidates_exact. apply in_seq in Bound. split; [lia|exact At].
  - intros ([n i] & Hit). apply owner_candidates_exact in Hit as [Bound At].
    exists n. split; [apply in_seq;lia|]. apply owner_cut_exact. now exists i.
Qed.

Theorem candidates_empty : forall M owners r w,
  owner_candidates M owners r w = [] <-> locate_argument M owners r w = false.
Proof.
  intros. rewrite <- not_true_iff_false,locate_exact,candidates_iff.
  destruct (owner_candidates M owners r w) as [|x xs].
  - split;[intros _ [y []]|reflexivity].
  - split;[discriminate|]. intro NoneFound. exfalso. apply NoneFound. exists x. now left.
Qed.
