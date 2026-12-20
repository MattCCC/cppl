(* The owner of a borrowed subobject can occur at any path prefix.
   Search exactly the possible cuts, including both endpoints. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxRepresentation NativeCxxLogic NativeCxxFrames NativeKernelObjects NativeKernelEncoding
  NativeKernelRepresentation KernelEntry NativeObligations NativeKernelSoundness NativeKernelOwnerStorage
  NativeKernelCallerLifetime NativeKernelCallerHistory NativeKernelArgumentOwners
  NativeKernelMemoryImage NativeKernelImageStorage.
From CppL Require Import NativeCxxOperands NativeKernelObservedInputs.
Import ListNotations.
Local Open Scope nat_scope.


Definition cut_limit (r : rv) :=
  match r with RVal _ => 0 | RLoc p | RMove p => length (path p) end.

Lemma inspect_past_path : forall M p n,
  length (path p) <= n ->
  inspect_place M p n = inspect_place M p (length (path p)).
Proof.
  intros * Bound. unfold inspect_place.
  assert (Head : firstn n (path p) = path p) by now apply firstn_all2.
  assert (Tail : skipn n (path p) = []) by now apply skipn_all2.
  rewrite Head,Tail,firstn_all,skipn_all. reflexivity.
Qed.

Theorem inspect_clamped : forall M r n,
  inspect_argument M r n = inspect_argument M r (Nat.min n (cut_limit r)).
Proof.
  intros. destruct (le_dec n (cut_limit r)) as [Short|Long].
  - now rewrite Nat.min_l.
  - rewrite Nat.min_r by lia. destruct r; [reflexivity| |];
      apply inspect_past_path; cbn [cut_limit] in Long; lia.
Qed.

Definition owner_cut M owners r w n :=
  match inspect_argument M r n with
  | Some (v,a) => value_same a w && existsb (value_same v) owners
  | None => false
  end.

Theorem owner_cut_exact : forall M owners r w n, owner_cut M owners r w n = true <->
  exists i v, inspect_argument M r n = Some (v,w) /\ nth_error owners i = Some v.
Proof.
  intros. unfold owner_cut. destruct (inspect_argument M r n) as [[v a]|].
  - rewrite andb_true_iff, value_same_iff, existsb_exists. split.
    + intros [-> (u & Hit & Same)]. apply value_same_iff in Same. subst u.
      apply In_nth_error in Hit as [i At]. now exists i,v.
    + intros (i & u & Eq & At). injection Eq as -> ->. split; [reflexivity|].
      exists u. split; [eapply nth_error_In; eassumption|now apply value_same_iff].
  - split; [discriminate|]. intros (i & v & Bad & _). discriminate.
Qed.

Definition allowed_cuts r := seq 0 (S (cut_limit r)).

Theorem bounded_location : forall M owners r w, located_in M owners r w <->
  exists n, In n (allowed_cuts r) /\ owner_cut M owners r w n = true.
Proof.
  intros. split.
  - intros (n & i & v & Read & At). exists (Nat.min n (cut_limit r)).
    split; [apply in_seq; lia|]. apply owner_cut_exact.
    exists i,v. now rewrite <- inspect_clamped.
  - intros (n & _ & Found). apply owner_cut_exact in Found. now exists n.
Qed.

Definition locate_argument M owners r w :=
  existsb (owner_cut M owners r w) (allowed_cuts r).

Theorem locate_exact : forall M owners r w, locate_argument M owners r w = true <->
  located_in M owners r w.
Proof. intros. unfold locate_argument. rewrite existsb_exists. symmetry. apply bounded_location. Qed.

Theorem locate_miss : forall M owners r w, locate_argument M owners r w = false <->
  forall n v, inspect_argument M r n = Some (v,w) -> ~ In v owners.
Proof.
  intros. rewrite <- not_true_iff_false, locate_exact. split.
  - intros Missing n v Read Member. apply Missing. apply In_nth_error in Member as [i At].
    now exists n,i,v.
  - intros Missing (n & i & v & Read & At). apply (Missing _ _ Read).
    eapply nth_error_In. exact At.
Qed.

Theorem expired_location : forall s p owners w, expired s p ->
  locate_argument (memory s) owners (RLoc p) w = false /\
  locate_argument (memory s) owners (RMove p) w = false.
Proof.
  intros * Expired. split; apply locate_miss; intros n v Read;
    exfalso; exact (inspect_current _ _ _ _ _ Read Expired).
Qed.
