From Stdlib Require Import List Bool Arith ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxRepresentation NativeKernelMemoryImage NativeKernelImageStorage
  NativeKernelSubscriptAllocation NativeKernelRequestService NativeKernelRequestTrace NativeKernelConsultations NativeKernelConsultedPrefix.
Import ListNotations.

Definition copy_requests (v : value) :=
  match copying v with
  | CopyOk => if owns_storage v then copy_needs v else []
  | CopyEmptyBox => copy_needs v
  | CopyMoved => []
  end.

Definition obtain_requests (s : state) (r : rv) :=
  match r with
  | RLoc p =>
    match fetch (memory s) p with
    | None | Some VMoved | Some (VUninit _) => []
    | Some v => copy_requests v
    end
  | _ => []
  end.

Lemma policy_acquire : forall E ds d s deny,
  agrees_on E (next s) 0 ds deny ->
  acquire (allocation_policy E deny) ds d s = acquire E ds d s.
Proof.
  intros * Agree. unfold acquire. now rewrite (proj1 (consulted_policy _ _ _ _ _ Agree)).
Qed.

Theorem policy_copy : forall E v d s deny,
  agrees_on E (next s) 0 (copy_requests v) deny ->
  copy (allocation_policy E deny) v d s = copy E v d s.
Proof.
  intros * Agree. unfold copy_requests in Agree. unfold copy.
  destruct (copying v); try reflexivity;
    try destruct (owns_storage v); try reflexivity;
    unfold chain; now rewrite (policy_acquire _ _ _ _ _ Agree).
Qed.

Lemma no_read_requests : forall V n p d,
  load p d (State V n) = Some Undefined ->
  obtain_requests (State V n) (RLoc p) = [].
Proof.
  intros V n p d. unfold load, obtain_requests. cbn [memory].
  destruct (fetch V p) as [v|]; [destruct v|]; intros; try discriminate; reflexivity.
Qed.

Lemma value_requests : forall s p v d,
  load p d s = Some (Returned s v) ->
  obtain_requests s (RLoc p) = copy_requests v.
Proof.
  intros * Read. unfold load in Read. unfold obtain_requests.
  destruct (fetch (memory s) p) as [w|]; [destruct w|]; try discriminate;
    injection Read as <-; reflexivity.
Qed.

Theorem policy_obtain : forall E r d s deny,
  agrees_on E (next s) 0 (obtain_requests s r) deny ->
  obtain (allocation_policy E deny) r d s = obtain E r d s.
Proof.
  intros E [v|p|p] d s deny Agree; try reflexivity.
  unfold obtain, chain, load. unfold obtain_requests in Agree.
  destruct (fetch (memory s) p) as [v|]; [destruct v|]; try reflexivity;
    apply policy_copy; exact Agree.
Qed.

Theorem policy_unobserved : forall E r d s deny,
  consultations E (next s) 0 (obtain_requests s r) = [] ->
  obtain (allocation_policy E deny) r d s = obtain E r d s.
Proof.
  intros * Empty. apply policy_obtain. intros j q Hit. rewrite Empty in Hit. contradiction.
Qed.

Theorem policy_read_failure : forall E p d s deny,
  load p d s = Some Undefined ->
  obtain (allocation_policy E deny) (RLoc p) d s = Some Undefined.
Proof. intros * Fail. unfold obtain, chain. now rewrite Fail. Qed.
