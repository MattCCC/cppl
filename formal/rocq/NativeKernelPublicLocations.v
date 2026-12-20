(* The four public inputs may borrow different subobjects of the same
   owner. Their order here only determines which bad input is reported. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxRepresentation NativeCxxLogic NativeCxxFrames NativeKernelObjects NativeKernelEncoding
  NativeKernelRepresentation KernelEntry NativeObligations NativeKernelSoundness NativeKernelOwnerStorage
  NativeKernelCallerLifetime NativeKernelCallerHistory NativeKernelArgumentOwners
  NativeKernelMemoryImage NativeKernelImageStorage.
From CppL Require Import NativeCxxOperands NativeKernelObservedInputs.
From CppL Require Import NativeKernelOwnerCuts.
From CppL Require Import NativeKernelOwnerCandidates.
From CppL Require Import NativeKernelOwnerAmbiguity.
Import ListNotations.
Local Open Scope nat_scope.


Inductive input_role := ContextRole | GoalRole | EvidenceRole | LimitsRole.

Definition input_roles := [ContextRole;GoalRole;EvidenceRole;LimitsRole].

Definition role_argument c role :=
  match role with
  | ContextRole => context_argument c
  | GoalRole => goal_argument c
  | EvidenceRole => evidence_argument c
  | LimitsRole => limits_argument c
  end.

Definition role_encoding c role :=
  match role with
  | ContextRole => enc_context (definitions c) (revision c)
  | GoalRole => enc_prop (goal c)
  | EvidenceRole => enc_evid (evidence c)
  | LimitsRole => enc_limits (limits c)
  end.

Definition role_located c owners M role :=
  located_in M owners (role_argument c role) (role_encoding c role).

Definition locate_role c owners M role :=
  locate_argument M owners (role_argument c role) (role_encoding c role).

Definition locate_inputs c owners M := forallb (locate_role c owners M) input_roles.

Definition missing_role c owners M :=
  find (fun role => negb (locate_role c owners M role)) input_roles.

Lemma role_listed : forall role, In role input_roles.
Proof. intros []; cbn [input_roles In]; auto. Qed.

Theorem roles_exact : forall c owners M, inputs_at c owners M <->
  forall role, role_located c owners M role.
Proof.
  intros c owners M. split.
  - intros [A [B [C D]]] []; [exact A|exact B|exact C|exact D].
  - intro All. exact (conj (All ContextRole)
      (conj (All GoalRole) (conj (All EvidenceRole) (All LimitsRole)))).
Qed.

Lemma locate_role_exact : forall c owners M role, locate_role c owners M role = true <->
  role_located c owners M role.
Proof. intros. apply locate_exact. Qed.

Theorem locate_inputs_exact : forall c owners M, locate_inputs c owners M = true <->
  inputs_at c owners M.
Proof.
  intros. unfold locate_inputs. rewrite forallb_forall,roles_exact. split.
  - intros All role. apply locate_role_exact. now apply All,role_listed.
  - intros All role _. now apply locate_role_exact.
Qed.

Theorem missing_role_sound : forall c owners M role, missing_role c owners M = Some role ->
  forall n v, inspect_argument M (role_argument c role) n = Some (v,role_encoding c role) ->
    ~ In v owners.
Proof.
  intros * Found. unfold missing_role in Found. apply find_some in Found as [_ Miss].
  rewrite negb_true_iff in Miss. exact (proj1 (locate_miss _ _ _ _) Miss).
Qed.

Theorem missing_role_exact : forall c owners M, missing_role c owners M = None <->
  inputs_at c owners M.
Proof.
  intros. rewrite <- locate_inputs_exact. unfold missing_role,locate_inputs,input_roles.
  cbn [find forallb]. destruct (locate_role c owners M ContextRole),
    (locate_role c owners M GoalRole), (locate_role c owners M EvidenceRole),
    (locate_role c owners M LimitsRole); cbn [negb andb]; split; congruence.
Qed.

Theorem input_candidates : forall c owners M, inputs_at c owners M <->
  forall role, exists candidate,
    In candidate (owner_candidates M owners (role_argument c role) (role_encoding c role)).
Proof.
  intros. rewrite roles_exact. unfold role_located. split; intros All role;
    specialize (All role); now apply candidates_iff.
Qed.

Theorem input_expired : forall c owners s role p, expired s p ->
  (role_argument c role = RLoc p \/ role_argument c role = RMove p) ->
  locate_inputs c owners (memory s) = false.
Proof.
  intros * Dead Form. rewrite <- not_true_iff_false,locate_inputs_exact,roles_exact.
  intro Good. specialize (Good role). apply locate_role_exact in Good.
  unfold locate_role in Good.
  destruct (expired_location s p owners (role_encoding c role) Dead) as [A B].
  destruct Form as [Eq|Eq]; rewrite Eq in Good; congruence.
Qed.

Theorem owner_enlargement : forall c owners more M, incl owners more ->
  locate_inputs c owners M = true -> locate_inputs c more M = true.
Proof.
  intros * Included. rewrite !locate_inputs_exact,!roles_exact.
  intros All role. destruct (All role) as (n & i & v & Read & At).
  assert (Member : In v more) by (apply Included;eapply nth_error_In;eassumption).
  apply In_nth_error in Member as [j Pos]. now exists n,j,v.
Qed.
