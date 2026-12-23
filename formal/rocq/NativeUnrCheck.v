(* A cut for a host proof of check.cpp. A successful return must
   expose the actual guard bytes and the three component executions.
   No successful execution of the whole public checker is presumed. *)
From Stdlib Require Import List ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxOperands
  NativeCxxRepresentation NativeKernelEncoding NativeKernelInterface NativeKernelChecker
  NativeKernelArgumentOwners NativeKernelPublicStack NativeKernelAcceptance
  KernelEntry NativeObligations NativeUnrTarget NativeUnrOutcomes NativeUnrLimits
  NativeUnrEntry NativeUnrGates.
Import ListNotations.
Local Open Scope nat_scope.

(* Also usable on ABIs with different offsets. This compares the
   unsigned number read with UINT32_MAX, not a nat successor. *)
Definition guard c bs flag :=
  let n := spelled (if low_byte_first c then bs else rev bs) in
  spells (low_byte_first c) (KU 32) bs (Z.of_nat (max_term_depth (limits c))) /\
  flag = Z.eqb n 4294967295.

Theorem layout_guard : forall c b p flag,
  decode (low_byte_first c) b p = Some (limits c) ->
  rejected_depth (low_byte_first c) b p = Some flag ->
  exists bs, bytes_at (octet b) (address b + offset p + 8)%Z 4 = Some bs /\ guard c bs flag.
Proof.
  intros * Read Branch.
  destruct (decoded_limits _ _ _ _ Read) as [_ [_ [Load Choice]]].
  unfold load_word in Load. destruct (bytes_at _ _ _) as [bs|] eqn:Bytes; [|discriminate].
  exists bs. split;[reflexivity|]. destruct (bytes_exact _ _ _ _ Bytes) as [Len [Good _]].
  injection Load as Eq. rewrite Choice in Branch. injection Branch as <-.
  split.
  - split;[exact Good|]. split;[now rewrite Len|exact (eq_sym Eq)].
  - now rewrite Eq.
Qed.

Lemma successor_room : forall c bs, guard c bs false ->
  (Z.of_nat (max_term_depth (limits c)) < 4294967295)%Z.
Proof.
  intros c bs [[Good [Len Eq]] Test].
  assert (Range : (spelled (if low_byte_first c then bs else rev bs) < 2 ^ 32)%Z).
  { rewrite <- Len. destruct (low_byte_first c).
    - exact (proj2 (spelled_range bs Good)).
    - rewrite <- length_rev. exact (proj2 (spelled_range _ (Forall_rev Good))). }
  symmetry in Test. apply Z.eqb_neq in Test. lia.
Qed.

Definition retire_body c h l final :=
  match release h final with
  | Some t => retire_inputs c (release l t)
  | None => None
  end.

Definition pieces c us payload t :=
  let '(s,ctx,q,k,lim) := prepare c us in
  exists h final,
    successful_calls (machine c) (memory s) (next s) ctx q k lim payload h final /\
    retire_body c h (next s) final = Some t.

Definition check_cut c (es : list event) (o : outcome state rv) :=
  match o with
  | Returned t r =>
      ((restored c t /\ exists e, r = RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) false e)) \/
       exists v us bs,
         r = RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) true v) /\
         In (DepthRead bs false) es /\ guard c bs false /\ pieces c us v t)
  | Raised t x => restored c t /\ caused (machine c) es x
  | Undefined | Terminated => False
  end.

Theorem check_cut_sound : type_of_refines -> describe_kind_refines ->
  (forall E, check_under_at E) ->
  forall c im es o, represented (Check c im) -> check_cut c es o -> post (Check c im) es o.
Proof.
  intros Types Describe Under c im es [t r|t x| |] Ready Cut; try contradiction.
  - destruct Cut as [[Rest No]|(v & us & bs & -> & _ & Guard & Calls)].
    + apply returned_check; [exact Ready|exact Rest|now right].
    + pose proof (caller_supplied c im (proj1 Ready)) as Inputs.
      pose proof (prepared _ us Inputs) as Prep. unfold pieces in Calls.
      pose proof (prepared_retired c us) as End.
      destruct (prepare c us) as [[[[s ctx] q] k] lim].
      destruct Prep as (B & A & G & K & H).
      destruct Calls as (h & final & Runs & Pop).
      destruct (calls_replay Types Describe Under _ _ _ _ _ _ _ _ _ _ Inputs B A G K H
        (successor_room _ _ Guard) Runs) as [(Time & mid & First & Last) Replay].
      destruct (End (next final)) as [Before Released].
      unfold retire_body in Pop. rewrite First,Last,Released in Pop. injection Pop as <-.
      apply returned_check; [exact Ready| |exact Replay].
      exact (conj eq_refl (Nat.le_trans _ _ _ Before Time)).
  - exact (raised_check _ _ _ _ _ Ready (proj1 Cut) (proj2 Cut)).
Qed.
