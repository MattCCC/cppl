(* A cut for a host proof of check.cpp. A successful return must
   expose the actual bytes of the depth test, the run of the guard's
   block and the three component executions. No successful execution
   of the whole public checker is presumed. *)
From Stdlib Require Import List ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic NativeCxxOperands
  NativeCxxRepresentation NativeKernelEncoding NativeKernelInterface NativeKernelChecker
  NativeKernelArgumentOwners NativeKernelPublicStack NativeKernelGuardEntry NativeKernelAcceptance
  KernelEntry NativeObligations NativeUnrTarget NativeUnrOutcomes NativeUnrLimits
  NativeUnrEntry NativeUnrGates NativeUnrCleanup.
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

(* The block of the guard (RFC 0069) is run between the depth test and the three
   calls. It leaves the store as it was, and the cell of the locals is the one
   that has the number l at which it ended. *)
Definition pieces c us payload t :=
  let '(s,ctx,q,k,lim) := prepare c us in
  exists l h final,
    inspected (machine c) (memory s) (next s) l ctx q k lim /\
    successful_calls (machine c) (memory s) l ctx q k lim payload h final /\
    retire_body c h l final = Some t.

Definition check_cut c (es : list event) (o : outcome state rv) :=
  match o with
  | Returned t r =>
      ((cleaned c es t None /\ exists e, r = RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) false e)) \/
       exists v us bs,
         r = RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) true v) /\
         In (DepthRead bs false) es /\ guard c bs false /\ pieces c us v t)
  | Raised t x => cleaned c es t (Some x)
  | Undefined | Terminated => False
  end.

(* What an exit owes, however a host came to it: the store of the caller is
   back, and the result replays or the exception was paid for on the way. A
   cut is one way to show it. *)
Definition check_facts c (es : list event) (o : outcome state rv) :=
  match o with
  | Returned t r => restored c t /\ replay c r
  | Raised t e => restored c t /\ caused (machine c) es e
  | Undefined | Terminated => False
  end.

Lemma facts_sound : forall c im es o, represented (Check c im) -> check_facts c es o -> post (Check c im) es o.
Proof.
  intros c im es [t r|t x| |] Ready Facts; try contradiction; destruct Facts as [Store Proof].
  - exact (returned_check _ _ _ _ _ Ready Store Proof).
  - exact (raised_check _ _ _ _ _ Ready Store Proof).
Qed.

Lemma check_effects : type_of_refines -> describe_kind_refines ->
  (forall E, check_under_at E) ->
  forall c es o, supplied c -> check_cut c es o -> check_facts c es o.
Proof.
  intros Types Describe Under c es [t r|t x| |] Inputs Cut; try contradiction.
  - destruct Cut as [[Rest No]|(v & us & bs & -> & _ & Guard & Calls)].
    + split;[exact (proj1 (cleanup_below _ _ _ _ (proj1 Inputs) Rest))|now right].
    + pose proof (prepared _ us Inputs) as Prep. unfold pieces in Calls.
      pose proof (prepared_retired c us) as End.
      destruct (prepare c us) as [[[[s ctx] q] k] lim].
      destruct Prep as (B & A & G & K & H).
      destruct Calls as (l & h & final & [Le _] & Runs & Pop).
      destruct (calls_replay Types Describe Under _ _ _ _ _ _ _ _ _ _ Inputs (below_later _ _ _ B Le) A G K H
        (successor_room _ _ Guard) Runs) as [(Time & mid & First & Last) Replay].
      destruct (End (next final)) as [Before Released].
      unfold retire_body in Pop. rewrite First,Last,Released in Pop. injection Pop as <-.
      exact (conj (conj eq_refl (Nat.le_trans _ _ _ Before (Nat.le_trans _ _ _ Le Time))) Replay).
  - destruct (cleanup_below _ _ _ _ (proj1 Inputs) Cut) as [Store Cause].
    exact (conj Store (Cause x eq_refl)).
Qed.

Theorem check_cut_sound : type_of_refines -> describe_kind_refines ->
  (forall E, check_under_at E) ->
  forall c im es o, represented (Check c im) -> check_cut c es o -> post (Check c im) es o.
Proof.
  intros Types Describe Under c im es o Ready Cut.
  exact (facts_sound c im es o Ready (check_effects Types Describe Under c es o (caller_supplied c im (proj1 Ready)) Cut)).
Qed.
