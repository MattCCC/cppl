(* Member headers supply the spare capacity and growth answers. Keep
   the actual allocation decisions and choice sequence for every index,
   even before the initial clock and after return or unwind. *)
From Stdlib Require Import List ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrScope NativeUnrMachine NativeUnrHost NativeUnrClosed NativeUnrAdaptive
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrAnswering NativeUnrSortedAnswering
  NativeUnrBufferMachine NativeUnrBufferSource NativeUnrBufferHost NativeUnrBufferJoin
  NativeUnrKernelMembers NativeUnrBufferReply NativeUnrBufferEndpoint NativeUnrBufferSorted
  NativeUnrFreshHost NativeUnrIntegrated NativeUnrIntegratedOrder.
From CppL Require NativeUnrHistory NativeCxxAddressSpace.
Import ListNotations.
Local Open Scope nat_scope.
Module B := NativeUnrBufferEndpoint.
Local Abbreviation follows i := (shadow drawing reply event count (stepping i)
  point event stepP (observes i) B.clock policy smaller reflects).
Local Abbreviation seen := (matching point stepP initial observes B.clock policy smaller reflects).
Local Abbreviation reached i := (reaches drawing reply event count (stepping i)).

Definition fixed_by (E : platform) (pi : nat -> reply) n :=
  Reply (r_spare (pi n)) (r_grown (pi n)) (buffer E n) (refuses E n) (turn E n) (r_natural (pi n)).

Local Lemma fixed_here : forall y n, fixed_by (fst y) (policy y) n = policy y n.
Proof.
  intros [E [rho [c K own h|ex K own h|m x|o]]] n; try reflexivity.
  - destruct c; try reflexivity. unfold policy. cbn [fst snd].
    destruct (join _ _ _); try reflexivity.
    unfold fixed_by, member_pol. destruct (Nat.eqb_spec n (next (client h))); subst; reflexivity.
  - unfold fixed_by, policy, pol, member_pol. cbn [fst snd].
    destruct (Nat.eqb_spec n (next (client (p_store m)))); subst; reflexivity.
Qed.

Local Abbreviation label i := (fixed_by (allocator (environment i))).
Local Lemma along : forall i pi sigma y d es fs z w,
  NativeUnrEveryPlatform.ready i ->
  follows i pi y d es fs z w -> observes i y d ->
  reached i (label i pi) (begun i sigma) d ->
  follows i (label i pi) y d es fs z w /\
  forall n, B.clock y <= n < B.clock z -> label i pi n = pi n.
Proof.
  intros i pi sigma y d es fs z w Ready Trace.
  induction Trace as [y d|y d e v es gs z w Step Silent Rest IH
    |y d e v d' fs es gs z w Step Ne Course Next Show Said Rest IH]; intros At R.
  - split; [constructor|intros; lia].
  - destruct (IH (proj1 Silent) R) as [Run Same].
    split; [eapply Unseen; eassumption|].
    rewrite <- (on_time _ _ _ At), (on_time _ _ _ (proj1 Silent)). exact Same.
  - assert (Same : forall n, B.clock y <= n < B.clock v -> label i pi n = pi n).
    { intros n Range. unfold fixed_by. rewrite (Said n Range), <- (proj1 At). apply fixed_here. }
    assert (Run : course drawing reply event count (stepping i) (label i pi) d fs d').
    { eapply (course_within drawing reply event count (stepping i) lost (pace_local _ _ _)
        (begun i sigma) (fun a => proj2 (call_paces i sigma Ready a)) pi); [exact Course|exact R|].
      rewrite (on_time _ _ _ At), (on_time _ _ _ Next). exact Same. }
    destruct (IH Next (course_reached _ _ _ _ _ _ Run R)) as [More Later]. split.
    + eapply NativeUnrAdaptive.Seen; [exact Step|exact Ne|exact Run|exact Next|exact Show| |exact More].
      intros n Range. rewrite (Same n Range). exact (Said n Range).
    + intros n Range. destruct (Nat.lt_ge_cases n (B.clock v)); [apply Same|apply Later]; lia.
Qed.

Lemma same_policy : forall i sigma pi, owed i -> fit (environment i) ->
  made_here point stepP exitP initial observes B.clock policy smaller reflects fit (context_given i) ->
  seen i sigma pi -> seen i sigma (label i pi) /\
  forall es y, walk point event stepP (initial i sigma) es y ->
    forall n, next (store_at i) <= n < B.clock y -> label i pi n = pi n.
Proof.
  intros i sigma pi O Fits Made [Finite All].
  assert (Ready : NativeUnrEveryPlatform.ready i).
  { apply (owed_ready _ O). pose proof (source_history _ Made) as M.
    destruct i as [c im|x|c im|x]; exact (NativeUnrHistory.from_ancestry _
      entered_from_callers NativeUnrClosed.simulated _ _ (NativeUnrClosed.made_history _ M _ _ eq_refl)). }
  split; [split; [exact Finite|]|]; intros es y Run;
    destruct (All _ _ Run) as (gs & d & View & _ & Trace);
    destruct (along i pi sigma _ _ _ _ _ _ Ready Trace (first _ _ O Fits) ltac:(constructor)) as [Aligned Same].
  2: exact Same.
  exists gs,d. split; [exact View|]. split; [|exact Aligned].
  eapply course_reached; [exact (shadow_course _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Aligned)|constructor].
Qed.

Section Policies.
Variable prior : list value.
Local Abbreviation G := (integrated prior).
Local Abbreviation call i sigma pi := (Calling point i sigma pi).

Local Lemma keep_prefix : forall f i sigma pi rho es y,
  start G source_octets f (call i sigma pi) ->
  start G source_octets f (call i sigma rho) ->
  NativeUnrTarget.path G (call i sigma pi) es (Within point y) ->
  NativeUnrTarget.path G (call i sigma rho) es (Within point y).
Proof.
  intros f i sigma pi rho es y From To Path.
  destruct (NativeUnrIntegrated.inside prior _ _ _ _ _ _ From Path)
    as (gs & -> & <- & _ & _ & _ & _ & W).
  exact (launch_walk prior i sigma rho gs y ltac:(destruct i; exact To) W).
Qed.

(* This choice is available from every start. Both labels describe
   exactly the same physical run at every point, including inside calls. *)
Theorem allocator_label : forall f i sigma pi,
  start G source_octets f (call i sigma pi) ->
  let E := allocator (environment i) in let rho := fixed_by E pi in
  let F := environment (NativeUnrEveryPlatform.answered i rho) in
  start G source_octets f (call i sigma rho) /\
  NativeCxxAddressSpace.addressable F /\ refuses F = refuses E /\
  turn F = turn (environment i) /\ buffer F = buffer E /\
  (forall es y, NativeUnrTarget.path G (call i sigma pi) es (Within point y) ->
    forall n, next (store_at (prepare prior i)) <= n < B.clock y -> rho n = pi n) /\
  forall es y, NativeUnrTarget.path G (call i sigma pi) es (Within point y) <->
    NativeUnrTarget.path G (call i sigma rho) es (Within point y).
Proof.
  intros f i sigma pi Start E rho F.
  destruct (proj1 Start) as (checker & a & r & l & Load & Found & O & Fit & Made & Match & Eq).
  cbn [reserve] in Eq. injection Eq as <- <- <-.
  destruct (same_policy _ _ _ O Fit Made Match) as [Policy Same].
  assert (Eq : rho = label (prepare prior i) pi) by (destruct i; reflexivity).
  assert (Begin : start G source_octets f (call i sigma rho)).
  { pose proof (proj2 Start) as Orig.
    split; [|exact Orig]. exists checker,(prepare prior i),sigma,rho.
    split; [exact Load|]. split; [exact Found|]. split; [exact O|]. split; [exact Fit|].
    split; [exact Made|]. split; [|reflexivity].
    now rewrite Eq. }
  split; [exact Begin|]. unfold F. rewrite answered_environment.
  split; [exact (allocator_space (environment i))|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split.
  - intros es y Path. destruct (NativeUnrIntegrated.inside prior _ _ _ _ _ _ Start Path)
      as (gs & _ & _ & _ & _ & _ & _ & Walk).
    rewrite Eq. exact (Same _ _ Walk).
  - intros es y. split; eapply keep_prefix; eassumption.
Qed.
End Policies.
