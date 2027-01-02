(* Table work may answer a choice from a comparison receipt. Keep
   those choices, and take every refusal from the actual allocator. *)
From Stdlib Require Import List Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrAnswering
  NativeUnrEveryPlatform NativeUnrPlatforms NativeUnrScope NativeUnrKernelMembers
  NativeUnrBufferMachine NativeUnrTableLoan NativeUnrTableRouting.
From CppL Require NativeUnrTableSorted NativeUnrIntegratedPolicy NativeUnrHostWithin
  NativeUnrIntegrated NativeCxxAddressSpace.
Import ListNotations.
Local Open Scope nat_scope.

Module T := NativeUnrTableSorted.
Module Q := NativeUnrTableRouting.
Module Policy := NativeUnrIntegratedPolicy.
Local Abbreviation G := T.sorted_table.
Local Abbreviation launch i init pi := (Calling Q.point i init pi).
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation path s es y := (NativeUnrTarget.path G s es (Within Q.point y)).

Definition fix_storage E n a :=
  Reply (r_spare a) (r_grown a) (buffer E n) (refuses E n) (r_turn a) (r_natural a).
Definition answers i (pi : nat -> reply) n := fix_storage (actual i) n (pi n).

Local Lemma client : forall p n,
  fix_storage (fst p) n (B.policy p n) = B.policy p n.
Proof.
  intros p n. pose proof (Policy.fixed_here p n) as Eq.
  pose proof (f_equal r_buffer Eq) as Buf. pose proof (f_equal r_refuses Eq) as Pay.
  cbn [Policy.fixed_by r_buffer r_refuses] in Buf,Pay.
  unfold fix_storage. rewrite Buf,Pay. destruct (B.policy p n). reflexivity.
Qed.

Local Lemma agrees : forall i x d, Q.observes i x d ->
  forall n, fix_storage (actual i) n (Q.policy x n) = Q.policy x n.
Proof.
  intros i [r [y [|m]]] d [View Repaid] n.
  - pose proof (proj1 (T.observed_client i r y d (conj View Repaid))) as Eq.
    unfold Q.policy,P.policy,A.policy. cbn [snd fst]. rewrite <- Eq.
    change (if P.duration y then P.returning i y d else A.observes i y d) in View.
    unfold P.duration,A.observes in View.
    destruct (snd (A.active y)); try reflexivity.
    destruct View as [_ [Same _]]. rewrite Same. apply client.
  - change (P.observes i (y,S m) d) in View. cbn [P.observes] in View.
    unfold Q.policy,P.policy,A.policy. cbn [snd fst].
    destruct (snd (A.active y)) as [| |site p]; try contradiction.
    destruct View as [_ (E & tau & own & h & cmd & K & bits & -> & Pending)].
    pose proof (proj1 Pending) as Eq. change (E = actual i) in Eq. rewrite <- Eq.
    exact (client (E,(tau,H.PRunning (NativeUnrLibrary.turn_number (S m) bits (fun _ => cmd)) K own h)) n).
Qed.

Local Lemma unchanged : forall i init pi rho es y,
  path (launch i init pi) es y -> path (launch i init rho) es y.
Proof.
  intros * Run. inversion Run as [|? v ? e fs Move Tail]; subst.
  destruct Move as [[_ [-> ->]]|[Bad _]]; [|exact (False_rect _ (Bad I))].
  econstructor; [|exact Tail]. left. split; [exact I|now split].
Qed.

Theorem allocator_label : forall sym i init pi,
  start G source_octets sym (launch i init pi) ->
  let E := actual i in let rho := answers i pi in let F := environment (NativeUnrEveryPlatform.answered i rho) in
  start G source_octets sym (launch i init rho) /\
  NativeCxxAddressSpace.addressable F /\ refuses F = refuses E /\ buffer F = buffer E /\
  turn F = turn (environment (NativeUnrEveryPlatform.answered i pi)) /\
  (forall es y, path (launch i init pi) es y ->
    forall n, next (store_at i) <= n < Q.clock y -> rho n = pi n) /\
  forall es y, path (launch i init pi) es y <-> path (launch i init rho) es y.
Proof.
  intros sym i init pi Start E rho F.
  pose proof Start as EntryData.
  destruct EntryData as (checker & j & sigma & choices & Load & Found & Ow & Fit & Made & Match & Eq).
  injection Eq as <- <- <-.
  pose proof (NativeUnrIntegrated.matching_history Q.point Q.stepP Q.exitP Q.initial Q.observes
    Q.clock Q.policy Q.below Q.reflects fit
    (fun a y d o View => P.exits a (snd y) d o (proj1 View)) _ Made) as Past.
  assert (First : Q.observes i (Q.initial i init) (begun i init)).
  { split; [apply P.first; assumption|intros Bad; discriminate]. }
  assert (Fixed : forall y d, Q.observes i y d -> forall n, pi n = Q.policy y n -> rho n = pi n).
  { intros y d View n Said. unfold rho,answers. rewrite Said. exact (agrees _ _ _ View n). }
  destruct (Policy.relabel Q.point Q.stepP Q.initial Q.observes Q.clock Q.policy Q.below Q.reflects
    i init pi rho (fun a y d View => P.on_time a (snd y) d (proj1 View))
    (NativeUnrHostWithin.owed_history _ Ow Past) First Fixed Match) as [Aligned Same].
  split.
  { exists checker,i,init,rho. exact (conj Load (conj Found (conj Ow (conj Fit (conj Made (conj Aligned eq_refl)))))). }
  unfold F. rewrite !answered_environment.
  split; [exact (allocator_space (environment i))|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split.
  - intros es y Run.
    destruct (T.table_prefix _ _ _ _ Start (proj1 (T.same_table_paths _ _ Start _ _) Run))
      as (a & picks & plan & rest & d & Entry & _ & _ & _ & _ & _ & Walk & _).
    injection Entry as <- <- <-. specialize (Same _ _ Walk).
    change (Q.clock (Q.initial i init)) with (next (store_at i) + 0) in Same.
    now rewrite Nat.add_0_r in Same.
  - intros es y. split; apply unchanged.
Qed.
