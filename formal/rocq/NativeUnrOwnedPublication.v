(* The same blocks witness the result conversion, an implicit transfer
   from a caller's place, and the caller's recovery and destruction.
   The claim has the revision of the Context that check actually read. *)
From Stdlib Require Import List ZArith Arith.
From CppL Require Import Syntax NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic NativeCxxPlatform
  NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  KernelEntry NativeSourceOctets NativeObligations NativeKernelLent NativeKernelLentDefine NativeKernelLentCheck NativeKernelReachedTokens
  NativeUnrTarget NativeUnrRun NativeUnrContextPlace NativeUnrLentPublication
  NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLibrary NativeUnrTableLogic
  NativeUnrTableNames NativeUnrTableTree
  NativeUnrSpecialLibrary NativeUnrSpecialSource NativeUnrSpecialGoals NativeUnrSpecialStores
  NativeUnrSpecialValues NativeUnrSpecialCopy NativeUnrSpecialEffects NativeUnrSpecialMove NativeUnrSpecialContext
  NativeUnrSpecialAcceptanceStorage NativeUnrSpecialAcceptance NativeUnrSpecialReturn
  NativeUnrSpecialRecovery NativeUnrCapabilityMove NativeUnrHost NativeUnrScope.
From CppL Require NativeUnrClosed.
Import ListNotations.
Local Open Scope nat_scope.

(* The abstract place can be versioned. The concrete spot may belong
   to the caller, a temporary, or storage owned by another object. *)
Definition transports s q x h l w empty points cells :=
  exists M, moved_at s q x M /\
    (forall E d, NativeCxxMachine.obtain E (RMove q) d s = Some (Returned (State M (next s)) x)) /\
    forall E batch, twp E kernel_special (moving batch l) h (fun ns t y =>
      ns = [] /\ y = Normal w /\ leaves l empty h t /\ settled_at t l empty /\
      next (blocks t) = next (blocks h) /\ next (client t) = next (client h) /\
      operation t = operation h /\ asked t = asked h /\
      stands points (memory (blocks t)) (moved_from x) empty [] /\
      (aside l cells -> stands points (memory (blocks t)) x w cells)).

Lemma transfer_at : forall s q x h l w points cells,
  fetch (memory s) q = Some x -> proper x = true -> is_scalar x = false ->
  (forall a b, x <> VPair a b) -> settled_at h l w -> proper w = true ->
  stands points (memory (blocks h)) x w cells -> movable x = true ->
  transports s q x h l w (left_by w) points cells.
Proof.
  intros s q x h l w points cells F Ok Scalar Pair S W Rep Move.
  destruct (obtain_at _ _ _ F Ok Scalar Pair) as (M & Get).
  exists M. split; [exact Get|]. split.
  - intros E d. assert (Read : NativeCxxMachine.load q d s = Some (Returned s x)).
    { unfold NativeCxxMachine.load. rewrite F. destruct x; try discriminate Ok; reflexivity. }
    unfold NativeCxxMachine.obtain, chain. rewrite Read, Scalar.
    unfold NativeCxxMachine.store. rewrite (proj1 Get). reflexivity.
  - intros E batch. unfold moving. cbn [NativeUnrSpecialLibrary.obtain].
    eapply twp_have; [exact S|exact W|].
    pose proof (stands_lies _ _ _ _ _ Rep) as L.
    pose proof (lies_takeable _ _ _ _ _ L Move) as T.
    eapply twp_mono; [exact (take_does E w T h l S)|].
    intros ns t y (-> & -> & Left).
    split; [reflexivity|]. split; [reflexivity|]. split; [exact Left|].
    split; [exact (leaves_settled _ _ _ _ _ S (left_fits _ T) Left)|].
    destruct (leaves_clocks _ _ _ _ Left) as (_ & B & C & Op & Q).
    split; [exact B|]. split; [exact C|]. split; [exact Op|]. split; [exact Q|].
    split; [exact (left_goal_holds _ _ _ _ _ Rep Move _)|].
    intro Disjoint. apply lies_stands. eapply lies_frame; [|exact L].
    intro a. exact (leaves_cells _ _ _ _ _ a Left (proj2 (proj2 (proj2 S))) Disjoint).
Qed.

Definition stored c P p h n z :=
  (forall wrapper s q u l points,
    let x := wrapped wrapper (payload P (revision c) true) in
    let w := wrapped wrapper (C.acceptance_object p (revision c) true) in
    let cells := seq (next (blocks h)) n in
    fetch (memory s) q = Some x -> settled_at u l w ->
    (forall a, In a cells -> lookup a (memory (blocks u)) = lookup a (memory (blocks z))) ->
    transports s q x u l w (wrapped wrapper C.emptied) points cells) /\
  (forall s q u l points, let x := context_held c in
    fetch (memory s) q = Some x -> settled_at u l x ->
    transports s q x u l x (enc_context [] None) points []).

Definition owned c result v t :=
  forall a D op j, let h := HStore t a D op j in numbered h ->
  exists P n z p, let r := revision c in
    result = RVal (wrapped true (payload P r true)) /\
    C.claim (payload P r true) = Some (v, r) /\
    enlarged n h z /\ numbered z /\ conversion (machine c) h n z P p r true /\
    stored c P p h n z /\
    (forall wrapper s q u l E batch points,
      let x := wrapped wrapper (payload P r true) in
      let w := wrapped wrapper (C.acceptance_object p r true) in
      fetch (memory s) q = Some x -> settled_at u (Raw l) w -> blocks u = blocks z ->
      exists M, moved_at s q x M /\
        twp E kernel_special (moving batch (Raw l)) u
          (delivered points u l x w (seq (next (blocks h)) n) wrapper)) /\
    let w := C.acceptance_object p r true in
    let init := HStore t a (blocks z) op j in
    forall k K, reach (machine c) kernel_special (TRunning (into_expected w k) K init)
      (fun ns y => ns = [] /\ exists d,
        y = TRunning (k (wrapped true w)) K d /\ aged init d /\
        caller (machine c) h n P p r d).

Theorem publication_owned : forall c result v, publication c result v -> forall t, owned c result v t.
Proof.
  intros c result v Pub t a D op j h Nu.
  destruct (publication_move _ _ _ h Pub) as (P & n & z & p & Eq & Claim & G & N & Run).
  pose proof (result_conversion (machine c) _ _ _ _ _ _ _ Nu G Run) as Convert.
  exists P, n, z, p. split; [exact Eq|]. split; [exact Claim|].
  split; [exact G|]. split; [exact (N Nu)|]. split; [exact Convert|]. split.
  - split.
    + intros wrapper s q u l points x w cells F S Same.
      assert (Rep : stands points (memory (blocks u)) x w cells).
      { apply lies_stands. eapply lies_frame; [exact Same|].
        exact (stands_lies _ _ _ _ _ (proj1 (proj1 (Run wrapper (machine c)) false points))). }
      replace (wrapped wrapper C.emptied) with (left_by w) by (destruct wrapper; reflexivity).
      eapply transfer_at; [exact F| | | |exact S| |exact Rep|apply movable_payload];
        destruct wrapper; first [reflexivity | intros; discriminate].
    + intros s q u l points x F S.
      exact (transfer_at s q x u l x points [] F eq_refl eq_refl (fun a b E => ltac:(discriminate))
        S eq_refl (inline_stands _ (inline_context _ _) points _) eq_refl).
  - split.
    + intros wrapper s q u l E batch points x w F S Bl.
      eapply acceptance_transfer; [exact F|exact S|].
      rewrite Bl. exact (proj1 (proj1 (Run wrapper E) batch points)).
    + intros w init k K. eapply reach_mono; [exact (proj2 Convert k K)|].
      intros ns y (-> & d & -> & Age & _ & Rep & _). split; [reflexivity|]. exists d.
      split; [reflexivity|]. split; [exact Age|]. destruct Age as (Cl & Bl & _ & _ & Au & Le).
      eapply caller_observed; [exact Nu| |exact Cl|exact Au|exact Le|exact Rep].
      unfold enlarged. rewrite Bl. exact G.
Qed.

Theorem defined_result_owned : forall beyond x g f es o c h fs t r v,
  past_names kernel_names beyond -> lendable x g f -> is_loan x g f ->
  A.runs (host x) kernel_enter kernel_open (define_start beyond x g) es (A.Stopped o) ->
  ends_on o (before c) -> at_reference c (reached_by x g) h ->
  A.runs (machine c) kernel_enter kernel_open (check_start beyond c) fs (A.Stopped (Returned t r)) ->
  verdict_of r = Publishes v ->
  memory t = memory (before c) /\ next (before c) < next t /\ publication c r v /\ owned c r v t.
Proof.
  intros beyond x g f es o c h fs t r v Past Ready Loan Define End Ref Check Verdict.
  destruct (define_then_check _ _ _ _ _ _ _ _ _ _ _ _ Past Ready Loan Define End Ref Check Verdict)
    as (Mem & Time & Pub). exact (conj Mem (conj Time (conj Pub (publication_owned _ _ _ Pub t)))).
Qed.

Corollary source_result_owned : forall c im s es u t result v,
  start source_host source_octets entry_point s ->
  observe_arguments source_host s = Some (Check c im) ->
  NativeUnrTarget.path source_host s es u ->
  observe_exit source_host u = Some (Returned t result) -> verdict_of result = Publishes v ->
  publication c result v /\ owned c result v t.
Proof.
  intros c im s es u t result v St Args Path Exit Verdict.
  pose proof (proj1 (checked_result_at source_host NativeUnrClosed.kernel_refined
    _ _ _ _ _ _ _ _ St Args Path Exit Verdict)) as Pub.
  exact (conj Pub (publication_owned _ _ _ Pub t)).
Qed.
