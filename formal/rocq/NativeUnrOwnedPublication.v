(* The same blocks witness the result conversion, an implicit transfer
   from a caller's place, and the caller's recovery and destruction.
   The claim has the revision of the Context that check actually read. *)
From Stdlib Require Import List ZArith Arith.
From CppL Require Import Syntax NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  KernelEntry NativeSourceOctets NativeObligations NativeKernelLent NativeKernelLentDefine NativeKernelReachedTokens
  NativeUnrTarget NativeUnrRun NativeUnrContextPlace NativeUnrLentPublication
  NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLibrary NativeUnrTableLogic
  NativeUnrTableNames NativeUnrTableTree
  NativeUnrSpecialLibrary NativeUnrSpecialSource NativeUnrSpecialGoals NativeUnrSpecialStores
  NativeUnrSpecialAcceptanceStorage NativeUnrSpecialAcceptance NativeUnrSpecialReturn
  NativeUnrSpecialRecovery NativeUnrCapabilityMove NativeUnrHost NativeUnrScope.
From CppL Require NativeUnrClosed.
Import ListNotations.
Local Open Scope nat_scope.

Definition owned c result v t :=
  forall a D op j, let h := HStore t a D op j in numbered h ->
  exists P n z p, let r := revision c in
    result = RVal (wrapped true (payload P r true)) /\
    C.claim (payload P r true) = Some (v, r) /\
    enlarged n h z /\ numbered z /\ conversion (machine c) h n z P p r true /\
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
  - intros wrapper s q u l E batch points x w F S Bl.
    eapply acceptance_transfer; [exact F|exact S|].
    rewrite Bl. exact (proj1 (proj1 (Run wrapper E) batch points)).
  - intros w init k K. eapply reach_mono; [exact (proj2 Convert k K)|].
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
