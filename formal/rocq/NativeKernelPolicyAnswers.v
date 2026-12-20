From Stdlib Require Import List Bool Arith ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxRepresentation NativeKernelMemoryImage NativeKernelImageStorage
  NativeKernelSubscriptAllocation NativeKernelRequestService NativeKernelRequestTrace NativeKernelConsultations NativeKernelConsultedPrefix.
Import ListNotations.

(* The trace omits the boolean answers. Together with the exit it
   determines every answer that affected this invocation. *)
Lemma invalid_not_allocation : forall E op d a l,
  invalid_length E op d a l <> AllocationFailure.
Proof.
  intros. unfold invalid_length. destruct d; try destruct (buffer E op); discriminate.
Qed.

Lemma unconsulted_service : forall E op ds i,
  consultations E op i ds = [] -> serve E op i ds <> Some AllocationFailure.
Proof.
  intros E op ds. induction ds as [|d ds IH]; intros i Empty; [discriminate|].
  cbn [consultations] in Empty. cbn [serve].
  destruct (demand_of E op d) as [a l| |r].
  - intros H. injection H as Bad. exact (invalid_not_allocation _ _ _ _ _ Bad).
  - exact (IH _ Empty).
  - destruct (Z.ltb difference_max (bytes r)); discriminate.
Qed.

Theorem consulted_answers : forall E op ds i deny,
  serve (allocation_policy E deny) op i ds = serve E op i ds ->
  consultations (allocation_policy E deny) op i ds = consultations E op i ds ->
  agrees_on E op i ds deny.
Proof.
  intros E op ds. induction ds as [|d ds IH]; intros i deny Exit Trace j q Read.
  - contradiction.
  - cbn [consultations] in Read. cbn [serve] in Exit. cbn [consultations] in Trace.
    rewrite policy_demand in Exit,Trace.
    destruct (demand_of E op d) as [a l| |r] eqn:Step.
    + contradiction.
    + exact (IH _ _ Exit Trace j q Read).
    + destruct (Z.ltb difference_max (bytes r)); [contradiction|].
      change (refuses (allocation_policy E deny) op i r) with (deny op i r) in Exit,Trace.
      destruct (deny op i r) eqn:After, (refuses E op i r) eqn:Before.
      * destruct Read as [Pair|[]]. injection Pair as <- <-. now rewrite After, Before.
      * injection Trace as Tail. exfalso. exact (unconsulted_service _ _ _ _ (eq_sym Tail) (eq_sym Exit)).
      * injection Trace as Tail. exfalso. exact (unconsulted_service _ _ _ _ Tail Exit).
      * injection Trace as Tail. destruct Read as [Pair|Later].
        -- injection Pair as <- <-. now rewrite After, Before.
        -- exact (IH _ _ Exit Tail j q Later).
Qed.

Theorem policy_trace_exact : forall E op ds i deny,
  agrees_on E op i ds deny <->
  serve (allocation_policy E deny) op i ds = serve E op i ds /\
  consultations (allocation_policy E deny) op i ds = consultations E op i ds.
Proof.
  intros. split; [apply consulted_policy|]. intros [Run Trace].
  exact (consulted_answers _ _ _ _ _ Run Trace).
Qed.
