(* How one run of check ends, exactly: the object it returns, the memory it
   leaves and the cause of the exception it raises, from the closed guarantee of
   check.cpp. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate KernelFuel NativeExecution
  NativeKernelObjects NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic
  NativeCxxRepresentation NativeKernelProgram NativeKernelEncoding NativeKernelRepresentation
  NativeKernelDepth KernelEntry NativeObligations NativeKernelSoundness NativeKernelCheckRefinement.
Import ListNotations.
Local Open Scope nat_scope.

(* The guarantee of check at the depth of the call, with the fresh-address bound kept. *)
Lemma run_completes : forall c o, callable c -> run c = Some o ->
  match o with
  | Returned t r => memory t = memory (before c) /\ next (before c) <= next t /\
      decided (definitions c) (revision c) (limits c) (goal c) (evidence c) r
  | Raised t x => memory t = memory (before c) /\ next (before c) <= next t /\ only_allocation x
  | Undefined | Terminated => False
  end.
Proof.
  intros c o' Hc E. pose proof Hc as (B & Ctx & A1 & A2 & A3 & A4 & R1 & R2 & R3 & R4).
  apply lies_representable, context_member_fits in R1. apply lies_representable, prop_fits' in R2.
  apply lies_representable, evidence_fits in R3. apply lies_representable, limits_member_fit in R4.
  unfold run in E. destruct c as [refuse low dep [M n] ds rev C P e L a b cv dv].
  cbn [machine low_byte_first depth before definitions revision model_context goal evidence limits context_argument goal_argument
    evidence_argument limits_argument memory next] in *.
  destruct (check_holds refuse a b cv dv ds rev P e L M n B R1 R2 R3 R4 A1 A2 A3 A4) as [o [[N R] H]].
  pose proof (kernel_deeper _ _ _ _ _ (Nat.max dep N) _ (Nat.le_max_l _ _) E) as E'.
  rewrite (R (Nat.max dep N) (Nat.le_max_r _ _)) in E'. injection E' as ->. exact H.
Qed.

Lemma left_from : forall c t, callable c -> memory t = memory (before c) -> next (before c) <= next t ->
  left_as_it_was c t.
Proof.
  intros c t (_ & _ & A1 & A2 & A3 & A4 & _) HM HN. symmetry in HM.
  repeat split; try exact HN; first [exact (eq_sym HM) | eapply argument_kept; eassumption].
Qed.

Theorem kernel_ends_exactly : native_kernel_exact.
Proof.
  intros c Hc. destruct (run c) as [o|] eqn:E; [|exact I].
  pose proof (run_completes c o Hc E) as H. pose proof Hc as (_ & Ctx & _).
  destruct o as [t r|t x| |]; try contradiction; cbn [ends_exactly].
  - destruct H as [HM [HN D]]. split; [|exact (left_from c t Hc HM HN)].
    destruct D as [(v & Q & k & -> & HA & HP & He & K) | (v & ->)]; [left | right; exists v; reflexivity].
    exists Q. unfold accepted in HA. subst v. split; [reflexivity|].
    split; [exact HP|]. destruct (K _ Ctx) as [l Kl]. exists k, (S (max_term_depth (limits c))), l.
    split; [exact He | exact (Kl l (le_n l))].
  - destruct H as [HM [HN A]]. split; [exact (left_from c t Hc HM HN)|]. split; [exact A|].
    unfold run in E. split; [exact (kernel_refused _ _ _ _ _ _ _ E A) | exact (failure_caused _ _ _ _ _ _ _ E A)].
Qed.

(* The four arguments after a normal return, and the caller's storage kept. *)
Section Returned.
Variables (c : call) (after : state) (r : rv).
Hypothesis callable_c : callable c.
Hypothesis run_c : run c = Some (Returned after r).

Lemma returned_left : left_as_it_was c after.
Proof. pose proof (kernel_ends_exactly c callable_c) as H. rewrite run_c in H. exact (proj2 H). Qed.

Theorem context_after : argument_is after (enc_context (definitions c) (revision c)) (context_argument c).
Proof. exact (proj1 (proj2 (proj2 returned_left))). Qed.
Theorem goal_after : argument_is after (enc_prop (goal c)) (goal_argument c).
Proof. exact (proj1 (proj2 (proj2 (proj2 returned_left)))). Qed.
Theorem evidence_after : argument_is after (enc_evid (evidence c)) (evidence_argument c).
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 returned_left))))). Qed.
Theorem limits_after : argument_is after (enc_limits (limits c)) (limits_argument c).
Proof. exact (proj2 (proj2 (proj2 (proj2 (proj2 returned_left))))). Qed.
Theorem memory_after : memory after = memory (before c).
Proof. exact (proj1 returned_left). Qed.
Theorem caller_intact_after : caller_intact c after.
Proof. exact (retained_all c after callable_c memory_after). Qed.

End Returned.
