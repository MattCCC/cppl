(* The native kernel's obligations, composed from the guarantee of `check`.

   The run of check from its C++ source, at any depth, ends; it has no
   undefined behaviour, leaves the caller's objects as they were, throws
   nothing but std::bad_alloc, and returns a rejection or an Acceptance whose
   proposition the model accepts on the same evidence. Each obligation of
   tools/formal/audit/NativeObligations.v follows from that one guarantee. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate KernelFuel EvidenceReplay NativeExecution
  NativeKernelObjects NativeCxxValue NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeKernelProgram
  NativeKernelEncoding NativeKernelInterface NativeKernelDepth NativeKernelRequests KernelEntry NativeObligations.
Import ListNotations.
Local Open Scope nat_scope.

(* What an Acceptance of check carries. *)
Definition accepted (P : prop) (revision : option nat) (v : value) : Prop :=
  v = VObj C_Acceptance [(F_proposition_, enc_of_prop P); (F_revision, VShared revision); (F_valid, VBool true)].
(* A result the model agrees with: an Acceptance of the goal given, whose
   evidence the model's checker accepts in every context of the definitions, or
   a Rejection. *)
Definition decided (ds : list definition) (revision : option nat) (L : core_limits) (P : native_prop) (e : native_evid)
    (r : rv) : Prop :=
  (exists v Q k, r = RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) true v) /\ accepted Q revision v /\
     P = native_of_prop Q /\ e = native_of_evid k /\
     forall C, context_of ds C -> exists l, forall l', l <= l' ->
       kernel_check_at_normal C (S (max_term_depth L)) l' check_certificate Q k = true) \/
  (exists v, r = RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) false v)).

(* The guarantee of check.cpp, for arguments given as values or as places. *)
Definition check_refines : Prop := forall refuse a b c d ds revision P e L M n,
  below n M -> context_fits ds -> fits_prop P -> fits_evid e -> limits_fit L ->
  argument_is (State M n) (enc_context ds revision) a -> argument_is (State M n) (enc_prop P) b ->
  argument_is (State M n) (enc_evid e) c -> argument_is (State M n) (enc_limits L) d ->
  realizable (enc_context ds revision) -> realizable (enc_prop P) -> realizable (enc_evid e) -> realizable (enc_limits L) ->
  pure (kernel refuse entry_point [a; b; c; d]) M n (decided ds revision L P e) (refused_request refuse).

Lemma argument_kept : forall s t v r, memory s = memory t -> argument_is s v r -> argument_is t v r.
Proof.
  intros [M n] [M' n'] v r E A d. specialize (A d). cbn [memory] in E. subst M'.
  destruct r as [w|p|p]; cbn in *; [injection A as ->; reflexivity| |];
    unfold load in *; cbn [memory] in *; destruct (fetch M p) as [[]|]; try discriminate; injection A as ->; reflexivity.
Qed.

Lemma verdict_accepted : forall Q revision v T U, accepted Q revision v ->
  verdict_of (RVal (VExp T U true v)) = Publishes (enc_of_prop Q).
Proof. intros Q revision v T U ->. reflexivity. Qed.

Section Composition.

Hypothesis check_ok : check_refines.

Lemma run_ends : forall c, callable c -> exists o,
  ends (kernel (refused c) entry_point [context_argument c; goal_argument c; evidence_argument c; limits_argument c])
    (before c) o /\
  match o with
  | Returned t r => memory t = memory (before c) /\ decided (definitions c) (revision c) (limits c) (goal c) (evidence c) r
  | Raised t x => memory t = memory (before c) /\ refused_request (refused c) x
  | Undefined | Terminated => False
  end.
Proof.
  intros c (B & Fds & Ctx & FP & Fe & FL & A1 & A2 & A3 & A4 & R1 & R2 & R3 & R4). destruct c as [refuse dep [M n] ds rev C P e L a b cv dv].
  cbn [refused depth before definitions revision model_context goal evidence limits context_argument goal_argument
    evidence_argument limits_argument memory next] in *.
  destruct (check_ok refuse a b cv dv ds rev P e L M n B Fds FP Fe FL A1 A2 A3 A4 R1 R2 R3 R4) as [o [R H]].
  exists o. split; [exact R|]. destruct o as [t r|t x| |]; try exact H; destruct H as (HM & _ & H); auto.
Qed.

Theorem kernel_refines : native_kernel_refinement.
Proof.
  intros c Hc. destruct (run_ends c Hc) as [o [[N R] H]]. unfold run.
  set (args := [context_argument c; goal_argument c; evidence_argument c; limits_argument c]) in *.
  destruct (kernel (refused c) entry_point args (depth c) (before c)) as [o'|] eqn:E; [|exact I].
  assert (o' = o) as ->.
  { pose proof (kernel_deeper _ _ _ _ _ (Nat.max (depth c) N) _ (Nat.le_max_l _ _) E) as E'.
    rewrite (R (Nat.max (depth c) N) (Nat.le_max_r _ _)) in E'. injection E' as ->. reflexivity. }
  pose proof Hc as (_ & _ & Ctx & _ & _ & _ & _ & A2 & A3 & _).
  destruct o as [t r|t x| |]; try contradiction; cbn [ends_well].
  - destruct H as [HM [(v & Q & k & -> & HA & HP & He & K) | (v & ->)]].
    + rewrite (verdict_accepted _ _ _ _ _ HA). split; [split|].
      * rewrite HP. reflexivity.
      * exists Q. split; [exact HP|]. destruct (K _ Ctx) as [l Kl]. exists k, (S (max_term_depth (limits c))), l.
        split; [exact He | exact (Kl l (le_n l))].
      * split; eapply argument_kept; [symmetry; exact HM | exact A2 | symmetry; exact HM | exact A3].
    + cbn [verdict_of]. split; [exact I|].
      split; eapply argument_kept; [symmetry; exact HM | exact A2 | symmetry; exact HM | exact A3].
  - destruct H as [_ [-> R']]. exact R'.
Qed.

Theorem kernel_terminates : native_kernel_terminates.
Proof.
  intros c Hc. destruct (run_ends c Hc) as [o [[N R] _]]. exists N. intros more.
  rewrite (R (N + more) ltac:(lia)). discriminate.
Qed.

Theorem kernel_sound : native_kernel_soundness.
Proof. exact (refinement_suffices kernel_refines). Qed.

Lemma enc_prop_false : forall X, enc_prop X = enc_prop NFalse -> X = NFalse.
Proof. intros [] E; cbn in E; try discriminate; reflexivity. Qed.
Lemma native_false : forall P, native_of_prop P = NFalse -> P = PFalse.
Proof. intros [] E; cbn in E; try discriminate; reflexivity. Qed.

Theorem kernel_consistent : native_kernel_consistent.
Proof.
  intros c after r published Hc Run V [I] E. pose proof (kernel_refines c Hc) as W.
  rewrite Run in W. cbn [ends_well] in W. rewrite V in W. destruct W as [[Same [P [Goal _]]] _].
  destruct (kernel_sound c after r published Hc Run V) as [Q [HQ Hold]].
  rewrite HQ in E. unfold enc_of_prop in E.
  pose proof (native_false Q (enc_prop_false _ E)) as ->. exact (Hold I).
Qed.

End Composition.
