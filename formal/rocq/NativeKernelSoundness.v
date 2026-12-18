(* The native kernel's obligations, composed from the guarantee of `check`.

   The run of check from its C++ source, at any depth, ends; it has no
   undefined behaviour, leaves the caller's objects as they were, throws
   nothing but a failure to get storage, and returns a rejection or an Acceptance whose
   proposition the model accepts on the same evidence. Each obligation of
   tools/formal/audit/NativeObligations.v follows from that one guarantee. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate KernelFuel EvidenceReplay NativeExecution
  NativeKernelObjects NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic
  NativeCxxRepresentation NativeKernelProgram NativeKernelEncoding NativeKernelInterface NativeKernelRepresentation
  NativeKernelDepth KernelEntry NativeObligations.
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
  pure (kernel refuse entry_point [a; b; c; d]) M n (decided ds revision L P e) only_allocation.

Lemma argument_kept : forall s t v r, memory s = memory t -> argument_is s v r -> argument_is t v r.
Proof.
  intros [M n] [M' n'] v r E A d. specialize (A d). cbn [memory] in E. subst M'.
  destruct r as [w|p|p]; cbn in *; [injection A as ->; reflexivity| |];
    unfold load in *; cbn [memory] in *; destruct (fetch M p) as [[]|]; try discriminate; injection A as ->; reflexivity.
Qed.

Lemma verdict_accepted : forall Q revision v T U, accepted Q revision v ->
  verdict_of (RVal (VExp T U true v)) = Publishes (enc_of_prop Q).
Proof. intros Q revision v T U ->. reflexivity. Qed.

(* What the caller's objects are in the memory they lie in: every number in
   range and every container no longer than the library allows. *)
Lemma lies_representable : forall c v, lies c v -> representable (machine c) kernel_underlying v.
Proof. intros c v H. pose proof (native_representable _ _ _ _ H) as R. exact (Forall_inv R). Qed.

(* Recover a single request, with its operation and part number, from the
   first failure of the actual sequence of demands. *)
Lemma serve_failure : forall E op ds part e, serve E op part ds = Some e -> failure_of E e.
Proof.
  intros E op ds. induction ds as [|d ds IH]; intros part e S; cbn [serve] in S; [discriminate|].
  destruct (demand_of E op d) as [a l| |r] eqn:D.
  - injection S as <-. exists op, part, d. rewrite D. split; [reflexivity|]. exact (invalid_exceeds _ _ _ _ _ D).
  - exact (IH _ _ S).
  - destruct (Z.ltb_spec difference_max (bytes r)) as [B|B].
    + injection S as <-. exists op, part, d. rewrite D. right. auto.
    + destruct (refuses E op part r) eqn:R; [|exact (IH _ _ S)].
      injection S as <-. exists op, part, d. rewrite D. left. split; [reflexivity|]. split; [|exact R].
      destruct (demand_sized E op d r D) as [[L _] A]. split; [split; assumption|exact A].
Qed.

Lemma failure_caused : forall E f args d s t x,
  kernel E f args d s = Some (Raised t x) -> only_allocation x -> failure_of E x.
Proof.
  intros E f args d s t x R A. destruct (kernel_refused _ _ _ _ _ _ _ R A) as (op & i & ds & S).
  exact (serve_failure E op ds i x S).
Qed.

Section Composition.

Hypothesis check_ok : check_refines.

Lemma run_ends : forall c, callable c -> exists o,
  ends (kernel (machine c) entry_point [context_argument c; goal_argument c; evidence_argument c; limits_argument c])
    (before c) o /\
  match o with
  | Returned t r => memory t = memory (before c) /\ decided (definitions c) (revision c) (limits c) (goal c) (evidence c) r
  | Raised t x => memory t = memory (before c) /\ only_allocation x
  | Undefined | Terminated => False
  end.
Proof.
  intros c (B & Ctx & A1 & A2 & A3 & A4 & R1 & R2 & R3 & R4).
  apply lies_representable, context_member_fits in R1. apply lies_representable, prop_fits' in R2.
  apply lies_representable, evidence_fits in R3. apply lies_representable, limits_member_fit in R4.
  destruct c as [refuse low dep [M n] ds rev C P e L a b cv dv].
  cbn [machine low_byte_first depth before definitions revision model_context goal evidence limits context_argument goal_argument
    evidence_argument limits_argument memory next] in *.
  destruct (check_ok refuse a b cv dv ds rev P e L M n B R1 R2 R3 R4 A1 A2 A3 A4) as [o [R H]].
  exists o. split; [exact R|]. destruct o as [t r|t x| |]; try exact H; destruct H as (HM & _ & H); auto.
Qed.

Lemma completed_run : forall c o, callable c -> run c = Some o ->
  match o with
  | Returned t r => memory t = memory (before c) /\ decided (definitions c) (revision c) (limits c) (goal c) (evidence c) r
  | Raised t x => memory t = memory (before c) /\ only_allocation x
  | Undefined | Terminated => False
  end.
Proof.
  intros c o' Hc E. destruct (run_ends c Hc) as [o [[N R] H]]. unfold run in E.
  set (args := [context_argument c; goal_argument c; evidence_argument c; limits_argument c]) in *.
  pose proof (kernel_deeper _ _ _ _ _ (Nat.max (depth c) N) _ (Nat.le_max_l _ _) E) as E'.
  rewrite (R (Nat.max (depth c) N) (Nat.le_max_r _ _)) in E'. injection E' as ->. exact H.
Qed.

(* A call may borrow any of its four arguments. The full caller store, and
   the storage of all four objects, survive both return and unwinding. *)
Definition retained (c : call) (t : state) (r : rv) (v : value) : Prop :=
  argument_is t v r /\ Forall (held (machine c)) (stored v).

Lemma argument_retained : forall c t r v, memory (before c) = memory t ->
  argument_is (before c) v r -> lies c v -> retained c t r v.
Proof.
  intros c t r v H A R. split; [eapply argument_kept; eassumption|].
  apply native_stored_held in R. cbn [flat_map] in R. rewrite app_nil_r in R. exact R.
Qed.

Definition caller_intact (c : call) (t : state) : Prop :=
  memory t = memory (before c) /\
  retained c t (context_argument c) (enc_context (definitions c) (revision c)) /\
  retained c t (goal_argument c) (enc_prop (goal c)) /\
  retained c t (evidence_argument c) (enc_evid (evidence c)) /\
  retained c t (limits_argument c) (enc_limits (limits c)).

Lemma retained_all : forall c t, callable c -> memory t = memory (before c) -> caller_intact c t.
Proof.
  intros c t (_ & _ & A1 & A2 & A3 & A4 & R1 & R2 & R3 & R4) M.
  split; [exact M|]. symmetry in M. split; [exact (argument_retained c t _ _ M A1 R1)|].
  split; [exact (argument_retained c t _ _ M A2 R2)|].
  split; [exact (argument_retained c t _ _ M A3 R3) | exact (argument_retained c t _ _ M A4 R4)].
Qed.

Lemma storage_kept : forall c, callable c ->
  match run c with
  | None => True
  | Some (Returned t _) | Some (Raised t _) => caller_intact c t
  | Some Undefined | Some Terminated => False
  end.
Proof.
  intros c H. destruct (run c) as [o|] eqn:Run; [|exact Logic.I].
  pose proof (completed_run c o H Run) as K. destruct o; try contradiction; apply retained_all; first [exact H | exact (proj1 K)].
Qed.

Theorem kernel_refines : native_kernel_refinement.
Proof.
  intros c Hc. destruct (run c) as [o|] eqn:E; [|exact I].
  pose proof (completed_run c o Hc E) as H. unfold run in E.
  pose proof Hc as (_ & Ctx & _ & A2 & A3 & _).
  destruct o as [t r|t x| |]; try contradiction; cbn [ends_well].
  - destruct H as [HM [(v & Q & k & -> & HA & HP & He & K) | (v & ->)]].
    + rewrite (verdict_accepted _ _ _ _ _ HA). split; [split|].
      * rewrite HP. reflexivity.
      * exists Q. split; [exact HP|]. destruct (K _ Ctx) as [l Kl]. exists k, (S (max_term_depth (limits c))), l.
        split; [exact He | exact (Kl l (le_n l))].
      * split; eapply argument_kept; [symmetry; exact HM | exact A2 | symmetry; exact HM | exact A3].
    + cbn [verdict_of]. split; [exact I|].
      split; eapply argument_kept; [symmetry; exact HM | exact A2 | symmetry; exact HM | exact A3].
  - destruct H as [HM A]. split; [exact HM|]. exact (failure_caused _ _ _ _ _ _ _ E A).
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
