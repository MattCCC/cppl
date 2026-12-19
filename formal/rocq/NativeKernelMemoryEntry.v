(* Operational safety does not require the caller to supply a logical
   model. Interpretation is conditional only at the point of concluding
   truth. All four arguments may be interior references. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution KernelFuel EvidenceReplay
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes NativeKernelUnder NativeKernelValidation
  NativeKernelRefutes NativeKernelContextAgreement KernelEntry NativeObligations NativeKernelSoundness
  NativeCxxPlatform NativeCxxOperandSelection NativeKernelGuardSelection NativeKernelGuardProducts
  NativeKernelAcceptance NativeKernelSelectedGuard NativeKernelOrderedEntry NativeKernelOrderedPublication NativeKernelRecursiveFrame NativeKernelChildCases
  NativeKernelRecursiveEntry NativeKernelRecursiveEvidence NativeKernelFacts
  NativeKernelRepresentation NativeKernelCheckRefinement NativeKernelFrameBufferPublication
  NativeKernelRecursivePublication NativeKernelFrameWalks NativeKernelRoutedEvidence NativeKernelRoutedPublication
  NativeCxxOperands NativeCxxParameterCell NativeCxxParameterOrder NativeKernelGuardParameters
  NativeKernelGuardBindingOrder NativeKernelInterleavedGuards NativeKernelCombinedBindings NativeKernelInitializedRoot
  NativeKernelInitializedValidator NativeKernelCombinedEntry NativeKernelBranchOrder NativeKernelBranchEvidence NativeKernelBranchEntry
  NativeKernelInitializedQueries NativeKernelBranchPublication NativeKernelQueryPublication NativeKernelDepth
  NativeKernelUniversalPublication NativeKernelNestedQueries NativeKernelLiveEntry NativeKernelLivePublication
  NativeCxxRepresentation NativeKernelOwnerStorage NativeKernelCallerLifetime NativeKernelCallerHistory NativeKernelArgumentOwners.
Import ListNotations.
Local Open Scope nat_scope.

Theorem captured_supplied : forall c, supplied c ->
  exists o, ends (public_entry c) (before c) o /\ public_exit c o.
Proof.
  intros c Call. apply supplied_decision; [exact Call|].
  destruct Call as (B & A & G & K & D & R1 & R2 & R3 & R4).
  apply lies_representable, context_member_fits in R1. apply lies_representable, prop_fits' in R2.
  apply lies_representable, evidence_fits in R3. apply lies_representable, limits_member_fit in R4.
  destruct (before c) as [M n]. cbn [memory next] in B |- *.
  exact (check_holds (machine c) _ _ _ _ _ (revision c) _ _ _ M n B R1 R2 R3 R4 A G K D).
Qed.

Lemma finished_entry : forall c o, supplied c -> forall d,
  public_entry c d (before c) = Some o ->
  ends (public_entry c) (before c) o /\ public_exit c o /\
    forall t x, o = Raised t x -> failure_of (machine c) x.
Proof.
  intros c o Call d Done.
  destruct (captured_supplied c Call) as [z [[k Later] Safe]].
  pose proof (kernel_deeper _ _ _ _ d (d+k) _ (Nat.le_add_r d k) Done) as Longer.
  unfold public_entry in Later. rewrite Later in Longer by lia. injection Longer as <-.
  split; [exists k; exact Later|]. split; [exact Safe|].
  intros t x ->. exact (failure_caused _ _ _ _ _ _ _ Done (proj2 (proj2 Safe))).
Qed.

Inductive checked_run (c : call) (o : outcome state rv) : Prop :=
| SourceDepth d : public_entry c d (before c) = Some o -> checked_run c o
| SelectedEnd pick tables traversal choices queries inner validate bind types :
    ends (live_check pick tables traversal choices queries inner validate bind types c)
      (before c) o -> checked_run c o
| SystemEnd linear pick tables traversal choices queries inner validate bind types :
    ends (system_check (Some linear) pick tables traversal choices queries inner validate bind types c)
      (before c) o -> checked_run c o.

Theorem run_safe : forall c o,
  supplied c -> checked_run c o -> public_exit c o /\ o <> Undefined /\ o <> Terminated.
Proof.
  intros c o Call Run.
  assert (Safe : public_exit c o).
  { destruct Run as [d R|pick tables traversal choices queries inner validate bind types R
                      |linear pick tables traversal choices queries inner validate bind types R].
    - exact (proj1 (proj2 (finished_entry c o Call d R))).
    - exact (proj1 (completed_system_check c Call None _ _ _ _ _ _ _ _ _ o R)).
    - exact (proj1 (completed_system_check c Call (Some linear) _ _ _ _ _ _ _ _ _ o R)). }
  split; [exact Safe|]. split; intros ->; exact Safe.
Qed.

Definition exit_state (s : state) (o : outcome state rv) : state :=
  match o with Returned t _ | Raised t _ => t | Undefined | Terminated => s end.

Theorem run_preserves : forall c o, live (before c) ->
  supplied c -> checked_run c o ->
  let t := exit_state (before c) o in
  caller_intact c t /\ advances_store (before c) t /\
  (forall p, fetch (memory t) p = fetch (memory (before c)) p) /\
  forall p, expired (before c) p -> expired t p.
Proof.
  intros c o L Call Run.
  destruct (run_safe _ _ Call Run) as [Safe _].
  destruct o as [t r|t x| |]; try contradiction.
  all: destruct Safe as [Keep [Time _]]; cbn [exit_state];
    pose proof (same_store _ _ L (proj1 Keep) Time) as Progress;
    split; [exact Keep|]; split; [exact Progress|]; split;
    [intros p; now rewrite (proj1 Keep)|intros p; exact (expired_later _ _ p Progress)].
Qed.

Definition publication (c : call) (t : state) (r : rv) (published : value) :=
  caller_intact c t /\ r = acceptance_value c /\ published = enc_prop (goal c) /\
  exists P k, goal c = native_of_prop P /\ evidence c = native_of_evid k /\
    forall C, context_of (definitions c) C ->
      (exists l, forall l', l <= l' ->
        kernel_check_at_normal C (S (max_term_depth (limits c))) l' check_certificate P k = true) /\
      forall M : model C, Semantics.holds (m_carrier _ M) (m_interp _ M) [] P.

Theorem run_publication : forall c t r p, supplied c -> checked_run c (Returned t r) ->
  verdict_of r = Publishes p -> publication c t r p.
Proof.
  intros c t r p Call Run Published. destruct (run_safe _ _ Call Run) as [Safe _].
  destruct (exact_publication _ _ _ _ Safe Published) as [R [P _]].
  split; [exact (proj1 Safe)|]. split; [exact R|]. split; [exact P|].
  destruct Safe as [_ [_ [No|(Q & k & v & _ & _ & Goal & Evidence & _ & Replay)]]]; [congruence|].
  now exists Q,k.
Qed.

Theorem memory_publication : forall n owners c t r p,
  history (State [] n) (before c) -> backed c owners ->
  checked_run c (Returned t r) -> verdict_of r = Publishes p ->
  publication c t r p.
Proof.
  intros n owners c t r p H B.
  exact (run_publication _ _ _ _ (from_owners _ _ (proj1 (caller_clock _ _ H)) B)).
Qed.

Theorem memory_completion : forall n owners c,
  history (State [] n) (before c) -> backed c owners ->
  (exists o, ends (public_entry c) (before c) o /\ public_exit c o) /\
  (forall d o, public_entry c d (before c) = Some o ->
    public_exit c o /\ o <> Undefined /\ o <> Terminated /\
    forall t e, o = Raised t e -> failure_of (machine c) e) /\
  forall pick tables traversal choices queries inner validate bind types,
    exists o, ends (live_check pick tables traversal choices queries inner validate bind types c)
      (before c) o /\ public_exit c o.
Proof.
  intros n owners c H B. pose proof (from_owners _ _ (proj1 (caller_clock _ _ H)) B) as Call.
  split; [exact (captured_supplied _ Call)|]. split; [|exact (live_supplied _ Call)].
  intros d o Done. destruct (run_safe _ _ Call (SourceDepth _ _ _ Done)) as [S [U T]].
  exact (conj S (conj U (conj T (proj2 (proj2 (finished_entry _ _ Call d Done)))))).
Qed.

Theorem publications_identical : forall c t r p u v q, supplied c ->
  checked_run c (Returned t r) -> verdict_of r = Publishes p ->
  checked_run c (Returned u v) -> verdict_of v = Publishes q ->
  r = v /\ p = q /\ publication c t r p /\ publication c u v q.
Proof.
  intros c t r p u v q Call First P Second Q.
  pose proof (run_publication _ _ _ _ Call First P) as A.
  pose proof (run_publication _ _ _ _ Call Second Q) as B.
  split; [rewrite (proj1 (proj2 A)), (proj1 (proj2 B)); reflexivity|].
  split; [rewrite (proj1 (proj2 (proj2 A))), (proj1 (proj2 (proj2 B))); reflexivity|].
  exact (conj A B).
Qed.
