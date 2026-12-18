(* Start at the public entry, including executions that refuse the
   proof or throw. No result from a run in the default order is needed. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution KernelFuel EvidenceReplay
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes NativeKernelUnder NativeKernelValidation
  NativeKernelRefutes NativeKernelContextAgreement KernelEntry NativeObligations NativeKernelSoundness
  NativeCxxPlatform NativeCxxOperandSelection NativeKernelGuardSelection NativeKernelGuardProducts
  NativeKernelAcceptance NativeKernelSelectedGuard NativeKernelOrderedEntry NativeKernelPremiseOrders
  NativeKernelRepresentation NativeKernelCheckRefinement NativeKernelFrameBufferPublication.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.


Definition premise_evidence (e : native_evid) :=
  match e with NEInd _ _ _ | NEExE _ _ _ => True | _ => False end.

Definition check_in_order pick c :=
  selected_entry pick (machine c)
    [context_argument c; goal_argument c; evidence_argument c; limits_argument c].

Definition ordered_verdict c r :=
  verdict_of r = Refuses \/
  exists P v,
    r = RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) true v) /\
    accepted P (revision c) v /\ verdict_of r = Publishes (enc_of_prop P) /\ sound_goal c P.

Lemma ordered_outcome : forall c r, callable c ->
  replayable (definitions c) (revision c) (limits c) (goal c) (evidence c) r ->
  ordered_verdict c r.
Proof.
  intros c r Call [(v & Q & k & -> & A & Goal & Decode & Good & Checked & _)|[v ->]]; [|now left].
  right. exists Q, v. split; [reflexivity|]. split; [exact A|].
  split; [exact (verdict_accepted _ _ _ _ _ A)|].
  exact (checked_sound _ _ _ Call Goal Good Decode Checked).
Qed.

Theorem ordered_publication : forall c, callable c -> premise_evidence (evidence c) ->
  forall pick, wp (check_in_order pick c)
    (fun t r => caller_intact c t /\ next (before c) <= next t /\ ordered_verdict c r)
    (fun t x => caller_intact c t /\ next (before c) <= next t /\ only_allocation x)
    (before c).
Proof.
  intros c Call Form pick.
  assert (Cases : guard_case pick (machine c) (evidence c)).
  { destruct (premise_orders pick (machine c)) as [Ind Open].
    destruct (evidence c); try contradiction; [apply Ind|apply Open]. }
  pose proof Call as (B & Ctx & A & G & K & D & R1 & R2 & R3 & R4).
  apply lies_representable, context_member_fits in R1. apply lies_representable, prop_fits' in R2.
  apply lies_representable, evidence_fits in R3. apply lies_representable, limits_member_fit in R4.
  unfold check_in_order. destruct (before c) as [M n] eqn:Entry.
  cbn [memory next] in B.
  eapply wp_mono; [exact (ordered_replayable type_of_ok describe_kind_holds check_under_holds pick
    (machine c) _ _ _ _ _ (revision c) _ (evidence c) _ M n Cases B R1 R2 R3 R4 A G K D)| |].
  - intros t r [Store [Time Verdict]]. split; [apply retained_all; [exact Call|now rewrite Entry]|].
    split; [exact Time|exact (ordered_outcome _ _ Call Verdict)].
  - intros t x [Store [Time Fail]]. split; [apply retained_all; [exact Call|now rewrite Entry]|].
    exact (conj Time Fail).
Qed.
