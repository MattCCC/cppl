From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxParser NativeKernelReferenceEvaluation NativeKernelReferenceInstall NativeKernelInterleavedReferences NativeCxxEquations NativeCxxSimpleCalls NativeKernelImmediateCall NativeKernelImmediateExpression NativeKernelNamedOperands NativeKernelCallSites NativeKernelReferenceActivation NativeKernelTransferCheck NativeKernelReferenceGather NativeKernelReferenceAdmission.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Section Entry.
Variable N : names.
Variable sc : scope.
Variable xs : list (param * operand).

Definition admitted_plan d s :=
  match gather d s (map snd xs) with
  | Some rs => entry_plan N sc (map fst xs) rs s
  | None => None
  end.

Theorem admission_exact : forall d s plan, admitted_plan d s = Some plan <->
  exists rs, gather d s (map snd xs) = Some rs /\
    reference_plan N sc (map fst xs) rs = Some plan /\ live_plan s plan.
Proof.
  intros. unfold admitted_plan. split.
  - destruct (gather d s (map snd xs)) as [rs|] eqn:Take; [|discriminate].
    intros Valid. exists rs. split; [reflexivity|]. now apply plan_valid.
  - intros (rs & Read & Resolved & Live). rewrite Read. apply plan_valid. auto.
Qed.

Lemma refused_plan : forall d s, Forall (ref_operand d s) xs ->
  (admitted_plan d s = None <->
   (exists u, In u (map snd xs) /\ act u d s = Some Undefined) \/
   exists rs, gather d s (map snd xs) = Some rs /\
     (reference_plan N sc (map fst xs) rs = None \/
      exists plan, reference_plan N sc (map fst xs) rs = Some plan /\ ~ live_plan s plan)).
Proof.
  intros * Good. rewrite <- (gather_missing _ _ _ (direct_operands _ _ _ Good)).
  unfold admitted_plan, entry_plan. split.
  - destruct (gather d s (map snd xs)) as [rs|]; [|auto].
    intros Bad. right. exists rs. split; [reflexivity|].
    destruct (reference_plan N sc (map fst xs) rs) as [plan|]; [|auto].
    right. exists plan. split; [reflexivity|]. intros Live.
    apply test_plan_exact in Live. rewrite Live in Bad. discriminate.
  - intros [Read|(rs & Read & [Unresolved|(plan & Capture & Invalid)])].
    + now rewrite Read.
    + now rewrite Read,Unresolved.
    + rewrite Read,Capture. destruct (test_plan s plan) eqn:Test; [|reflexivity].
      exfalso. apply Invalid. now apply test_plan_exact.
Qed.

Variable layout : sym -> option (list (sym * rty * option value)).
Variable E : platform.

Theorem reference_entry : forall d s, Forall (ref_operand d s) xs ->
  forall pick env k,
  interleaved N layout E sc pick xs env k d s =
    match admitted_plan d s with
    | Some plan => k (activate plan env) d s
    | None => Some Undefined
    end.
Proof.
  intros * Good pick env k.
  rewrite interleaved_exact by exact Good. unfold bind_after, admitted_plan.
  rewrite gather_exact by now apply direct_operands.
  destruct (gather d s (map snd xs)) as [rs|] eqn:Read; [|reflexivity].
  exact (direct_binding_result _ _ _ _ (gather_kinds _ _ _ Good)
    (gather_places _ _ _ Good _ Read) _ _ _ _ _ _).
Qed.

Theorem entry_survives : forall d s, Forall (ref_operand d s) xs ->
  forall pick env k,
  interleaved N layout E sc pick xs env k d s <> Some Undefined <->
  exists plan, admitted_plan d s = Some plan /\ k (activate plan env) d s <> Some Undefined.
Proof.
  intros * Good pick env k. rewrite reference_entry by assumption.
  destruct (admitted_plan d s) as [plan|].
  - split; [intros; now exists plan|]. intros [p [Eq Run]]. now injection Eq as <-.
  - split; [intros H; exfalso; apply H; reflexivity|intros [p [Bad _]]; discriminate].
Qed.

Theorem admitted_probe : forall d s, Forall (ref_operand d s) xs ->
  forall pick env,
  (exists plan, admitted_plan d s = Some plan) <->
  interleaved N layout E sc pick xs env (fun _ => NativeCxxMachine.ret (RVal VUnit)) d s =
    Some (Returned s (RVal VUnit)).
Proof.
  intros * Good pick env. rewrite reference_entry by assumption.
  destruct (admitted_plan d s) as [p|].
  - split; [reflexivity|intros; now exists p].
  - split; [intros [p H]; discriminate|discriminate].
Qed.
End Entry.
