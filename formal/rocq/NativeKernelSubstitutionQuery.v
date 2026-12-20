From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax CheckedSubstitution NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelSizes NativeKernelBoxes NativeKernelInterface NativeKernelReturnCallOrder NativeKernelIndexParameterOrder NativeKernelIndexOrderExact NativeKernelIndexOrderClock NativeKernelDepth NativeKernelIndexOrderAgreement NativeKernelIndexClient NativeKernelSubstitution NativeKernelIndexShift NativeKernelSubstitutionCalls NativeKernelSubstitutionLayer NativeKernelNestedSubstitution NativeKernelSubstitutionSchedule NativeKernelSubstitutionPlan.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.


Inductive substitution_request :=
| ShiftTerm (t : term) (n k : nat)
| ShiftProposition (p : prop) (n k : nat)
| InstantiateTerm (t u : term) (k : nat)
| InstantiateProposition (p : prop) (u : term) (k : nat).

Definition request_checked job :=
  match job with
  | ShiftTerm t n k => option_map enc_of_term (checked_shift index_bound n k t)
  | ShiftProposition p n k => option_map enc_of_prop (checked_pshift index_bound n k p)
  | InstantiateTerm t u k => option_map enc_of_term (checked_inst index_bound u k t)
  | InstantiateProposition p u k => option_map enc_of_prop (checked_pinst index_bound u k p)
  end.

Definition request_valid job M a b c :=
  match job with
  | ShiftTerm t n k =>
    gives M a (enc_of_term t) /\ gives M b (V_index n) /\ gives M c (V_index k) /\
    term_fits t /\ fits_index n /\ fits_index k
  | ShiftProposition p n k =>
    gives M a (enc_of_prop p) /\ gives M b (V_index n) /\ gives M c (V_index k) /\
    prop_fits p /\ fits_index n /\ fits_index k
  | InstantiateTerm t u k =>
    gives M a (enc_of_term t) /\ gives M b (enc_of_term u) /\ gives M c (V_index k) /\
    term_fits t /\ term_fits u /\ fits_index k
  | InstantiateProposition p u k =>
    gives M a (enc_of_prop p) /\ gives M b (enc_of_term u) /\ gives M c (V_index k) /\
    prop_fits p /\ term_fits u /\ fits_index k
  end.

Definition invoke_request g job :=
  match job with
  | ShiftTerm _ _ _ => ts g | ShiftProposition _ _ _ => ps g
  | InstantiateTerm _ _ _ => ti g | InstantiateProposition _ _ _ => pi g
  end.

Definition request_result (answer : option value) r :=
  exists v, answer = Some v /\ r = RVal v.

Lemma encode_computation : forall A (o : option A) enc fits m M n,
  pure m M n (computes o enc fits) (overflows o) ->
  pure m M n (request_result (option_map enc o)) (overflows (option_map enc o)).
Proof.
  intros * [[t r|t e| |] [Done Post]]; try contradiction.
  - exists (Returned t r). split; [exact Done|].
    destruct Post as [Mem [Clock [x [-> [-> Good]]]]].
    repeat split; try assumption. exists (enc x). auto.
  - exists (Raised t e). split; [exact Done|].
    destruct Post as [Mem [Clock Fault]]. split; [exact Mem|]. split; [exact Clock|].
    destruct Fault as [Space|[Kind ->]]; [now left|right; auto].
Qed.

Theorem invoke_correct : forall g, correct_calls g ->
  forall job M m a b c, below m M -> request_valid job M a b c ->
  pure (invoke_request g job a b c) M m
    (request_result (request_checked job)) (overflows (request_checked job)).
Proof.
  intros g [TS [PS [TI [PI _]]]] job M m a b c Below Ready.
  destruct job; destruct Ready as [A [B [C [D [E F]]]]]; cbn [invoke_request request_checked];
    eapply encode_computation; [eapply TS|eapply PS|eapply TI|eapply PI]; eassumption.
Qed.

Theorem planned_request : forall refuse plan job M m a b c, below m M ->
  request_valid job M a b c ->
  pure (invoke_request (plan_calls refuse plan) job a b c) M m
    (request_result (request_checked job)) (overflows (request_checked job)).
Proof. intros. apply invoke_correct; [apply plans_correct|assumption|assumption]. Qed.
