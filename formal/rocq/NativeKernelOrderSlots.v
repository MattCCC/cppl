From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations
  NativeCxxArgumentOrder NativeCxxOperandSelection.
From CppL Require Import NativeKernelOperandChoice.
From CppL Require Import NativeKernelAdaptiveOrder.
From CppL Require Import NativeKernelScriptedOrder.
From CppL Require Import NativeKernelOrderBallots.
From CppL Require Import NativeKernelOrderCompiler.
From CppL Require Import NativeKernelOrderUniform NativeKernelOrderStability.
From CppL Require Import NativeKernelOrderTrace.
From CppL Require Import NativeKernelTraceReplay.
From CppL Require Import NativeKernelOrderDepthTest.
From CppL Require Import NativeKernelOrderProfiles NativeKernelScheduleTransport NativeKernelExactSlots NativeKernelTrialTransport NativeKernelOrderPartition NativeKernelOrderPrefix NativeKernelOrderResults NativeKernelOrderExecution NativeKernelOrderProbe NativeKernelProbeDepth.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Lemma slots_sym : forall us vs, same_slots us vs -> same_slots vs us.
Proof.
  intros * Both. induction Both as [|u v us vs Step _ IH];constructor;[|assumption].
  intros d s. symmetry. apply Step.
Qed.

Lemma slots_trans : forall us vs, same_slots us vs ->
  forall ws, same_slots vs ws -> same_slots us ws.
Proof.
  intros * First. induction First as [|u v us vs Step _ IH];intros ws Second.
  - inversion Second. constructor.
  - inversion Second as [|? w ? rest Next Tail];subst.
    constructor;[|exact (IH _ Tail)]. intros d s. transitivity (act v d s);[apply Step|apply Next].
Qed.

Lemma slots_length : forall us vs, same_slots us vs -> length us = length vs.
Proof. intros * Both. induction Both;cbn;congruence. Qed.

Theorem slots_steady : forall us vs, same_slots us vs -> steady_arguments us -> steady_arguments vs.
Proof.
  intros * Both. induction Both as [|u v us vs Step _ IH];intros Good;[constructor|].
  apply Forall_cons_iff in Good as [Stable Rest].
  constructor;[|now apply IH]. intros d s o Hit j Le.
  rewrite <- (Step d s) in Hit. rewrite <- (Step j s). exact (Stable _ _ _ Hit _ Le).
Qed.

Lemma slot_split : forall us vs ls u rs, same_slots us vs -> us = ls ++ u::rs ->
  exists lefts v rights, vs = lefts ++ v::rights /\
    same_slots ls lefts /\ same_action u v /\ same_slots rs rights.
Proof.
  intros us vs ls u rs Both ->. revert vs Both.
  induction ls as [|x xs IH];intros vs Both.
  - inversion Both as [|? v ? ys First Rest];subst. exists [],v,ys.
    split;[reflexivity|split;[constructor|now split]].
  - inversion Both as [|? y ? ys First Rest];subst.
    destruct (IH _ Rest) as (ls & v & rs' & -> & L & Step & R).
    exists (y::ls),v,rs'. split;[reflexivity|]. split;[now constructor|now split].
Qed.

Theorem slot_choice : forall i x xs y ys ls u rs lefts v rights,
  same_slots (x::xs) (y::ys) ->
  take_operand i x xs = (ls,u,rs) -> take_operand i y ys = (lefts,v,rights) ->
  same_slots ls lefts /\ same_action u v /\ same_slots rs rights.
Proof.
  intros * Both A B.
  destruct (take_operand_split _ _ _ _ _ _ A) as [First Size].
  destruct (take_operand_split _ _ _ _ _ _ B) as [Second Size'].
  destruct (slot_split _ _ _ _ _ Both First) as (l & w & r & Eq & L & Step & R).
  pose proof (slots_length _ _ Both) as Count. cbn [length] in Count.
  destruct (position_unique _ _ _ _ _ _ _ _ _ Second Eq eq_refl
    ltac:(rewrite <- (slots_length _ _ L),Size,Size';injection Count as ->;reflexivity))
    as [-> [-> ->]]. now split;[|split].
Qed.

Lemma slot_tail : forall ls lefts rs rights, same_slots ls lefts -> same_slots rs rights ->
  same_slots (ls ++ rs) (lefts ++ rights).
Proof. intros. now apply Forall2_app. Qed.

Theorem slot_read_plan : forall plan us vs, same_slots us vs ->
  same_slots (read_plan plan us) (read_plan plan vs).
Proof.
  induction plan as [|i ps IH];intros us vs Both;[assumption|].
  destruct us as [|x xs],vs as [|y ys];try solve [inversion Both;constructor].
  cbn [read_plan]. destruct (take_operand i x xs) as [[ls u] rs] eqn:A.
  destruct (take_operand i y ys) as [[l v] r] eqn:B.
  destruct (slot_choice _ _ _ _ _ _ _ _ _ _ _ Both A B) as [L [Step R]].
  constructor;[assumption|]. apply IH. now apply slot_tail.
Qed.

Theorem slot_partition : forall plan us vs, same_slots us vs ->
  same_slots (touched plan us) (touched plan vs) /\ same_slots (pending plan us) (pending plan vs).
Proof.
  induction plan as [|i ps IH];intros us vs Both;[split;[constructor|assumption]|].
  destruct us as [|x xs],vs as [|y ys];try solve [inversion Both;split;constructor].
  cbn [touched pending]. destruct (take_operand i x xs) as [[ls u] rs] eqn:A.
  destruct (take_operand i y ys) as [[l v] r] eqn:B.
  destruct (slot_choice _ _ _ _ _ _ _ _ _ _ _ Both A B) as [L [Step R]].
  destruct (IH _ _ (slot_tail _ _ _ _ L R)). now split;[constructor|].
Qed.

Theorem slot_computed : forall d us s t xs, computed d us s t xs ->
  forall vs, same_slots us vs -> computed d vs s t xs.
Proof.
  intros * C. induction C as [s|u us s t v r rs Head Tail IH];intros vs Both.
  - inversion Both. constructor.
  - inversion Both as [|? w ? ws Step Rest];subst.
    econstructor;[rewrite <- (Step d s);exact Head|exact (IH _ Rest)].
Qed.
