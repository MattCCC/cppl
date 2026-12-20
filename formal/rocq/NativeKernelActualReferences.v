From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeKernelGroupedFunctions NativeKernelAdjacentReferences.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Section Actual.
Variable N : names.
Variable sc : scope.

Definition eligible (arg : param * rv) :=
  match plan_one N sc (fst arg) (snd arg) with Some _ => true | None => false end.

Lemma eligible_exact : forall p r,
  eligible (p,r) = true <-> exists item, plan_one N sc p r = Some item.
Proof.
  intros p r. unfold eligible. cbn [fst snd]. destruct (plan_one N sc p r).
  - split; [intros; eexists; reflexivity|reflexivity].
  - split; [discriminate|intros [? H]; discriminate].
Qed.

Lemma eligible_checks : forall p r,
  eligible (p,r) = (resolved_ref N sc p && place_input r)%bool.
Proof.
  intros p r. unfold eligible, plan_one, resolved_ref. cbn [fst snd].
  destruct (is_reference (par_type p)), (resolved N sc (par_type p)), r; reflexivity.
Qed.

Lemma actual_pair_sound : forall ps args,
  consecutive eligible (combine ps args) = true ->
  consecutive (resolved_ref N sc) ps = true.
Proof.
  induction ps as [|p ps IH]; intros [|r args] Pair; try discriminate.
  destruct ps as [|q ps], args as [|u args]; try discriminate.
  cbn [combine consecutive] in Pair |- *.
  apply orb_true_iff in Pair as [Here|Later].
  - rewrite !eligible_checks in Here. apply orb_true_iff. left. repeat rewrite andb_true_iff in *. tauto.
  - apply orb_true_iff. right. exact (IH (u::args) Later).
Qed.

Lemma direct_pair_complete : forall ps args,
  length ps = length args -> forallb place_input args = true ->
  consecutive eligible (combine ps args) = consecutive (resolved_ref N sc) ps.
Proof.
  induction ps as [|p ps IH]; intros [|r args] Len Direct; try discriminate; try reflexivity.
  destruct ps as [|q ps], args as [|u args]; try discriminate; try reflexivity.
  apply andb_true_iff in Direct as [R Rest].
  pose proof (IH (u::args) (Nat.succ_inj _ _ Len) Rest) as Same.
  apply andb_true_iff in Rest as [U _].
  cbn [combine consecutive] in Same |- *. rewrite Same, !eligible_checks, R, U.
  now rewrite !andb_true_r.
Qed.

Theorem pair_witness : forall ps args,
  consecutive eligible (combine ps args) = true <->
  exists head p r q u tail i j,
    combine ps args = head ++ (p,r) :: (q,u) :: tail /\
    plan_one N sc p r = Some i /\ plan_one N sc q u = Some j.
Proof.
  intros. rewrite consecutive_exact. split.
  - intros (l & [p r] & [q u] & t & Eq & P & Q).
    apply eligible_exact in P as [i P]. apply eligible_exact in Q as [j Q].
    exists l,p,r,q,u,t,i,j. auto.
  - intros (l & p & r & q & u & t & i & j & Eq & P & Q).
    exists l,(p,r),(q,u),t. rewrite !eligible_exact. eauto.
Qed.
End Actual.
