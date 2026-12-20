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
From CppL Require Import NativeKernelOrderPrefix NativeKernelOrderPartition NativeKernelOrderResults.
From CppL Require Import NativeKernelOrderExecution.
From CppL Require Import NativeKernelOrderProbe.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Lemma chain_persistent : forall A B (m : exec A) (f : A -> exec B),
  persistent m -> (forall r, persistent (f r)) -> persistent (chain m f).
Proof.
  intros * Step Next d s o Done j Le. unfold chain in *.
  destruct (m d s) as [[t r|t e| |]|] eqn:First;try discriminate;
    rewrite (Step d s _ First j Le);try assumption.
  exact (Next r _ _ _ Done _ Le).
Qed.

Theorem run_persistent : forall A us order run, arranged A us order run ->
  steady_arguments us ->
  forall k, (forall rs, persistent (k rs)) -> persistent (run k).
Proof.
  intros * Arr. induction Arr as [|ls u rs order run Tail IH];intros Good k Body.
  - apply Body.
  - destruct (split_steady _ _ _ Good) as [Stable Rest].
    apply chain_persistent;[assumption|]. intros r. apply IH;[assumption|].
    intros. apply Body.
Qed.

Theorem probe_persistent : forall pick us, steady_arguments us -> persistent (probe pick us).
Proof.
  intros * Good. apply adaptive_persistent;[assumption|].
  intros order run Arr. apply (run_persistent _ _ _ _ Arr Good).
  intros vs d s o Done j High. exact Done.
Qed.

Theorem stop_deeper : forall pick us d s cause, steady_arguments us ->
  stopped pick us d s cause -> cause <> PendingDepth ->
  forall j, d <= j -> stopped pick us j s cause.
Proof.
  intros * Good Stop Actual j High.
  rewrite <- probe_interrupted in Stop |- *.
  destruct cause;[contradiction| | | ];exact (probe_persistent pick us Good _ _ _ Stop _ High).
Qed.

Theorem stop_depth_unique : forall pick us d j s a b, steady_arguments us ->
  stopped pick us d s a -> stopped pick us j s b ->
  a <> PendingDepth -> b <> PendingDepth -> a = b.
Proof.
  intros * Good Left Right A B.
  exact (execution_interruption_unique _ _ _ _ _ _ _ _
    (stop_deeper _ _ _ _ _ Good Left A (d+j) ltac:(lia))
    (stop_deeper _ _ _ _ _ Good Right B (d+j) ltac:(lia))).
Qed.

Theorem probe_arguments_unique : forall pick us d j s t xs v ys, steady_arguments us ->
  probe pick us d s = Some (Returned t xs) -> probe pick us j s = Some (Returned v ys) ->
  t = v /\ xs = ys.
Proof.
  intros * Good Left Right.
  pose proof (persistent_unique _ _ (probe_persistent pick us Good) _ _ _ _ _ Left Right) as Eq.
  injection Eq as -> ->. auto.
Qed.

Theorem itinerary_unique : forall pick us d j s o a, steady_arguments us ->
  probe pick us d s = Some o -> probe pick us j s = Some a ->
  itinerary pick us d s = itinerary pick us j s.
Proof.
  intros * Good L R. unfold itinerary.
  transitivity (attempts pick (length us) [] us (d+j) s).
  - symmetry. exact (attempts_final _ _ _ _ _ _ _ _ _ Good L (d+j) ltac:(lia)).
  - exact (attempts_final _ _ _ _ _ _ _ _ _ Good R (d+j) ltac:(lia)).
Qed.

Theorem probe_cutoff_split : forall A pick us (k : list rv -> exec A) d s,
  adaptive_order A pick us k d s = None <->
  stopped pick us d s PendingDepth \/
  exists v args, probe pick us d s = Some (Returned v args) /\ k args d v = None.
Proof.
  intros. rewrite <- probe_interrupted,probe_factor. unfold chain. split.
  - destruct (probe pick us d s) as [[v args|v a| |]|];try discriminate;intros Step.
    + right. now exists v,args.
    + now left.
  - intros [Stop|(v & args & Hit & Step)];[now rewrite Stop|now rewrite Hit].
Qed.

Theorem completion_requires_probe : forall A pick us (k : list rv -> exec A) d s o,
  adaptive_order A pick us k d s = Some o -> exists a, probe pick us d s = Some a.
Proof.
  intros. destruct (probe pick us d s) as [a|] eqn:Step;[now exists a|].
  rewrite probe_factor in H. unfold chain in H. rewrite Step in H. discriminate.
Qed.

Theorem completion_itinerary : forall A B pick us (k : list rv -> exec A) (h : list rv -> exec B)
  d j s o a, steady_arguments us ->
  adaptive_order A pick us k d s = Some o -> adaptive_order B pick us h j s = Some a ->
  itinerary pick us d s = itinerary pick us j s.
Proof.
  intros * Good Left Right.
  destruct (completion_requires_probe _ _ _ _ _ _ _ Left) as [x X].
  destruct (completion_requires_probe _ _ _ _ _ _ _ Right) as [y Y].
  exact (itinerary_unique _ _ _ _ _ _ _ Good X Y).
Qed.
