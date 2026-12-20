From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeCxxSingleAction NativeKernelRelativeOrder NativeKernelRelativeDepth NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelFinalTrial.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma single_after_reads : forall P d xs u, Forall (constant_on P) (map (at_depth d) xs) ->
  maintains P (at_depth d u) ->
  at_most_one P (map (at_depth d) (xs ++ [u])) /\
  Forall (maintains P) (map (at_depth d) (xs ++ [u])).
Proof.
  intros * Reads Last. rewrite map_app. split.
  - apply stable_prefix;[exact Reads|]. cbn [map]. right;constructor.
  - apply Forall_app. split.
    + eapply Forall_impl;[|exact Reads]. intros x H. now apply constant_maintains.
    + constructor; [exact Last|constructor].
Qed.

Lemma final_order_at : forall A E P d xs u, final_trial xs u ->
  Forall (constant_on P) (map (at_depth d) xs) -> maintains P (at_depth d u) ->
  forall order run, arranged A (xs ++ [u]) order run -> forall k s, P s ->
  operands E false (xs ++ [u]) k d s = run k d s.
Proof.
  intros * [NoMoves [Tests [U Clean]]] Reads Last order run Plan k s Good.
  rewrite (final_trial_source A E xs u d s NoMoves Tests U
    (harmless_stable P d s xs Good Clean Reads)).
  destruct (single_after_reads P d xs u Reads Last) as [One All].
  destruct (frozen_plan _ d _ _ _ Plan) as [run' [New Same]].
  rewrite <- Same, <- frozen_turn. symmetry.
  exact (relative_order _ _ _ _ _ New One All k d s Good).
Qed.

Lemma final_order_from : forall A E P m xs u, final_trial xs u ->
  Forall (stable_read P) xs -> (forall d, m <= d -> maintains P (at_depth d u)) ->
  exists n, forall d, n <= d -> forall order run, arranged A (xs ++ [u]) order run ->
  forall k s, P s -> operands E false (xs ++ [u]) k d s = run k d s.
Proof.
  intros * Trial Reads Final. destruct (stable_list P xs Reads) as [n R].
  exists (m+n). intros d D. exact (final_order_at A E P d xs u Trial (R d ltac:(lia))
    (Final d ltac:(lia))).
Qed.
