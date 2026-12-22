From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeCxxSingleAction NativeKernelRelativeOrder NativeKernelRelativeDepth NativeKernelRelativeReads NativeKernelFinalTrial NativeKernelFinalDepth NativeKernelRelativeTrials NativeCxxOrderBridge.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* A child order can be chosen independently of its enclosing argument order. *)
Definition child_agreement (P : state -> Prop) u v :=
  exists n, forall d, n <= d -> forall s, P s -> act u d s = act v d s.

Lemma child_maintains : forall P d u v,
  (forall s, P s -> act u d s = act v d s) ->
  maintains P (at_depth d u) -> maintains P (at_depth d v).
Proof.
  intros * Eq Keep j s t r Good Run.
  apply (Keep j s t r Good). cbn [at_depth act]. rewrite (Eq s Good). exact Run.
Qed.

Lemma prefix_replacement : forall A xs u v d s,
  Forall (harmless_at d s) xs -> act u d s = act v d s ->
  forall (k : list rv -> exec A),
    in_turn false (xs ++ [u]) k d s = in_turn false (xs ++ [v]) k d s.
Proof.
  intros * Reads Eq. induction Reads as [|x xs [_ [r Read]] T IH]; intros k.
  - cbn [app in_turn]. unfold chain at 1 2. now rewrite Eq.
  - cbn [app in_turn]. unfold chain at 1 2. rewrite Read. apply IH.
Qed.

Theorem independent_last : forall A E P m xs u v,
  final_trial xs u -> final_trial xs v -> Forall (stable_read P) xs ->
  (forall d, m <= d -> maintains P (at_depth d u)) -> child_agreement P u v ->
  exists cutoff, forall d, cutoff <= d -> forall order run,
    arranged A (xs ++ [v]) order run -> forall k s, P (begun (xs ++ [u]) s) ->
      operands E false (xs ++ [u]) k d s = run k d (begun (xs ++ [u]) s).
Proof.
  intros * [NoMoves [Trial [Empty Clean]]] V Reads Stable [j Eq].
  destruct (stable_list P _ Reads) as [n R].
  exists (m+n+j). intros d D order run Plan k s Good.
  pose proof (R d ltac:(lia)) as Frozen.
  pose proof (Eq d ltac:(lia)) as Same.
  pose proof (harmless_stable P d _ xs Good Clean Frozen) as Prefix.
  pose proof (child_maintains P d u v Same (Stable d ltac:(lia))) as Keep.
  destruct (operands_arranged A E (xs ++ [u]) k s NoMoves) as (order0 & run0 & Plan0 & Source).
  rewrite Source.
  destruct (single_after_reads P d xs u Frozen (Stable d ltac:(lia))) as [OneU AllU].
  destruct (frozen_plan _ d _ _ _ Plan0) as [run0' [New0 Same0]].
  rewrite <- Same0, (relative_order _ _ _ _ _ New0 OneU AllU k d _ Good), frozen_turn.
  rewrite (prefix_replacement A xs u v d _ Prefix (Same _ Good) k).
  destruct (single_after_reads P d xs v Frozen Keep) as [One All].
  destruct (frozen_plan _ d _ _ _ Plan) as [run' [New SameRun]].
  rewrite <- SameRun, <- frozen_turn. symmetry.
  exact (relative_order _ _ _ _ _ New One All k d _ Good).
Qed.
