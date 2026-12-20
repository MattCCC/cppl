From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* The read-only branch of index_any is selected from the value at
   the actual place, independently of the parameter's declared type.
   A failed read cannot establish a normal return. *)
Definition no_map (s : state) p :=
  forall o k t rows, fetch (memory s) p <> Some (VMap o k t rows).

Lemma vector_no_map : forall s p t vs, fetch (memory s) p = Some (VVec t vs) -> no_map s p.
Proof. unfold no_map. intros. congruence. Qed.

Lemma expired_no_map : forall s p, fetch (memory s) p = None -> no_map s p.
Proof. unfold no_map. intros. congruence. Qed.

Lemma read_not_map : forall s p d t v,
  no_map s p -> read (RLoc p) d s = Some (Returned t v) ->
  t = s /\ forall o k ty rows, v <> VMap o k ty rows.
Proof.
  intros * Safe Run. unfold read,load in Run.
  destruct (fetch (memory s) p) as [w|] eqn:F; [|discriminate].
  assert (w <> VMoved) by (intro Eq; subst w; discriminate).
  assert (forall ty, w <> VUninit ty) by (intros ty Eq; subst w; discriminate).
  assert (t = s /\ v = w) by (destruct w; split; congruence).
  destruct H1 as [-> ->]. split; [reflexivity|]. intros o k ty rows Eq.
  apply (Safe o k ty rows). now rewrite F,Eq.
Qed.

Section Access.
Variable E : platform.
Variables (sc : scope) (env : environment) (s : state).
Local Abbreviation evaluate := (eval kernel_names kernel_global kernel_layout E kernel_tables (kernel E) sc env).

Definition plain_base e :=
  exists p, (forall d, evaluate e d s = Some (Returned s (RLoc p))) /\ no_map s p.

Lemma vector_plain : forall a, vector_base E sc env s a -> plain_base a.
Proof.
  intros a (p & t & vs & Location & Data).
  exists p. exact (conj Location (vector_no_map _ _ _ _ Data)).
Qed.

Lemma ref_plain : forall x ty p, String.eqb x "std::is_same_v" = false ->
  assoc x env = Some (BRef ty p) ->
  no_map s p -> plain_base (EId x []).
Proof.
  intros * Name B F. exists p. split; [|exact F].
  intros d. rewrite eval_name, Name. unfold variable_named. rewrite B. reflexivity.
Qed.

Lemma local_plain : forall x ty p, String.eqb x "std::is_same_v" = false ->
  assoc x env = Some (BObj ty p) ->
  no_map s p -> plain_base (EId x []).
Proof.
  intros * Name B F. exists p. split; [|exact F].
  intros d. rewrite eval_name, Name. unfold variable_named. rewrite B. reflexivity.
Qed.

Lemma field_plain : forall ty p, assoc "node" env = Some (BRef ty p) ->
  no_map s (member p F_arguments) ->
  plain_base (EMember (EId "node" []) "arguments").
Proof.
  intros * B F. exists (member p F_arguments). split; [|exact F].
  intros d. rewrite eval_member, eval_name. unfold variable_named. rewrite B. reflexivity.
Qed.

Lemma plain_index : forall a i, plain_base a -> guard_read sc i = true ->
  reads_here s (evaluate (EIndex a i)).
Proof.
  intros a i (p & Base & Safe) Index d t v Run.
  rewrite eval_index in Run. unfold chain at 1 in Run. rewrite Base in Run.
  apply chain_returned in Run as (w & j & Arg & Access).
  pose proof (guard_observation E sc env i Index d s w j Arg) as Eq. subst w.
  unfold index_any in Access. apply chain_returned in Access as (w & val & V & Rest).
  destruct (read_not_map _ _ _ _ _ Safe V) as [-> NotMap].
  assert (Read : chain (read j) (subscript (RLoc p)) d s = Some (Returned t v)).
  { destruct val; try exact Rest. exfalso. eapply NotMap. reflexivity. }
  apply chain_returned in Read as (w & z & Step & End).
  rewrite (observes_read _ _ _ _ _ Step) in End.
  exact (observes_subscript _ _ _ _ _ _ End).
Qed.

Lemma plain_move : forall a z,
  assoc "std::move" env = None -> plain_base a ->
  reads_here s (evaluate (ECall (EId "std::move" []) [EIndex a (EInt z SufNone)])).
Proof.
  intros a z Free Base d t v Run. rewrite eval_call, Free in Run.
  change (chain (evaluate (EIndex a (EInt z SufNone)))
    (fun r => NativeCxxMachine.ret (match r with RLoc p => RMove p | _ => r end)) d s =
    Some (Returned t v)) in Run.
  apply chain_returned in Run as (w & j & Arg & Result).
  injection Result as -> _. exact (plain_index a (EInt z SufNone) Base eq_refl d t j Arg).
Qed.

End Access.
