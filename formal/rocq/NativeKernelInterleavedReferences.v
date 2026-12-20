From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxParser NativeKernelReferenceEvaluation NativeKernelReferenceInstall.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Section Evaluation.
Variable N : names.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable E : platform.
Variable sc : scope.

Definition bind_after (xs : list (param * operand)) env (k : environment -> exec rv) :=
  in_turn false (map snd xs) (fun rs => bind_params N layout E sc (map fst xs) rs env k).

Definition install_after (xs : list (param * operand)) env (k : environment -> exec rv) :=
  fun rs => install_checked N sc (map fst xs) rs env k.

Definition combined_operands := map (initialize_ref N layout E sc).

Lemma late_check : forall d s p r xs env (k : environment -> exec rv),
  is_reference (par_type p) = true -> place_input r = true ->
  Forall (ref_operand d s) xs ->
  chain (act (check_ref N layout E sc p r)) (fun b =>
    in_turn false (map snd xs) (fun rs =>
      install_ref N sc p b env (fun e => bind_params N layout E sc (map fst xs) rs e k))) d s =
    in_turn false (map snd xs) (fun rs =>
      bind_params N layout E sc (p::map fst xs) (r::rs) env k) d s.
Proof.
  intros * Ref Direct More.
  rewrite (inspect_defer d s _ _ (check_inspection _ _ _ _ _ _ _ _) (direct_operands _ _ _ More)
    (fun b rs => install_ref N sc p b env
      (fun e => bind_params N layout E sc (map fst xs) rs e k))).
  apply inspect_continue; [now apply direct_operands|].
  intros. cbn [bind_params]. now apply reference_declaration.
Qed.

Lemma interleaved_source : forall d s xs,
  Forall (ref_operand d s) xs -> forall env k,
  in_turn false (combined_operands xs) (install_after xs env k) d s = bind_after xs env k d s.
Proof.
  intros d s xs Good. induction Good as [|[p u] xs One More IH]; intros env k; [reflexivity|].
  destruct One as [Ref [Read Direct]]. cbn [fst snd] in Ref,Read,Direct.
  unfold combined_operands, bind_after, install_after in *.
  cbn [map in_turn fst snd initialize_ref act].
  destruct Read as [[r Run]|Bad].
  - specialize (Direct r Run).
    unfold chain. rewrite Run.
    rewrite <- (late_check d s p r xs env k Ref Direct More).
    destruct (check_location N layout E sc p r d s) as [Bad|(ty & q & Ty & Checked)].
    + unfold chain. now rewrite Bad.
    + unfold chain. rewrite Checked. cbn [install_checked]. unfold install_ref. rewrite Ty.
      apply IH.
  - unfold chain. now rewrite Bad.
Qed.

Theorem interleaved_permutation : forall d s xs,
  Forall (ref_operand d s) xs -> forall order run,
  arranged rv (combined_operands xs) order run -> forall env k,
    run (install_after xs env k) d s = bind_after xs env k d s.
Proof.
  intros * Good order run Arr env k.
  rewrite (inspect_order _ _ _ _ Arr _ _ (initialized_inspections _ _ _ _ _ _ _ Good)).
  now apply interleaved_source.
Qed.

Definition interleaved pick xs env k :=
  selected pick (combined_operands xs) (install_after xs env k).

Theorem interleaved_exact : forall pick xs env k d s,
  Forall (ref_operand d s) xs ->
  interleaved pick xs env k d s = bind_after xs env k d s.
Proof.
  intros * Good. unfold interleaved.
  destruct (selected_run pick (combined_operands xs) (install_after xs env k) s)
    as (order & run & Arr & Run).
  rewrite Run. exact (interleaved_permutation _ _ _ Good _ _ Arr env k).
Qed.
End Evaluation.
