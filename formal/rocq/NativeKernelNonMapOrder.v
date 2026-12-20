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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelFormatRead NativeKernelIntegerView.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Ltac replay_plain :=
  lazymatch goal with Site : In ?es (indexed_arguments ?id) |- _ =>
    let args := eval vm_compute in (indexed_arguments id) in
    change (In es args) in Site; cbn [In] in Site;
    repeat (destruct Site as [Site|Site]; [subst es|]); try contradiction
  end;
  apply replay_readers;
  repeat lazymatch goal with
    | |- Forall _ [] => apply Forall_nil
    | |- Forall _ (_ :: _) => apply Forall_cons
    end;
  try first [lazymatch goal with |- reads_here _ (act (fact_arg _ _ _ (ECall _ _))) =>
            unfold fact_arg, argument_role; cbn [operand_of act]; apply plain_move; assumption end
        | lazymatch goal with |- reads_here _ (act (fact_arg _ _ _ (EIndex _ _))) =>
            unfold fact_arg, argument_role; cbn [operand_of act]; apply plain_index; [assumption | reflexivity] end
        | lazymatch goal with |- reads_here ?s (act (fact_arg ?E ?sc ?env ?e)) =>
            intros d t v H; exact (guard_observation E sc env e eq_refl d s t v H) end].

Theorem normalize_plain_order : forall E f env s ty p es,
  In es (indexed_arguments (arithmetic_function "normalize_primitive" 0)) ->
  assoc "operands" env = Some (BObj ty p) ->
  no_map s p ->
  assoc "std::move" env = None -> call_replayed E f env es s.
Proof.
  intros E f env s ty p es Site B F Move.
  pose proof (local_plain E (scope_of f) env s "operands" _ _ eq_refl B F) as Base.
  replay_plain.
Qed.

Theorem float_plain_order : forall E f env s ty p es,
  In es (indexed_arguments (float_term_function "normalize_float_primitive" 0)) ->
  assoc "operands" env = Some (BObj ty p) ->
  no_map s p -> call_replayed E f env es s.
Proof.
  intros E f env s ty p es Site B F.
  pose proof (local_plain E (scope_of f) env s "operands" _ _ eq_refl B F) as Base.
  replay_plain.
Qed.

Theorem type_plain_order : forall E f env s ty p es,
  In es (indexed_arguments (context_function "type_of_impl" 0)) ->
  assoc "node" env = Some (BRef ty p) ->
  no_map s (member p F_arguments) -> call_replayed E f env es s.
Proof.
  intros E f env s ty p es Site B F.
  pose proof (field_plain E (scope_of f) env s _ _ B F) as Base.
  replay_plain.
Qed.

Theorem list_plain_order : forall E f env s lty lp rty rp es,
  In es (indexed_arguments (arithmetic_function "compare_lists" 0)) ->
  assoc "lhs" env = Some (BRef lty lp) -> no_map s lp ->
  assoc "rhs" env = Some (BRef rty rp) -> no_map s rp ->
  call_replayed E f env es s.
Proof.
  intros * Site L SL R SR.
  pose proof (ref_plain E (scope_of f) env s "lhs" _ _ eq_refl L SL) as Left.
  pose proof (ref_plain E (scope_of f) env s "rhs" _ _ eq_refl R SR) as Right.
  replay_plain.
Qed.

Theorem fold_plain_order : forall E f env s ty p es atype addr,
  In es (indexed_arguments (float_term_function "fold" 0)) ->
  assoc "bits" env = Some (BRef ty p) -> no_map s p ->
  assoc "annotation" env = Some (BRef atype addr) ->
  assoc "std::get" env = None -> assoc "FloatType" env = None ->
  local_only (scope_of f) "value" = true -> local_only (scope_of f) "truncated" = true ->
  call_replayed E f env es s.
Proof.
  intros * Site B F Ann Get Name Value Trunc.
  pose proof (ref_plain E (scope_of f) env s "bits" _ _ eq_refl B F) as Base.
  assert (V : guard_read (scope_of f) (EUn UDeref (EId "value" [])) = true).
  { unfold guard_read. rewrite read_shape. apply Bool.orb_true_iff. left.
    apply Bool.orb_true_iff. left. unfold observed_argument.
    apply Bool.orb_true_iff. right. exact Value. }
  assert (T : guard_read (scope_of f) (EUn UDeref (EId "truncated" [])) = true).
  { unfold guard_read. rewrite read_shape. apply Bool.orb_true_iff. left.
    apply Bool.orb_true_iff. left. unfold observed_argument.
    apply Bool.orb_true_iff. right. exact Trunc. }
  replay_plain.
  all: unfold fact_arg, argument_role; cbn [operand_of act].
  all: intros d t v Run.
  all: first [exact (integer_method_read E (scope_of f) env _ _ _ Ann d s t v Run)
    |exact (proj1 (format_location E (scope_of f) env _ _ Ann Get Name d s t v Run))
    |exact (guard_observation E (scope_of f) env (EUn UDeref (EId "value" [])) V d s t v Run)
    |exact (guard_observation E (scope_of f) env (EUn UDeref (EId "truncated" [])) T d s t v Run)].
Qed.
