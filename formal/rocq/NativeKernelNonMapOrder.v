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

Ltac plain_here :=
  match goal with B : forall x, memory x = memory _ -> plain_base _ _ _ x _ |- _ =>
    apply B; apply replay_memory end.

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
  try first [lazymatch goal with |- reads_here _ (act (fact_arg _ _ _ (ECall (EId "std::move" []) [EId _ []]))) =>
            unfold fact_arg, argument_role; cbn [operand_of act]; apply move_name_read; assumption end
        | lazymatch goal with |- reads_here _ (act (fact_arg _ _ _ (ECall _ _))) =>
            unfold fact_arg, argument_role; cbn [operand_of act]; apply plain_move; [assumption | plain_here] end
        | lazymatch goal with |- reads_here _ (act (fact_arg _ _ _ (EIndex _ _))) =>
            unfold fact_arg, argument_role; cbn [operand_of act]; apply plain_index; [plain_here | reflexivity] end
        | lazymatch goal with |- reads_here ?s (act (fact_arg ?E ?sc ?env ?e)) =>
            intros d t v H; exact (guard_observation E sc env e eq_refl d s t v H) end].

Theorem normalize_plain_order : forall E f env s ty p es,
  In es (indexed_arguments (arithmetic_function "normalize_primitive" 0)) ->
  assoc "operands" env = Some (BObj ty p) ->
  no_map s p ->
  assoc "std::move" env = None -> call_replayed E f env es s.
Proof.
  intros E f env s ty p es Site B F Move.
  assert (Base : forall x, memory x = memory s -> plain_base E (scope_of f) env x (EId "operands" []))
    by (intros x Mx; apply (local_plain E _ env x "operands" _ _ eq_refl B); unfold no_map; rewrite Mx; exact F).
  replay_plain.
Qed.

(* The same with the binding of `lhs` that the text makes. Where the element
   named is an object, the declaration `Term& lhs = operands[z];` hands the
   rest of its block the environment with `lhs` bound to it, in the same state,
   and the call is replayed there. NativeKernelIndexedSites.vector_index_place
   gives the premise about the element for a vector. *)
Theorem normalize_plain_named : forall E f env s ty p z es kind current
    (k : environment -> exec control) d t c q,
  In (z, es) (named_calls (arithmetic_function "normalize_primitive" 0)) ->
  assoc "operands" env = Some (BObj ty p) ->
  no_map s p ->
  assoc "std::move" env = None ->
  exec_stmt kernel_names kernel_global kernel_layout E kernel_tables (kernel E) (scope_of f) kind current env
    (names_operand z) k d s = Some (Returned t c) ->
  eval kernel_names kernel_global kernel_layout E kernel_tables (kernel E) (scope_of f) env
    (EIndex (EId "operands" []) (EInt z SufNone)) d s = Some (Returned s (RLoc q)) ->
  exists u, k (("lhs", BRef u q) :: env) d s = Some (Returned t c) /\
    call_replayed E f (("lhs", BRef u q) :: env) es s.
Proof.
  intros * Site B F Move Run Element. unfold names_operand in Run.
  apply reference_declared in Run as (w & r & Arg & Decl); [|reflexivity|discriminate].
  rewrite Element in Arg. injection Arg as <- <-.
  apply declared_location in Decl as [u Bound]; [|reflexivity].
  exists u. split; [exact Bound|].
  apply (normalize_plain_order E f (("lhs", BRef u q) :: env) s ty p es); [|exact B|exact F|exact Move].
  rewrite named_arguments in Site. exact (in_combine_r _ _ _ _ Site).
Qed.

Theorem float_plain_order : forall E f env s ty p es,
  In es (indexed_arguments (float_term_function "normalize_float_primitive" 0)) ->
  assoc "operands" env = Some (BObj ty p) ->
  no_map s p -> call_replayed E f env es s.
Proof.
  intros E f env s ty p es Site B F.
  assert (Base : forall x, memory x = memory s -> plain_base E (scope_of f) env x (EId "operands" []))
    by (intros x Mx; apply (local_plain E _ env x "operands" _ _ eq_refl B); unfold no_map; rewrite Mx; exact F).
  replay_plain.
Qed.

Theorem type_plain_order : forall E f env s ty p es,
  In es (indexed_arguments (context_function "type_of_impl" 0)) ->
  assoc "node" env = Some (BRef ty p) ->
  no_map s (member p F_arguments) -> call_replayed E f env es s.
Proof.
  intros E f env s ty p es Site B F.
  assert (Base : forall x, memory x = memory s ->
      plain_base E (scope_of f) env x (EMember (EId "node" []) "arguments"))
    by (intros x Mx; apply (field_plain E _ env x _ _ B); unfold no_map; rewrite Mx; exact F).
  replay_plain.
Qed.

Theorem list_plain_order : forall E f env s lty lp rty rp es,
  In es (indexed_arguments (arithmetic_function "compare_lists" 0)) ->
  assoc "lhs" env = Some (BRef lty lp) -> no_map s lp ->
  assoc "rhs" env = Some (BRef rty rp) -> no_map s rp ->
  call_replayed E f env es s.
Proof.
  intros * Site L SL R SR.
  assert (Left : forall x, memory x = memory s -> plain_base E (scope_of f) env x (EId "lhs" []))
    by (intros x Mx; apply (ref_plain E _ env x "lhs" _ _ eq_refl L); unfold no_map; rewrite Mx; exact SL).
  assert (Right : forall x, memory x = memory s -> plain_base E (scope_of f) env x (EId "rhs" []))
    by (intros x Mx; apply (ref_plain E _ env x "rhs" _ _ eq_refl R); unfold no_map; rewrite Mx; exact SR).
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
  assert (Base : forall x, memory x = memory s -> plain_base E (scope_of f) env x (EId "bits" []))
    by (intros x Mx; apply (ref_plain E _ env x "bits" _ _ eq_refl B); unfold no_map; rewrite Mx; exact F).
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
  all: first [exact (integer_method_read E (scope_of f) env _ _ _ Ann d _ t v Run)
    |exact (proj1 (format_location E (scope_of f) env _ _ Ann Get Name d _ t v Run))
    |exact (guard_observation E (scope_of f) env (EUn UDeref (EId "value" [])) V d _ t v Run)
    |exact (guard_observation E (scope_of f) env (EUn UDeref (EId "truncated" [])) T d _ t v Run)].
Qed.
