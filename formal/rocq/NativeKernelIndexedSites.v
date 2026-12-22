(* Instantiations for the ten direct calls that subscript an operand
   vector or the arguments of a term. The callee and depth in
   call_replayed are arbitrary. *)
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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface.
From CppL Require Import NativeKernelGuardOrder NativeKernelOrderScope.
From CppL Require Import NativeKernelIndexedRead.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.



Definition indexed_arguments id :=
  flat_map (fun fn => if Pos.eqb (fst fn) id then map snd (effect_calls (snd fn)) else [])
    relevant_functions.

Example indexed_counts :
  (length (indexed_arguments (arithmetic_function "normalize_primitive" 0)),
   length (indexed_arguments (float_term_function "normalize_float_primitive" 0)),
   length (indexed_arguments (context_function "type_of_impl" 0))) = (4,1,5).
Proof. vm_compute. reflexivity. Qed.

Ltac base_here :=
  match goal with B : forall x, memory x = memory _ -> vector_base _ _ _ x _ |- _ =>
    apply B; apply replay_memory end.

Ltac replay_indexed :=
  lazymatch goal with Site : In ?es (indexed_arguments ?id) |- _ =>
    let args := eval vm_compute in (indexed_arguments id) in
    change (In es args) in Site; cbn [In] in Site;
    repeat (destruct Site as [Site|Site]; [subst es|]); try contradiction
  end;
  apply replay_readers;
  repeat lazymatch goal with
    | |- Forall _ [] => constructor
    | |- Forall _ (_ :: _) => constructor
    end;
  first [lazymatch goal with |- reads_here _ (act (fact_arg _ _ _ (ECall _ _))) =>
            unfold fact_arg, argument_role; cbn [operand_of act]; apply move_index_read; [assumption | base_here] end
        | lazymatch goal with |- reads_here _ (act (fact_arg _ _ _ (EIndex _ _))) =>
            unfold fact_arg, argument_role; cbn [operand_of act]; apply vector_index_read; [base_here | reflexivity] end
        | lazymatch goal with |- reads_here ?s (act (fact_arg ?E ?sc ?env ?e)) =>
            intros d t v H; exact (guard_observation E sc env e eq_refl d s t v H) end].

Theorem normalize_indices : forall E f env s ty p T vs es,
  In es (indexed_arguments (arithmetic_function "normalize_primitive" 0)) ->
  assoc "operands" env = Some (BObj ty p) ->
  fetch (memory s) p = Some (VVec T vs) ->
  assoc "std::move" env = None -> call_replayed E f env es s.
Proof.
  intros E f env s ty p T vs es Site B F Move.
  assert (Base : forall x, memory x = memory s -> vector_base E (scope_of f) env x (EId "operands" []))
    by (intros x Mx; apply (operands_base E _ env x ty p T vs B); rewrite Mx; exact F).
  replay_indexed.
Qed.

Theorem float_indices : forall E f env s ty p T vs es,
  In es (indexed_arguments (float_term_function "normalize_float_primitive" 0)) ->
  assoc "operands" env = Some (BObj ty p) ->
  fetch (memory s) p = Some (VVec T vs) -> call_replayed E f env es s.
Proof.
  intros E f env s ty p T vs es Site B F.
  assert (Base : forall x, memory x = memory s -> vector_base E (scope_of f) env x (EId "operands" []))
    by (intros x Mx; apply (operands_base E _ env x ty p T vs B); rewrite Mx; exact F).
  replay_indexed.
Qed.

Theorem type_indices : forall E f env s ty p T vs es,
  In es (indexed_arguments (context_function "type_of_impl" 0)) ->
  assoc "node" env = Some (BRef ty p) ->
  fetch (memory s) (member p F_arguments) = Some (VVec T vs) -> call_replayed E f env es s.
Proof.
  intros E f env s ty p T vs es Site B F.
  assert (Base : forall x, memory x = memory s -> vector_base E (scope_of f) env x (EMember (EId "node" []) "arguments"))
    by (intros x Mx; apply (arguments_base E _ env x ty p T vs B); rewrite Mx; exact F).
  replay_indexed.
Qed.

Example stale_vector_is_not_a_base : forall E sc,
  let p := Place 0 (Some 1) [] in
  let env := [("operands", BObj RAny p)] in
  let s := State [(0, Cell 2 (VVec RAny []))] 1 in
  ~ vector_base E sc env s (EId "operands" []).
Proof.
  intros E sc p env s (q & T & vs & Read & F).
  specialize (Read 0). change (Some (Returned s (RLoc p)) = Some (Returned s (RLoc q))) in Read.
  injection Read as Eq. subst q. discriminate F.
Qed.
