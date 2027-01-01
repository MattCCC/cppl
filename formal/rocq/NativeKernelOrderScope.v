(* Track the open direct calls by caller file, keeping each occurrence.
   Count nested direct calls in the two declaration contexts excluded
   from the function body traversal separately. The counts measure
   syntax only. They imply neither reachability nor safe evaluation. *)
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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelGuardOrder.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition relevant_functions :=
  filter (fun fn => negb (at_heap_level (snd fn))) kernel_functions.
Definition remaining_callers :=
  filter (fun fn => negb (Nat.eqb (length (effect_calls (snd fn))) 0)) relevant_functions.
Definition remaining_targets :=
  nodup Pos.eq_dec (map fst (sites_in effect_calls)).
Definition source_paths :=
  nodup string_dec (map (fun fn => fn_file (snd fn)) remaining_callers).
Definition by_file path :=
  flat_map (fun fn => if String.eqb path (fn_file (snd fn)) then effect_calls (snd fn) else [])
    relevant_functions.
Definition site_totals := map (fun file => (file, length (by_file file))) source_paths.

Definition default_sites (f : func) :=
  flat_map (fun e => match e with Some ex => expression_sites ex | None => [] end)
    (fn_defaults f).
Definition member_initializer_sites (f : func) :=
  flat_map (fun field => initializer_sites (snd field)) (fn_inits f).
Definition default_count (f : func) :=
  length (filter (fun e => match e with Some _ => true | _ => false end) (fn_defaults f)).
Definition explicit_counts (f : func) :=
  (default_count f, length (fn_inits f)).
Definition declarations_count :=
  fold_right (fun fn p => let '(n,m) := explicit_counts (snd fn) in (n + fst p, m + snd p)) (0,0) relevant_functions.
Definition decl_calls (g : func -> list site) := flat_map (fun fn => g (snd fn)) relevant_functions.
Definition order_scope :=
  (length relevant_functions, length remaining_callers, length remaining_targets,
    declarations_count, length (decl_calls default_sites), length (decl_calls member_initializer_sites)).

Example declaration_scope : order_scope = (458, 47, 43, (16, 23), 0, 0).
Proof. vm_compute. reflexivity. Qed.

Example remaining_by_source :
  site_totals =
    [("kernel/src/arithmetic.cpp", 12); ("kernel/src/check.cpp", 7);
     ("kernel/src/context.cpp", 5); ("kernel/src/float_facts.cpp", 106);
     ("kernel/src/float_terms.cpp", 10); ("kernel/src/floating.cpp", 1);
     ("kernel/src/int_facts.cpp", 35); ("kernel/src/linear.cpp", 6);
     ("kernel/src/proof.cpp", 3); ("kernel/src/proposition.cpp", 3);
     ("kernel/src/substitution.cpp", 20); ("kernel/src/types.cpp", 2)] /\
  fold_right Nat.add 0 (map snd site_totals) = length (sites_in effect_calls).
Proof. vm_compute. split; reflexivity. Qed.
