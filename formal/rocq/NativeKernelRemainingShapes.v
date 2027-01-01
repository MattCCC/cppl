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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Count positions after the existing guard and subscript partition.
   A call can have several operands requiring a separate proof. *)
Definition outstanding_args f p :=
  filter (fun e => negb (guard_read (scope_of f) e)) (snd (p : site)).

Definition remaining_groups table :=
  flat_map (fun fn => map (outstanding_args (snd fn)) (open_body (fst fn) (snd fn))) table.

Lemma group_count : forall table,
  length (remaining_groups table) =
    length (flat_map (fun fn => open_body (fst fn) (snd fn)) table).
Proof.
  induction table as [|[i f] tail IH]; [reflexivity|].
  unfold remaining_groups in *. cbn [flat_map]. now rewrite !length_app,length_map,IH.
Qed.

Definition two_direct es := match es with
  | [ECall (EFunction _) _; ECall (EFunction _) _] => true
  | _ => false end.

Definition move_read sc e :=
  guard_read sc e ||
  match e with ECall (EId name []) [a] => String.eqb name "std::move" && guard_read sc a | _ => false end.

Definition move_read_site f (p : site) :=
  forallb (move_read (scope_of f)) (snd p).

(* A cast to an xvalue names the same local at every operand clock.
   Its sibling may allocate or evaluate a call. *)
Definition moved_name e :=
  match e with
  | ECall (EId name []) [a] => String.eqb name "std::move" && bare a
  | _ => false end.
Definition paired_move f (p : site) :=
  match fields_of_class kernel_names (sc_class (scope_of f)), snd p with
  | [],[a;b] => moved_name a || moved_name b
  | _,_ => false end.
(* Keep the specialized classifications of the other callees. *)
Definition move_site f p := move_read_site f p || (Pos.eqb (fst p) 512 && paired_move f p).

Definition extra_move_calls id f :=
  filter (move_site f) (open_body id f).
Definition after_move_calls id f :=
  filter (fun p => negb (move_site f p)) (open_body id f).

Theorem nested_pair_count :
  let pending := remaining_groups kernel_functions in
  (length pending, length (filter two_direct pending)) = (190,107).
Proof. vm_compute. reflexivity. Qed.

Theorem move_read_split : forall id f,
  Permutation (open_body id f) (extra_move_calls id f ++ after_move_calls id f).
Proof.
  intros. unfold extra_move_calls,after_move_calls. generalize (open_body id f).
  induction l as [|p tail IH]; [constructor|].
  cbn [filter]. destruct (move_site f p); [now apply perm_skip|].
  eapply Permutation_trans; [apply perm_skip; exact IH|apply Permutation_middle].
Qed.

Theorem move_read_counts :
  (length (by_function extra_move_calls),length (by_function after_move_calls)) = (18,172).
Proof. vm_compute. reflexivity. Qed.
