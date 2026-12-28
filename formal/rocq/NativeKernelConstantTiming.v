From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Read the format from either a value parameter or a reference.
   A mere declared tag is insufficient to identify its contents. *)
Definition fmt_read env M p F :=
  (exists t, assoc "f" env = Some (BObj t p) \/ assoc "f" env = Some (BRef t p)) /\
  gives M (RLoc p) (V_fmt F).

Inductive float_constant := PosZero | NegZero | UnitFloat | Precision.

Definition constant_id c :=
  match c with
  | PosZero => floats "zero" 0 | NegZero => floats "negative_zero" 0
  | UnitFloat => floats "one" 0 | Precision => floats "precision" 0
  end.

Definition constant_expr c := ECall (EFunction (constant_id c)) [EId "f" []].

Definition constant_value F c :=
  match c with
  | PosZero => enc_of_term (FLit F 0)
  | NegZero => enc_of_term (FLit F (nzero_bits F))
  | UnitFloat => enc_of_term (FLit F (one_bits F))
  | Precision => VInt (KU 16) (Z.of_nat (prec_nat F))
  end.

Definition constant_steps c := match c with Precision => 1 | PosZero => 3 | _ => 4 end.

Lemma constant_clock : forall E a F c M n,
  below n M -> gives M a (V_fmt F) ->
  wp (kernel E (constant_id c) [a])
    (fun s r => s = State M (constant_steps c + n) /\ yields (constant_value F c) r)
    (fun _ _ => False) (State M n).
Proof.
  intros E a F [] M n B A.
  - exact (float_zero_clock E a F M n B A).
  - exact (float_negative_zero_clock E a F M n B A).
  - exact (float_one_clock E a F M n B A).
  - exact (float_precision_clock E a F M n B A).
Qed.

Lemma format_operand : forall E sc env M p F, fmt_read env M p F ->
  drops_self env (EId "f" []) = false /\
  act (fact_arg E sc env (EId "f" [])) = NativeCxxMachine.ret (RLoc p).
Proof.
  intros E sc env M p F [[t [Lookup|Lookup]] _];
    unfold fact_arg,argument_role; cbn [operand_of act drops_self];
    rewrite eval_name; unfold variable_named; rewrite Lookup; split; reflexivity.
Qed.

Theorem timed_constant : forall E sc env M n p F c,
  below n M -> fmt_read env M p F ->
  timed_operand M n (fact_arg E sc env (constant_expr c))
    (RVal (constant_value F c), constant_steps c).
Proof.
  intros E sc env M n p F c B Read m Le.
  destruct (format_operand E sc env M p F Read) as [Keep Eval].
  unfold fact_arg,constant_expr,argument_role. cbn [operand_of act]. rewrite eval_function.
  cbn [filter roles_in]. rewrite Keep.
  cbn [negb modes_for argument_units operand_of role_of names_object moved_names map operands interfere concerned kind].
  cbn [in_turn act]. unfold fact_arg,argument_role in Eval. cbn [operand_of act] in Eval.
  rewrite Eval. cbn [snd fst]. rewrite Nat.add_comm.
  pose proof (constant_clock E (RLoc p) F c M m (below_later _ _ _ B Le) (proj2 Read)) as Steps.
  destruct Steps as [[s r| | |] [End H]]; try contradiction.
  destruct H as [-> ->]. exact End.
Qed.
