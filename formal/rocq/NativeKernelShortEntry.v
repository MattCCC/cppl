From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelClockEffects NativeKernelBinaryEffects NativeKernelSlotExchange NativeKernelShiftedParameters
  NativeCxxHeapLogic NativeCxxParser NativeCxxEquations NativeKernelFunctionBindings NativeKernelValueExchange NativeKernelBinaryParameterOrder NativeKernelImmediateCall NativeKernelReturnEffects NativeKernelReturnedBinary NativeKernelExpressionAdmission NativeKernelReturnCallOrder NativeKernelValueCutCases NativeKernelObservedSlots NativeKernelShortTruth.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* No truth conversion is required of the second argument on the skip path. *)
Inductive logical_answer (stop : bool) (x y : value) : bool -> Prop :=
| skips_operand : builtin_truth x stop -> logical_answer stop x y stop
| needs_operand : forall c, builtin_truth x (negb stop) -> builtin_truth y c ->
    logical_answer stop x y c.

Theorem short_answer : forall stop x y c, logical_answer stop x y c ->
  forall call users p q d s,
    load p d s = Some (Returned s x) -> load q d s = Some (Returned s y) ->
    short_eval call users stop p q d s = Some (Returned s (RVal (VBool c))).
Proof.
  intros * Cases call users p q d s X Y. destruct Cases as [Done|b More Right].
  - apply stops_here. exact (truth_from_cell _ _ Done _ _ _ _ _ X).
  - rewrite reads_right by exact (truth_from_cell _ _ More _ _ _ _ _ X).
    unfold chain. now rewrite (truth_from_cell _ _ Right call users _ _ _ Y).
Qed.

Lemma finish_bool : forall E layout ty (m : exec rv) d s c,
  m d s = Some (Returned s (RVal (VBool c))) ->
  chain (chain m (finish layout E (ByValue ty))) (returned (ByValue ty)) d s =
    cast_exit E layout ty (VBool c) d s.
Proof.
  intros * Answer. unfold cast_exit,chain. rewrite Answer. cbn [finish].
  unfold chain. destruct (into E layout ty (RVal (VBool c)) d s) as [[| | |]|]; reflexivity.
Qed.

Section Calls.
Variable N : names.
Variable global : string -> option value.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable E : platform.
Variable T : tables.
Variable call : positive -> list rv -> exec rv.

Theorem logical_slots : forall sc p q a b ty stop x y c,
  par_name p <> par_name q -> String.eqb (par_name p) "std::is_same_v" = false ->
  String.eqb (par_name q) "std::is_same_v" = false ->
  logical_answer stop x y c ->
  observes_pair (placed_body p q a b (continue_body N global layout E T call sc
    (ByValue ty) (returning p q (stop_op stop)))) x y (cast_exit E layout ty (VBool c)).
Proof.
  intros * Dist P Q Cases px py d s X Y.
  unfold placed_body,continue_body,returning,direct_stmt. rewrite exec_return.
  apply finish_bool. fold (binary_body N global layout E T call sc (par_name p) (par_name q)
    (stop_op stop) [(par_name q,BObj b py);(par_name p,BObj a px)]).
  rewrite short_locals by assumption. eapply short_answer; eassumption.
Qed.

Theorem logical_entry : forall f p q a b ty stop r u x y c,
  direct_pair N f p q a b ty (returning p q (stop_op stop)) ->
  immediate_value E layout a r x -> immediate_value E layout b u y ->
  logical_answer stop x y c -> flat_target ty = true ->
  forall d s, run_function N global layout E T call f [r;u] d s =
    reversed_entry N global layout E T call f p q a b r u ty (returning p q (stop_op stop)) d s.
Proof.
  intros * Pair R U Cases Flat.
  refine (observed_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pair R U _ (cast_flat E layout ty (VBool c) Flat)).
  destruct Pair as [_ [_ [_ [_ [_ [_ [_ [Dist [P Q]]]]]]]]].
  apply logical_slots; assumption.
Qed.
End Calls.

Lemma logical_integers : forall stop k z l w, k <> KLiteral -> l <> KLiteral ->
  let x := negb (Z.eqb z 0) in let y := negb (Z.eqb w 0) in
  logical_answer stop (VInt k z) (VInt l w) (if stop then orb x y else andb x y).
Proof.
  intros stop k z l w K L.
  pose proof (builtin_integer _ z K) as A. pose proof (builtin_integer _ w L) as B.
  destruct stop, (negb (Z.eqb z 0)); first [apply skips_operand; exact A | apply needs_operand; assumption].
Qed.
