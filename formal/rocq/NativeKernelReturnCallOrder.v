From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelClockEffects NativeKernelBinaryEffects NativeKernelSlotExchange NativeKernelShiftedParameters
  NativeCxxHeapLogic NativeCxxParser NativeCxxEquations NativeKernelFunctionBindings NativeKernelValueExchange NativeKernelBinaryParameterOrder NativeKernelImmediateCall NativeKernelReturnEffects NativeKernelReturnedBinary NativeKernelExpressionAdmission.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Section Call.
Variable N : names.
Variable global : string -> option value.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable E : platform.
Variable T : tables.
Variable call : positive -> list rv -> exec rv.

Definition reversed_entry f p q a b r u ty stmt :=
  guard_exit (fn_noexcept f) (reversed_continuation layout E p q a b r u []
    (continue_body N global layout E T call (scope_of f) (ByValue ty) stmt)).

Definition direct_pair f p q a b ty stmt : Prop :=
  fn_params f = [p;q] /\ length (fn_defaults f) = 2 /\
  fn_body f = Some stmt /\ kind_of N (scope_of f) (fn_return f) = Some (ByValue ty) /\
  (String.eqb (fn_class f) "" || fn_static f)%bool = true /\
  usable N (scope_of f) p a /\ usable N (scope_of f) q b /\
  par_name p <> par_name q /\ String.eqb (par_name p) "std::is_same_v" = false /\
  String.eqb (par_name q) "std::is_same_v" = false.

Theorem exchange_entry : forall f p q a b ty stmt r u x y op,
  direct_pair f p q a b ty stmt ->
  immediate_value E layout a r x -> immediate_value E layout b u y ->
  heap_blind (op x y) ->
  (forall px py d s, continue_body N global layout E T call (scope_of f) (ByValue ty) stmt
     [(par_name q,BObj b py);(par_name p,BObj a px)] d s = load_two op px py d s) ->
  forall d s, run_function N global layout E T call f [r;u] d s =
    reversed_entry f p q a b r u ty stmt d s.
Proof.
  intros * [Params [Len [Body [Kind [Free [P [Q _]]]]]]] R U Blind Code d s.
  rewrite (saturated_free _ _ _ _ _ _ _ _ _ Body Kind Free [r;u] Len), Params.
  apply guard_entry. eapply exchange_continuation; eassumption.
Qed.

Definition returning p q op := direct_stmt (par_name p) (par_name q) op.

Theorem exchange_return : forall f p q a b ty op r u x y,
  direct_pair f p q a b ty (returning p q op) ->
  immediate_value E layout a r x -> immediate_value E layout b u y ->
  eager_op op = true -> heap_blind (compute_return E layout ty op x y) ->
  forall d s, run_function N global layout E T call f [r;u] d s =
    reversed_entry f p q a b r u ty (returning p q op) d s.
Proof.
  intros * Pair R U Eager Blind.
  refine (exchange_entry _ _ _ _ _ _ _ _ _ _ _ _ Pair R U Blind _).
  destruct Pair as [_ [_ [_ [_ [_ [_ [_ [Diff [X Y]]]]]]]]].
  intros. apply direct_locals; assumption.
Qed.

Theorem integer_entry : forall f p q a b ty op r u k x l y,
  direct_pair f p q a b ty (returning p q op) ->
  immediate_value E layout a r (VInt k x) -> immediate_value E layout b u (VInt l y) ->
  eager_op op = true -> flat_target ty = true ->
  forall d s, run_function N global layout E T call f [r;u] d s =
    reversed_entry f p q a b r u ty (returning p q op) d s.
Proof.
  intros * Pair R U Eager Flat. eapply exchange_return; try eassumption.
  now apply integer_return.
Qed.

Theorem enum_entry : forall f p q a b ty op r u k x l y,
  direct_pair f p q a b ty (returning p q op) ->
  immediate_value E layout a r (VEnum k x) -> immediate_value E layout b u (VEnum l y) ->
  eager_op op = true -> flat_target ty = true ->
  forall d s, run_function N global layout E T call f [r;u] d s =
    reversed_entry f p q a b r u ty (returning p q op) d s.
Proof.
  intros * Pair R U Eager Flat. eapply exchange_return; try eassumption.
  now apply enum_return.
Qed.

Theorem text_entry : forall f p q a b r u x y,
  direct_pair f p q a b RStr (returning p q BAdd) ->
  immediate_value E layout a r (VStr x) -> immediate_value E layout b u (VStr y) ->
  forall d s, run_function N global layout E T call f [r;u] d s =
    reversed_entry f p q a b r u RStr (returning p q BAdd) d s.
Proof.
  intros * Pair R U. eapply exchange_return; try eassumption; [reflexivity|apply concat_return].
Qed.
End Call.
