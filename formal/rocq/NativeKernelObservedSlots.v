From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelClockEffects NativeKernelBinaryEffects NativeKernelSlotExchange NativeKernelShiftedParameters
  NativeCxxHeapLogic NativeCxxParser NativeCxxEquations NativeKernelFunctionBindings NativeKernelValueExchange NativeKernelBinaryParameterOrder NativeKernelImmediateCall NativeKernelReturnEffects NativeKernelReturnedBinary NativeKernelExpressionAdmission NativeKernelReturnCallOrder NativeKernelValueCutCases.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* A continuation can branch before reading its second argument. These load
   equations are preconditions on the cells, with no requirement to read them. *)
Definition observes_pair (k : place -> place -> exec rv) x y (m : exec rv) :=
  forall p q d s, load p d s = Some (Returned s x) -> load q d s = Some (Returned s y) ->
    k p q d s = m d s.

Lemma flip_observed : forall k x y m, observes_pair k x y m ->
  observes_pair (fun p q => k q p) y x m.
Proof. unfold observes_pair. intros. now apply H. Qed.

Theorem forward_observed : forall k x y m, readable_value x = true -> readable_value y = true ->
  observes_pair k x y m -> heap_blind m -> forall d s,
  first_then_second x y k d s = m d (tick (tick s)).
Proof.
  intros * X Y Obs Blind d s.
  transitivity (first_then_second x y (load_two (fun _ _ => m)) d s).
  - unfold first_then_second. rewrite <- !opened_value. unfold close_value.
    rewrite <- !opened_value. unfold close_value,load_two,chain.
    change (next (extended s x)) with (S (next s)).
    rewrite (Obs _ _ _ _ (read_first s x y d X) (read_second s x y d Y)).
    now rewrite (read_first s x y d X), (read_second s x y d Y).
  - apply forward_slots; assumption.
Qed.

Theorem reverse_observed : forall k x y m, readable_value x = true -> readable_value y = true ->
  observes_pair k x y m -> heap_blind m -> forall d s,
  second_then_first x y k d s = m d (tick (tick s)).
Proof.
  intros * X Y Obs Blind.
  exact (forward_observed _ _ _ _ Y X (flip_observed _ _ _ _ Obs) Blind).
Qed.

Theorem observed_exchange : forall k x y m, readable_value x = true -> readable_value y = true ->
  observes_pair k x y m -> heap_blind m -> forall d s,
  first_then_second x y k d s = second_then_first x y k d s.
Proof.
  intros * X Y Obs Blind d s.
  rewrite (forward_observed _ _ _ _ X Y Obs Blind). symmetry.
  now apply reverse_observed.
Qed.

Definition placed_body p q a b (k : environment -> exec rv) px py :=
  k [(par_name q,BObj b py);(par_name p,BObj a px)].

Theorem observed_entry : forall N global layout E T call f p q a b ty stmt r u x y m,
  direct_pair N f p q a b ty stmt ->
  immediate_value E layout a r x -> immediate_value E layout b u y ->
  observes_pair (placed_body p q a b
    (continue_body N global layout E T call (scope_of f) (ByValue ty) stmt)) x y m ->
  heap_blind m ->
  forall d s, run_function N global layout E T call f [r;u] d s =
    reversed_entry N global layout E T call f p q a b r u ty stmt d s.
Proof.
  intros * [Params [Len [Body [Kind [Free [[A [P L]] [[B [Q M]] _]]]]]]] [R RX] [U UY] Obs Blind d s.
  rewrite (saturated_free _ _ _ _ _ _ _ _ _ Body Kind Free [r;u] Len), Params.
  apply guard_entry.
  specialize (observed_exchange _ _ _ _ RX UY Obs Blind d s) as Exchange.
  unfold reversed_continuation. cbn [bind_params].
  rewrite (plain_parameter N layout E _ p a A P L),U,R.
  cbn [chain NativeCxxMachine.ret].
  transitivity (first_then_second x y (placed_body p q a b
    (continue_body N global layout E T call (scope_of f) (ByValue ty) stmt)) d s).
  - apply receiver_pointwise. intros. rewrite (plain_parameter N layout E _ q b B Q M),U.
    reflexivity.
  - exact Exchange.
Qed.
