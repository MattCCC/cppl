From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelClockEffects NativeKernelBinaryEffects NativeKernelSlotExchange NativeKernelShiftedParameters
  NativeCxxHeapLogic NativeCxxParser NativeCxxEquations NativeKernelFunctionBindings NativeKernelValueExchange NativeKernelBinaryParameterOrder NativeKernelImmediateCall NativeKernelReturnEffects.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition direct_stmt x y op := SReturn (Some (EBin op (EId x []) (EId y []))).

Lemma finish_loaded : forall E layout ty op p q d s,
  chain (chain (load_two (binary_value E op) p q) (finish layout E (ByValue ty)))
    (returned (ByValue ty)) d s = load_two (compute_return E layout ty op) p q d s.
Proof.
  intros. unfold load_two, binary_value, compute_return, cast_exit, chain.
  destruct (load p d s) as [[s1 x| | |]|]; try reflexivity.
  destruct (load q d s1) as [[s2 y| | |]|]; try reflexivity.
  destruct (binary E op x y d s2) as [[s3 z| | |]|]; try reflexivity.
  cbn [NativeCxxMachine.ret finish returned]. unfold chain.
  destruct (into E layout ty (RVal z) d s3) as [[| | |]|]; reflexivity.
Qed.

Section Statements.
Variable N : names.
Variable global : string -> option value.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable E : platform.
Variable T : tables.
Variable call : positive -> list rv -> exec rv.
Variable sc : scope.

Lemma direct_locals : forall x y op a b p q env ty,
  eager_op op = true -> String.eqb x "std::is_same_v" = false ->
  String.eqb y "std::is_same_v" = false -> x <> y ->
  forall d s, continue_body N global layout E T call sc (ByValue ty) (direct_stmt x y op)
    ((y,BObj b q)::(x,BObj a p)::env) d s = load_two (compute_return E layout ty op) p q d s.
Proof.
  intros * Eager X Y Diff d s. unfold continue_body, direct_stmt. rewrite exec_return.
  fold (binary_body N global layout E T call sc x y op ((y,BObj b q)::(x,BObj a p)::env)).
  rewrite (binary_locals _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eager X Y Diff). apply finish_loaded.
Qed.

Definition reversed_continuation p q a b r u env (k : list (string * binding) -> exec rv) :=
  chain (into E layout b u) (fun y =>
    with_cell y (fun py =>
      chain (into E layout a r) (fun x =>
        with_cell x (fun px => k ((par_name q,BObj b py)::(par_name p,BObj a px)::env))))).

Theorem exchange_continuation : forall p q a b r u x y env k op,
  usable N sc p a -> usable N sc q b ->
  immediate_value E layout a r x -> immediate_value E layout b u y ->
  heap_blind (op x y) ->
  (forall px py d s, k ((par_name q,BObj b py)::(par_name p,BObj a px)::env) d s =
    load_two op px py d s) ->
  forall d s, bind_params N layout E sc [p;q] [r;u] env k d s =
    reversed_continuation p q a b r u env k d s.
Proof.
  intros * [A [P L]] [B [Q M]] [R RX] [U UY] Blind Names d s.
  transitivity (first_then_second x y (load_two op) d s).
  - cbn [bind_params]. rewrite (plain_parameter N layout E sc p a A P L),R.
    unfold first_then_second. cbn [chain NativeCxxMachine.ret].
    apply receiver_pointwise. intros. rewrite (plain_parameter N layout E sc q b B Q M),U.
    cbn [chain NativeCxxMachine.ret]. apply receiver_pointwise. intros. apply Names.
  - rewrite (slot_exchange _ _ _ RX UY Blind).
    unfold second_then_first,reversed_continuation. rewrite U,R. cbn [chain NativeCxxMachine.ret].
    apply receiver_pointwise. intros. apply receiver_pointwise. intros. symmetry. apply Names.
Qed.
End Statements.
