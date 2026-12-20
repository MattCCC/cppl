From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelClockEffects NativeKernelBinaryEffects NativeKernelSlotExchange NativeKernelShiftedParameters
  NativeCxxHeapLogic NativeCxxParser NativeCxxEquations NativeKernelFunctionBindings NativeKernelValueExchange.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition eager_op op := match op with BLogAnd | BLogOr => false | _ => true end.
Definition binary_value E op a b :=
  chain (binary E op a b) (fun v => NativeCxxMachine.ret (RVal v)).

Lemma binary_independent : forall E op a b,
  heap_blind (binary E op a b) -> heap_blind (binary_value E op a b).
Proof. intros. apply blind_chain; [assumption|intros; apply blind_return]. Qed.

Section Expression.
Variable N : names.
Variable global : string -> option value.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable E : platform.
Variable T : tables.
Variable call : positive -> list rv -> exec rv.
Variable sc : scope.

Definition binary_body x y op env :=
  eval N global layout E T call sc env (EBin op (EId x []) (EId y [])).

Lemma eager_names : forall x y op env, eager_op op = true ->
  binary_body x y op env =
    chain (eval N global layout E T call sc env (EId x [])) (fun left =>
      chain (read left) (fun a =>
        chain (eval N global layout E T call sc env (EId y [])) (fun right =>
          chain (read right) (binary_value E op a)))).
Proof.
  intros * Eager. unfold binary_body. rewrite eval_binary.
  destruct op; try discriminate; reflexivity.
Qed.

Lemma object_local : forall x env ty p,
  String.eqb x "std::is_same_v" = false -> assoc x env = Some (BObj ty p) ->
  eval N global layout E T call sc env (EId x []) = NativeCxxMachine.ret (RLoc p).
Proof.
  intros * Ordinary Named. cbn [eval]. rewrite Ordinary. unfold variable_named. now rewrite Named.
Qed.

Lemma binary_locals : forall x y op a b p q env,
  eager_op op = true -> String.eqb x "std::is_same_v" = false ->
  String.eqb y "std::is_same_v" = false -> x <> y ->
  binary_body x y op ((y,BObj b q)::(x,BObj a p)::env) = load_two (binary_value E op) p q.
Proof.
  intros * Eager X Y Dist. rewrite eager_names by assumption.
  apply String.eqb_neq in Dist.
  rewrite (object_local x _ a p X) by (cbn [assoc]; now rewrite Dist,String.eqb_refl).
  rewrite (object_local y _ b q Y) by (cbn [assoc]; now rewrite String.eqb_refl).
  reflexivity.
Qed.

Definition reversed_body p q a b r u op env :=
  chain (into E layout b u) (fun y =>
    with_cell y (fun py =>
      chain (into E layout a r) (fun x =>
        with_cell x (fun px => binary_body (par_name p) (par_name q) op
          ((par_name q,BObj b py)::(par_name p,BObj a px)::env))))).

Definition normal_body p q r u op env :=
  bind_params N layout E sc [p;q] [r;u] env (binary_body (par_name p) (par_name q) op).

Theorem eager_exchange : forall p q a b r u x y op env,
  usable N sc p a -> usable N sc q b -> par_name p <> par_name q ->
  String.eqb (par_name p) "std::is_same_v" = false ->
  String.eqb (par_name q) "std::is_same_v" = false ->
  immediate_value E layout a r x -> immediate_value E layout b u y ->
  eager_op op = true -> heap_blind (binary E op x y) ->
  forall d s, normal_body p q r u op env d s = reversed_body p q a b r u op env d s.
Proof.
  intros * [A [P L]] [B [Q M]] Diff X Y [R RX] [U UY] Eager Blind d s.
  assert (Names : forall px py, binary_body (par_name p) (par_name q) op
    ((par_name q,BObj b py)::(par_name p,BObj a px)::env) = load_two (binary_value E op) px py)
    by (intros; now apply binary_locals).
  transitivity (first_then_second x y (load_two (binary_value E op)) d s).
  - unfold normal_body. cbn [bind_params].
    rewrite (plain_parameter N layout E sc p a A P L),R.
    unfold first_then_second. cbn [chain NativeCxxMachine.ret].
    apply receiver_pointwise. intros. rewrite (plain_parameter N layout E sc q b B Q M),U.
    cbn [chain NativeCxxMachine.ret]. apply receiver_pointwise. intros. now rewrite Names.
  - rewrite (slot_exchange _ _ _ RX UY (binary_independent _ _ _ _ Blind)).
    unfold second_then_first,reversed_body. rewrite U,R. cbn [chain NativeCxxMachine.ret].
    apply receiver_pointwise. intros. apply receiver_pointwise. intros. now rewrite Names.
Qed.
End Expression.
