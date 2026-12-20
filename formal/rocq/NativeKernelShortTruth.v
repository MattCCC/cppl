From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelClockEffects NativeKernelBinaryEffects NativeKernelSlotExchange NativeKernelShiftedParameters
  NativeCxxHeapLogic NativeCxxParser NativeCxxEquations NativeKernelFunctionBindings NativeKernelValueExchange NativeKernelBinaryParameterOrder NativeKernelImmediateCall NativeKernelReturnEffects NativeKernelReturnedBinary NativeKernelExpressionAdmission NativeKernelReturnCallOrder NativeKernelValueCutCases NativeKernelObservedSlots.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition stop_op (stop : bool) := if stop then BLogOr else BLogAnd.

Definition builtin_truth (v : value) (b : bool) :=
  match v with VObj _ _ => False | _ => truthy v = NativeCxxMachine.ret b end.

Lemma truth_from_cell : forall v b, builtin_truth v b ->
  forall call users p d s, load p d s = Some (Returned s v) ->
  truth call users (RLoc p) d s = Some (Returned s b).
Proof.
  intros * Plain call users p d s Hit. unfold truth,chain. cbn [read]. rewrite Hit.
  destruct v; try contradiction; unfold builtin_truth in Plain; now rewrite Plain.
Qed.

Lemma builtin_integer : forall k z, k <> KLiteral -> builtin_truth (VInt k z) (negb (Z.eqb z 0)).
Proof. intros [] z K; try contradiction; reflexivity. Qed.

Lemma builtin_pointer : forall p,
  builtin_truth (VPtr p) (match p with Some _ => true | None => false end).
Proof. reflexivity. Qed.

Lemma builtin_option : forall t opt,
  builtin_truth (VOpt t opt) (match opt with Some _ => true | None => false end).
Proof. reflexivity. Qed.

Definition short_eval call users (stop : bool) p q :=
  chain (truth call users (RLoc p)) (fun b =>
    let right := chain (truth call users (RLoc q)) (fun c => NativeCxxMachine.ret (RVal (VBool c))) in
    if stop then if b then NativeCxxMachine.ret (RVal (VBool true)) else right
    else if b then right else NativeCxxMachine.ret (RVal (VBool false))).

Lemma stops_here : forall call users stop p q d s,
  truth call users (RLoc p) d s = Some (Returned s stop) ->
  short_eval call users stop p q d s = Some (Returned s (RVal (VBool stop))).
Proof. intros * Left. unfold short_eval,chain. rewrite Left. destruct stop; reflexivity. Qed.

Lemma reads_right : forall call users stop p q d s,
  truth call users (RLoc p) d s = Some (Returned s (negb stop)) ->
  short_eval call users stop p q d s =
    chain (truth call users (RLoc q)) (fun c => NativeCxxMachine.ret (RVal (VBool c))) d s.
Proof. intros * Left. unfold short_eval,chain. rewrite Left. destruct stop; reflexivity. Qed.

Section Local.
Variable N : names.
Variable global : string -> option value.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable E : platform.
Variable T : tables.
Variable call : positive -> list rv -> exec rv.
Variable sc : scope.

Theorem short_locals : forall x y stop a b p q env,
  String.eqb x "std::is_same_v" = false -> String.eqb y "std::is_same_v" = false -> x <> y ->
  binary_body N global layout E T call sc x y (stop_op stop) ((y,BObj b q)::(x,BObj a p)::env) =
    short_eval call (casts T) stop p q.
Proof.
  intros * X Y Dist. apply String.eqb_neq in Dist.
  assert (L : eval N global layout E T call sc ((y,BObj b q)::(x,BObj a p)::env) (EId x []) =
    NativeCxxMachine.ret (RLoc p))
    by (apply object_local with a; [exact X|cbn [assoc]; now rewrite Dist,String.eqb_refl]).
  assert (R : eval N global layout E T call sc ((y,BObj b q)::(x,BObj a p)::env) (EId y []) =
    NativeCxxMachine.ret (RLoc q))
    by (apply object_local with b; [exact Y|cbn [assoc]; now rewrite String.eqb_refl]).
  unfold binary_body. destruct stop; rewrite eval_binary; cbn [stop_op]; rewrite L,R;
    unfold short_eval; cbn [chain NativeCxxMachine.ret]; reflexivity.
Qed.
End Local.
