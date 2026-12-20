From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelClockEffects NativeKernelBinaryEffects NativeKernelSlotExchange NativeKernelFunctionBindings NativeKernelShiftedParameters
  NativeCxxHeapLogic NativeCxxParser.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition using_names x y (op : value -> value -> exec rv) (env : environment) :=
  match assoc x env, assoc y env with
  | Some (BObj _ p),Some (BObj _ q) => load_two op p q
  | _,_ => undefined
  end.

Lemma names_assigned : forall x y op a b p q env, x <> y ->
  using_names x y op ((y,BObj b q)::(x,BObj a p)::env) = load_two op p q.
Proof.
  intros * Different. unfold using_names. cbn [assoc].
  rewrite String.eqb_refl. apply String.eqb_neq in Different. now rewrite Different,String.eqb_refl.
Qed.

Definition usable N sc (p : param) ty :=
  resolved N sc (par_type p) = Some ty /\ is_reference (par_type p) = false /\ ty <> RSpan.

Definition immediate_value E layout ty arg v :=
  into E layout ty arg = NativeCxxMachine.ret v /\ readable_value v = true.

Lemma settled_value : forall E layout ty v, settled layout ty v ->
  readable_value v = true -> immediate_value E layout ty (RVal v) v.
Proof.
  intros * Ready Read. split; [|exact Read].
  rewrite into_plain by exact (proj1 Ready).
  change (initialize E layout ty v = NativeCxxMachine.ret v). now apply initialize_settled.
Qed.

Section Values.
Variable N : names.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable E : platform.
Variable sc : scope.
Variables p q : param.
Variables a b : rty.
Variables r u : rv.
Variable env : environment.

Definition from_left op :=
  bind_params N layout E sc [p;q] [r;u] env (using_names (par_name p) (par_name q) op).

(* Conversion and reservation of q precede conversion and reservation
   of p. Name lookup still uses the original formal parameter order. *)
Definition from_right op :=
  chain (into E layout b u) (fun y =>
    with_cell y (fun py =>
      chain (into E layout a r) (fun x =>
        with_cell x (fun px => using_names (par_name p) (par_name q) op
          ((par_name q,BObj b py)::(par_name p,BObj a px)::env))))).

Hypothesis distinct : par_name p <> par_name q.
Hypothesis first_type : usable N sc p a.
Hypothesis second_type : usable N sc q b.

Lemma first_slots : forall x y,
  immediate_value E layout a r x -> immediate_value E layout b u y ->
  forall op d s, from_left op d s = first_then_second x y (load_two op) d s.
Proof.
  intros * [R _] [U _] op d s. destruct first_type as [A [P L]], second_type as [B [Q M]].
  unfold from_left. cbn [bind_params].
  rewrite (plain_parameter N layout E sc p a A P L).
  rewrite R. unfold first_then_second. cbn [chain NativeCxxMachine.ret].
  apply receiver_pointwise. intros. rewrite (plain_parameter N layout E sc q b B Q M),U.
  cbn [chain NativeCxxMachine.ret]. apply receiver_pointwise. intros. now rewrite names_assigned.
Qed.

Lemma second_slots : forall x y,
  immediate_value E layout a r x -> immediate_value E layout b u y ->
  forall op d s, from_right op d s = second_then_first x y (load_two op) d s.
Proof.
  intros * [R _] [U _] op d s. unfold from_right. rewrite R,U.
  unfold second_then_first,chain. cbn [NativeCxxMachine.ret].
  apply receiver_pointwise. intros. apply receiver_pointwise. intros. now rewrite names_assigned.
Qed.

Theorem exchange_parameters : forall x y op,
  immediate_value E layout a r x -> immediate_value E layout b u y ->
  heap_blind (op x y) -> forall d s, from_left op d s = from_right op d s.
Proof.
  intros * X Y Body d s. rewrite (first_slots _ _ X Y),(second_slots _ _ X Y).
  exact (slot_exchange _ _ _ (proj2 X) (proj2 Y) Body _ _).
Qed.
End Values.
