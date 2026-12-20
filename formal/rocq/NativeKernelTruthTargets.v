(* Extract the recursive Boolean dispatch and both operand reads in
   product_always_fits. Keep the receiver tests at all six targets. *)
From Stdlib Require Import String List ZArith Lia.
From CppL Require Import Syntax Semantics Normalize Certificate Linear NativeExecution
  NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelInterface NativeKernelLinearState NativeKernelLinear NativeKernelLinearMembers
  NativeKernelCells NativeKernelLinearConstraints NativeKernelLinearSteps
  NativeKernelLinearOperands NativeKernelBuilderTargets.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.

Section Interfaces.
Variables (ds : list definition) (L : core_limits) (G : list ty) (E : platform).

Definition product_via : method -> Prop :=
  ltac:(let T := eval unfold product_always_fits_refines_at in
            (product_always_fits_refines_at ds L G E) in
        at_method E (linear_function "Builder::product_always_fits" 0) T).

Definition exact_via : method -> Prop :=
  ltac:(let T := eval unfold unbounded_checked in (unbounded_checked ds L G E) in
        at_method E (linear_function "Builder::unbounded" 0) T).

Definition outside_via (call : method) := forall N n c0 r St a e b w s,
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> expression_at N c0 a e ->
  gives N b (enc_int w (sign_number s)) -> apart c0 b -> int_ty_ok w s = true ->
  wp (call [RLoc (at_cell c0);a;b]) (ends_well ds L G N n c0 r RUnit
    (fun v S2 => v = VUnit /\ S2 = Linear.outside St e w s)) (ends_badly N n c0 r) (State N n).
End Interfaces.

(* The parameter is used where the residual interpreter calls a member.
   Supplying the original method reduces back to the captured body. *)
Ltac route_values E src :=
  let v := constr:(call_member (kernel E) C_Builder (linear_function "Builder::value" 0)) in
  let lifted := eval pattern v in src in
  lazymatch lifted with ?f _ =>
    exact (fun values => f (call_member (fun _ => values) C_Builder (linear_function "Builder::value" 0)))
  end.

Definition product_code (E : platform) : method -> rv -> rv -> exec rv :=
  ltac:(let src := constr:(fun p a => kernel_body E (kernel E)
          (linear_function "Builder::product_always_fits" 0) [p;a]) in
        let body := eval residual in src in route_values E body).

Definition product_call E values : method := fun args =>
  match args with [p;a] => product_code E values p a | _ => undefined end.

Lemma original_product : forall E p a,
  product_call E (kernel E (linear_function "Builder::value" 0)) [p;a] =
  kernel_body E (kernel E) (linear_function "Builder::product_always_fits" 0) [p;a].
Proof. reflexivity. Qed.

Definition truth_code (E : platform) :
    method -> method -> method -> method -> method -> method -> rv -> rv -> rv -> exec rv :=
  ltac:(let src := constr:(fun p a h => kernel_body E (kernel E)
          (linear_function "Builder::truth" 0) [p;a;h]) in
        let body := eval residual in src in
        let t := constr:(call_member (kernel E) C_Builder (linear_function "Builder::truth" 0)) in
        let v := constr:(call_member (kernel E) C_Builder (linear_function "Builder::value" 0)) in
        let u := constr:(call_member (kernel E) C_Builder (linear_function "Builder::unbounded" 0)) in
        let b := constr:(call_member (kernel E) C_Builder (linear_function "Builder::bound" 0)) in
        let o := constr:(call_member (kernel E) C_Builder (linear_function "Builder::outside" 0)) in
        let m := constr:(call_member (kernel E) C_Builder (linear_function "Builder::product_always_fits" 0)) in
        let lifted := eval pattern t, v, u, b, o, m in body in
        lazymatch lifted with ?f _ _ _ _ _ _ =>
          exact (fun child values arithmetic inside beyond products => f
            (call_member (fun _ => child) C_Builder (linear_function "Builder::truth" 0))
            (call_member (fun _ => values) C_Builder (linear_function "Builder::value" 0))
            (call_member (fun _ => arithmetic) C_Builder (linear_function "Builder::unbounded" 0))
            (call_member (fun _ => inside) C_Builder (linear_function "Builder::bound" 0))
            (call_member (fun _ => beyond) C_Builder (linear_function "Builder::outside" 0))
            (call_member (fun _ => products) C_Builder (linear_function "Builder::product_always_fits" 0)))
        end).

Definition truth_call E child values arithmetic inside beyond products : method := fun args =>
  match args with
  | [p;a;h] => truth_code E child values arithmetic inside beyond products p a h
  | _ => undefined
  end.

Definition captured_truth E := truth_call E
  (kernel E (linear_function "Builder::truth" 0))
  (kernel E (linear_function "Builder::value" 0))
  (kernel E (linear_function "Builder::unbounded" 0))
  (kernel E (linear_function "Builder::bound" 0))
  (kernel E (linear_function "Builder::outside" 0))
  (kernel E (linear_function "Builder::product_always_fits" 0)).

Lemma original_truth : forall E p a h, captured_truth E [p;a;h] =
  kernel_body E (kernel E) (linear_function "Builder::truth" 0) [p;a;h].
Proof. reflexivity. Qed.

Lemma truth_wrong_arity : forall E child values arithmetic inside beyond products args,
  List.length args <> 3 ->
  truth_call E child values arithmetic inside beyond products args = undefined.
Proof. intros * H. destruct args as [|p [|a [|h [|x xs]]]]; first [reflexivity|contradiction]. Qed.

Ltac read_value ds L G c0 r Vok t w s Ft Fw :=
  eapply (wp_method ds L G); [eapply (Vok r _ _ c0 _ _ t _ w s);
    [below_tac | lia | builder_here | cbn [gives]; own_fetch | part_apart | exact Ft |
     gives_tac | part_apart | exact Fw] | | |];
  [called | called; define_run; first [member_failed | raised] | called; raised].
