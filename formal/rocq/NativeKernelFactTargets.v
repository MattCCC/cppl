(* The ordinary equality paths translate both operands. Boolean
   equalities can instead enter truth. Retain the source dispatch for
   every other call, including normalization and constraint creation. *)
From Stdlib Require Import String List.
From CppL Require Import Syntax Semantics Normalize Certificate Linear NativeExecution
  NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelInterface NativeKernelLinearState NativeKernelLinear NativeKernelBuilderTargets.
Import ListNotations.
Local Open Scope string_scope.

Section Interface.
Variables (ds : list definition) (L : core_limits) (G : list ty) (E : platform).
Definition truth_via : method -> Prop :=
  ltac:(let T := eval unfold truth_refines_at in (truth_refines_at ds L G E) in
        at_method E (linear_function "Builder::truth" 0) T).
End Interface.

Ltac proposition_member E i :=
  let src := constr:(fun p a => kernel_body E (kernel E) i [p;a]) in
  let body := eval residual in src in
  let v := constr:(call_member (kernel E) C_Builder (linear_function "Builder::value" 0)) in
  let t := constr:(call_member (kernel E) C_Builder (linear_function "Builder::truth" 0)) in
  let lifted := eval pattern v, t in body in
  lazymatch lifted with ?f _ _ =>
    exact (fun values truth_call => f
      (call_member (fun _ => values) C_Builder (linear_function "Builder::value" 0))
      (call_member (fun _ => truth_call) C_Builder (linear_function "Builder::truth" 0)))
  end.

Definition fact_code (E : platform) : method -> method -> rv -> rv -> exec rv :=
  ltac:(proposition_member E (linear_function "Builder::fact" 0)).
Definition refuted_code (E : platform) : method -> method -> rv -> rv -> exec rv :=
  ltac:(proposition_member E (linear_function "Builder::refuted" 0)).

Definition proposition_call (f : rv -> rv -> exec rv) : method := fun args =>
  match args with [p;a] => f p a | _ => undefined end.

Lemma original_fact : forall E p a,
  fact_code E (kernel E (linear_function "Builder::value" 0))
    (kernel E (linear_function "Builder::truth" 0)) p a =
  kernel_body E (kernel E) (linear_function "Builder::fact" 0) [p;a].
Proof. reflexivity. Qed.

Lemma original_refuted : forall E p a,
  refuted_code E (kernel E (linear_function "Builder::value" 0))
    (kernel E (linear_function "Builder::truth" 0)) p a =
  kernel_body E (kernel E) (linear_function "Builder::refuted" 0) [p;a].
Proof. reflexivity. Qed.
