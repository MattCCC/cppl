From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelFactSteps NativeKernelFloatFactTerms NativeKernelFloatMonotonicity
  NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelFloatBasicRows NativeKernelIntFactTerms NativeKernelRowOrder
  NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeCxxOperandPair.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

(* Specialize the resolved bodies to their declared arities. The
   interpreter instance must recover the actual source by conversion.
   An unexpected arity cannot be dispatched by the selection. *)
Definition grouping := platform -> bool -> list operand -> (list rv -> exec rv) -> exec rv.

Record helper (i : positive) (arity : nat) := Helper {
  grouped_body : grouping -> platform -> list rv -> exec rv;
  as_captured : forall E args, List.length args = arity ->
    grouped_body (@among rv) E args = kernel_body E (kernel E) i args;
  wrong_arity : forall group E args, List.length args <> arity -> grouped_body group E args = undefined
}.
Arguments grouped_body {i arity}.
Arguments as_captured {i arity}.
Arguments wrong_arity {i arity}.

Ltac abstract_helper source :=
  let term := eval residual in source in
  let grouped := eval pattern (@among rv) in term in
  lazymatch grouped with
  | ?body _ =>
    let args := fresh "args" in let Count := fresh "Count" in
    refine (Helper _ _ body _ _);
    [intros E args Count | intros group E args Count];
    repeat (destruct args as [|? args]; cbn [List.length] in Count;
      [first [discriminate | contradiction | reflexivity]
      | try solve [discriminate | reflexivity]])
  end.

Ltac capture_helper :=
  lazymatch goal with
  | |- helper ?i 1 =>
      let src := constr:(fun E args => match args with
        | [a] => kernel_body E (kernel E) i [a] | _ => undefined end) in
      abstract_helper src
  | |- helper ?i 2 =>
      let src := constr:(fun E args => match args with
        | [a; b] => kernel_body E (kernel E) i [a; b] | _ => undefined end) in
      abstract_helper src
  | |- helper ?i 3 =>
      let src := constr:(fun E args => match args with
        | [a; b; c] => kernel_body E (kernel E) i [a; b; c] | _ => undefined end) in
      abstract_helper src
  | |- helper ?i 4 =>
      let src := constr:(fun E args => match args with
        | [a; b; c; d] => kernel_body E (kernel E) i [a; b; c; d] | _ => undefined end) in
      abstract_helper src
  end.

Definition helper_call {i arity} (h : helper i arity) pick E :=
  grouped_body h (table_group pick) E.

Ltac enter_helper :=
  lazymatch goal with
  | |- pure (helper_call ?h ?pick ?E ?args) ?M ?n ?P ?X =>
    let body := eval lazy beta iota zeta delta [helper_call grouped_body h table_group]
        in (helper_call h pick E args) in
    lazymatch body with
    | context [selected pick _ _] => change (pure body M n P X)
    | context [in_any_order (turn E _) _ _] => change (pure body M n P X)
    end
  end.

Ltac fixed_argument := unfold fixed_result; eexists; intros; reflexivity.
Ltac at_most_one :=
  cbn [one_action];
  repeat first [exact Logic.I | left; split; [fixed_argument|]
    | right; repeat lazymatch goal with |- Forall _ _ => constructor end; fixed_argument].

Ltac choose_helper :=
  lazymatch goal with
  | |- wp (selected _ ?us _) _ _ _ =>
      first [apply selected_single;
               [solve [at_most_one] | cbv beta iota zeta delta [in_turn spread act]]
            | let moves := eval lazy beta iota zeta delta [all_spent spent joined] in (all_spent us) in
              lazymatch moves with
              | [] => selected_row_step
              | _ => apply selected_branches
              end]
  | |- wp _ _ _ _ /\ _ => split
  | |- True => exact Logic.I
  | |- branches _ _ _ _ _ _ =>
      cbn [branches each_split List.length List.app act put_result firstn skipn spread];
      repeat lazymatch goal with
      | |- _ /\ _ => split
      | |- True => exact Logic.I
      end
  end.

Ltac helper_step := first [choose_helper | selected_row_step | fact_step].
Ltac run_helpers := repeat (repeat helper_step; try (split_if; try excluded)).
Ltac run_moving_helpers :=
  repeat (repeat first [move_body | move_premise | quantify_step | helper_step];
          try (split_if; try excluded)).

Ltac paired_step :=
  lazymatch goal with
  | |- wp (selected _ [Operand _ (NativeCxxMachine.ret _) _; _; _] _) _ _ _ =>
      apply insert_first
  | _ => helper_step
  end.
Ltac run_pairs := repeat (repeat paired_step; try (split_if; try excluded)).
