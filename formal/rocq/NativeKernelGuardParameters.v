(* Recover the two guard parameter lists at their public depth literal. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics
  NativeKernelProgram NativeKernelInterface NativeKernelLogic.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Record signature := Signature {
  references : list parameter;
  resume : list rv -> exec rv
}.

Definition source_bindings E p := parameters_in_source E kernel_layout
  (references p) (VInt (KU 32) 0) (resume p).

Definition selected_bindings E pick p := enter_in_order E kernel_layout pick
  (references p) (VInt (KU 32) 0) (resume p).

Definition five (k : place -> place -> place -> place -> place -> exec rv) rs :=
  match rs with
  | [RLoc a; RLoc b; RLoc c; RLoc d; RLoc h] => k a b c d h
  | _ => undefined
  end.

Definition seven (k : place -> place -> place -> place -> place -> place -> place -> exec rv) rs :=
  match rs with
  | [RLoc a; RLoc b; RLoc c; RLoc d; RLoc e; RLoc f; RLoc h] => k a b c d e f h
  | _ => undefined
  end.

(* Read the reference types and continuation from the resolved function.
   Keep the body abstract in each place supplied by the binding order. *)
Ltac read_refs src :=
  lazymatch src with
  | bind_reference _ kernel_layout ?t (RLoc ?p) ?k =>
    let tail := eval cbv beta in (k p) in
    let ps := read_refs tail in constr:((t, p) :: ps)
  | chain (into _ kernel_layout _ _) _ => constr:(@nil parameter)
  end.

Ltac guard_continuation src slots h :=
  lazymatch src with
  | bind_reference _ kernel_layout _ _ ?k =>
    lazymatch slots with
    | ?p :: ?ps => let tail := eval cbv beta in (k p) in guard_continuation tail ps h
    end
  | chain (into _ kernel_layout _ _) ?k =>
    lazymatch slots with
    | [] =>
      let finish := eval cbv beta in (k (VInt (KU 32) 0)) in
      lazymatch finish with
      | with_cell _ ?body => exact (body h)
      end
    end
  end.

Definition validation_parameters (E : platform) (call : positive -> list rv -> exec rv)
    (a b c d : place) : signature.
Proof.
  let src := eval residual in (kernel_body E call (check_function "validate_proposition" 0)
    [RLoc a; RLoc b; RLoc c; RLoc d; RVal (VInt (KI 32) 0)]) in
  let ps := read_refs src in refine (Signature ps (five _));
    intros x y z u h; guard_continuation src [x; y; z; u] h.
Defined.

Lemma validation_source : forall E call a b c d,
  kernel_body E call (check_function "validate_proposition" 0)
    [RLoc a; RLoc b; RLoc c; RLoc d; RVal (VInt (KI 32) 0)] =
  source_bindings E (validation_parameters E call a b c d).
Proof. reflexivity. Qed.

Definition evidence_parameters (E : platform) (call : positive -> list rv -> exec rv)
    (a b c d e f : place) : signature.
Proof.
  let src := eval residual in (kernel_body E call (check_function "check_under" 0)
    [RLoc a; RLoc b; RLoc c; RLoc d; RLoc e; RLoc f; RVal (VInt (KI 32) 0)]) in
  let ps := read_refs src in refine (Signature ps (seven _));
    intros x y z u v w h; guard_continuation src [x; y; z; u; v; w] h.
Defined.

Lemma evidence_source : forall E call a b c d e f,
  kernel_body E call (check_function "check_under" 0)
    [RLoc a; RLoc b; RLoc c; RLoc d; RLoc e; RLoc f; RVal (VInt (KI 32) 0)] =
  source_bindings E (evidence_parameters E call a b c d e f).
Proof. reflexivity. Qed.
