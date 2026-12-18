From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelGuardBindingOrder
  NativeCxxParser NativeCxxEquations NativeCxxSimpleCalls NativeKernelEntryOrder KernelEntry.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* At these guards an argument is a named lvalue or a depth literal.
   Each selected operation evaluates its own expression before starting
   the binding. Only the depth owns a cell, released by close_value.
   Reject any other shape before it can enter the continuation. *)
Definition evaluate_reference E t (u : operand) :=
  Operand Name (chain (act u) (fun r =>
    match r with
    | RLoc p => bind_reference E kernel_layout t (RLoc p)
                  (fun q => NativeCxxMachine.ret (RLoc q))
    | _ => undefined
    end)) (spent u).

Definition evaluate_depth E (u : operand) :=
  Operand Action (chain (act u) (fun r =>
    match r with
    | RVal (VInt _ _) => chain (into E kernel_layout (RInt (KU 32)) r) open_value
    | _ => undefined
    end)) (spent u).

Fixpoint initializers E (ps : list parameter) (us : list operand) : option (list operand) :=
  match ps, us with
  | [], [u] => Some [evaluate_depth E u]
  | (t,_) :: ps, u :: us =>
    match initializers E ps us with
    | Some tail => Some (evaluate_reference E t u :: tail)
    | None => None
    end
  | _, _ => None
  end.

Definition initialize_guard E pick (p : signature) args : exec rv :=
  match initializers E (references p) args with
  | Some us =>
      fun d s => selected pick us (fun rs => close_value (next s) (resume p rs)) d s
  | None => undefined
  end.

Example missing_depth : forall E pick p, initialize_guard E pick p [] = undefined.
Proof. intros. unfold initialize_guard. destruct (references p) as [|[t x] ps]; reflexivity. Qed.

Example temporary_reference : forall E t v,
  act (evaluate_reference E t (Operand Name (NativeCxxMachine.ret (RVal v)) [])) = undefined.
Proof. reflexivity. Qed.

(* Use the two argument lists recovered by the source traversal. *)
Definition guard_arguments E call env i :=
  match kernel_function entry_point with
  | Some f =>
    match nth_error (NativeKernelEntryOrder.guards f) i with
    | Some (_, es) => entry_roles E call f env es
    | None => []
    end
  | None => []
  end.

Record entry_types := EntryTypes {
  context_type : rty;
  goal_type : rty;
  proof_type : rty;
  limits_type : rty;
  locals_type : rty;
  premises_type : rty
}.

Definition validation_names types ctx l p k lim :=
  [("locals", BObj (locals_type types) l); ("limits", BRef (limits_type types) lim);
   ("proof", BRef (proof_type types) k); ("proposition", BRef (goal_type types) p);
   ("context", BRef (context_type types) ctx)].
Definition evidence_names types ctx l h p k lim :=
  ("assumptions", BObj (premises_type types) h) :: validation_names types ctx l p k lim.

Lemma validation_initializers : forall E call types ctx l p k lim,
  let ps := references (validation_parameters E call ctx l p lim) in
  initializers E ps (guard_arguments E call (validation_names types ctx l p k lim) 0) =
  Some (entries E kernel_layout ps (VInt (KU 32) 0)).
Proof. reflexivity. Qed.

Lemma evidence_initializers : forall E call types ctx l h p k lim,
  let ps := references (evidence_parameters E call ctx l h p k lim) in
  initializers E ps (guard_arguments E call (evidence_names types ctx l h p k lim) 1) =
  Some (entries E kernel_layout ps (VInt (KU 32) 0)).
Proof. reflexivity. Qed.
