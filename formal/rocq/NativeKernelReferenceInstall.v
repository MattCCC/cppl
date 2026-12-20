From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxParser NativeKernelReferenceEvaluation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Section Install.
Variable N : names.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable E : platform.
Variable sc : scope.

(* Only the successful check carries the location into the environment. *)
Definition install_ref p b (env : environment) (k : environment -> exec rv) :=
  match resolved N sc (par_type p), b with
  | Some ty,RLoc q => k ((par_name p,BRef ty q)::env)
  | _,_ => undefined
  end.

Lemma reference_chain : forall ty q (k : rv -> exec rv) d s,
  chain (bind_reference E layout ty (RLoc q) (fun u => NativeCxxMachine.ret (RLoc u))) k d s =
    bind_reference E layout ty (RLoc q) (fun u => k (RLoc u)) d s.
Proof.
  intros. destruct ty; try reflexivity;
    cbv beta iota delta [bind_reference chain peek];
    destruct (fetch (memory s) q) as [v|]; try reflexivity.
  all: repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.

Lemma reference_declaration : forall p r env k d s,
  is_reference (par_type p) = true -> place_input r = true ->
  chain (act (check_ref N layout E sc p r)) (fun b => install_ref p b env k) d s =
    declare N layout E sc (par_type p) (par_name p) r env k d s.
Proof.
  intros * Ref Direct. unfold declare, install_ref, check_ref. rewrite Ref.
  destruct (resolved N sc (par_type p)) as [ty|]; [|reflexivity].
  destruct r; [discriminate| |]; cbn [direct_place act]; rewrite reference_chain; reflexivity.
Qed.

Fixpoint install_checked ps rs (env : environment) (k : environment -> exec rv) :=
  match ps,rs with
  | [],[] => k env
  | p::rest,r::tail => install_ref p r env (fun e => install_checked rest tail e k)
  | _,_ => undefined
  end.

Lemma check_location : forall p r d s,
  act (check_ref N layout E sc p r) d s = Some Undefined \/
  exists ty q, resolved N sc (par_type p) = Some ty /\
    act (check_ref N layout E sc p r) d s = Some (Returned s (RLoc q)).
Proof.
  intros. unfold check_ref.
  destruct (resolved N sc (par_type p)) as [ty|], (direct_place r) as [q|];
    try solve [left; reflexivity].
  destruct (reference_check E layout ty q d s) as [[b Run]|Bad]; [|now left].
  right. exists ty,q. split; [reflexivity|].
  pose proof (bind_required E layout rv ty q (fun u => NativeCxxMachine.ret (RLoc u)) d s
    ltac:(change (act (bind_slot E layout ty q) d s <> Some Undefined); congruence)) as Live.
  cbn [act]. now rewrite bind_success.
Qed.

Lemma inspect_continue : forall d s us, Forall (inspection d s) us ->
  forall k h : list rv -> exec rv, (forall rs, k rs d s = h rs d s) ->
  in_turn false us k d s = in_turn false us h d s.
Proof.
  intros * H. induction H as [|u us U More IH]; intros k h Same; [apply Same|].
  cbn [in_turn]. unfold chain. destruct U as [[b Run]|Run]; rewrite Run;
    [apply IH; intros; apply Same|reflexivity].
Qed.
End Install.
