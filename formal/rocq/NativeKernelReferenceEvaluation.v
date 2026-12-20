From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxParser.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* An operand can be a location, an xvalue, or an undefined
   inspection. A temporary would have different lifetime obligations. *)
Definition direct_at d s u :=
  inspection d s u /\
  forall r, act u d s = Some (Returned s r) -> place_input r = true.

Definition ref_operand d s (a : param * operand) :=
  is_reference (par_type (fst a)) = true /\ direct_at d s (snd a).

Lemma direct_operands : forall d s xs,
  Forall (ref_operand d s) xs -> Forall (inspection d s) (map snd xs).
Proof.
  intros * Good. induction Good; [constructor|].
  destruct H as [_ [Here _]]. now constructor.
Qed.

(* Move one check past any tail of inspections. Neither side can
   preempt a throw or allocate a temporary, even on failure. *)
Lemma inspect_defer : forall d s u us,
  inspection d s u -> Forall (inspection d s) us ->
  forall k : rv -> list rv -> exec rv,
  chain (act u) (fun r => in_turn false us (k r)) d s =
    in_turn false us (fun rs => chain (act u) (fun r => k r rs)) d s.
Proof.
  intros * First Rest. induction Rest as [|v vs V More IH]; intros k; [reflexivity|].
  cbn [in_turn]. destruct V as [[r Run]|Bad].
  - specialize (IH (fun x rs => k x (r::rs))).
    destruct First as [[a Step]|Stop]; unfold chain in *; rewrite Run in *;
      [rewrite Step in *|rewrite Stop in *]; try rewrite Run; exact IH.
  - destruct First as [[a Step]|Stop]; unfold chain; rewrite Bad;
      [rewrite Step|rewrite Stop]; now try rewrite Bad.
Qed.

Section Checks.
Variable N : names.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable E : platform.
Variable sc : scope.

Definition check_ref (p : param) (r : rv) : operand :=
  Operand Name (match resolved N sc (par_type p),direct_place r with
    | Some ty,Some location =>
        bind_reference E layout ty (RLoc location) (fun q => NativeCxxMachine.ret (RLoc q))
    | _,_ => undefined
    end) [].

Lemma check_inspection : forall p r d s, inspection d s (check_ref p r).
Proof.
  intros. unfold check_ref.
  destruct (resolved N sc (par_type p)) as [ty|], (direct_place r) as [q|];
    try solve [right; reflexivity].
  exact (reference_check E layout ty q d s).
Qed.

Definition initialize_ref (a : param * operand) :=
  Operand Name (chain (act (snd a)) (fun r => act (check_ref (fst a) r))) (spent (snd a)).

Lemma initial_inspection : forall d s a,
  inspection d s (snd a) -> inspection d s (initialize_ref a).
Proof.
  intros d s [p u] H. cbn [snd] in H.
  unfold inspection, initialize_ref. cbn [act fst snd]. unfold chain.
  destruct H as [[r Run]|Run]; rewrite Run; [apply check_inspection|right; reflexivity].
Qed.

Theorem initialized_inspections : forall d s xs, Forall (ref_operand d s) xs ->
  Forall (inspection d s) (map initialize_ref xs).
Proof.
  intros * Good. induction Good; [constructor|]. constructor; [|exact IHGood].
  apply initial_inspection. exact (proj1 (proj2 H)).
Qed.
End Checks.
