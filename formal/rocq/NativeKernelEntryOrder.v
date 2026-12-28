(* The two calls that guard publication in check.cpp. Obtain their
   arguments from the resolved program and run each expression with
   any argument order, in any environment and at any interpreter depth. *)
From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelLogic NativeKernelInterface KernelEntry.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Fixpoint guard_calls (s : stmt) : list (positive * list expr) :=
  match s with
  | STry body _ | SBlock body => guard_calls body
  | SSeq a b => guard_calls a ++ guard_calls b
  | SIf _ (SDecl _ _ (IEq (ECall (EFunction i) es))) _ _ _ => [(i, es)]
  | _ => []
  end.

Definition guards f := match fn_body f with Some s => guard_calls s | None => [] end.
Definition shape (x : positive * list expr) := (fst x, length (snd x)).

Lemma check_guards : forall f, kernel_function entry_point = Some f ->
  map shape (guards f) =
    [(check_function "validate_proposition" 0, 5); (check_function "check_under" 0, 7)] /\
  forallb (fun x => forallb simple_argument (snd x)) (guards f) = true.
Proof.
  intros f H. injection H as <-. vm_compute. repeat split.
Qed.

Definition entry_roles platform call f env es :=
  call_roles kernel_names kernel_global kernel_layout platform kernel_tables call (scope_of f) env es.

Theorem entry_argument_order : forall f, kernel_function entry_point = Some f ->
  forall i es, In (i, es) (guards f) ->
  forall platform call env order, Permutation order (entry_roles platform call f env es) ->
    (exists run, arranged rv (entry_roles platform call f env es) order run) /\
    forall run, arranged rv (entry_roles platform call f env es) order run -> forall d s,
    run (call i) d s =
    eval kernel_names kernel_global kernel_layout platform kernel_tables call (scope_of f) env
      (ECall (EFunction i) es) d s.
Proof.
  intros f H i es Arg platform call env order P.
  destruct (check_guards _ H) as [_ All].
  apply forallb_forall with (x := (i, es)) in All; [|exact Arg].
  refine (unprepared_call_order _ _ _ _ _ _ _ _ _ _ _ All order P).
  injection H as <-. vm_compute in Arg.
  destruct Arg as [Eq | [Eq|[]]]; injection Eq as <- <-; cbn [snd filter];
    repeat match goal with |- context [if negb (drops_self env ?e) then _ else _] =>
      destruct (drops_self env e); cbn [negb] end; reflexivity.
Qed.
