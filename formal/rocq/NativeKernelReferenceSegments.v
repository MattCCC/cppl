From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Group consecutive direct references even in a mixed signature.
   Finish each group before a value conversion, temporary, unresolved
   declaration or mismatch. No argument crosses those operations. *)
Definition plan_one N sc p r :=
  match is_reference (par_type p), resolved N sc (par_type p), direct_place r with
  | true,Some ty,Some location => Some (par_name p,(ty,location))
  | _,_,_ => None
  end.

Lemma plan_one_exact : forall N sc p r item,
  plan_one N sc p r = Some item <->
  reference_plan N sc [p] [r] = Some [item].
Proof.
  intros. unfold plan_one. cbv beta iota fix delta [reference_plan].
  destruct (is_reference (par_type p)), (resolved N sc (par_type p)), (direct_place r);
    split; intros H; try discriminate; solve [inversion H; reflexivity].
Qed.

Lemma plan_one_declare : forall N sc p r item,
  plan_one N sc p r = Some item -> forall E layout env k d s,
  bind_named E layout [item] env k d s =
    declare N layout E sc (par_type p) (par_name p) r env k d s.
Proof.
  intros * One E layout env k d s.
  unfold plan_one in One.
  destruct (is_reference (par_type p)) eqn:Ref, (resolved N sc (par_type p)) as [ty|] eqn:Ty,
      (direct_place r) as [q|] eqn:P; try discriminate.
  injection One as <-. unfold declare. rewrite Ty, Ref.
  destruct r as [v|loc|loc]; try discriminate; injection P as <-; reflexivity.
Qed.

Definition segment_policy := nat -> list named_parameter -> selection.
Section Segments.
Variable N : names.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable E : platform.
Variable choose : segment_policy.
Variable sc : scope.

Definition flush_plan j plan :=
  schedule_plan E layout (choose j plan) plan.

Fixpoint segments j (pending : list named_parameter) ps args env (k : environment -> exec rv) :=
  match ps,args with
  | [],[] => flush_plan j pending env k
  | p::rest,r::tail =>
    match plan_one N sc p r with
    | Some item => segments j (pending ++ [item]) rest tail env k
    | None => flush_plan j pending env (fun e =>
      declare N layout E sc (par_type p) (par_name p) r e
        (fun e' => segments (S j) [] rest tail e' k))
    end
  | _,_ => flush_plan j pending env (fun _ => undefined)
  end.

Lemma flush_exact : forall j pending env k d s,
  flush_plan j pending env k d s = bind_named E layout pending env k d s.
Proof.
  intros. unfold flush_plan, schedule_plan. rewrite reference_selection.
  exact (named_sequence _ _ _ _ _ _ _).
Qed.

Theorem segments_exact : forall ps args j pending env k d s,
  segments j pending ps args env k d s =
    bind_named E layout pending env (fun e => bind_params N layout E sc ps args e k) d s.
Proof.
  induction ps as [|p ps IH]; intros [|r args] j pending env k d s;
    cbn [segments bind_params].
  1-3: apply flush_exact.
  destruct (plan_one N sc p r) as [item|] eqn:One.
  - rewrite IH, named_append. apply named_pointwise. intros.
    now apply (plan_one_declare _ _ _ _ _ One).
  - rewrite flush_exact. apply named_pointwise. intros.
    apply declare_pointwise. intros. exact (IH args (S j) [] _ _ _ _).
Qed.

Definition grouped_params := segments 0 [].

Theorem grouped_params_exact : forall ps args env k d s,
  grouped_params ps args env k d s = bind_params N layout E sc ps args env k d s.
Proof. intros. exact (segments_exact ps args 0 [] env k d s). Qed.
End Segments.
