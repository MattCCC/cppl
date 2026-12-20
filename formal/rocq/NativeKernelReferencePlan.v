From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* The resolved parameter type is used for each reference check.
   Temporaries and value parameters remain on the original path. *)
Definition named_parameter := (string * parameter)%type.
Definition direct_place (r : rv) :=
  match r with RVal _ => None | RLoc p | RMove p => Some p end.

Fixpoint reference_plan N sc (ps : list param) (args : list rv) : option (list named_parameter) :=
  match ps,args with
  | [],[] => Some []
  | p::rest,r::tail =>
    match is_reference (par_type p), resolved N sc (par_type p), direct_place r,
          reference_plan N sc rest tail with
    | true,Some ty,Some location,Some plan =>
        Some ((par_name p,(ty,location))::plan)
    | _,_,_,_ => None
    end
  | _,_ => None
  end.

Fixpoint install_places (plan : list named_parameter) (rs : list rv)
    (env : environment) (k : environment -> exec rv) : exec rv :=
  match plan,rs with
  | [],[] => k env
  | (x,(ty,_))::tail,RLoc p::rest =>
    install_places tail rest ((x,BRef ty p)::env) k
  | _,_ => undefined
  end.

Lemma reference_plan_lengths : forall N sc ps args plan,
  reference_plan N sc ps args = Some plan ->
  length ps = length plan /\ length args = length plan.
Proof.
  intros N sc ps. induction ps as [|p ps IH]; intros [|r args] plan Run;
    cbn [reference_plan] in Run; try discriminate.
  - injection Run as <-. split; reflexivity.
  - destruct (is_reference (par_type p)), (resolved N sc (par_type p)), (direct_place r),
      (reference_plan N sc ps args) as [tail|] eqn:Next; try discriminate.
    injection Run as <-. destruct (IH _ _ Next). cbn. now split; f_equal.
Qed.

Lemma reference_plan_names : forall N sc ps args plan,
  reference_plan N sc ps args = Some plan -> map fst plan = map par_name ps.
Proof.
  intros N sc ps. induction ps as [|p ps IH]; intros [|r args] plan Run;
    cbn [reference_plan] in Run; try discriminate.
  - injection Run as <-. reflexivity.
  - destruct (is_reference (par_type p)), (resolved N sc (par_type p)), (direct_place r),
      (reference_plan N sc ps args) as [tail|] eqn:Next; try discriminate.
    injection Run as <-. cbn. f_equal. exact (IH _ _ Next).
Qed.

Lemma binding_continuation : forall E layout ty p (k h : place -> exec rv),
  (forall q d s, k q d s = h q d s) ->
  forall d s, bind_reference E layout ty (RLoc p) k d s =
    bind_reference E layout ty (RLoc p) h d s.
Proof.
  intros * Same d s. destruct ty; try apply Same;
    cbv beta iota delta [bind_reference chain peek];
    destruct (fetch (memory s) p) as [v|]; try reflexivity;
    repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    first [reflexivity | apply Same].
Qed.

Definition bind_plan E layout plan env k :=
  bind_places E layout (map snd plan) (fun rs => install_places plan rs env k).

Theorem captured_reference_plan : forall N sc ps args plan,
  reference_plan N sc ps args = Some plan -> forall E layout env k d s,
  bind_params N layout E sc ps args env k d s = bind_plan E layout plan env k d s.
Proof.
  intros N sc ps. induction ps as [|p ps IH]; intros [|r args] plan Run E layout env k d s;
    cbn [reference_plan] in Run; try discriminate.
  - injection Run as <-. reflexivity.
  - destruct (is_reference (par_type p)) eqn:Ref, (resolved N sc (par_type p)) as [ty|] eqn:Ty,
      (direct_place r) as [q|] eqn:P, (reference_plan N sc ps args) as [tail|] eqn:Next; try discriminate.
    injection Run as <-. cbn [bind_params]. unfold declare. rewrite Ty, Ref.
    destruct r as [v|loc|loc]; try discriminate; injection P as <-;
      unfold bind_plan; cbn [map snd bind_places fst install_places].
    all: apply (binding_continuation E layout ty loc); intros; apply (IH _ _ Next).
Qed.

Definition schedule_plan E layout pick plan env k :=
  ordered_references E layout pick (map snd plan) (fun rs => install_places plan rs env k).

Definition schedule_params N layout E pick sc ps args env (k : environment -> exec rv) :=
  match reference_plan N sc ps args with
  | Some plan => schedule_plan E layout pick plan env k
  | None => bind_params N layout E sc ps args env k
  end.

Theorem schedule_params_exact : forall N layout E pick sc ps args env k d s,
  schedule_params N layout E pick sc ps args env k d s =
  bind_params N layout E sc ps args env k d s.
Proof.
  intros. unfold schedule_params. destruct (reference_plan _ _ _ _) as [plan|] eqn:Plan; [|reflexivity].
  unfold schedule_plan. rewrite reference_selection.
  exact (eq_sym (captured_reference_plan _ _ _ _ _ Plan E layout env k d s)).
Qed.
