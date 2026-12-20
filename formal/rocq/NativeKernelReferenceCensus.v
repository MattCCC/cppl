From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* The census classifies declarations. A particular invocation also
   has to supply one location or xvalue per parameter after defaults. *)
Definition resolved_ref N sc p :=
  is_reference (par_type p) &&
  match resolved N sc (par_type p) with Some _ => true | None => false end.
Definition place_input r := match r with RVal _ => false | _ => true end.

Theorem plan_exists : forall N sc ps args,
  (exists plan, reference_plan N sc ps args = Some plan) <->
  length ps = length args /\ forallb (resolved_ref N sc) ps = true /\
    forallb place_input args = true.
Proof.
  intros N sc ps. induction ps as [|p ps IH]; intros [|r args];
    cbn [reference_plan forallb length]; try solve [split; [intros [? H]; discriminate|intros [H _]; discriminate]].
  - split; [intros; auto|intros; now exists []].
  - unfold resolved_ref at 1.
    destruct (is_reference (par_type p)), (resolved N sc (par_type p)), r;
      cbn [direct_place place_input andb];
      try solve [split; [intros [? H]; discriminate|intros [? [? ?]]; discriminate]].
    all: split.
    all: try solve [intros [plan Run];
      destruct (reference_plan N sc ps args) as [tail|] eqn:Next; [|discriminate];
      destruct (proj1 (IH args) (ex_intro _ tail Next)) as [L [R P]];
      split; [now f_equal|now split]].
    all: intros [L [R P]]; apply Nat.succ_inj in L;
      destruct (proj2 (IH args) (conj L (conj R P))) as [tail Next];
      rewrite Next; eexists; reflexivity.
Qed.

Definition has_body (f : func) :=
  match fn_body f, kind_of kernel_names (scope_of f) (fn_return f) with
  | Some _,Some _ => true | _,_ => false
  end.
Definition all_refs f :=
  has_body f && forallb (resolved_ref kernel_names (scope_of f)) (fn_params f).
Definition many_refs f := all_refs f && Nat.leb 2 (length (fn_params f)).
Definition executable_bodies :=
  filter (fun fn => negb (at_heap_level (snd fn)) && has_body (snd fn)) kernel_functions.
Definition reference_bodies :=
  filter (fun fn => all_refs (snd fn)) executable_bodies.
Definition reorderable_bodies :=
  filter (fun fn => many_refs (snd fn)) executable_bodies.
Definition reference_counts :=
  (length executable_bodies, length reference_bodies, length reorderable_bodies).

Theorem reordered_plan : forall id f args,
  In (id,f) reorderable_bodies ->
  length (fn_params f) = length args -> forallb place_input args = true ->
  exists plan, reference_plan kernel_names (scope_of f) (fn_params f) args = Some plan /\
    2 <= length plan.
Proof.
  intros id f args. unfold reorderable_bodies. generalize executable_bodies.
  intros functions Site Len Places. apply filter_In in Site as [_ Ready].
  unfold many_refs,all_refs in Ready. cbn [snd] in Ready.
  apply andb_true_iff in Ready as [All Enough]. apply andb_true_iff in All as [_ Refs].
  apply Nat.leb_le in Enough.
  destruct (proj2 (plan_exists _ _ _ _) (conj Len (conj Refs Places))) as [plan Run].
  exists plan. split; [exact Run|]. now rewrite <- (proj1 (reference_plan_lengths _ _ _ _ _ Run)).
Qed.

Example reference_inventory : reference_counts = (308,104,28).
Proof. vm_compute. reflexivity. Qed.
