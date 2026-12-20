From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Section Consecutive.
Context {A : Type}.
Variable good : A -> bool.

Fixpoint consecutive (xs : list A) : bool :=
  match xs with
  | [] => false
  | x :: tail =>
    match tail with
    | [] => false
    | y :: _ => (good x && good y) || consecutive tail
    end
  end.

Theorem consecutive_exact : forall xs,
  consecutive xs = true <->
  exists before x y after, xs = before ++ x :: y :: after /\ good x = true /\ good y = true.
Proof.
  induction xs as [|x xs IH].
  - split; [discriminate|]. intros [[|a l] [u [v [r [Eq _]]]]]; discriminate.
  - destruct xs as [|y ys].
    + split; [discriminate|]. intros [[|a [|b l]] [u [v [r [Eq _]]]]]; discriminate.
    + change (consecutive (x::y::ys)) with ((good x && good y || consecutive (y::ys))%bool).
      rewrite orb_true_iff, andb_true_iff, IH.
      split.
      * intros [[G H]|[l [u [v [r [Eq G]]]]]].
        -- exists [],x,y,ys. auto.
        -- exists (x::l),u,v,r. split; [cbn [app]; now rewrite <- Eq|exact G].
      * intros [[|a l] [u [v [r [Eq G]]]]].
        -- injection Eq as <- <- <-. now left.
        -- injection Eq as _ Tail. right. exists l,u,v,r. auto.
Qed.
End Consecutive.

Definition adjacent_refs f :=
  consecutive (resolved_ref kernel_names (scope_of f)) (fn_params f).
Definition adjacent_bodies :=
  filter (fun fn => adjacent_refs (snd fn)) executable_bodies.
Definition mixed_bodies :=
  filter (fun fn => negb (all_refs (snd fn))) adjacent_bodies.

Lemma adjacent_body : forall id f,
  In (id,f) adjacent_bodies ->
  exists before p q after, fn_params f = before ++ p::q::after /\
    resolved_ref kernel_names (scope_of f) p = true /\
    resolved_ref kernel_names (scope_of f) q = true.
Proof.
  intros id f. unfold adjacent_bodies. generalize executable_bodies.
  intros fs Member. apply filter_In in Member as [_ Pair]. now apply consecutive_exact.
Qed.

Definition adjacent_counts := (length adjacent_bodies, length mixed_bodies).
Lemma all_group_is_adjacent : forall f,
  many_refs f = true -> adjacent_refs f = true.
Proof.
  intros f H. unfold many_refs, all_refs in H.
  apply andb_true_iff in H as [All Len]. apply andb_true_iff in All as [_ Refs].
  unfold adjacent_refs. destruct (fn_params f) as [|p [|q ps]]; try discriminate.
  cbn [forallb] in Refs. apply andb_true_iff in Refs as [P Q].
  apply andb_true_iff in Q as [Q _]. cbn [consecutive]. now rewrite P,Q.
Qed.

Lemma adjacent_classification : forall id f,
  In (id,f) adjacent_bodies <->
  In (id,f) reorderable_bodies \/ In (id,f) mixed_bodies.
Proof.
  intros id f. unfold mixed_bodies, reorderable_bodies, adjacent_bodies.
  generalize executable_bodies. intros fs. rewrite !filter_In. cbn [snd].
  split.
  - intros [InF Pair]. destruct (all_refs f) eqn:All.
    + left. split; [assumption|]. unfold many_refs. rewrite All.
      unfold adjacent_refs in Pair. destruct (fn_params f) as [|p [|q ps]]; try discriminate.
      reflexivity.
    + right. auto.
  - intros [[InF Many]|[H _]]; [split; [assumption|now apply all_group_is_adjacent]|exact H].
Qed.

Example adjacent_inventory : adjacent_counts = (47,19).
Proof. vm_compute. reflexivity. Qed.
