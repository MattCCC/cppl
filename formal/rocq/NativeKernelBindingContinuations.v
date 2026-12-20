From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* The continuation of a declaration can use the fresh cell or the
   temporary vector backing a span. Preserve every exit through release. *)
Lemma chain_pointwise : forall A (m : exec A) (k h : A -> exec rv),
  (forall a d s, k a d s = h a d s) ->
  forall d s, chain m k d s = chain m h d s.
Proof.
  intros * Same d s. unfold chain. destruct (m d s) as [[| | |]|]; try reflexivity. apply Same.
Qed.

Lemma binding_pointwise : forall E layout ty r (k h : place -> exec rv),
  (forall p d s, k p d s = h p d s) ->
  forall d s, bind_reference E layout ty r k d s = bind_reference E layout ty r h d s.
Proof.
  intros E layout ty [v|p|p] k h Same d s.
  - cbn [bind_reference]. apply chain_pointwise. intros. now apply receiver_pointwise.
  - now apply binding_continuation.
  - exact (binding_continuation E layout ty p k h Same d s).
Qed.

Lemma span_pointwise : forall r (k h : rv -> exec rv),
  (forall a d s, k a d s = h a d s) ->
  forall d s, spanned r k d s = spanned r h d s.
Proof.
  intros [v|p|p] k h Same d s; try apply Same.
  destruct v; try apply Same. cbn [spanned]. apply receiver_pointwise. intros. apply Same.
Qed.

Theorem declare_pointwise : forall N layout E sc ty x r env (k h : environment -> exec rv),
  (forall a d s, k a d s = h a d s) -> forall d s,
  declare N layout E sc ty x r env k d s = declare N layout E sc ty x r env h d s.
Proof.
  intros * Same d s. unfold declare. destruct (resolved N sc ty) as [t|]; [|reflexivity].
  destruct (is_reference ty).
  - apply binding_pointwise. intros. apply Same.
  - assert (Move : forall u j w,
      chain (into E layout t u)
        (fun v => with_cell v (fun p => k ((x,BObj t p)::env))) j w =
      chain (into E layout t u)
        (fun v => with_cell v (fun p => h ((x,BObj t p)::env))) j w).
    { intros. apply chain_pointwise. intros. apply receiver_pointwise. intros. apply Same. }
    destruct t; try apply Move. apply span_pointwise. exact Move.
Qed.

Fixpoint bind_named E layout (plan : list named_parameter) env (k : environment -> exec rv) :=
  match plan with
  | [] => k env
  | (x,(ty,p))::ps => bind_reference E layout ty (RLoc p)
      (fun q => bind_named E layout ps ((x,BRef ty q)::env) k)
  end.

Theorem named_sequence : forall E layout plan env k d s,
  bind_plan E layout plan env k d s = bind_named E layout plan env k d s.
Proof.
  intros E layout plan. induction plan as [|[x [ty p]] plan IH]; intros env k d s; [reflexivity|].
  unfold bind_plan. cbn [map snd bind_places fst install_places bind_named].
  apply binding_continuation. intros. apply IH.
Qed.

Lemma named_pointwise : forall E layout plan env (k h : environment -> exec rv),
  (forall env d s, k env d s = h env d s) ->
  forall d s, bind_named E layout plan env k d s = bind_named E layout plan env h d s.
Proof.
  intros E layout plan. induction plan as [|[x [ty p]] plan IH]; intros env k h Same d s.
  - apply Same.
  - cbn [bind_named]. apply binding_continuation. intros. now apply IH.
Qed.

Lemma named_append : forall E layout xs ys env k d s,
  bind_named E layout (xs ++ ys) env k d s =
    bind_named E layout xs env (fun e => bind_named E layout ys e k) d s.
Proof.
  intros E layout xs. induction xs as [|[x [ty p]] xs IH]; intros; [reflexivity|].
  cbn [app bind_named]. apply binding_continuation. intros. apply IH.
Qed.
