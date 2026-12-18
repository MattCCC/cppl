(* A truth test in a Box accessor may use the captured conversion
   operator. A successful conversion to bool cannot require copying
   a value that owns storage. No shape of the input heap is assumed. *)
From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeCxxMoveNames NativeKernelLogic NativeKernelBoxes.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Abbreviation scope_truth := ltac:(function_number "kernel/include/cppl/kernel/builder_fuel.hpp"
  "detail::BuilderFuel::Scope::operator bool" 0) (only parsing).

Lemma chain_returned : forall A B (m : exec A) (f : A -> exec B) d s t r,
  chain m f d s = Some (Returned t r) ->
  exists u a, m d s = Some (Returned u a) /\ f a d u = Some (Returned t r).
Proof.
  intros A B m f d s t r H. unfold chain in H.
  destruct (m d s) as [[u a| | |]|] eqn:Step; try discriminate. eauto.
Qed.

Lemma observes_then : forall m k, observes m -> observes k -> observes (then_ m k).
Proof.
  intros m k One Two. unfold then_. apply observes_chain; [exact One|].
  intros []; exact Two || leaf_observation.
Qed.

Lemma observes_quiet : forall A (m : exec A), observes m -> observes (quiet m).
Proof.
  intros A m Stable d s t r H. unfold quiet in H.
  destruct (m d s) as [[]|] eqn:Run; try discriminate.
  injection H as <- <-. now apply (Stable _ _ _ _ Run).
Qed.

Lemma bool_no_storage : forall v w,
  coerce kernel_layout conversion_depth (RInt KBool) v = Some w -> owns_storage v = false.
Proof.
  intros v w. destruct v; try reflexivity; try discriminate.
  match goal with |- context [VInit ?xs] => destruct xs as [|x [|y ys]] end;
    try reflexivity; destruct x; reflexivity || discriminate.
Qed.

Lemma observes_bool : forall E p,
  observes (into E kernel_layout (RInt KBool) (RLoc p)).
Proof.
  intros E p d s t r H. cbn [into obtain] in H.
  apply chain_returned in H as (u & v & Value & Convert).
  apply chain_returned in Value as (w & x & Read & Copy).
  pose proof (observes_load _ _ _ _ _ Read) as Eq. subst w.
  cbn [initialize] in Convert. unfold of_option in Convert.
  destruct (coerce _ _ _ _) eqn:Shape; [|discriminate]. injection Convert as <- _.
  unfold copy in Copy. destruct (copying x); try discriminate.
  - destruct (owns_storage x) eqn:Own.
    + apply chain_returned in Copy as (z & a & Step & End). injection End as _ ->.
      rewrite (bool_no_storage _ _ Shape) in Own. discriminate.
    + now injection Copy as -> _.
  - apply chain_returned in Copy as (z & a & Step & End). discriminate.
Qed.

Lemma observes_bind_ret : forall A B (a : A) (f : A -> exec B),
  observes (f a) -> observes (chain (NativeCxxMachine.ret a) f).
Proof. intros. exact H. Qed.

Lemma scope_truth_read : forall E depth p,
  observes (kernel_at E depth scope_truth [RLoc p]).
Proof.
  intros E [|depth] p; [leaf_observation|].
  cbn [kernel_at].
  lazymatch goal with |- observes (kernel_body ?r ?call ?i ?args) =>
    let body := residual_body r call i args in change (observes body) end.
  cbn [located field_access]. apply observes_quiet, observes_chain.
  - apply observes_then; [|leaf_observation]. apply observes_bind_ret.
    cbn [finish]. apply observes_chain; [apply observes_bool|intros; leaf_observation].
  - intros []; leaf_observation.
Qed.

Lemma truthy_read : forall v, observes (truthy v).
Proof.
  intros v. destruct v; try solve [leaf_observation].
  match goal with |- context [VInt ?k _] => destruct k end; leaf_observation.
Qed.

Lemma truth_location : forall E depth p,
  observes (truth (kernel_at E depth) (casts kernel_tables) (RLoc p)).
Proof.
  intros E depth p. unfold truth. apply observes_chain; [apply observes_read|].
  intros v. destruct v; try apply truthy_read.
  assert (Table : exists c, casts kernel_tables = [(c,scope_truth)]) by (eexists; reflexivity).
  destruct Table as [cls Table]. rewrite Table. cbn [for_class].
  match goal with |- context [Pos.eqb ?a cls] => destruct (Pos.eqb a cls) end; [|leaf_observation].
  apply observes_chain; [apply scope_truth_read|].
  intros r. apply observes_chain; [apply observes_read|apply truthy_read].
Qed.
