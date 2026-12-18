(* The overload tables come from the captured headers. Follow normal
   returns of get and operator* by induction on call depth, including
   nested calls when the stored value is another class. *)
From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeCxxMoveNames NativeKernelLogic NativeKernelEncoding NativeKernelBoxes NativeKernelObserverTruth.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Abbreviation box_member name := ltac:(function_number "kernel/include/cppl/kernel/box.hpp" name 0) (only parsing).

Lemma dereference_location : forall call,
  (forall p, observes (call (box_member "Box::operator*") [RLoc p])) ->
  forall p, observes (dereference call (stars kernel_tables) (RLoc p)).
Proof.
  intros call Star p. unfold dereference. apply observes_chain; [apply observes_read|].
  intros v. destruct v; try solve [apply observes_chain; [apply observes_pointee|intros; leaf_observation]].
  assert (Table : exists cls, stars kernel_tables = [(cls,box_member "Box::operator*")])
    by (eexists; reflexivity).
  destruct Table as [cls Table]. rewrite Table. cbn [for_class].
  match goal with |- context [Pos.eqb ?a cls] => destruct (Pos.eqb a cls) end; [apply Star|leaf_observation].
Qed.

Local Ltac open_observer :=
  lazymatch goal with |- observes (kernel_body ?r ?call ?i ?args) =>
    let body := residual_body r call i args in change (observes body) end;
  cbn [located field_access].

Lemma reference_finish : forall E r, observes (finish kernel_layout E ByReference r).
Proof. intros E []; leaf_observation. Qed.

Lemma get_guard : forall (call : positive -> list rv -> exec rv) p,
  observes (truth call (casts kernel_tables) (RLoc p)) ->
  observes (chain
    (chain (truth call (casts kernel_tables) (RLoc p))
      (fun b => NativeCxxMachine.ret (RVal (VBool (negb b)))))
    (fun r => chain (truth call (casts kernel_tables) r)
      (fun x => if x then then_ (raise InvalidBoxFailure) (NativeCxxMachine.ret CNext)
                else NativeCxxMachine.ret CNext))).
Proof.
  intros call p Truth d s t r H.
  apply chain_returned in H as (u & b & Test & Next).
  apply chain_returned in Test as (w & bit & Value & Neg).
  rewrite (Truth _ _ _ _ Value) in Neg.
  injection Neg as <- <-. destruct bit; discriminate || now injection Next as -> _.
Qed.

Lemma get_observes : forall E call,
  (forall p, observes (truth call (casts kernel_tables) (RLoc p))) ->
  (forall p, observes (call (box_member "Box::operator*") [RLoc p])) ->
  forall p, observes (kernel_body E call (box_member "Box::get") [RLoc p]).
Proof.
  intros E call Truth Stars p. open_observer.
  apply observes_chain; [|intros []; leaf_observation].
  apply observes_then; [|leaf_observation]. apply observes_then.
  - exact (get_guard call (member p F_own) (Truth _)).
  - apply observes_chain; [|apply reference_finish].
    exact (dereference_location call Stars (member p F_own)).
Qed.

Lemma call_get : forall call p,
  (forall q, observes (call (box_member "Box::get") [RLoc q])) ->
  observes (call_member call C_Box (box_member "Box::get") (RLoc p) []).
Proof.
  intros call p Get. unfold call_member. apply observes_chain.
  - intros d s t r H. unfold peek in H. destruct (fetch _ _); [now injection H as -> _|discriminate].
  - intros v. destruct v; try solve [leaf_observation].
    match goal with |- context [if ?b then _ else _] => destruct b end; [apply Get|leaf_observation].
Qed.

Lemma star_observes : forall E call p,
  (forall q, observes (call (box_member "Box::get") [RLoc q])) ->
  observes (kernel_body E call (box_member "Box::operator*") [RLoc p]).
Proof.
  intros E call p Get. open_observer. apply observes_chain; [|intros []; leaf_observation].
  apply observes_then; [|leaf_observation]. apply observes_chain; [|apply reference_finish].
  exact (call_get call p Get).
Qed.

Lemma box_reads : forall E depth,
  (forall p, observes (kernel_at E depth (box_member "Box::operator*") [RLoc p])) /\
  (forall p, observes (kernel_at E depth (box_member "Box::get") [RLoc p])).
Proof.
  intros E depth. induction depth as [|depth [Stars Get]]; [split; intros p; leaf_observation|].
  split.
  - intros p. exact (star_observes E _ p Get).
  - exact (get_observes E _ (truth_location E depth) Stars).
Qed.

Lemma arrow_observes : forall E call p,
  (forall q, observes (call (box_member "Box::get") [RLoc q])) ->
  observes (kernel_body E call (box_member "Box::operator->") [RLoc p]).
Proof.
  intros E call p Get. open_observer. apply observes_chain; [|intros []; leaf_observation].
  apply observes_then; [|leaf_observation].
  intros d s t r H. apply chain_returned in H as (u & a & Address & Finish).
  apply chain_returned in Address as (w & result & Run & Addr).
  pose proof (call_get call p Get d s w result Run) as Eq. subst w.
  destruct result; try discriminate Addr. injection Addr as <- <-.
  now injection Finish as -> _.
Qed.

Lemma arrow_location : forall E p,
  observes (arrow (kernel E) (arrows kernel_tables) (RLoc p)).
Proof.
  intros E p. unfold arrow. apply observes_chain; [apply observes_read|].
  intros v. destruct v; try solve [apply observes_chain; [apply observes_pointee|intros; leaf_observation]].
  assert (Table : exists cls, arrows kernel_tables = [(cls,box_member "Box::operator->")])
    by (eexists; reflexivity).
  destruct Table as [cls Table]. rewrite Table. cbn [for_class].
  match goal with |- context [Pos.eqb ?a cls] => destruct (Pos.eqb a cls) end; [|leaf_observation].
  apply observes_chain.
  - intros [|d] s t r H; [discriminate|].
    exact (arrow_observes E _ p (proj2 (box_reads E d)) _ _ _ _ H).
  - intros a. apply observes_chain; [apply observes_pointee|intros; leaf_observation].
Qed.
