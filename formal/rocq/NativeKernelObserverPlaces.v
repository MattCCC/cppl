(* The base of a dereference must designate a place. A global or an
   enumerator could instead produce a temporary. Check both fallbacks
   in the actual scope of the expression. *)
From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition forms_place (m : exec rv) := forall d s t r,
  m d s = Some (Returned t r) -> t = s /\ exists p, r = RLoc p.

Lemma place_chain : forall m f,
  forms_place m -> (forall p, forms_place (f (RLoc p))) -> forms_place (chain m f).
Proof.
  intros m f M F d s t r H. apply chain_returned in H as (u & a & Step & End).
  destruct (M _ _ _ _ Step) as [-> [p ->]]. exact (F p _ _ _ _ End).
Qed.

Lemma field_place : forall ref i p, forms_place (field_access ref i (RLoc p)).
Proof.
  intros ref i p d s t r H. split; [exact (observes_field _ _ _ _ _ _ _ H)|].
  destruct ref; [|injection H as <-; eauto].
  cbn [field_access] in H. apply chain_returned in H as (u & a & Step & End).
  destruct a; injection End as _ <-; eauto.
Qed.

Lemma arrow_place : forall E p, forms_place (arrow (kernel E) (arrows kernel_tables) (RLoc p)).
Proof.
  intros E p d s t r H. split; [exact (arrow_location _ _ _ _ _ _ H)|].
  unfold arrow in H. apply chain_returned in H as (u & v & Read & Rest).
  destruct v; try solve [apply chain_returned in Rest as (w & q & Get & End); injection End as _ <-; eauto].
  match type of Rest with context [match ?o with Some _ => _ | None => _ end] =>
    destruct o; [|discriminate] end.
  apply chain_returned in Rest as (w & q & Call & Next).
  apply chain_returned in Next as (z & a & Get & End). injection End as _ <-. eauto.
Qed.

Definition local_only sc x :=
  match enumerator kernel_names sc x, scoped_lookup kernel_global sc x with
  | None, None => negb (String.eqb x "std::is_same_v")
  | _, _ => false
  end.

Fixpoint place_path sc e :=
  match e with
  | EId x _ => local_only sc x
  | EMember a _ | EArrow a _ => place_path sc a
  | _ => false
  end.

Section Places.
Variable E : platform.
Variables (sc : scope) (env : environment).
Local Abbreviation evaluate := (eval kernel_names kernel_global kernel_layout E kernel_tables (kernel E) sc env).

Lemma named_place : forall x ts, local_only sc x = true -> forms_place (evaluate (EId x ts)).
Proof.
  intros x ts. unfold local_only.
  destruct (enumerator kernel_names sc x) eqn:Enum, (scoped_lookup kernel_global sc x) eqn:Glob;
    try discriminate.
  intros S. apply Bool.negb_true_iff in S. rewrite eval_name, S. unfold variable_named.
  destruct (assoc x env) as [[]|].
  all: try solve [intros d0 start endstate result H; discriminate].
  all: try solve [intros d0 start endstate result H; injection H as <- <-; split; [reflexivity|eexists; reflexivity]].
  rewrite Enum, Glob. destruct (existsb _ _), (this_place env), (intern kernel_names x);
    first [apply field_place|intros d0 start endstate result H; discriminate].
Qed.

Lemma path_place : forall e, place_path sc e = true -> forms_place (evaluate e).
Proof.
  fix IH 1. intros e Path. destruct e; try discriminate Path.
  - now apply named_place.
  - rewrite eval_member. apply place_chain; [now apply IH|].
    intros p. destruct (intern kernel_names s); [apply field_place|intros d u t r H; discriminate].
  - rewrite eval_arrow. apply place_chain; [now apply IH|].
    intros p. apply place_chain; [apply arrow_place|].
    intros q. destruct (intern kernel_names s); [apply field_place|intros d u t r H; discriminate].
Qed.
End Places.
