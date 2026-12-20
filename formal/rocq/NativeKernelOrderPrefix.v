From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations
  NativeCxxArgumentOrder NativeCxxOperandSelection.
From CppL Require Import NativeKernelOperandChoice.
From CppL Require Import NativeKernelAdaptiveOrder.
From CppL Require Import NativeKernelScriptedOrder.
From CppL Require Import NativeKernelOrderBallots.
From CppL Require Import NativeKernelOrderCompiler.
From CppL Require Import NativeKernelOrderUniform NativeKernelOrderStability.
From CppL Require Import NativeKernelOrderTrace.
From CppL Require Import NativeKernelTraceReplay.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


(* A run of successful operand actions, with no reset of the intermediate
   machine state between actions. The values here are in visit order. *)
Inductive computed (d : nat) : list operand -> state -> state -> list rv -> Prop :=
| no_values s : computed d [] s s []
| computed_next u us s t v r rs :
    act u d s = Some (Returned t r) ->
    computed d us t v rs ->
    computed d (u::us) s v (r::rs).

Theorem computed_length : forall d us s t vs, computed d us s t vs -> length vs = length us.
Proof. intros * C. induction C;cbn;congruence. Qed.

Theorem computed_unique : forall d us s t vs, computed d us s t vs ->
  forall t' vs', computed d us s t' vs' -> t = t' /\ vs = vs'.
Proof.
  intros * C. induction C as [s|u us s t v r rs Head Tail IH];intros w xs C'.
  - inversion C'. auto.
  - inversion C' as [|? ? ? t' ? r' rs' Head' Tail'];subst.
    rewrite Head in Head'. injection Head' as <- <-.
    destruct (IH _ _ Tail'). now subst.
Qed.

Lemma computed_append : forall d us s t vs, computed d us s t vs ->
  forall rest v xs, computed d rest t v xs -> computed d (us ++ rest) s v (vs ++ xs).
Proof.
  intros * C. induction C;intros;cbn [app];[assumption|econstructor;eauto].
Qed.

Theorem computed_split : forall d prefix suffix s t vs, computed d (prefix ++ suffix) s t vs ->
  exists w xs ys, vs = xs ++ ys /\ computed d prefix s w xs /\ computed d suffix w t ys.
Proof.
  intros d prefix. induction prefix as [|u us IH];intros suffix s t vs C.
  - exists s,[],vs. split;[reflexivity|split;[constructor|assumption]].
  - inversion C as [|? ? ? w ? r rs Step Tail];subst.
    destruct (IH _ _ _ _ Tail) as (v & xs & ys & -> & L & R).
    exists v,(r::xs),ys. split;[reflexivity|split;[econstructor;eauto|assumption]].
Qed.

Theorem computed_deeper : forall d us s t vs, computed d us s t vs ->
  steady_arguments us -> forall j, d <= j -> computed j us s t vs.
Proof.
  intros * C. induction C as [s|u us s t v r rs Head Tail IH];intros Good j High;[constructor|].
  apply Forall_cons_iff in Good as [First Rest].
  econstructor;[exact (First d s _ Head j High)|exact (IH Rest j High)].
Qed.

Theorem computed_depth_unique : forall d j us s t vs v xs, steady_arguments us ->
  computed d us s t vs -> computed j us s v xs -> t = v /\ vs = xs.
Proof.
  intros * Good Left Right.
  exact (computed_unique _ _ _ _ _ (computed_deeper _ _ _ _ _ Left Good (d+j) ltac:(lia))
    _ _ (computed_deeper _ _ _ _ _ Right Good (d+j) ltac:(lia))).
Qed.

Inductive interruption :=
| PendingDepth
| Thrown (t : state) (e : exception_kind)
| InvalidExecution
| ForcedTermination.

Definition interrupted (A : Type) (reason : interruption) : option (outcome state A) :=
  match reason with
  | PendingDepth => None
  | Thrown t e => Some (Raised t e)
  | InvalidExecution => Some Undefined
  | ForcedTermination => Some Terminated
  end.

Lemma interrupted_injective : forall A a b, interrupted A a = interrupted A b -> a = b.
Proof.
  intros A [] [];cbn [interrupted];intro E;try discriminate;congruence.
Qed.

Lemma interrupted_chain : forall A (m : exec rv) d s cause,
  m d s = interrupted rv cause ->
  forall k : rv -> exec A, chain m k d s = interrupted A cause.
Proof.
  intros A m d s cause Step k. unfold chain. rewrite Step. now destruct cause.
Qed.

Definition first_stop d s visited cause :=
  exists prefix u t vs, visited = prefix ++ [u] /\ computed d prefix s t vs /\
    act u d t = interrupted rv cause.

Theorem stop_unique : forall d s us x y, first_stop d s us x -> first_stop d s us y -> x = y.
Proof.
  intros * (ps & u & t & rs & -> & P & Stop) (qs & v & w & xs & Eq & Q & Halt).
  apply app_inj_tail in Eq as [<- <-].
  destruct (computed_unique _ _ _ _ _ P _ _ Q) as [<- <-].
  apply (interrupted_injective rv). congruence.
Qed.

Theorem stopped_not_computed : forall d s us cause, first_stop d s us cause ->
  forall t vs, ~ computed d us s t vs.
Proof.
  intros * (ps & u & t & rs & -> & P & Stop) v xs C.
  destruct (computed_split _ _ _ _ _ _ C) as (w & ys & zs & _ & L & R).
  destruct (computed_unique _ _ _ _ _ P _ _ L) as [<- <-].
  inversion R;subst;destruct cause;cbn [interrupted] in Stop;congruence.
Qed.
