From Stdlib Require Import List String Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxOperandSelection.
From CppL Require Import NativeCxxInteger NativeCxxSyntax NativeCxxInduction NativeCxxParser NativeCxxSemantics
  NativeCxxEquations NativeCxxArgumentOrder NativeCxxReadOrder NativeCxxSimpleCalls NativeCxxSingleAction
  NativeCxxSparseOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelProgram NativeKernelEntryOrder
  NativeKernelCallSites NativeKernelSparseCalls NativeKernelFieldOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelScheduleTransport.
From CppL Require Import NativeKernelScheduleTree.
From CppL Require Import NativeKernelScheduleGate.
From CppL Require Import NativeKernelScheduleSites.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Every direct call appearing inside a recorded argument is recorded
   in the same function, even under a lambda or a switch arm. *)
Definition contains_arguments (xs : list site) :=
  forall p, In p xs -> incl (flat_map expression_sites (snd p)) xs.

Lemma contains_empty : contains_arguments [].
Proof. intros p []. Qed.

Lemma contains_append : forall l r, contains_arguments l -> contains_arguments r ->
  contains_arguments (l ++ r).
Proof.
  intros * L R p Member q Desc. apply in_app_iff in Member.
  apply in_or_app. destruct Member as [M|M];[left;exact (L _ M _ Desc)|right;exact (R _ M _ Desc)].
Qed.

Lemma contains_flat : forall A (get : A -> list site) xs,
  Forall (fun x => contains_arguments (get x)) xs -> contains_arguments (flat_map get xs).
Proof. intros * All. induction All;[apply contains_empty|]. cbn. now apply contains_append. Qed.

Lemma contains_direct : forall i es, contains_arguments (flat_map expression_sites es) ->
  contains_arguments ((i,es)::flat_map expression_sites es).
Proof.
  intros * Rest p [<-|Member] q Child;right;[exact Child|exact (Rest _ Member _ Child)].
Qed.

Lemma contains_call : forall fn es, contains_arguments (expression_sites fn) ->
  Forall (fun e => contains_arguments (expression_sites e)) es ->
  contains_arguments (expression_sites (ECall fn es)).
Proof.
  intros fn es Head All. pose proof (contains_flat expr expression_sites es All) as Tail.
  assert (Both : contains_arguments (expression_sites fn ++ flat_map expression_sites es))
    by now apply contains_append.
  cbn [expression_sites]. destruct fn;try exact Both.
  destruct es as [|a [|b es]];try exact Tail. now apply contains_direct.
Qed.

Theorem contains_syntax :
  (forall e, contains_arguments (expression_sites e)) /\
  (forall s, contains_arguments (statement_sites s)) /\
  (forall i, contains_arguments (initializer_sites i)) /\
  (forall c, contains_arguments (condition_sites c)).
Proof.
  apply (syntax_induction (fun e => contains_arguments (expression_sites e))
    (fun s => contains_arguments (statement_sites s))
    (fun i => contains_arguments (initializer_sites i))
    (fun c => contains_arguments (condition_sites c)));
    intros;try (apply contains_call;assumption).
  all: try match goal with o : option expr |- _ => destruct o;cbn [held] in * end.
  all: cbn [expression_sites statement_sites initializer_sites condition_sites];
    repeat first [assumption | apply contains_empty | apply contains_append |
      solve [apply contains_flat;assumption]].
Qed.

Theorem body_contains_arguments : forall f, contains_arguments (body_sites f).
Proof.
  intros f. unfold body_sites. destruct (at_heap_level f);[apply contains_empty|].
  destruct (fn_body f) as [s|];[exact (proj1 (proj2 contains_syntax) s)|apply contains_empty].
Qed.

Theorem argument_contains_call : forall f p e q, In p (body_sites f) ->
  In e (snd p) -> In q (expression_sites e) -> In q (body_sites f).
Proof.
  intros * Parent Arg Child. apply (body_contains_arguments f p Parent).
  apply in_flat_map. now exists e.
Qed.

Theorem child_in_body : forall f p, In p (body_sites f) -> incl (child_sites p) (body_sites f).
Proof.
  intros * Parent q Child. exact (body_contains_arguments f p Parent q (nested_occurs p q Child)).
Qed.

Theorem links_in_body : forall f, incl (below_calls f) (body_sites f).
Proof.
  intros f q Child. apply in_flat_map in Child as (p & Parent & Direct).
  exact (child_in_body f p Parent q Direct).
Qed.

Inductive argument_path : site -> list site -> site -> Prop :=
| AtRoot : forall p, argument_path p [] p
| Descend : forall p q r path, In q (child_sites p) ->
    argument_path q path r -> argument_path p (q::path) r.

Lemma paths_compose : forall p q r xs ys,
  argument_path p xs q -> argument_path q ys r -> argument_path p (xs ++ ys) r.
Proof.
  intros * H K. induction H;[exact K|]. cbn. econstructor;[eassumption|]. now apply IHargument_path.
Qed.

Theorem path_in_body : forall f p path q, argument_path p path q ->
  In p (body_sites f) -> Forall (fun x => In x (body_sites f)) path /\ In q (body_sites f).
Proof.
  intros * Route. induction Route as [p|p q r path Child Tail IH];intros Start.
  - split;[constructor|exact Start].
  - pose proof (child_in_body _ _ Start _ Child) as Next.
    destruct (IH Next) as [All Final]. split;[now constructor|exact Final].
Qed.
