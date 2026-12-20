From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxHeapLogic NativeKernelReferenceActivation NativeKernelValueCrossing.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Copies may advance the allocation counter even on an exception.
   Keep the memory bound in the success case used by with_cell. *)
Definition still_memory {A} (m : exec A) :=
  forall d s t v, m d s = Some (Returned t v) ->
    memory t = memory s /\ next s <= next t.

Lemma still_keep : forall m, still_memory m ->
  forall d s, below (next s) (memory s) -> keeps_input m d s.
Proof.
  intros m Still d s B t v Run. destruct (Still _ _ _ _ Run) as [Mem Clock].
  rewrite Mem. split; [apply extends_refl|eapply below_later; eassumption].
Qed.

Lemma still_chain : forall A B (m : exec A) (k : A -> exec B),
  still_memory m -> (forall v, still_memory (k v)) -> still_memory (chain m k).
Proof.
  intros A B m k M K d s t v. unfold chain.
  destruct (m d s) as [[u x| | |]|] eqn:Step; try discriminate. intros Run.
  destruct (M _ _ _ _ Step) as [First L]. destruct (K x _ _ _ _ Run) as [Last R].
  split; [now rewrite Last|lia].
Qed.

Lemma still_ret : forall A (x : A), still_memory (NativeCxxMachine.ret x).
Proof. intros A x d s t v Run. injection Run as <- <-. split; auto. Qed.

Lemma still_undefined : forall A, still_memory (@undefined A).
Proof. intros A d s t v Run. discriminate. Qed.

Lemma still_optional : forall A (o : option A), still_memory (of_option o).
Proof. intros A [x|]; [apply still_ret|apply still_undefined]. Qed.

Lemma still_load : forall p, still_memory (load p).
Proof.
  intros p d s t v Run. unfold load in Run.
  destruct (fetch (memory s) p) as [x|]; [destruct x|]; try discriminate;
    injection Run as <- <-; split; auto.
Qed.

Lemma still_acquire : forall E ds, still_memory (acquire E ds).
Proof.
  intros E ds d s t v Run. unfold acquire in Run.
  destruct (serve E (next s) 0 ds); try discriminate.
  injection Run as <- <-. cbn. split; auto.
Qed.

Lemma still_raise : forall A e, still_memory (@raise A e).
Proof. intros A e d s t v Run. discriminate. Qed.

Theorem still_copy : forall E v, still_memory (copy E v).
Proof.
  intros E v. unfold copy. destruct (copying v).
  all: try destruct (owns_storage v);
    first [apply still_ret | apply still_undefined |
      apply still_chain; [apply still_acquire|intros; first [apply still_ret|apply still_raise]]].
Qed.
