From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelFactSteps NativeKernelIntFactTerms NativeKernelFloatFactTerms NativeKernelDepth NativeKernelFactorySupply NativeKernelFactoryLeaves.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

(* Direct call in float_row_at. Each argument is a newly produced
   proposition. Both are passed to the actual inline header body. *)
Lemma disjunction_spec : forall E a b P Q M n,
  below n M -> gives M a (enc_of_prop P) -> gives M b (enc_of_prop Q) ->
  prop_fits P -> prop_fits Q ->
  pure (kernel E (prop_header "Proposition::disjunction" 0) [a; b]) M n
    (yields (enc_of_prop (POr P Q))) only_allocation.
Proof.
  intros E a b P Q M n B A1 A2 H1 H2. enter. unfold pure. fact_run. all: close.
Qed.

Theorem disjunction_factory : forall E M n P Q, below n M -> prop_fits P -> prop_fits Q ->
  factory_units E M n (prop_header "Proposition::disjunction" 0)
    [RVal (enc_of_prop P); RVal (enc_of_prop Q)] (RVal (enc_of_prop (POr P Q))).
Proof.
  intros * B Left Right. factory_body.
  all: apply yields_factory; [exact B|]; intros m Size; apply disjunction_spec; auto; reflexivity.
Qed.
