From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelFactSteps NativeKernelFloatFactTerms NativeKernelFloatMonotonicity
  NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelFloatBasicRows NativeKernelIntFactTerms NativeKernelRowOrder
  NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeKernelHelperSelection NativeCxxOperandPair
  NativeKernelFloatBindings NativeKernelFloatTermsOrder NativeKernelFloatTestsOrder
  NativeKernelIntegerBindings NativeKernelQuotientOrder NativeKernelPredicateHelpers
  NativeKernelMonotoneHelpers NativeKernelHelperCoverage NativeKernelHelperLinks NativeKernelNestedQuantifiers
  NativeKernelNestedRelations NativeKernelNestedPredicates NativeKernelNestedQuotient
  NativeKernelNestedMono0 NativeKernelNestedMono1 NativeKernelNestedMono2
  NativeKernelConversionOrder NativeKernelIntFacts NativeKernelIntTableOrder NativeKernelNestedTables
  NativeKernelFacts NativeKernelTableDispatch NativeKernelDispatchOrder NativeKernelUndecodedRows
  NativeKernelTableDomain NativeKernelNestedDispatch NativeKernelNestedIntSwitch CheckedSubstitution.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

Lemma nested_conversion_missing : forall pick refuse a b c k f w s M n,
  below n M -> gives M a (V_index k) -> gives M b (VEnum E_FloatFormat (Z.of_nat f)) -> gives M (RLoc c) (enc_int w s) ->
  fits_index k -> fits_width w -> sign_of s = None ->
  pure (nested_from pick refuse a b (RLoc c)) M n no_row only_allocation.
Proof.
  intros pick refuse a b c k f w s M n B A1 A2 A3 K W U. destruct (unsigned_machine w s U) as [Um Us]. references. numerals.
  enter_builder. repeat bind. unfold pure. fact_run. all: try congruence. all: leave; reflexivity.
Qed.

Ltac nested_failures :=
  repeat (repeat lazymatch goal with
    | |- wp (nested_from _ _ _ _ _) _ _ _ =>
      eapply wp_pure; [solve [eauto using nested_conversion_missing with kernel_specs]
                      | result_tac; shape | cbv beta; intros]
    | |- wp (nested_at _ _ _ _) _ _ _ => fail
    | _ => first [dispatch_step | progress cbn [spent]]
    end; try (split_if; try excluded)).

Theorem nested_float_undecoded : forall pick, omitted (nested_dispatch pick).
Proof.
  intros pick refuse a b k ts M n B A Sh K S W C. numerals.
  destruct ts as [|[w s|i us|z us|f|] [|[w' s'|i' us'|z' us'|f'|] [|T'' ts]]]; cbn [every fits_type] in W;
    repeat match goal with H : _ /\ _ |- _ => destruct H end; try discriminate C.
  all: enter_nested_dispatch; unfold pure.
  all: nested_failures.
  all: try solve [leave; reflexivity].
  all: try solve [decoded_type C].
  all: assert (U : sign_of s' = None) by
    (destruct f as [|[|f]]; try lia; destruct (sign_of s') eqn:Es; [cbn in C; rewrite Es in C; discriminate C | reflexivity]).
  all: nested_failures.
  all: leave; reflexivity.
Qed.

Theorem nested_int_undecoded : forall pick, omitted (nested_int pick).
Proof.
  intros pick refuse a b k ts M n B A Sh K S W C. numerals.
  destruct ts as [|[w s|i us|z us|f|] [|T' ts]]; cbn [every fits_type] in W;
    repeat match goal with H : _ /\ _ |- _ => destruct H end; try discriminate C.
  1: assert (Es : sign_of s = None) by (destruct (sign_of s) eqn:Es; [cbn in C; rewrite Es in C; discriminate C | reflexivity]);
     destruct (unsigned_machine w s Es) as [Um Us].
  all: enter_nested_int; unfold pure; selected_facts.
  all: try congruence. all: leave; reflexivity.
Qed.
