(* Type lists outside the model must still be rejected. Check both
   reordered builders and the conversion path on their native inputs. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelFactSteps NativeKernelFloatFactTerms NativeKernelFloatMonotonicity
  NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelFloatBasicRows NativeKernelIntFactTerms NativeKernelRowOrder
  NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeKernelHelperSelection NativeKernelTableDispatch
  NativeKernelFacts NativeKernelTableSelections NativeKernelConversionOrder
  NativeKernelDispatchOrder NativeKernelIntTableOrder NativeKernelUndecodedRows CheckedSubstitution.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

Lemma unsupported_conversion : forall pick refuse a b c k f w s M n,
  below n M -> gives M a (V_index k) -> gives M b (VEnum E_FloatFormat (Z.of_nat f)) -> gives M (RLoc c) (enc_int w s) ->
  fits_index k -> fits_width w -> sign_of s = None ->
  pure (conversion_table (table_group pick) refuse a b (RLoc c)) M n no_row only_allocation.
Proof.
  intros pick refuse a b c k f w s M n B A1 A2 A3 K W U. destruct (unsigned_machine w s U) as [Um Us]. references. numerals.
  unfold conversion_table. cbv beta iota zeta delta [table_group]. repeat bind. unfold pure. fact_run. all: try congruence. all: leave; reflexivity.
Qed.

Definition omitted (build : platform -> rv -> rv -> exec rv) :=
  forall refuse a b k ts M n, below n M -> gives M a (V_index k) ->
  shows M b (map enc_type ts) -> fits_index k -> fits_size (List.length ts) ->
  every fits_type ts -> collect (map type_of_native ts) = None ->
  pure (build refuse a b) M n no_row only_allocation.

Ltac failing_rows :=
  repeat (repeat lazymatch goal with
    | |- wp (conversion_table _ _ _ _ _) _ _ _ =>
      eapply wp_pure; [solve [eauto using unsupported_conversion with kernel_specs]
                      | result_tac; shape | cbv beta; intros]
    | |- wp (float_table _ _ _ _) _ _ _ => fail
    | _ => first [dispatch_step | progress cbn [spent]]
    end; try (split_if; try excluded)).

Theorem float_order_undecoded : forall pick, omitted (dispatcher_selection pick).
Proof.
  intros pick refuse a b k ts M n B A Sh K S W C. numerals.
  destruct ts as [|[w s|i us|z us|f|] [|[w' s'|i' us'|z' us'|f'|] [|T'' ts]]]; cbn [every fits_type] in W;
    repeat match goal with H : _ /\ _ |- _ => destruct H end; try discriminate C.
  all: enter_table_selection; unfold pure.
  all: failing_rows.
  all: try solve [leave; reflexivity].
  all: try solve [decoded_type C].
  all: assert (U : sign_of s' = None) by
    (destruct f as [|[|f]]; try lia; destruct (sign_of s') eqn:Es; [cbn in C; rewrite Es in C; discriminate C | reflexivity]).
  all: failing_rows.
  all: leave; reflexivity.
Qed.

Theorem int_order_undecoded : forall pick, omitted (integer_table (table_group pick)).
Proof.
  intros pick refuse a b k ts M n B A Sh K S W C. numerals.
  destruct ts as [|[w s|i us|z us|f|] [|T' ts]]; cbn [every fits_type] in W;
    repeat match goal with H : _ /\ _ |- _ => destruct H end; try discriminate C.
  1: assert (Es : sign_of s = None) by (destruct (sign_of s) eqn:Es; [cbn in C; rewrite Es in C; discriminate C | reflexivity]);
     destruct (unsigned_machine w s Es) as [Um Us].
  all: enter_integer_table; unfold pure; selected_facts.
  all: try congruence. all: leave; reflexivity.
Qed.
