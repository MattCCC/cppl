From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelFactSteps NativeKernelFloatFactTerms NativeKernelFloatMonotonicity
  NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelFloatBasicRows NativeKernelIntFactTerms NativeKernelRowOrder
  NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeKernelHelperSelection.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

Definition float_mono_body : helper (floats "mono" 0) 4 := ltac:(capture_helper).

(* The selected fle and fin groups are themselves arguments to a call
   that moves body. Finish each group's arguments before the continuation,
   including the selected groups within an initialization unit. *)
Ltac mono_argument_using calls :=
  first [calls | choose_helper | selected_row_step
    | lazymatch goal with |- wp (fun d s => in_any_order _ _ _ d _) _ _ _ =>
      eapply wp_argument_result;
       [solve [evaluate_units; repeat (repeat (mono_argument_using calls); try (split_if; try (exfalso; congruence)));
          first [cbn [memory next]; split; [reflexivity | split; [reflexivity | lia]]
                | leave; first [assumption | reflexivity] ]]
       | let j := fresh "j" in let L := fresh "L" in intros j L; cbv beta iota ]
      end
    | fact_step].
Ltac mono_argument := mono_argument_using ltac:(first [move_body | move_premise | quantify_step]).
Ltac run_mono := repeat (repeat mono_argument; try (split_if; try excluded)).

Lemma selected_float_mono0 : forall pick refuse a c d F x y M n,
  below n M -> gives M a (V_fmt F) -> gives M c (enc_of_term x) -> gives M d (enc_of_term y) -> term_fits x -> term_fits y ->
  pure (helper_call float_mono_body pick refuse [a; RVal (VInit []); c; d]) M n
    (yields (enc_of_prop (FloatFacts.mono F [] x y))) only_allocation.
Proof. intros pick refuse a c d F x y M n B A1 A3 A4 X Y. enter_helper.
  inline_terms. inline_props. inline (floats "implies" 0). inline (floats "fle" 0). inline (floats "f2" 0).
  inline (floats "is1" 0). inline (floats "all1" 0). inline (floats "all2" 0). inline (floats "all3" 0).
  named_consts. unfold pure. run_mono. all: close. Optimize Proof. Qed.

Lemma selected_float_mono1 : forall pick refuse a c d F P x y M n,
  below n M -> gives M a (V_fmt F) -> gives M c (enc_of_term x) ->
  gives M d (enc_of_term y) -> prop_fits P -> term_fits x -> term_fits y ->
  pure (helper_call float_mono_body pick refuse [a; RVal (VInit [enc_of_prop P]); c; d]) M n
    (yields (enc_of_prop (FloatFacts.mono F [P] x y))) only_allocation.
Proof. intros pick refuse a c d F P x y M n B A1 A3 A4 H X Y. enter_helper.
  inline_terms. inline_props. inline (floats "implies" 0). inline (floats "fle" 0). inline (floats "f2" 0).
  inline (floats "is1" 0). inline (floats "all1" 0). inline (floats "all2" 0). inline (floats "all3" 0).
  named_consts. unfold pure. run_mono. all: close. Optimize Proof. Qed.

Lemma selected_float_mono2 : forall pick refuse a c d F P Q x y M n,
  below n M -> gives M a (V_fmt F) -> gives M c (enc_of_term x) ->
  gives M d (enc_of_term y) -> prop_fits P -> prop_fits Q -> term_fits x -> term_fits y ->
  pure (helper_call float_mono_body pick refuse [a; RVal (VInit [enc_of_prop P; enc_of_prop Q]); c; d]) M n
    (yields (enc_of_prop (FloatFacts.mono F [P; Q] x y))) only_allocation.
Proof. intros pick refuse a c d F P Q x y M n B A1 A3 A4 H1 H2 X Y. enter_helper.
  inline_terms. inline_props. inline (floats "implies" 0). inline (floats "fle" 0). inline (floats "f2" 0).
  inline (floats "is1" 0). inline (floats "all1" 0). inline (floats "all2" 0). inline (floats "all3" 0).
  named_consts. unfold pure. run_mono. all: close. Optimize Proof. Qed.
