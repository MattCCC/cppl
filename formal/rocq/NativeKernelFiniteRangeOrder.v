From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Typing NativeTypeAdmission Normalize Certificate Linear LinearFuel LinearConsistency NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelCells NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinearState NativeKernelLinear NativeKernelLinearValues
  NativeKernelLinearRanges NativeKernelLinearConstraints NativeKernelLinearTranslation NativeKernelLinearMembers NativeKernelLinearVariable
  NativeKernelLinearStatic NativeKernelLinearWrap NativeKernelLinearSteps.
From CppL Require Import NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeCxxOperandPair
  NativeKernelRowOrder NativeKernelHelperSelection NativeKernelWalkOrder.
From CppL Require Import NativeKernelMemberOrder NativeKernelLinearConversion NativeKernelUnboundedOrder NativeKernelConversionOrders.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope exec_scope.
#[local] Unset Lia Cache.
#[local] Hint Resolve inlined_term_primitive : inlined_functions.
#[local] Opaque min_int max_int.

Ltac same_index := cbn [memory]; rewrite ?convert_index by assumption; reflexivity.
#[local] Ltac store_same ::= same_index.
Ltac index_group :=
  lazymatch goal with |- returns _ _ _ _ _ =>
    unfold returns; cbn [memory next]; rewrite ?convert_index by assumption;
    split; [reflexivity | split; [lia | cbv beta]]
  end.
Ltac range_step := first [progress cbn [spent] | index_group | progress cbn [fst]].
Ltac range_steps := conversion_steps; repeat (range_step; conversion_steps).

Section ConversionOrder.
Variables (ds : list definition) (L : core_limits) (G : list ty) (refuse : NativeCxxPlatform.platform) (pick : selection).

Lemma finite_range_conversion : type_of_refines ->
  forall r, beneath (value_at_level ds L G refuse) r -> conversion_case ds L G refuse pick r true.
Proof using Type.
  conversion_start ds L G refuse. Optimize Proof.
  conversion_kinds Okf Ok Mode fw fs w s i Fi.
  all: repeat (range_step; conversion_steps; rewrite ?(convert_index i Fi), ?(index_mod i Fi));
    try solve [raised]; try solve [errs]; try solve [numerals; lia].
  all: conversion_ranges fw fs i Fi S1 ex rx kx Hx Rfx Kfx. Optimize Proof. Optimize Heap.
  all: conversion_modulus w Ww.
  all: floored w (max_int w s - min_int fw fs)%Z; range_steps; try solve [raised]; try solve [numerals; lia].
  Optimize Proof.
  all: floored w (max_int fw fs - min_int w s)%Z; range_steps; try solve [raised]; try solve [errs]; try solve [numerals; lia].
  all: try solve [raised]. all: try solve [errs].
  all: conversion_variable S1 w s x ex Fw. Optimize Proof. Optimize Heap.
  all: conversion_rows v0 vars1 S1 Nv Fk rx w Ir Bx Hx Rfx. Optimize Proof.
  all: conversion_term Fi Cv Fk Bk Hk w Fm2 currentN CONT. Optimize Proof.
  all: conversion_result i Fi ex k w rx kx X1 Rf2 Kfx v0.
Qed.
End ConversionOrder.
