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
  NativeKernelMonotoneHelpers NativeKernelHelperCoverage NativeKernelHelperLinks NativeKernelNestedQuantifiers.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

(* The comparison moves both term parameters before any allocation
   in its body. The caller must see those moves even on a throw. *)
Lemma nested_fle_moved : forall pick E a F i j x y M n (Q : state -> rv -> Prop) X,
  below i M -> i < j -> j < n -> term_fits x -> term_fits y ->
  gives ((j,Cell 0 (enc_of_term y)) :: (i,Cell 0 (enc_of_term x)) :: M) a (V_fmt F) ->
  (forall m, n <= m -> Q (State ((j,Cell 0 VMoved) :: (i,Cell 0 VMoved) :: M) m)
    (RVal (enc_of_prop (FloatFacts.fle F x y)))) ->
  (forall m e, n <= m -> only_allocation e ->
     X (State ((j,Cell 0 VMoved) :: (i,Cell 0 VMoved) :: M) m) e) ->
  wp (assembled link_fle pick E [a; RMove (at_cell i); RMove (at_cell j)]) Q X
    (State ((j,Cell 0 (enc_of_term y)) :: (i,Cell 0 (enc_of_term x)) :: M) n).
Proof.
  intros pick E a F i j x y M n Q X B L R Tx Ty A K Fail.
  inline_terms. inline_props. enter_nested. named_consts. run_nested.
  all: first [apply K; lia | apply Fail; [lia | assumption]].
Qed.

Ltac compare_moved :=
  lazymatch goal with
  | |- wp (assembled link_fle _ _ [_; RMove _; RMove _]) _ _ _ =>
      eapply nested_fle_moved;
        [below_tac | lia | lia | assumption | assumption | gives_tac
        | let m := fresh "m" in let Lm := fresh "Lm" in intros m Lm; cbv beta iota; shape
        | let m := fresh "m" in let Lm := fresh "Lm" in let x := fresh "x" in let X := fresh "X" in
          intros m x Lm X; cbv beta iota]
  end.
