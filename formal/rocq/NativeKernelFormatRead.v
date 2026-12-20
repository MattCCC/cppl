From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* In the formatting branch the receiver of std::get is an lvalue.
   Success yields another place. A wrong alternative may still throw. *)
Lemma selected_alternative_place : forall ty p,
  forms_place (get_alternative ty (RLoc p)).
Proof.
  intros ty p d s t r Run. unfold get_alternative in Run.
  apply chain_returned in Run as (w & v & Read & Rest).
  pose proof (observes_read _ _ _ _ _ Read) as ReadOnly. subst w.
  destruct v; try discriminate.
  match type of Rest with context [if ?c then _ else _] => destruct c; [|discriminate] end.
  apply chain_returned in Rest as (w & q & Part & End).
  pose proof (observes_part _ _ _ _ _ _ Part) as Eq. subst w.
  injection End as <- <-. split; [reflexivity|now exists q].
Qed.

Definition annotation_node := EMember (EId "annotation" []) "node".
Definition float_alternative := ECall (EId "std::get" [TyName "FloatType" []]) [annotation_node].
Definition annotation_format := EMember float_alternative "format".

Section Annotation.
Variable E : platform.
Variables (sc : scope) (env : environment).
Local Abbreviation evaluate := (eval kernel_names kernel_global kernel_layout E kernel_tables (kernel E) sc env).

Lemma annotation_location : forall ty p, assoc "annotation" env = Some (BRef ty p) ->
  forms_place (evaluate annotation_node).
Proof.
  intros * B. unfold annotation_node. rewrite eval_member, eval_name.
  unfold variable_named. rewrite B.
  apply place_chain.
  - intros d s t v H. injection H as <- <-. split; [reflexivity|now exists p].
  - intros q. destruct (intern kernel_names "node"); [apply field_place|intros d s t r H; discriminate].
Qed.

Lemma format_alternative_location : forall ty p, assoc "annotation" env = Some (BRef ty p) ->
  assoc "std::get" env = None -> assoc "FloatType" env = None ->
  forms_place (evaluate float_alternative).
Proof.
  intros * B Get Name. unfold float_alternative. rewrite eval_call, Get.
  cbn [type_arguments]. rewrite Name.
  change (forms_place (chain (evaluate annotation_node)
    (fun r => match resolved kernel_names sc (TyName "FloatType" []) with
              | Some T => get_alternative T r
              | None => undefined
              end))).
  apply place_chain; [exact (annotation_location _ _ B)|].
  intros q. destruct (resolved _ _ _); [apply selected_alternative_place|intros d s t r H; discriminate].
Qed.

Lemma format_location : forall ty p, assoc "annotation" env = Some (BRef ty p) ->
  assoc "std::get" env = None -> assoc "FloatType" env = None ->
  forms_place (evaluate annotation_format).
Proof.
  intros * B Get Name. unfold annotation_format. rewrite eval_member.
  apply place_chain; [exact (format_alternative_location _ _ B Get Name)|].
  intros q. destruct (intern kernel_names "format"); [apply field_place|intros d s t r H; discriminate].
Qed.
End Annotation.
