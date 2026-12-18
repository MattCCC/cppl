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
  NativeKernelConversionOrder NativeKernelIntFacts NativeKernelIntTableOrder
  NativeKernelNestedTables NativeKernelNestedResults.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

(* The local call lists select exactly the same implementation as
   the builders at every listed identifier. A missing selected child
   gets no source-order fallback, even in a nonempty list. *)
Definition child_lists := [
  children link_all2; children link_all3; children link_fin;
  children link_fle; children link_flt; children link_int_all3;
  children link_quotient_product_fits; children link_toward_zero;
  children link_antitone; children link_negation_keeps;
  children link_nan_operand; children link_finite_not_nan; children link_mono].

Lemma included_routes : Forall (Forall (fun r => In r routes)) child_lists.
Proof.
  unfold child_lists, routes.
  cbn [children link_all2 link_all3 link_fin link_fle link_flt link_int_all3
       link_quotient_product_fits link_toward_zero link_antitone link_negation_keeps
       link_nan_operand link_finite_not_nan link_mono].
  repeat lazymatch goal with
    | |- Forall _ _ => constructor
    | |- In ?r (?r :: _) => left; reflexivity
    | |- In _ (_ :: _) => right
    end.
Qed.

Lemma route_agreement : forall xs pick E i,
  (forall r, In r xs -> In r routes) -> In i (map fst xs) ->
  resolve_helpers xs pick E i = resolve_helpers routes pick E i.
Proof.
  assert (Unique : NoDup (map fst routes)).
  { rewrite (proj1 all_routes).
    replace nested_ids with (nodup Pos.eq_dec nested_ids) by reflexivity.
    apply NoDup_nodup. }
  assert (Find : forall ys : list route, NoDup (map fst ys) -> forall pick E i f, In (i,f) ys ->
                 resolve_helpers ys pick E i = f pick E).
  { induction ys as [|[j g] ys IH]; intros U pick E i f Hit; [contradiction|].
    inversion U as [|? ? Fresh Rest]; subst. cbn [resolve_helpers].
    destruct Hit as [Hit|Hit].
    - inversion Hit; subst. now rewrite Pos.eqb_refl.
    - destruct (Pos.eqb_spec i j) as [->|Ne].
      + exfalso. apply Fresh. exact (in_map fst ys (j,f) Hit).
      + exact (IH Rest pick E i f Hit). }
  induction xs as [|[j g] xs IH]; intros pick E i Inc Hit; [contradiction|].
  cbn [resolve_helpers]. destruct (Pos.eqb_spec i j) as [->|Ne].
  - symmetry. eapply Find; [exact Unique|]. apply Inc. now left.
  - apply IH; [intros r H; apply Inc; now right|].
    destruct Hit as [Eq|Hit]; [exfalso; apply Ne; now symmetry|exact Hit].
Qed.

Theorem local_dispatch : forall xs pick E i,
  In xs child_lists -> In i (map fst xs) ->
  resolve_helpers xs pick E i = resolve_helpers routes pick E i.
Proof.
  intros xs pick E i L H. apply route_agreement; [|exact H].
  pose proof included_routes as All. rewrite Forall_forall in All.
  specialize (All _ L). now rewrite Forall_forall in All.
Qed.

Theorem omitted_route : forall xs pick E i,
  In i nested_ids -> ~ In i (map fst xs) ->
  forall args, resolve_helpers xs pick E i args = undefined.
Proof.
  induction xs as [|[j g] xs IH]; intros pick E i Known Absent args.
  - apply missing_child. exact Known.
  - cbn [resolve_helpers]. destruct (Pos.eqb_spec i j) as [->|Ne].
    + exfalso. apply Absent. now left.
    + apply IH; [exact Known|]. intros H. apply Absent. now right.
Qed.

Example missing_term_builder : forall pick E args,
  resolve_helpers (children link_all2) pick E (floats "f2" 0) args = undefined.
Proof.
  intros. apply omitted_route.
  - cbn [nested_ids]. repeat first [left; reflexivity | right].
  - cbn [children link_all2 map fst leaf In]. intuition discriminate.
Qed.

Example malformed_tables : forall pick E x,
  nested_float_call E pick [x] = undefined /\ nested_int_call E pick [x] = undefined.
Proof. intros. split; reflexivity. Qed.
