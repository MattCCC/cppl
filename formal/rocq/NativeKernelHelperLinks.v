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
  NativeKernelMonotoneHelpers NativeKernelHelperCoverage.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

(* Resolve nested calls using the identifiers of the captured bodies.
   The three forwarding functions call helpers even though the groups
   in their own bodies belong to the general order proof. *)
Definition float_all2_body : helper (floats "all2" 0) 2 := ltac:(capture_helper).
Definition float_all3_body : helper (floats "all3" 0) 2 := ltac:(capture_helper).
Definition float_fin_body : helper (floats "fin" 0) 2 := ltac:(capture_helper).

Definition nested_ids := Eval cbv [map helper_keys key fst] in
  map fst (key float_all2_body :: key float_all3_body :: key float_fin_body :: helper_keys).

Definition dispatch := platform -> positive -> list rv -> exec rv.
Definition route := (positive * (selection -> platform -> list rv -> exec rv))%type.

Definition leaf {i n} (h : helper i n) : route := (i,helper_call h).

(* An omitted child in the selected set cannot silently run in source order. *)
Fixpoint resolve_helpers (children : list route) (pick : selection) (E : platform) (i : positive) :=
  match children with
  | [] => if existsb (Pos.eqb i) nested_ids then fun _ : list rv => @undefined rv else kernel E i
  | (j,call) :: tail =>
      if Pos.eqb i j then call pick E else resolve_helpers tail pick E i
  end.

Record linked {i n} (h : helper i n) := Link {
  children : list route;
  calls : dispatch -> grouping -> platform -> list rv -> exec rv;
  same_body : calls kernel = grouped_body h
}.
Arguments children {i n h}.
Arguments calls {i n h}.
Arguments same_body {i n h}.

Ltac link_to routes :=
  lazymatch goal with
  | |- linked ?h =>
    let source := eval lazy beta iota zeta delta [grouped_body h] in (grouped_body h) in
    let body := eval pattern kernel in source in
    lazymatch body with
    | ?f _ => refine (Link _ _ h routes f _); reflexivity
    end
  end.

Definition assembled {i n} {h : helper i n} (f : linked h) pick :=
  calls f (resolve_helpers (children f) pick) (table_group pick).

Definition branch {i n} {h : helper i n} (f : linked h) : route := (i,assembled f).

Theorem original_link : forall i n (h : helper i n) (f : linked h) E args,
  List.length args = n ->
  calls f kernel (@among rv) E args = kernel_body E (kernel E) i args.
Proof. intros. rewrite same_body. now apply as_captured. Qed.

Theorem missing_child : forall pick E i, In i nested_ids ->
  forall args, resolve_helpers [] pick E i args = undefined.
Proof.
  intros pick E i H args. assert (Hit : existsb (Pos.eqb i) nested_ids = true).
  { apply existsb_exists. exists i. split; [exact H|apply Pos.eqb_refl]. }
  cbn [resolve_helpers]. now rewrite Hit.
Qed.

Definition link_all2 : linked float_all2_body :=
  ltac:(link_to [leaf float_all1_body]).
Definition link_all3 : linked float_all3_body :=
  ltac:(link_to [leaf float_all1_body; branch link_all2]).
Definition link_int_all3 : linked int_all3_body :=
  ltac:(link_to [leaf int_all2_body]).
Definition link_fin : linked float_fin_body :=
  ltac:(link_to [leaf float_f1_body; leaf float_is1_body]).
Definition link_fle : linked float_fle_body :=
  ltac:(link_to [leaf float_f2_body; leaf float_is1_body]).
Definition link_flt : linked float_flt_body :=
  ltac:(link_to [leaf float_f2_body; leaf float_is1_body]).

Ltac enter_nested :=
  lazymatch goal with
  | |- wp (assembled ?f ?pick ?E ?args) ?Q ?X ?s =>
    let src := eval unfold assembled in (assembled f pick E args) in
    let t := eval lazy beta iota zeta delta [calls children f resolve_helpers leaf branch
      nested_ids existsb Pos.eqb orb table_group] in src in
    change (wp t Q X s)
  | |- wp (helper_call ?h ?pick ?E ?args) ?Q ?X ?s =>
    let t := eval lazy beta iota zeta delta [helper_call grouped_body h table_group]
        in (helper_call h pick E args) in
    change (wp t Q X s)
  end.

#[export] Hint Resolve selected_float_all1 selected_float_implies selected_float_f1 selected_float_f2
  selected_float_is1 selected_float_is0 selected_int_is0 selected_int_is1 selected_int_all2
  selected_int_implies : kernel_specs.

Ltac nested_call :=
  lazymatch goal with
  | |- wp (?call ?args) ?Q ?X ?s =>
    lazymatch call with
    | assembled _ _ _ => idtac
    | helper_call _ _ _ => idtac
    end;
    let args' := model_args args in modelled args';
    change (wp (call args') Q X s);
    eapply wp_pure; [solve [eauto with kernel_specs] | result_tac; shape | cbv beta; intros]
  end.

Ltac nested_step := first [nested_call | enter_nested | paired_step].
Ltac run_nested := repeat (repeat nested_step; try (split_if; try excluded)).
