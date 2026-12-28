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
From CppL Require Import NativeKernelBranchOrder NativeKernelCheckRefinement NativeKernelOrderedTyping.
From CppL Require Import NativeKernelBuilderTargets.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope exec_scope.
#[local] Unset Lia Cache.
#[local] Hint Resolve inlined_term_primitive : inlined_functions.
#[local] Opaque min_int max_int.
#[local] Ltac same_index := cbn [memory]; rewrite ?convert_index by assumption; reflexivity.
#[local] Ltac store_same ::= same_index.
#[local] Ltac index_group :=
  lazymatch goal with |- returns _ _ _ _ _ =>
    unfold returns; cbn [memory next]; rewrite ?convert_index by assumption;
    split; [reflexivity | split; [lia | cbv beta]]
  end.
(* The steps stop at the search of the range table while its key is not
   written as an index. A member of the table arrives there with the order
   of the table decided, a subscript with the table still to project. *)
#[local] Ltac range_step :=
  first [progress cbn [spent] | index_group
        | lazymatch goal with |- context [map_order _ _ (fst _)] => progress cbn [fst] end
        | lazymatch goal with |- wp (?f (map_order _ _ None) _ (map range_row _) _) _ _ _ => cbn [fst] end].

(* Factor the type call out of the selected conversion body. The order
   at this recursive query can differ from the member's operand order. *)
Definition conversion_program (E : platform) (pick : selection) :
    (list rv -> exec rv) -> list rv -> exec rv :=
  ltac:(let src := eval lazy beta iota zeta delta [helper_call grouped_body conversion_body table_group]
          in (helper_call conversion_body pick E) in
        let typing := constr:(kernel E (context_function "type_of" 0)) in
        let lifted := eval pattern typing in src in
        lazymatch lifted with ?f _ => exact f end).

Definition query_conversion E pick order :=
  conversion_program E pick (type_target E order).

Lemma original_query_conversion : forall E pick,
  query_conversion E pick None = helper_call conversion_body pick E.
Proof. reflexivity. Qed.

(* Preserve the class and receiver checks when the operand recursively
   invokes value() on the Builder which is already one level deeper. *)
Definition conversion_with_values (E : platform) (pick : selection) (order : option selection) :
    method -> method :=
  ltac:(let src := eval lazy beta iota zeta delta [query_conversion conversion_program]
          in (query_conversion E pick order) in
        let target := constr:(call_member (kernel E) C_Builder (builder_id "Builder::value")) in
        let lifted := eval pattern target in src in
        lazymatch lifted with ?f _ =>
          exact (fun values => f (call_member (fun _ => values) C_Builder (builder_id "Builder::value"))) end).

Lemma original_operand_call : forall E pick order,
  conversion_with_values E pick order (kernel E (builder_id "Builder::value")) =
    query_conversion E pick order.
Proof. reflexivity. Qed.

#[local] Opaque type_target.
Ltac enter_query_conversion :=
  unfold member_execution;
  lazymatch goal with
  | |- wp (conversion_with_values ?E ?pick ?order ?values ?args) ?Q ?X ?s =>
    let body := eval lazy beta iota zeta delta [conversion_with_values]
        in (conversion_with_values E pick order values args) in
    lazymatch body with context [type_target E order _] => change (wp body Q X s) end
  end.

Lemma type_supplied_query : forall refuse ds L G M n c0 r St g pc pl lv r2 vars St2 vt xt dt rt a t view (order : option selection),
  below n M -> builder_at M c0 ds L G r St -> lookup c0 M = Some (Cell g (enc_builder pc pl lv r2 vars St2 vt xt dt rt)) ->
  gives M view lv -> gives M a (enc_of_term t) -> term_fits t ->
  pure (type_target refuse order [RLoc pc; view; a; RLoc pl]) M n
    (expects (RClass C_Type) enc_ty (fun T => ty_fits T /\ type_of (signature_of ds) G t = Some T)) only_allocation.
Proof.
  intros refuse ds L G M n c0 r St g pc pl lv r2 vars St2 vt xt dt rt a t view Tk B BA Lk' Ready A Ft.
  destruct BA as (g' & b & pc' & pl' & lv' & rv & q & first & tq & before & after & Lk & Bo & Rc & Fc & Cf & Rl & Fl & Lf & Elv & Rq & Lb & Fq & Gs & Gf).
  destruct Bo as (hints & vt' & xt' & dt' & rt' & _ & -> & _). rewrite Lk in Lk'. injection Lk' as ? ? ? ? ? ? ? ? ? ? ? ?. subst pc' pl'.
  eapply pure_weaken; [eapply (target_type refuse Tk _ _ _ _ ds G (native_of_term t) L M n B);
    [split; [exact Cf | exists rv; exact Fc] | | exact A | apply (proj2 (term_fits_iff _)); exact Ft | split; [exact Lf | exact Fl]] | | intros e He; exact He].
  - split; [exact Gs | split; [exact Gf | right]]. exists q, first, tq, before, after. rewrite length_map, length_rev.
    split; [subst; exact Ready | split; [exact Lb | exact Fq]].
  - intros res [(T & -> & Tf & u & Eu & ET) | He]; [left | right; exact He]. exists T. split; [reflexivity | split; [exact Tf|]].
    rewrite term_of_encoded in Eu. injection Eu as ->. exact ET.
Qed.

Lemma type_at_query : forall refuse ds L G M n c0 r St g pc pl lv r2 vars St2 vt xt dt rt a t (order : option selection),
  below n M -> builder_at M c0 ds L G r St -> lookup c0 M = Some (Cell g (enc_builder pc pl lv r2 vars St2 vt xt dt rt)) ->
  gives M a (enc_of_term t) -> term_fits t ->
  pure (type_target refuse order [RLoc pc; RLoc (member (at_cell c0) F_locals_); a; RLoc pl]) M n
    (expects (RClass C_Type) enc_ty (fun T => ty_fits T /\ type_of (signature_of ds) G t = Some T)) only_allocation.
Proof.
  intros * B BA Lk A Ft.
  eapply type_supplied_query; [exact B|exact BA|exact Lk| |exact A|exact Ft].
  cbn [gives]. eapply fetch_member; [eapply fetch_cell; exact Lk|reflexivity].
Qed.

Section ConversionOrder.
Variables (ds : list definition) (L : core_limits) (G : list ty) (refuse : NativeCxxPlatform.platform) (pick : selection).

Definition operand_conversion_case (values : method) (order : option selection) (r : nat) (both : bool) : Prop := forall N n c0 St a i b w s x,
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> gives N a (V_index i) -> apart c0 a -> fits_index i ->
  i < List.length (svars St) -> gives N b (enc_prim OConvert w s [x]) -> apart c0 b -> int_ty_ok w s = true -> term_fits x ->
  machine_pair ds G w x = both ->
  member_execution ds L G N n c0 r RUnit (fun v St' =>
    v = VUnit /\ eventually (fun l => Linear.define_conversion (signature_of ds) (body_of ds) G (S (max_term_depth L)) l St i w s x) St')
    (conversion_with_values refuse pick order values [RLoc (at_cell c0); a; b]).

Definition query_conversion_case := operand_conversion_case (kernel refuse (builder_id "Builder::value")).

Lemma finite_from_calls : forall values order,
  forall r, beneath (value_via ds L G values) r -> operand_conversion_case values order r true.
Proof using Type.
  intros values.
  conversion_start_with ds L G refuse ltac:(fun _ => enter_query_conversion) type_supplied_query. Optimize Proof.
  conversion_kinds Okf Ok Mode fw fs w s i Fi.
  all: repeat (range_step; conversion_steps; rewrite ?(convert_index i Fi), ?(index_mod i Fi));
    try solve [raised]; try solve [errs]; try solve [numerals; lia].
  all: conversion_ranges fw fs i Fi S1 ex rx kx Hx Rfx Kfx. Optimize Proof. Optimize Heap.
  all: conversion_modulus w Ww.
  all: floored w (max_int w s - min_int fw fs)%Z; conversion_steps; repeat (range_step; conversion_steps); try solve [raised]; try solve [numerals; lia].
  Optimize Proof.
  all: floored w (max_int fw fs - min_int w s)%Z; conversion_steps; repeat (range_step; conversion_steps); try solve [raised]; try solve [errs]; try solve [numerals; lia].
  all: try solve [raised]. all: try solve [errs].
  all: conversion_variable S1 w s x ex Fw. Optimize Proof. Optimize Heap.
  all: conversion_rows v0 vars1 S1 Nv Fk rx w Ir Bx Hx Rfx. Optimize Proof.
  all: conversion_term Fi Cv Fk Bk Hk w Fm2 currentN CONT. Optimize Proof.
  all: conversion_result i Fi ex k w rx kx X1 Rf2 Kfx v0.
Qed.

Lemma infinite_from_calls : forall values order,
  forall r, beneath (value_via ds L G values) r -> operand_conversion_case values order r false.
Proof using Type.
  intros values.
  conversion_start_with ds L G refuse ltac:(fun _ => enter_query_conversion) type_supplied_query. Optimize Proof.
  conversion_kinds Okf Ok Mode fw fs w s i Fi.
  (* The operand's value itself. *)
  { equated i Fi S1 ex rx kx Hx Rfx Kfx.
    all: called. all: try solve [raised]. 2: solve [value_run; first [errs | raised]].
    concluded. apply converted_exact; assumption. }
  all: repeat (range_step; conversion_steps; rewrite ?(convert_index i Fi), ?(index_mod i Fi));
    try solve [raised]; try solve [errs]; try solve [numerals; lia].
  all: conversion_ranges fw fs i Fi S1 ex rx kx Hx Rfx Kfx.
  conversion_modulus w Ww.
  all: conversion_variable S1 w s x ex Fw. Optimize Proof. Optimize Heap.
  all: conversion_rows v0 vars1 S1 Nv Fk rx w Ir Bx Hx Rfx. Optimize Proof.
  all: conversion_term Fi Cv Fk Bk Hk w Fm2 currentN CONT. Optimize Proof.
  all: conversion_result i Fi ex k w rx kx X1 Rf2 Kfx v0.
Qed.
Lemma conversion_from_calls : forall values order r, beneath (value_via ds L G values) r ->
  conversion_via ds L G (conversion_with_values refuse pick order values) r.
Proof.
  intros values order r V N n c0 St a i b w s x B C0 BA A Ap Fi Li Bb Abb Ok Fx.
  destruct (machine_pair ds G w x) eqn:Mode.
  - exact (finite_from_calls values order r V N n c0 St a i b w s x B C0 BA A Ap Fi Li Bb Abb Ok Fx Mode).
  - exact (infinite_from_calls values order r V N n c0 St a i b w s x B C0 BA A Ap Fi Li Bb Abb Ok Fx Mode).
Qed.

Lemma query_finite_range_conversion : forall order,
  forall r, beneath (value_at_level ds L G refuse) r -> query_conversion_case order r true.
Proof. exact (finite_from_calls (kernel refuse (builder_id "Builder::value"))). Qed.

Lemma query_infinite_range_conversion : forall order,
  forall r, beneath (value_at_level ds L G refuse) r -> query_conversion_case order r false.
Proof. exact (infinite_from_calls (kernel refuse (builder_id "Builder::value"))). Qed.
End ConversionOrder.

Theorem selected_conversion_query : forall ds L G E pick order r both,
  query_conversion_case ds L G E pick order r both.
Proof.
  intros ds L G E pick order r []; [apply query_finite_range_conversion|apply query_infinite_range_conversion];
    intros r' _; exact (values_at_all_levels ds L G E r').
Qed.
