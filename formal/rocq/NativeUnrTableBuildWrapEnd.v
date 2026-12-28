From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTableCompared NativeUnrTablePickedPolicy NativeUnrTablePickedWalk NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues NativeKernelLinearMembers
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeUnrTableRank NativeUnrTableValues NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeCxxOrderBridge NativeUnrCalls NativeUnrBufferTags.
From CppL Require Import NativeUnrTableDispatch NativeUnrTableSource
  NativeUnrTableBirth NativeUnrTableArguments NativeUnrTablePathStep NativeUnrTableRegistrationHost NativeUnrTableSubtractCalls
  NativeUnrTableSubtractBridge NativeUnrTableSubtractReference NativeUnrTableSubtractDispatch NativeUnrTableClientPath NativeUnrTableRegistrationConstrain.
From CppL Require Import NativeUnrTableSubtractResult NativeUnrTableSubtractText NativeUnrTableRangeSteps NativeUnrTableBuildEmpty.
From CppL Require NativeUnrTablePathRepeat NativeKernelSubtractDiagnostic.
From CppL Require NativeCxxFrames Linear Normalize NativeKernelLinearTranslation NativeKernelCheckRefinement NativeKernelLinearConstraints NativeUnrTablePathRecurse NativeUnrBufferFuel.
From CppL Require Import NativeUnrTableRegistrationInput.
From CppL Require Import NativeUnrTableBuildPrefix NativeUnrTableBuildPrefixKey NativeUnrTableBuildPrefixExit.
From CppL Require Import NativeUnrTableBuildPrefixFlow NativeUnrTableCache.
From CppL Require NativeUnrTablePathConvertScope NativeUnrTablePathValue NativeKernelPolynomial NativeKernelLinearValue NativeKernelLinearSteps.
From CppL Require Import NativeUnrTableBuildPoly NativeUnrTableBuildWrapTail NativeUnrTableBuildWrapRange.
From CppL Require Import NativeUnrTableBuildWrapProduct NativeUnrTableScaleMultiply NativeUnrTableBuildWrapSums.
From CppL Require Import NativeUnrTableBuildBounded NativeUnrTableBuildWrapTools NativeUnrTableDepth.
From CppL Require NativeUnrTablePathMove NativeUnrTableIndexGuard.
From CppL Require Import NativeUnrTableBuildRecord.
From CppL Require Import NativeUnrTableBuildPush NativeUnrTableSubtractLoop NativeUnrTablePathSingleton NativeUnrTableNaturalInsert NativeUnrTableSubtractCopy.
From CppL Require NativeKernelLogic NativeUnrTablePathWrapText NativeUnrTablePathWrapTerm.
From CppL Require Import NativeUnrTableBuildWrapInsert NativeUnrTableBuildPublish
  NativeUnrTableRegistrationBound NativeUnrTableBuildConstrain NativeUnrTableBuildLimitText
  NativeUnrTableBuildLimitRun NativeUnrTableScaleInvocation NativeUnrTableFinishText NativeUnrTableFinishInvocation.
From CppL Require Semantics NativeUnrTablePathCoverage NativeUnrTableCombination.
From CppL Require LinearCanonical NativeUnrTablePathFind.
From CppL Require Import NativeUnrTableBuildWrapBound.
Import BodySteps NativeUnrRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation charged := NativeUnrTableStack.charged.
Local Abbreviation diagnostic_cost := NativeUnrTablePathRepeat.diagnostic_cost.

Local Abbreviation fuel_place a := (NativeCxxValue.member (at_cell a) F_fuel_).
Local Abbreviation pushed_frame := NativeKernelLinearRanges.scope_object.
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry NativeUnrMarks.given_here.
Local Abbreviation frame_heap a M n := (memory (frame_at a M n true)).
Local Abbreviation diagnostic_clock := NativeUnrTablePathRepeat.diagnostic_clock.
Local Abbreviation sleeping a M n := (memory (frame_at a M n false)).


Local Abbreviation index St := (List.length (Linear.svars St)).
Local Abbreviation modulus := NativeUnrTablePathWrapText.negative_modulus.
Definition finite_rows rs (ix:nat) w := rs ++ [(ix,modulus w)].
Definition wrapped_expr e ix w := Linear.eplus e ix (- Semantics.modulus w).

Lemma finite_expression : forall rs z e ix w,
  expr_equiv rs z e -> LinearCanonical.increasing (finite_rows rs ix w) ->
  expr_equiv (finite_rows rs ix w) z (wrapped_expr e ix w).
Proof.
  intros * (_ & Equal & Same) Order.
  split; [exact Order|]. split; [|exact Same].
  intros v. unfold wrapped_expr,finite_rows. cbn [Linear.eplus Linear.eterms].
  rewrite !LinearCanonical.coeff_app, Equal. reflexivity.
Qed.

(* On a thrown insert no bound is attempted. On success that same tree
   serves as donor for negated, lower and upper. *)
Lemma registered_wrapped : forall i u sigma own h K M a term ty n f key d w s poly g rs z
    b l high ix c ret D cq t ds limits G r St e,
  let env := prepared_env a term ty n f key in let F := registration_stack b K in
  let L := wrap_frame M d w s poly g rs z b l high ix in
  let cmd := registered_wrap env d b ret in
  let first := at_host i sigma own h cmd F in let origin := (sigma,Running cmd F (State L c)) in
  NativeCxxLogic.below d M -> S d < b -> NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> Syntax.int_ok w = true ->
  natural_table T_terms D cq 0 t (map fst rs) -> rows t = enc_terms rs -> rows_fit rs ->
  every (fun x => fst x < ix) rs -> fits_index ix ->
  fits_wide z -> expr_equiv rs z e -> client_at i first origin ->
  exists full tree keys tag ys N result,
    bound_path i u sigma own ret K origin first (expression_cells N d w s poly tag ys z) result /\
    wrap_kind result /\ constraints_only a M N /\
    natural_table T_terms full cq 0 tree keys /\ holds_terms (memory (blocks full)) tree ys /\
    (result = Normal CNext ->
      ys = finite_rows rs ix w /\ expr_equiv ys z (wrapped_expr e ix w) /\
      NativeKernelLinear.builder_at N a ds limits G r (Linear.bound St (wrapped_expr e ix w) w s)).
Proof.
  intros * Below Fresh Model Ty Other Width Table Rows Fit Small Index Wide Expr At.
  assert (Machine : NativeKernelLinear.machine_width w).
  { destruct w; [discriminate Width|].
    apply (NativeKernelLinearConstraints.type_machine _ s); [unfold Syntax.int_ty_ok;now rewrite Width|lia]. }
  destruct (wrap_insert i u sigma own h F M a term ty n f key d w s poly g rs z b l high ix c ret D cq t
    Fresh (wrap_type_read _ _ _ _ _ _ _ _ _ _ _ _ _ Below Fresh Ty) Machine
    Table Rows Fit Small Index At)
    as (full & tree & keys & tag & held & inserted & es & events & Path & Cost & _ & Paid & Run & Seen &
      Final & Owned).
  exists full,tree,keys,tag. destruct inserted as [v|err].
  - assert (Plus : expr_equiv (finite_rows rs ix w) z (wrapped_expr e ix w)).
    { apply finite_expression; [exact Expr|].
      destruct Owned as (_ & _ & _ & _ & _ & Inc). exact Inc. }
    destruct (wrap_bounded i u sigma own held K M a term ty n f key d w s poly tag (finite_rows rs ix w)
      z b l high ix (S (S c)) ret full tree ds limits G r St (wrapped_expr e ix w)
      Below Fresh Model Ty Other Width Owned (proj2 (proj2 (proj2 (proj2 Final)))) Wide Plus Seen)
      as (N & result & Tail & Kind & Only & Updated).
    exists (finite_rows rs ix w),N,result. split.
    + exact (wrapped_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path (eq_sym Cost) Run Tail).
    + split; [exact Kind|]. split; [exact Only|]. split; [exact Final|]. split; [exact Owned|].
      intro More. exact (conj eq_refl (conj Plus (Updated More))).
  - exists rs,M,(Thrown err). split.
    + refine (wrapped_control i u sigma own ret K _ _ (expression_cells M d w s poly tag rs z)
        (Thrown err) _ _ _ _ _ _ _ _ (S (S c)) [] Path (eq_sym Cost) Run Seen _ _).
      * apply pass_drop,pass_drop,resting.
      * rewrite app_nil_r. intros ex Eq Err. injection Eq as <-. exact (Paid err eq_refl Err).
    + split; [exact I|]. split.
      * destruct (builder_arranged _ _ _ _ _ _ _ Model) as (v & H & cs & Get).
        exists H,v,cs,v,cs. split; [exact Get|]. symmetry. now apply NativeCxxFrames.update_self.
      * split; [exact Final|]. split; [exact Owned|]. discriminate.
Qed.

Definition wrapped_state St w s v e :=
  Linear.bound (with_wrap St w s v e) (wrapped_expr e (index St) w) w s.

Definition published_constraints a M N :=
  exists vec Y, assign true M (variables_at a) vec = Some Y /\ constraints_only a Y N.

Definition wrap_finished result :=
  wrap_kind result \/ result = Normal (CReturn (diagnostic_value NativeUnrTablePathMove.full_message)).

Lemma normal_publication : forall a M N ds limits G r St w s v e rv,
  wrap_outcome a M N ds limits G r St w s v e (Normal rv) ->
  rv = RVal VUnit \/ (N = M /\ rv = diagnostic_value NativeUnrTablePathMove.full_message).
Proof.
  intros * Published. destruct rv as [x| |]; [destruct x| |];
    first [left;reflexivity|right;exact Published].
Qed.

(* From the result of centered to the cache-insertion continuation.
   Keep the actual term tree, not only its abstract expression. *)
Theorem finite_tail : forall i u sigma own h K M a term ty n f key d w s poly g rs c ret z
    ds limits G r St D cq donor v e,
  let env := prepared_env a term ty n f key in
  let cmd := finite_store env d ret (RVal (V_wide z)) in
  let first := at_host i sigma own h cmd K in
  let origin := (sigma,Running cmd K (State (expression_cells M d w s poly g rs 0) c)) in
  NativeCxxLogic.below d M -> S d < c -> NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> Syntax.int_ok w = true -> fits_wide z ->
  natural_table T_terms D cq 0 donor (map fst rs) -> rows donor = enc_terms rs -> rows_fit rs ->
  every (fun x => fst x < index St) rs -> fetch M (at_cell f) = Some (norm_value v) ->
  NativeKernelTrees.term_fits v -> expr_equiv rs z e -> client_at i first origin ->
  exists full tree keys tag ys N result,
    bound_path i u sigma own ret K origin first (expression_cells N d w s poly tag ys z) result /\
    wrap_finished result /\ NativeKernelLinearMembers.moved a M N /\
    (N = M \/ published_constraints a M N) /\
    natural_table T_terms full cq 0 tree keys /\ holds_terms (memory (blocks full)) tree ys /\
    (result = Normal CNext ->
      ys = finite_rows rs (index St) w /\ expr_equiv ys z (wrapped_expr e (index St) w) /\
      published_constraints a M N /\
      NativeKernelLinear.builder_at N a ds limits G r (wrapped_state St w s v e)).
Proof.
  intros * Below Fresh Model Ty Other Width Wide Table Rows Fit Small Norm VF Expr At.
  pose proof (held_table _ _ _ _ _ _ Table Rows Fit) as Owned.
  destruct (centered_published i u sigma own h K M a term ty n f key d w s poly g rs c ret z
    ds limits G r St D donor v e Below Fresh Model Ty Width Wide Owned
    (proj2 (proj2 (proj2 (proj2 Table)))) Small Norm VF At)
   as (b & low & high & endc & result & N & es & events & last &
       Early & _ & _ & _ & Published & Path & Cost & Paid & Run & Seen).
  pose proof (NativeKernelLinearMembers.moved_refl _ _ _ _ _ _ _ Model) as Same.
  destruct result as [rv|err].
  - destruct (normal_publication _ _ _ _ _ _ _ _ _ _ _ _ _ Published) as [->|[-> ->]].
    + destruct Published as (Index & Moved & There & vec & Store).
      assert (Base : NativeCxxLogic.below d N /\ fetch N ty = Some (type_value w s)).
      { destruct Moved as [cell ->]. split; [now apply NativeCxxHeapLogic.below_update|].
        unfold fetch. now rewrite NativeCxxHeapLogic.lookup_update_other by exact Other. }
      destruct (registered_wrapped i u sigma own last K N a term ty n f key d w s poly g rs z
        b low high (index St) endc ret D cq donor ds limits G r (with_wrap St w s v e) e
        (proj1 Base) ltac:(lia) There (proj2 Base) Other Width Table Rows Fit Small Index Wide Expr Seen)
       as (full & tree & keys & tag & ys & P & answer & Rest & Kind & Constraints & Saved & Held & Good).
      exists full,tree,keys,tag,ys,P,answer. split.
      * exact (wrapped_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path (eq_sym Cost) Run Rest).
      * split; [now left|]. split.
        -- destruct Constraints as (H & ver & cs & gen & qs & _ & ->).
           now apply NativeKernelLinearMembers.moved_step.
        -- split; [right;exists vec,N;now split|]. split;[exact Saved|]. split;[exact Held|]. intro More.
           destruct (Good More) as (ListEq & Expression & Kept).
           split; [exact ListEq|]. split; [exact Expression|]. split; [|exact Kept].
           exists vec,N. now split.
    + exists D,donor,(map fst rs),g,rs,M,(Normal (CReturn (diagnostic_value NativeUnrTablePathMove.full_message))).
      split.
      * exists endc,es,events,last. split; [exact Path|]. split; [exact (eq_sym Cost)|].
        split;[exact Run|]. split; [exact Seen|]. intros err Bad;discriminate Bad.
      * split; [now right|]. split;[exact Same|]. split; [now left|]. split; [exact Table|].
        split; [exact Owned|discriminate].
  - destruct Published as [-> _].
    exists D,donor,(map fst rs),g,rs,M,(Thrown err). split.
    + exists endc,es,events,last. split; [exact Path|]. split; [exact (eq_sym Cost)|].
      split; [exact Run|]. split; [exact Seen|].
      intros ex Eq Err. injection Eq as <-. exact (Paid err eq_refl Err).
    + split; [left;exact I|]. split;[exact Same|]. split; [now left|]. split; [exact Table|].
      split; [exact Owned|discriminate].
Qed.

(* Both structural writes increment the builder generation.  Read the
   unversioned fields again, so later code can stamp the new iterators. *)
Lemma published_field : forall a M N field,
  published_constraints a M N ->
  In field [F_values_; F_variables_; F_ranges_; F_divisions_; F_fuel_] ->
  let p := NativeCxxValue.member (at_cell a) field in fetch N p = fetch M p.
Proof.
  intros * (vec & Y & Put & H & g & cs & gen & ys & Old & ->) Field p.
  assert (Kept : fetch Y p = fetch M p).
  { refine (plain_sibling p (variables_at a) M true vec Y eq_refl eq_refl _ Put).
    destruct Field as [<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity. }
  rewrite <- Kept. unfold fetch,p. change (root _) with a.
  rewrite (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Old),Old.
  destruct Field as [<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
Qed.

Lemma wrapped_room : forall count St w s v e,
  NativeUnrTablePathCoverage.cache_room count St ->
  NativeUnrTablePathCoverage.cache_room count (wrapped_state St w s v e).
Proof.
  intros * Room. unfold NativeUnrTablePathCoverage.cache_room in *.
  unfold wrapped_state,with_wrap. destruct w;
    cbn [Linear.bound Linear.constrain Linear.with_cons Linear.with_var Linear.svars Linear.svalues];
    rewrite app_length; cbn [List.length];lia.
Qed.

Lemma builder_registered_count : forall ds L G M a r St,
  NativeKernelLinear.builder_at M a ds L G r St ->
  exists xs, fetch M (variables_at a) = Some (variables xs) /\
    List.length xs = index St /\ (Z.of_nat (List.length xs) <= difference_max)%Z.
Proof.
  intros * Model.
  destruct (NativeKernelLinearValues.builder_at_parts ds L G M a r St Model)
     as (g & pc & pl & lv & hints & vt & xt & dt & rt & Get & (Len & _ & _ & _ & _ & Size & _) & _).
  exists (NativeKernelLinearValues.enc_vars (Linear.svars St) hints).
  split; [unfold fetch;change (root _) with a;rewrite Get;reflexivity|].
  rewrite NativeKernelLinearValues.enc_vars_length by exact Len.
  split;[reflexivity|]. change (Z.of_nat (index St) <= 2^63-1)%Z. pose proof (proj1 Size). lia.
Qed.

Lemma wrapped_registration : forall ds L G a M N r St w s v e t k,
  NativeKernelLinear.builder_at M a ds L G r St ->
  NativeKernelLinear.builder_at N a ds L G r (wrapped_state St w s v e) ->
  registered a t M k -> registered a t N k.
Proof.
  intros * Model Updated (xs & Read & Count & _).
  destruct (builder_registered_count _ _ _ _ _ _ _ Model) as (vs & Get & Length & _).
  rewrite Read in Get. injection Get as <-.
  destruct (builder_registered_count _ _ _ _ _ _ _ Updated) as (ys & Seen & Size & Bound).
  exists ys. split;[exact Seen|]. split;[|exact Bound].
  unfold wrapped_state,with_wrap in Size. destruct w;
    cbn [Linear.bound Linear.constrain Linear.with_cons Linear.with_var Linear.svars] in Size;
    rewrite app_length in Size;lia.
Qed.
