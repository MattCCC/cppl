(* The two constraints made by bound, over the singleton range of
   scaled and the range returned by negated. *)
From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Sorted.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTableCompared NativeUnrTableDispatch NativeUnrTablePickedPolicy NativeUnrTablePickedWalk
  NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrTableBuilder NativeUnrTableBirth NativeUnrTableArguments NativeUnrTableDepth NativeUnrTableRegistration
  NativeUnrTableRegistrationInput NativeUnrTableRegistrationFlow NativeUnrTableRegistrationBound
  NativeUnrTableRegistrationClient
  NativeUnrTableSource NativeUnrSpecialSource NativeUnrTableCode NativeUnrSpecialCode.
From CppL Require NativeUnrSource NativeUnrRunWithin NativeUnrRun NativeUnrMarks NativeUnrTableSites
  NativeUnrTableMembers NativeCxxOperands
  Syntax NativeCxxLogic NativeCxxHeapLogic NativeCxxInteger NativeKernelLinear NativeKernelLinearConstraints
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrCalls NativeUnrTableStack.
From CppL Require Import NativeUnrTableClientPath.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation run_entry := NativeUnrRun.kernel_enter.
Local Abbreviation run_open := NativeUnrRun.kernel_open.
Local Abbreviation terms_args p variable product := ([RLoc p; RLoc variable; RLoc product]).

Module BodySteps.
Ltac source_body :=
  lazymatch goal with |- ?path (Running (NativeUnrRun.kernel_enter ?n ?args) _ _) _ =>
    let decl := eval vm_compute in (kernel_function n) in
    let code := match decl with Some ?f => f end in
    let Decl := fresh "Decl" in
    let Entry := fresh "Entry" in
    assert (Decl : kernel_function n = Some code) by (vm_compute; reflexivity);
    pose proof (NativeUnrRunWithin.entered_function n code 0%N args Decl) as Entry;
    cbn [NativeUnrMarks.variant] in Entry;
    rewrite Entry; clear Entry Decl
  end.
Ltac expose_source :=
  lazymatch goal with |- ?path (Running ?cmd ?K ?s) ?z =>
    let hd := eval hnf in cmd in change (path (Running hd K s) z)
  end.
Ltac step_control :=
  first [refine (pass_control _ _ _ _ _ _ _ _)|refine (seen_pass_control _ _ _ _ _ _ _ _ _ _)];
    [split; [reflexivity|intros; exact (conj I eq_refl)]|intros; reflexivity|].
Ltac nested_call := first [apply pass_invoke|apply (seen_pass_invoke _ _)]; [vm_compute; reflexivity|source_body].

Ltac call_number n :=
  expose_source;
  lazymatch goal with |- ?path (Running (Invoke ?code _ _) _ _) _ =>
    change code with n; nested_call
  end.

Ltac binary_arguments :=
  lazymatch goal with |- ?path (Running (in_any_order ?n ?us ?fn ?k) _ _) _ =>
    let head := eval hnf in us in
    let args := lazymatch head with ?x :: ?tail =>
       let rest := eval hnf in tail in
       lazymatch rest with ?y :: ?endargs => constr:([x;y]) end end in
    change us with args;
    replace (in_any_order n args fn k) with (in_any_order 0 args fn k)
      by (assert (Order : n mod 2 = 0 \/ n mod 2 = 1)
            by (pose proof (Nat.mod_upper_bound n 2 ltac:(discriminate)); lia);
          unfold in_any_order;
          cbn [map List.length NativeCxxOperands.indexed NativeCxxOperands.ordered];
          destruct Order as [-> | ->]; cbn [NativeCxxOperands.taken_out]; reflexivity)
  end.

Ltac triple_arguments :=
  lazymatch goal with |- ?path (Running (in_any_order ?n ?us ?fn ?k) _ _) _ =>
    let head := eval hnf in us in
    let args := lazymatch head with ?x :: ?tail =>
       let rest := eval hnf in tail in
       lazymatch rest with ?y :: ?rest' =>
         let last := eval hnf in rest' in
         lazymatch last with ?z :: ?endargs => constr:([x;y;z]) end end end in
    change us with args;
    replace (in_any_order n args fn k) with (in_any_order 0 args fn k)
      by (assert (One : n mod 3 = 0 \/ n mod 3 = 1 \/ n mod 3 = 2)
            by (pose proof (Nat.mod_upper_bound n 3 ltac:(discriminate)); lia);
          assert (Two : n / 3 mod 2 = 0 \/ n / 3 mod 2 = 1)
            by (pose proof (Nat.mod_upper_bound (n/3) 2 ltac:(discriminate)); lia);
          unfold in_any_order;
          cbn [map List.length NativeCxxOperands.indexed NativeCxxOperands.ordered];
          destruct One as [-> | [-> | ->]]; cbn [NativeCxxOperands.taken_out];
          destruct Two as [-> | ->]; cbn [NativeCxxOperands.taken_out]; reflexivity)
  end.
End BodySteps.
Import BodySteps.

Local Abbreviation active n ix M :=
  (State ((n,Cell 1 (enc_expression [(ix,1%Z)] 0)) :: M) (S (S (S n)))).

(* The early return for mathematical integers does not enter scaled.
   On a machine integer the width and signedness tests consume no
   allocations or automatic slots, including the short-circuit case. *)
Section Machine.
Context {mode : path_mode}.
Lemma machine_observed : forall {D : Type} (asking : nat -> nat -> list need -> list D)
    (writing : bool -> place -> value -> list D) E s ty w sign k K,
  fetch (memory s) ty = Some (type_value (S w) sign) ->
  Syntax.int_ty_ok (S w) sign = true ->
  @following mode D asking writing E [] (Running (Invoke 500 [RLoc ty] k) K s)
    (Running (k (RVal (VBool true))) K s).
Proof.
  intros * Read OK.
  nested_call.
  expose_source. eapply (seen_pass_peek asking writing); [exact Read|reflexivity|].
  call_number 495%positive.
  expose_source. eapply (seen_pass_peek asking writing); [exact Read|reflexivity|].
  pose proof (NativeCxxLogic.fetch_member _ _ F_width _ (VInt (KU 16) (Z.of_nat (S w))) Read eq_refl) as Width.
  expose_source. eapply (seen_pass_load asking writing); [exact Width|reflexivity|reflexivity|].
  pose proof (NativeKernelLinearConstraints.type_machine _ _ OK (Nat.neq_succ_0 _)) as Range.
  unfold NativeKernelLinear.machine_width in Range.
  assert (Promote : NativeCxxInteger.convert (KI (Z.max 32 32)) (Z.of_nat (S w)) = Z.of_nat (S w)).
  { apply NativeCxxInteger.convert_in_kind. apply NativeCxxLogic.in_range.
    change (-2147483648 <= Z.of_nat (S w) <= 2147483647)%Z. lia. }
  expose_source. rewrite Promote.
  change (NativeCxxInteger.convert (KI (Z.max 32 32)) 1) with 1%Z.
  rewrite (proj2 (Z.leb_le 1 (Z.of_nat (S w))) ltac:(lia)).
  expose_source. eapply (seen_pass_load asking writing); [exact Width|reflexivity|reflexivity|].
  expose_source. rewrite Promote.
  change (NativeCxxInteger.convert (KI (Z.max 32 32)) 64) with 64%Z.
  rewrite (proj2 (Z.leb_le (Z.of_nat (S w)) 64) ltac:(lia)).
  expose_source. step_control.
  pose proof (NativeCxxLogic.fetch_member _ _ F_signedness _
    (VEnum E_Signedness (Z.of_nat (sign_number sign))) Read eq_refl) as Sign.
  expose_source. eapply (seen_pass_load asking writing); [exact Sign|reflexivity|reflexivity|].
  destruct sign.
  all: try (expose_source; eapply (seen_pass_load asking writing); [exact Sign|reflexivity|reflexivity|]).
  all: expose_source; step_control.
  all: apply (seen_resting asking writing).
Qed.


Lemma machine_passage : forall E s ty w sign k K,
  fetch (memory s) ty = Some (type_value (S w) sign) ->
  Syntax.int_ty_ok (S w) sign = true ->
  @passage_in mode E [] (Running (Invoke 500 [RLoc ty] k) K s)
    (Running (k (RVal (VBool true))) K s).
Proof.
  exact (machine_observed (fun a j ns => [(a,j,ns)]) (fun _ _ _ => [])).
Qed.
End Machine.

(* Keep the marked call lookup opaque during symbolic execution of
   scaled. Only these entries of the captured table are needed. *)
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.table_entry.

Lemma range_marks :
  Marks.table_here NativeUnrRun.kernel_marks division_scope
    (EMember (EId "expression" []) "terms") = true /\
  Marks.table_here NativeUnrRun.kernel_marks division_scope
    (EMember (EId "result" []) "terms") = true /\
  Marks.table_entry NativeUnrRun.kernel_marks (Marks.Calls "begin") [] = Some 133%positive /\
  Marks.table_entry NativeUnrRun.kernel_marks (Marks.Calls "end") [] = Some 134%positive /\
  Marks.table_entry NativeUnrRun.kernel_marks Marks.Reads [] = Some 123%positive /\
  Marks.table_entry NativeUnrRun.kernel_marks Marks.Advances [] = Some 125%positive.
Proof. vm_compute. repeat split. Qed.

Lemma range_passage_in : forall mode E s p rs g, map_at T_terms rs g s p ->
  (mode = Projection \/ (mode = Coefficients /\ exists x y, rs = [(x,y)])) ->
  let q := stamped g p in
  @table_path_in mode E 133 [RLoc p] s [] s (Normal (RVal (VIter q 0))) /\
  @table_path_in mode E 134 [RLoc p] s [] s (Normal (RVal (VIter q (List.length rs)))) /\
  @table_path_in mode E 123 [RVal (VIter q 0)] s [] s (Normal (RLoc (NativeUnrSource.row_at q 0))) /\
  @table_path_in mode E 125 [RVal (VIter q 0)] s [] s (Normal (RVal (VIter q 1))).
Proof.
  intros * Map Allow q. destruct range_marks as (_ & _ & First & Past & Read & Bump).
  destruct (map_current _ _ _ _ _ Map) as (cl & Get & Valid & Gen).
  split; [|split; [|split]].
  all: intros k K; apply pass_member; [vm_compute; reflexivity| |].
  1,3,5,7: destruct Allow as [->|(-> & x & y & ->)];
    [exact I|first [eapply coefficient_query | eapply coefficient_iterator];
        [first [left;reflexivity | right;reflexivity]|exact Map]].
  - rewrite (NativeUnrRun.kernel_tabled _ _ _ (Marks.table_entry_found _ _ _ _ First)).
    unfold NativeUnrSource.table_program. change (NativeUnrSource.forms []) with (@nil bool).
    rewrite First. expose_source.
    eapply pass_load; [exact (map_fetch _ _ _ _ _ Map)|reflexivity|reflexivity|].
    expose_source. eapply pass_anchor; [exact Get|exact Valid|]. rewrite Gen.
    expose_source. step_control. apply resting.
  - rewrite (NativeUnrRun.kernel_tabled _ _ _ (Marks.table_entry_found _ _ _ _ Past)).
    unfold NativeUnrSource.table_program. change (NativeUnrSource.forms []) with (@nil bool).
    rewrite Past. expose_source.
    eapply pass_load; [exact (map_fetch _ _ _ _ _ Map)|reflexivity|reflexivity|].
    expose_source. eapply pass_anchor; [exact Get|exact Valid|]. rewrite Gen.
    expose_source. step_control. apply resting.
  - rewrite (NativeUnrRun.kernel_tabled _ _ _ (Marks.table_entry_found _ _ _ _ Read)).
    expose_source. step_control. apply resting.
  - rewrite (NativeUnrRun.kernel_tabled _ _ _ (Marks.table_entry_found _ _ _ _ Bump)).
    expose_source. step_control. apply resting.
Qed.

Lemma range_passage : forall E s p rs g, map_at T_terms rs g s p ->
  let q := stamped g p in
  @table_path_in Projection E 133 [RLoc p] s [] s (Normal (RVal (VIter q 0))) /\
  @table_path_in Projection E 134 [RLoc p] s [] s (Normal (RVal (VIter q (List.length rs)))) /\
  @table_path_in Projection E 123 [RVal (VIter q 0)] s [] s (Normal (RLoc (NativeUnrSource.row_at q 0))) /\
  @table_path_in Projection E 125 [RVal (VIter q 0)] s [] s (Normal (RVal (VIter q 1))).
Proof. intros. apply range_passage_in; [assumption|now left]. Qed.

Local Opaque NativeUnrMarks.given_here.

Lemma fetched_terms : forall s p ix coeff,
  fetch (memory s) p = Some (enc_expression [(ix,coeff)] 0) ->
  exists g, map_at T_terms [(V_index ix,V_wide coeff)] g s (NativeCxxValue.member p F_terms).
Proof.
  intros * Get.
  pose proof (NativeCxxLogic.fetch_member _ _ F_terms _
    (map_value T_terms [(V_index ix,V_wide coeff)]) Get eq_refl) as Read.
  unfold fetch, current in Read. destruct (lookup _ _) as [[g v]|] eqn:Cell; [|discriminate].
  exists g,v. split; [exact Cell|]. cbn [contents generation] in Read.
  destruct (version _) as [old|] eqn:Version; [|exact (conj (or_introl eq_refl) Read)].
  destruct (Nat.eqb_spec old g) as [->|Other]; [exact (conj (or_intror eq_refl) Read)|discriminate].
Qed.

Definition finished_value ix coeff x :=
  VObj C_LinearConstraint
    [(F_terms,VVec (RPair (RInt (KU 32)) (RInt (KI 128))) [VPair (V_index ix) (V_wide coeff)]);
     (F_constant,V_wide x)].
Definition wrapped_constraint ix coeff x :=
  VExp (RClass C_LinearConstraint) (RClass C_CoreError) true (finished_value ix coeff x).

Definition entry_need := [Append (RPair (RInt (KU 32)) (RInt (KI 128))) 1].
Definition finish_result E n ix coeff x :=
  let d := S (S (S n)) in
  match serve E (S (S n)) 0 entry_need with
  | Some err => (d,Thrown err)
  | None => (S (S (S d)),Normal (RVal (wrapped_constraint ix coeff x)))
  end.

Lemma finish_argument : forall E M n p ix coeff extra x,
  NativeCxxLogic.below n M -> fetch M p = Some (enc_expression [(ix,coeff)] 0) ->
  fits_index ix -> fits_wide coeff -> coeff <> 0%Z ->
  NativeCxxLogic.gives M extra (V_wide x) -> fits_wide x ->
  @passage_in Coefficients E [(S (S n),0,entry_need)] (Running (run_entry 463 [RLoc p;extra]) [] (State M n))
    (Stopped (NativeUnrTableStack.returned (State M (fst (finish_result E n ix coeff x)))
      (snd (finish_result E n ix coeff x)))).
Proof.
  intros * Low Read Fit Wide Nonzero Extra Small.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Read Low) as P.
  refine (passage_join E [] _ (Running (Begin (V_wide x) _) [] (State M n)) _ _ _ _).
  { destruct extra as [v|q|q]; cbn [NativeCxxLogic.gives] in Extra; [subst v | | contradiction].
    all: source_body; expose_source; eapply pass_peek; [exact Read|reflexivity|].
    2: expose_source; eapply pass_load; [exact Extra|reflexivity|reflexivity|].
    all: expose_source; rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind x) Small));
      apply resting. }
    apply pass_begin. expose_source. apply pass_begin.

    destruct range_marks as (Input & _ & First & Past & Star & Bump).
    expose_source.
    lazymatch goal with |- @passage_in _ _ _ (Running ?cmd _ _) _ =>
      lazymatch cmd with context [Marks.table_here _ ?sc _] => change sc with division_scope end
    end.
    rewrite Input, First, Past, Star, Bump. expose_source.
    set (blank := VObj C_LinearConstraint
      [(F_terms,VVec (RPair (RInt (KU 32)) (RInt (KI 128))) []);(F_constant,V_wide 0)]).
    set (s0 := State ((S n,Cell 0 blank)::(n,Cell 0 (V_wide x))::M) (S (S n))).
    assert (Read0 : fetch (memory s0) p = Some (enc_expression [(ix,coeff)] 0)).
    { unfold s0. cbn [memory]. rewrite !NativeCxxLogic.fetch_there by lia. exact Read. }
    destruct (fetched_terms _ _ _ _ Read0) as [g Map].
    lazymatch goal with |- @passage_in _ _ _ (Running _ _ ?s) _ => change s with s0 end.
    eapply pass_load; [exact (map_fetch _ _ _ _ _ Map)|reflexivity|reflexivity|].
    destruct (range_passage_in Coefficients E _ _ _ _ Map (or_intror (conj eq_refl (ex_intro _ _ (ex_intro _ _ eq_refl))))) as (Begin & End & Deref & BumpRun).
    expose_source. eapply (passage_join _ [] _ _ _ _ (Begin _ _)).
    cbn [ends]. expose_source. eapply (passage_join _ [] _ _ _ _ (End _ _)).
    cbn [ends]. expose_source. eapply (passage_join _ [] _ _ _ _ (Deref _ _)).
    cbn [ends].
    pose proof (map_row _ _ _ _ _ 0 _ _ Map eq_refl) as Row.
    expose_source. eapply pass_load; [exact Row|reflexivity|reflexivity|].

    pose proof (NativeCxxLogic.fetch_member _ _ F_second _ (V_wide coeff) Row eq_refl) as Second.
    pose proof (NativeCxxLogic.fetch_member _ _ F_first _ (V_index ix) Row eq_refl) as FirstKey.
    expose_source. eapply pass_load; [exact Second|reflexivity|reflexivity|]. expose_source.

    change (Z.max 128 32) with 128%Z.
    rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind coeff) Wide)).
    change (NativeCxxInteger.convert (KI 128) 0) with 0%Z.
    rewrite (proj2 (Z.eqb_neq _ _) Nonzero). expose_source.

    assert (Vector : Marks.table_here NativeUnrRun.kernel_marks division_scope
       (EMember (EId "constraint" []) "terms") = false) by (vm_compute; reflexivity).
    rewrite Vector. expose_source.

    set (t := RPair (RInt (KU 32)) (RInt (KI 128))).
    eapply pass_load with (v:=VVec t []); [unfold s0; cbn [born memory next]; unfold fetch;
      cbn [member root at_cell]; rewrite NativeCxxHeapLogic.lookup_cons_eq; reflexivity|reflexivity|reflexivity|].
    expose_source.

    refine (pass_acquire E _ _ _ _ [] _ _).
    cbn [next s0]. unfold finish_result. change [Append t (S (List.length []))] with entry_need.
    destruct (serve E (S (S n)) 0 entry_need) as [err|] eqn:Serve; cbn [fst snd].
    - do 2 (lazymatch goal with |- @passage_in _ _ _ (Unwound _ (Automatic ?a :: _) _) _ =>
              refine (crossing _ _ (EndCell a) _ _ [] _ _ _);
              [exact I|intros; cbn [step NativeUnrMachine.unwind release tick born memory next s0]; now rewrite Nat.eqb_refl|]
            end).
      refine (crossing _ _ (Action Unwind) _ _ [] _ _ (resting _ _)); [exact I|intros; reflexivity].
    - expose_source.

    eapply pass_load; [exact FirstKey|reflexivity|reflexivity|].
    expose_source. eapply pass_load; [exact Second|reflexivity|reflexivity|]. expose_source.

    rewrite (NativeCxxInteger.convert_in_kind _ _ (index_kind _ Fit)),
      (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind coeff) Wide)).
    eapply pass_write; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity| |].
    { unfold assign. cbn [tick born memory next s0 root member at_cell].
      rewrite NativeCxxHeapLogic.lookup_cons_eq. reflexivity. }
    rewrite NativeUnrTableTree.update_cons_eq. expose_source.

    apply pass_member; [vm_compute; reflexivity| |].
    { eapply (coefficient_iterator _ _ _ (V_index ix) (V_wide coeff)); [now right|].
      destruct Map as (v & Cell & Version & Term). exists v. split; [|exact (conj Version Term)].
      cbn [tick memory s0] in Cell |- *.
      rewrite NativeCxxHeapLogic.lookup_cons_ne in Cell |- * by (cbn [member root]; lia).
      exact Cell. }
    rewrite (NativeUnrRun.kernel_tabled _ _ _ (Marks.table_entry_found _ _ _ _ Bump)).
    expose_source. step_control. expose_source.
    eapply pass_load.
    { cbn [memory]. rewrite !NativeCxxLogic.fetch_there by (cbn [member root]; lia).
      exact (NativeCxxLogic.fetch_member _ _ F_constant _ (V_wide 0) Read eq_refl). }
    { reflexivity. } { reflexivity. }
    expose_source.

    eapply pass_peek; [exact (NativeCxxLogic.fetch_here _ _ _ [PField F_constant] _)|reflexivity|].
    expose_source. eapply pass_write; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity| |].
    { unfold assign. cbn [tick born memory next s0 root member at_cell].
      rewrite NativeCxxHeapLogic.lookup_cons_eq. reflexivity. }
    rewrite NativeUnrTableTree.update_cons_eq. expose_source.
    apply pass_order. intro argument. cbv beta. binary_arguments.
    expose_source. eapply pass_load.
    { cbn [tick memory]. rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell]; lia).
      exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
    { reflexivity. } { reflexivity. }
    expose_source. rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind x) Small)).
    lazymatch goal with |- @passage_in _ _ _ (Running (Invoke _ ?args _) _ ?s) _ =>
      change args with [RLoc (NativeCxxValue.member (at_cell (S n)) F_constant); RVal (V_wide x)]
    end.

    call_number 424%positive. expose_source.
    eapply pass_peek; [exact (NativeCxxLogic.fetch_here _ _ _ [PField F_constant] _)|reflexivity|].
    expose_source. rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind x) Small)).
    apply pass_begin. expose_source.

    apply pass_order. intro digit. cbv beta. triple_arguments.
    expose_source.

    eapply pass_load.
    { cbn [tick born memory next s0].
      rewrite NativeCxxLogic.fetch_there by (cbn [member root at_cell]; lia).
      exact (NativeCxxLogic.fetch_here _ _ _ [PField F_constant] _). }
    { reflexivity. } { reflexivity. }
    expose_source. eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
    expose_source. eapply pass_peek.
    { cbn [tick born memory next s0]. rewrite NativeCxxLogic.fetch_there by (cbn [member root at_cell]; lia).
      exact (NativeCxxLogic.fetch_here _ _ _ [PField F_constant] _). }
    { reflexivity. }
    expose_source.

    change (NativeCxxInteger.convert (KI 128) 0) with 0%Z.
    rewrite Z.add_0_l, (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind x) Small)).
    eapply pass_write.
    { cbn [tick born memory next s0 root at_cell member].
      rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell]; lia).
      exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
    { reflexivity. }
    { unfold assign. cbn [tick born memory next s0 root member at_cell].
      rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
      rewrite NativeCxxHeapLogic.lookup_cons_eq. reflexivity. }
    rewrite NativeUnrTableTree.update_cons_ne by lia. rewrite NativeUnrTableTree.update_cons_eq.
    expose_source.

    apply pass_leave. expose_source. step_control.
    rewrite (proj2 (NativeKernelLinear.wide_in_kind x) Small). expose_source.

    assert (Move : Marks.given_here NativeUnrRun.kernel_marks division_scope "constraint" = false)
      by (vm_compute; reflexivity).
    rewrite Move. expose_source.
    eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
    expose_source. apply pass_leave. expose_source. apply pass_leave.
    expose_source. step_control. apply resting.
Qed.

Lemma finish_one : forall E M n p ix coeff extra x,
  NativeCxxLogic.below n M -> fetch M p = Some (enc_expression [(ix,coeff)] 0) ->
  fits_index ix -> fits_wide coeff -> coeff <> 0%Z ->
  fetch M extra = Some (V_wide x) -> fits_wide x ->
  @passage_in Coefficients E [(S (S n),0,entry_need)] (Running (run_entry 463 [RLoc p;RLoc extra]) [] (State M n))
    (Stopped (NativeUnrTableStack.returned (State M (fst (finish_result E n ix coeff x)))
      (snd (finish_result E n ix coeff x)))).
Proof. intros. exact (finish_argument E M n p ix coeff (RLoc extra) x H H0 H1 H2 H3 H4 H5). Qed.

Definition argument_code a p extra := [RLoc (at_cell a); RLoc p; extra].
Definition insert_constraint (cs : list value) := [Append (RClass C_LinearConstraint) (S (List.length cs))].
Definition constrain_result E M n a h cs g ix coeff x :=
  let nr := S (S (S (S n))) in
  let d := S (S (S (S (S nr)))) in
  match serve E nr 0 entry_need with
  | Some err => ([],State M (S nr),Thrown err)
  | None =>
      let qs := [(d,0,insert_constraint cs)] in
      match serve E d 0 (insert_constraint cs) with
      | Some err => (qs,State M (S d),Thrown err)
      | None =>
          let more := around h (cs ++ [finished_value ix coeff x]) in
          (qs,State (update a (Cell (S g) more) M) (S d), Normal (accepted VUnit))
      end
  end.

Lemma constrain_one : forall E M n a h cs g p ix coeff extra x,
  NativeCxxLogic.below n M -> lookup a M = Some (Cell g (around h cs)) ->
  fetch M p = Some (enc_expression [(ix,coeff)] 0) ->
  fits_index ix -> fits_wide coeff -> coeff <> 0%Z ->
  NativeCxxLogic.gives M extra (V_wide x) -> fits_wide x ->
  let res := constrain_result E M n a h cs g ix coeff x in
  @passage_in Coefficients E ((S (S (S (S n))),0,entry_need)::fst (fst res))
   (Running (run_entry 459 (argument_code a p extra)) [] (State M n))
   (Stopped (NativeUnrTableStack.returned (snd (fst res)) (snd res))).
Proof.
  intros * Low Old Read Fit Wide Nonzero Extra Small res.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Read Low) as P.
  pose proof (Low _ _ Old) as A.
  set (M1 := (n,Cell 0 (V_wide x))::M).
  assert (Read1 : fetch M1 p = Some (enc_expression [(ix,coeff)] 0)).
  { unfold M1. now rewrite NativeCxxLogic.fetch_there by lia. }
  assert (Low1 : NativeCxxLogic.below (S (S n)) M1).
  { unfold M1. apply NativeCxxLogic.below_cons; [eapply NativeCxxLogic.below_later; [exact Low|lia]|lia]. }
  pose proof (finish_argument E M1 (S (S n)) p ix coeff (RVal (V_wide x)) x Low1 Read1 Fit Wide Nonzero
    eq_refl Small) as Finish.
  source_body.
  expose_source. eapply pass_peek; [exact Read|reflexivity|].
  destruct extra as [v|q|q]; cbn [NativeCxxLogic.gives] in Extra; [subst v | | contradiction].
  2: expose_source; eapply pass_load; [exact Extra|reflexivity|reflexivity|].
  all: expose_source; rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind x) Small)).
  all: apply pass_begin; expose_source; apply pass_order; intro order; cbv beta; binary_arguments; expose_source.

  all: eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
  all: expose_source; rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind x) Small)).
  all: lazymatch goal with |- @passage_in _ _ _ (Running (Invoke ?j _ _) _ _) _ =>
    change j with 463%positive end.
  all: eapply (passage_join E [(S (S (S (S n))),0,entry_need)] _ _ _ _
    (passage_call E 463 [RLoc p;RVal (V_wide x)] _ _ (State M1 (S (S n))) _ _ _
      ltac:(vm_compute; reflexivity) Finish)).
  all: unfold res,constrain_result,finish_result;
    destruct (serve E (S (S (S (S n)))) 0 entry_need) as [err|] eqn:Serve;
    cbn [fst snd ends].
  all: try solve [apply pass_drop; refine (crossing _ _ (Action Unwind) _ _ [] _ _ (resting _ _));
      [exact I|intros; reflexivity]].
  all: expose_source; apply pass_begin; expose_source.
  all: eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
  all: expose_source.

  all: eapply pass_peek.
  1,4: unfold M1; cbn [born memory next]; rewrite !NativeCxxLogic.fetch_there by (cbn [member root at_cell]; lia);
    exact (NativeCxxLogic.fetch_member _ _ F_system_ _ _
      (NativeCxxHeapLogic.fetch_cell _ _ _ _ Old) eq_refl).
  1,3: reflexivity.
  all: expose_source.

  all: do 2 (eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|];
    expose_source).

  all: eapply pass_part; [exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)|reflexivity|].
  all: expose_source.

  all: lazymatch goal with |- @passage_in _ _ _ (Running ?cmd _ _) _ =>
    lazymatch cmd with context [Marks.table_here _ ?sc _] => change sc with division_scope end
  end.
  all: assert (Vector : Marks.table_here NativeUnrRun.kernel_marks division_scope
       (EMember (EId "system_" []) "constraints") = false) by (vm_compute; reflexivity).
  all: rewrite Vector; expose_source.
  all: eapply pass_inside_load with (v:= VVec (RClass C_LinearConstraint) cs);
    [unfold M1; cbn [born memory next]; rewrite !NativeCxxLogic.fetch_there by (cbn [member root at_cell]; lia);
     exact (NativeCxxLogic.fetch_member _ _ F_constraints _ _
        (NativeCxxLogic.fetch_member _ _ F_system_ _ _ (NativeCxxHeapLogic.fetch_cell _ _ _ _ Old) eq_refl) eq_refl)
    |reflexivity|discriminate|].
  all: expose_source.

  all: destruct (serve E (S (S (S (S (S (S (S (S (S n))))))))) 0 (insert_constraint cs)) as [err|] eqn:Serve2;
    cbn [snd fst]; refine (pass_acquire E _ _ _ _ [] _ _); cbn [born next];
    change [Append (RClass C_LinearConstraint) (S (List.length cs))] with (insert_constraint cs);
    rewrite Serve2.
  all: try solve [apply pass_drop; apply pass_drop;
      refine (crossing _ _ (Action Unwind) _ _ [] _ _ (resting _ _)); [exact I|intros; reflexivity]].
  all: expose_source.

  all: eapply pass_load with (v:=finished_value ix coeff x);
    [unfold fetch; cbn [tick born memory next root extend at_cell];
      rewrite NativeCxxHeapLogic.lookup_cons_eq; reflexivity|reflexivity|reflexivity|].
  all: expose_source.

  all: eapply pass_write; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|
    unfold assign; cbn [tick born memory next root extend at_cell];
      rewrite NativeCxxHeapLogic.lookup_cons_eq; reflexivity|].
  all: rewrite NativeUnrTableTree.update_cons_eq; expose_source.
  all: eapply pass_write;
    [unfold M1; cbn [memory]; rewrite !NativeCxxLogic.fetch_there by (cbn [member root at_cell]; lia);
      exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Old)|reflexivity|
     unfold M1,assign; cbn [tick born memory next root member at_cell];
       rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia; rewrite Old; reflexivity|].
  all: unfold M1; rewrite !NativeUnrTableTree.update_cons_ne by lia.
  all: expose_source; apply pass_leave; expose_source; apply pass_leave.
  all: expose_source; step_control; apply resting.
Qed.

(* Record the two actual constrain entries, including the case
   where an exception from the first prevents the second. *)
Definition reads_row E ix coeff ns r :=
  exists M n a h cs g p extra x,
    let res := constrain_result E M n a h cs g ix coeff x in
    NativeCxxLogic.below n M /\ lookup a M = Some (Cell g (around h cs)) /\
    NativeCxxLogic.gives M extra (V_wide x) /\ fits_wide x /\
    fetch M p = Some (enc_expression [(ix,coeff)] 0) /\
    ns = (S (S (S (S n))),0,entry_need)::fst (fst res) /\ r = snd res /\
    @table_path_in Coefficients E 459 (argument_code a p extra) (State M n) ns (snd (fst res)) r.

Definition reads_bounds E ix ns r :=
  (reads_row E ix (-1) ns r /\ exists err, r = Thrown err) \/
  (exists low high, ns = low ++ high /\
     reads_row E ix (-1) low (Normal (accepted VUnit)) /\ reads_row E ix 1 high r).

Lemma constrain_text : forall E M n a h cs g p ix coeff extra x,
  NativeCxxLogic.below n M -> lookup a M = Some (Cell g (around h cs)) ->
  fetch M p = Some (enc_expression [(ix,coeff)] 0) ->
  fits_index ix -> fits_wide coeff -> coeff <> 0%Z ->
  NativeCxxLogic.gives M extra (V_wide x) -> fits_wide x ->
  exists ns u r, completed a h M n u /\
    (r = Normal (accepted VUnit) \/ exists err, r = Thrown err) /\
    @table_path_in Coefficients E 459 (argument_code a p extra) (State M n) ns u r /\ reads_row E ix coeff ns r.
Proof.
  intros * Low Old Read Fit Wide Nonzero Extra Small.
  pose proof (constrain_one E M n a h cs g p ix coeff extra x
     Low Old Read Fit Wide Nonzero Extra Small) as Passage.
  cbv zeta in Passage.
  set (res := constrain_result E M n a h cs g ix coeff x) in *.
  exists ((S (S (S (S n))),0,entry_need)::fst (fst res)),(snd (fst res)),(snd res).
  assert (Done : completed a h M n (snd (fst res)) /\
      (snd res = Normal (accepted VUnit) \/ exists err, snd res = Thrown err)).
  { unfold res,constrain_result. destruct (serve E _ _ _).
    2: destruct (serve E _ _ _).
    all: split; [unfold completed; cbn [snd fst memory next]; do 2 eexists;
      split; [first [reflexivity|symmetry; exact (NativeUnrTableSites.update_same _ _ _ Old)]|lia]|
      first [left; reflexivity|right; eexists; reflexivity]]. }
  split; [exact (proj1 Done)|]. split; [exact (proj2 Done)|].
  assert (Call : @table_path_in Coefficients E 459 (argument_code a p extra) (State M n)
      ((S (S (S (S n))),0,entry_need)::fst (fst res)) (snd (fst res)) (snd res)).
  { intros k K. apply passage_call; [|exact Passage].
    vm_compute. reflexivity. }
  split; [exact Call|]. exists M,n,a,h,cs,g,p,extra,x.
  split; [exact Low|]. split; [exact Old|]. split; [exact Extra|]. split; [exact Small|].
  exact (conj Read (conj eq_refl (conj eq_refl Call))).
Qed.

Definition recorded_body E x (P : list request -> ending rv -> Prop) :=
  exists rs u r, @passage_in Coefficients E rs x (Stopped (NativeUnrTableStack.returned u r)) /\ P rs r.

Lemma recorded_step : forall E x y rs (P : list request -> ending rv -> Prop), @passage_in Coefficients E rs x y ->
  recorded_body E y (fun qs r => P (rs ++ qs) r) -> recorded_body E x P.
Proof.
  intros * Run (qs & u & r & Tail & Seen). exists (rs ++ qs),u,r.
  split; [eapply passage_join; eassumption|exact Seen].
Qed.

Lemma recorded_throw : forall E e M d (P : list request -> ending rv -> Prop), P [] (Thrown e) ->
  recorded_body E (Unwound e [] (State M d)) P.
Proof.
  intros * Seen. exists [],(State M d),(Thrown e). split; [|exact Seen].
  refine (crossing _ _ (Action Unwind) _ _ [] _ _ (resting _ _)); [exact I|intros; reflexivity].
Qed.

Lemma recorded_pop : forall E a e cl M d K P,
  recorded_body E (Unwound e K (State M d)) P ->
  recorded_body E (Unwound e (Automatic a::K) (State ((a,cl)::M) d)) P.
Proof.
  intros * (qs & u & r & Tail & Seen). exists qs,u,r. split; [|exact Seen].
  exact (pass_drop _ _ _ _ _ _ _ _ _ Tail).
Qed.

Lemma recorded_leave : forall E a k cl M d K P,
  recorded_body E (Running k K (State M d)) P ->
  recorded_body E (Running (Leave k) (Automatic a::K) (State ((a,cl)::M) d)) P.
Proof.
  intros * (qs & u & r & Tail & Seen). exists qs,u,r. split; [now apply pass_leave|exact Seen].
Qed.

Lemma recorded_return : forall E v s (P : list request -> ending rv -> Prop), P [] (Normal v) -> recorded_body E (Running (Return v) [] s) P.
Proof.
  intros * Seen. exists [],s,(Normal v). split; [step_control; apply resting|exact Seen].
Qed.

Local Abbreviation power w := (2 ^ Z.of_nat w)%Z.

Section Limits.
Context {mode : path_mode}.
Lemma modulus_observed : forall {D : Type} (asking : nat -> nat -> list need -> list D)
    (writing : bool -> place -> value -> list D) E s ty w sign,
  fetch (memory s) ty = Some (type_value w sign) ->
  NativeKernelLinear.machine_width w -> forall k K,
  @following mode D asking writing E [] (Running (Invoke 429 [RLoc ty] k) K s)
    (Running (k (RVal (V_wide (power w)))) K s).
Proof.
  intros * Read Width k K.
  pose proof (NativeKernelLinear.machine_powers _ Width) as Powers.
  unfold NativeKernelLinear.machine_width in Width.
  nested_call.
  expose_source. eapply (seen_pass_peek asking writing); [exact Read|reflexivity|].
  pose proof (NativeCxxLogic.fetch_member _ _ F_width _ (VInt (KU 16) (Z.of_nat w)) Read eq_refl) as Get.
  expose_source. eapply (seen_pass_load asking writing); [exact Get|reflexivity|reflexivity|]. expose_source.

  assert (Range : NativeCxxInteger.in_kind (KI 128) (power w) = true).
  { apply NativeKernelLinear.wide_in_kind. unfold fits_wide. lia. }
  assert (Shift : NativeCxxInteger.arith BShl (KI 128) 1 (KU 16) (Z.of_nat w) =
    Some (KI 128, power w)).
  { eapply (NativeCxxLogic.arith_shift_left _ _ _ _ _ (KI 32)); [reflexivity|reflexivity| |apply Z.mul_1_l|exact Range].
    apply andb_true_iff. split; [apply Z.leb_le|apply Z.ltb_lt]; lia. }
  rewrite Shift. expose_source.
  rewrite (NativeCxxInteger.convert_in_kind _ _ Range). step_control. apply (seen_resting asking writing).
Qed.

Lemma modulus_passage : forall E s ty w sign, fetch (memory s) ty = Some (type_value w sign) ->
  NativeKernelLinear.machine_width w ->
  @table_path_in mode E 429 [RLoc ty] s [] s (Normal (RVal (V_wide (power w)))).
Proof. exact (modulus_observed (fun a j ns => [(a,j,ns)]) (fun _ _ _ => [])). Qed.

Lemma divide_modulus : forall w, NativeKernelLinear.machine_width w ->
  NativeCxxInteger.arith BDiv (KI 128) (power w) (KI 32) 2 =
    Some (KI 128,(2^(Z.of_nat w-1))%Z).
Proof.
  intros * Width.
  pose proof (NativeKernelLinear.machine_powers _ Width) as Powers.
  pose proof (NativeKernelLinear.half_modulus _ Width) as Half.
  eapply NativeCxxLogic.arith_exact; try reflexivity; try discriminate.
  - apply NativeKernelLinear.wide_in_kind. unfold fits_wide; lia.
  - cbn [NativeCxxLogic.exact_result]. now rewrite Half.
  - apply NativeKernelLinear.wide_in_kind. unfold fits_wide; lia.
Qed.

Lemma minimum_observed : forall {D : Type} (asking : nat -> nat -> list need -> list D)
    (writing : bool -> place -> value -> list D) E s ty w sign,
  fetch (memory s) ty = Some (type_value w sign) ->
  NativeKernelLinear.machine_width w -> forall k K,
  @following mode D asking writing E [] (Running (Invoke 430 [RLoc ty] k) K s)
    (Running (k (RVal (V_wide (Semantics.min_int w sign)))) K s).
Proof.
  intros * Read Width k K.
  pose proof (NativeKernelLinear.machine_powers _ Width) as Powers.
  pose proof (modulus_observed asking writing E s ty w sign Read Width) as Modulus.
  nested_call.
  expose_source. eapply (seen_pass_peek asking writing); [exact Read|reflexivity|].
  pose proof (NativeCxxLogic.fetch_member _ _ F_signedness _
    (VEnum E_Signedness (Z.of_nat (sign_number sign))) Read eq_refl) as Sign.
  expose_source. eapply (seen_pass_load asking writing); [exact Sign|reflexivity|reflexivity|].
  destruct sign; expose_source.

  2: step_control; apply (seen_resting asking writing).
  lazymatch goal with |- @following _ _ _ _ _ _ (Running (Invoke ?j _ _) _ _) _ => change j with 429%positive end.
  eapply (seen_passage_join asking writing E [] _ _ [] _ (Modulus _ _)). cbn [ends].
  expose_source.

  rewrite (divide_modulus _ Width). expose_source.

  assert (Range : NativeCxxInteger.in_kind (KI 128) (- (2^(Z.of_nat w-1))) = true).
  { apply NativeKernelLinear.wide_in_kind. unfold fits_wide; lia. }
  unfold NativeCxxInteger.negate.
  change (NativeCxxInteger.promote (KI 128)) with (Some (KI 128)).
  cbv beta iota. rewrite (NativeCxxInteger.represent_in_kind _ _ Range).
  expose_source. rewrite (NativeCxxInteger.convert_in_kind _ _ Range).
  step_control. apply (seen_resting asking writing).
Qed.

Lemma minimum_passage : forall E s ty w sign, fetch (memory s) ty = Some (type_value w sign) ->
  NativeKernelLinear.machine_width w ->
  @table_path_in mode E 430 [RLoc ty] s [] s (Normal (RVal (V_wide (Semantics.min_int w sign)))).
Proof. exact (minimum_observed (fun a j ns => [(a,j,ns)]) (fun _ _ _ => [])). Qed.

Lemma maximum_passage : forall E s ty w sign, fetch (memory s) ty = Some (type_value w sign) ->
  NativeKernelLinear.machine_width w ->
  @table_path_in mode E 431 [RLoc ty] s [] s (Normal (RVal (V_wide (Semantics.max_int w sign)))).
Proof.
  intros * Read Width k K.
  pose proof (NativeKernelLinear.machine_powers _ Width) as Powers.
  pose proof (modulus_passage E s ty w sign Read Width) as Modulus.
  nested_call.
  expose_source. eapply pass_peek; [exact Read|reflexivity|].
  pose proof (NativeCxxLogic.fetch_member _ _ F_signedness _
    (VEnum E_Signedness (Z.of_nat (sign_number sign))) Read eq_refl) as Sign.
  expose_source. eapply pass_load; [exact Sign|reflexivity|reflexivity|].
  destruct sign; expose_source.
  all: lazymatch goal with |- @passage_in _ _ _ (Running (Invoke ?j _ _) _ _) _ => change j with 429%positive end.
  all: eapply (passage_join E [] _ _ [] _ (Modulus _ _)); cbn [ends]; expose_source.
  1: rewrite (divide_modulus _ Width); expose_source.

  all: lazymatch goal with |- context [NativeCxxInteger.arith BSub (KI 128) ?z (KI 32) 1] =>
    assert (Range : NativeCxxInteger.in_kind (KI 128) (z-1) = true)
      by (apply NativeKernelLinear.wide_in_kind; unfold fits_wide; lia);
    assert (Subtract : NativeCxxInteger.arith BSub (KI 128) z (KI 32) 1 = Some (KI 128,(z-1)%Z))
      by (eapply NativeCxxLogic.arith_exact; try reflexivity; try discriminate;
          [apply NativeKernelLinear.wide_in_kind; unfold fits_wide; lia|exact Range]);
    rewrite Subtract; expose_source; rewrite (NativeCxxInteger.convert_in_kind _ _ Range)
  end.
  all: step_control; apply resting.
Qed.

Lemma multiply_width : forall width E M n a z,
  NativeCxxLogic.below n M -> lookup a M = Some (Cell 0 (V_wide 0)) ->
  fits_wide z -> fits_wide (z * -1) ->
  @table_path_in mode E 425 [RVal (V_wide z);RVal (VInt (KI width) (-1));RLoc (at_cell a)]
    (State M n) [] (State (update a (Cell 0 (V_wide (z * -1))) M) (S (S (S n))))
    (Normal (RVal (VBool true))).
Proof.
  intros * Low Old Fit Result k K.
  pose proof (Low _ _ Old) as A.
  pose proof (proj2 (NativeKernelLinear.wide_in_kind z) Fit) as Wide.
  pose proof (proj2 (NativeKernelLinear.wide_in_kind (z * -1)) Result) as Safe.
  nested_call.
  expose_source. rewrite (NativeCxxInteger.convert_in_kind _ _ Wide). apply pass_begin.
  expose_source. change (NativeCxxInteger.convert (KI 128) (-1)) with (-1)%Z. apply pass_begin.
  expose_source. eapply pass_peek.
  { cbn [memory born next]. rewrite !NativeCxxLogic.fetch_there by (cbn [root at_cell]; lia).
    exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Old). }
  { reflexivity. }
  expose_source. apply pass_order. intro digit. cbv beta. triple_arguments.
  expose_source. eapply pass_load.
  { cbn [tick born memory next]. rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell]; lia).
    exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
  { reflexivity. } { reflexivity. }
  expose_source. eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
  expose_source. eapply pass_peek.
  { cbn [tick born memory next]. rewrite !NativeCxxLogic.fetch_there by (cbn [root at_cell]; lia).
    exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Old). }
  { reflexivity. }
  expose_source. rewrite (NativeCxxInteger.convert_in_kind _ _ Safe).
  eapply pass_write.
  { cbn [tick born memory next root at_cell].
    rewrite !NativeCxxLogic.fetch_there by (cbn [root at_cell]; lia).
    exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Old). }
  { reflexivity. }
  { unfold assign. cbn [tick born memory next root at_cell].
    rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. rewrite Old. reflexivity. }
  rewrite !NativeUnrTableTree.update_cons_ne by lia. rewrite Safe.
  expose_source. apply pass_leave. expose_source. apply pass_leave.
  expose_source. step_control. apply resting.
Qed.

Lemma multiply_top : forall E M n a z,
  NativeCxxLogic.below n M -> lookup a M = Some (Cell 0 (V_wide 0)) ->
  fits_wide z -> fits_wide (z * -1) ->
  @table_path_in mode E 425 [RVal (V_wide z);RVal (VInt (KI 32) (-1));RLoc (at_cell a)]
    (State M n) [] (State (update a (Cell 0 (V_wide (z * -1))) M) (S (S (S n))))
    (Normal (RVal (VBool true))).
Proof. exact (multiply_width 32). Qed.
End Limits.

Lemma complete_throw : forall E e M d,
  @completed_path_in Coefficients E (Unwound e [] (State M d)).
Proof.
  intros. exists [],(State M d),(Thrown e).
  refine (crossing _ _ (Action Unwind) _ _ [] _ _ (resting _ _)); [exact I|intros; reflexivity].
Qed.

Lemma complete_pop : forall E a e cl M d K,
  @completed_path_in Coefficients E (Unwound e K (State M d)) ->
  @completed_path_in Coefficients E (Unwound e (Automatic a::K) (State ((a,cl)::M) d)).
Proof.
  intros * (qs & u & r & Tail). exists qs,u,r. exact (pass_drop _ _ _ _ _ _ _ _ _ Tail).
Qed.

Lemma complete_leave : forall E a k cl M d K,
  @completed_path_in Coefficients E (Running k K (State M d)) ->
  @completed_path_in Coefficients E (Running (Leave k) (Automatic a::K) (State ((a,cl)::M) d)).
Proof.
  intros * (qs & u & r & Tail). exists qs,u,r. now apply pass_leave.
Qed.

Lemma complete_return : forall E v s, @completed_path_in Coefficients E (Running (Return v) [] s).
Proof.
  intros. exists [],s,(Normal v). step_control. apply resting.
Qed.

Definition negated_reply ix := RVal (VExp (RClass C_Expression) (RClass C_CoreError) true
  (enc_expression [(ix,(-1)%Z)] 0)).

Lemma bound_machine_entry : forall E M n a ty w sign ix,
  NativeCxxLogic.below n M -> fetch M ty = Some (type_value (S w) sign) ->
  Syntax.int_ty_ok (S w) sign = true ->
  let s := active n ix M in
  exists k,
   @passage_in Coefficients E [] (Running (run_entry 455 (terms_args (at_cell a) (at_cell n) ty)) [] s)
      (Running (Invoke 461 [RLoc (at_cell n)] k) [] s) /\
   forall d h g cs, next s <= d -> lookup a M = Some (Cell g (around h cs)) -> root ty <> a -> fits_index ix ->
     recorded_body E (Running (k (negated_reply ix)) [] (State (memory s) d)) (reads_bounds E ix).
Proof.
  intros * Low Ty OK s. eexists. split.
  - unfold s.
    source_body.
    expose_source. eapply pass_peek; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|].
    assert (Read : fetch (memory (active n ix M)) ty = Some (type_value (S w) sign)).
    { cbn [memory]. rewrite NativeCxxLogic.fetch_there; [exact Ty|].
      exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Ty Low)). }
    expose_source. eapply pass_peek; [exact Read|reflexivity|].
    expose_source. eapply (passage_join _ [] _ _ [] _ (machine_passage _ _ _ _ _ _ _ Read OK)).
    expose_source. apply resting.
  - intros d h g cs Time Old Other Fit.
    pose proof (NativeKernelLinearConstraints.type_machine _ _ OK (Nat.neq_succ_0 _)) as Width.
    pose proof (NativeKernelLinearConstraints.bounds_wide _ sign Width) as Bounds.
    pose proof (NativeCxxLogic.fetch_root _ _ _ _ Ty Low) as T.
    pose proof (Low _ _ Old) as A.
    change (S (S (S n)) <= d) in Time.
    set (B := VExp (RClass C_Expression) (RClass C_CoreError) true (enc_expression [(ix,(-1)%Z)] 0)).
    set (M1 := (d,Cell 0 B)::memory s).
    set (d1 := S (S d)).
    set (opposite := extend 0 (at_cell d) PSome).
    assert (Stored : lookup a M1 = Some (Cell g (around h cs))).
    { unfold M1,s. cbn [memory]. rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. exact Old. }
    assert (TypeRead : fetch M1 ty = Some (type_value (S w) sign)).
    { unfold M1,s. cbn [memory]. rewrite !NativeCxxLogic.fetch_there by lia. exact Ty. }
    pose proof (@minimum_passage Coefficients E (State M1 d1) _ _ _ TypeRead Width) as Minimum.
    eapply (recorded_step E _ _ []).
    + expose_source. apply pass_begin. expose_source.
      eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
      expose_source.

      apply pass_order. intro digit. cbv beta.
      lazymatch goal with |- @passage_in _ _ _ (Running (in_any_order ?n ?us ?fn ?k) _ _) _ =>
        let head := eval hnf in us in
        let args := lazymatch head with ?x :: ?tail =>
          let rest := eval hnf in tail in
          lazymatch rest with ?y :: ?endargs => constr:([x;y]) end end in
        change us with args
      end.
      assert (Order : digit mod 2 = 0 \/ digit mod 2 = 1)
        by (pose proof (Nat.mod_upper_bound digit 2 ltac:(discriminate)); lia).
      unfold in_any_order. cbn [map List.length NativeCxxOperands.indexed NativeCxxOperands.ordered].
      destruct Order as [-> | ->]; cbn [NativeCxxOperands.taken_out]; expose_source.

      1: do 2 (eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|];
        expose_source).
      1: eapply pass_part; [exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)|reflexivity|expose_source].
      all: lazymatch goal with |- @passage_in _ _ _ (Running (Invoke ?j _ _) _ _) _ => change j with 430%positive end.
      all: eapply (passage_join _ [] _ _ [] _ (Minimum _ _)); cbn [ends]; expose_source.
      2: do 2 (eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|];
        expose_source).
      2: eapply pass_part; [exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)|reflexivity|expose_source].
      all: eapply pass_peek; [exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Stored)|reflexivity|expose_source].

      all: rewrite (NativeCxxInteger.convert_in_kind _ _
        (proj2 (NativeKernelLinear.wide_in_kind (Semantics.min_int (S w) sign)) ltac:(unfold fits_wide; lia))).
      all: apply resting.
    + assert (Low1 : NativeCxxLogic.below d1 M1).
      { unfold M1,s,d1. cbn [memory].
        apply NativeCxxLogic.below_cons; [|lia].
        apply NativeCxxLogic.below_cons; [eapply NativeCxxLogic.below_later; [exact Low|lia]|lia]. }
      assert (Neg : fetch M1 opposite = Some (enc_expression [(ix,(-1)%Z)] 0)).
      { unfold fetch, M1, opposite. cbn [root extend at_cell].
        rewrite NativeCxxHeapLogic.lookup_cons_eq. reflexivity. }
      destruct (constrain_text E M1 d1 a h cs g opposite ix (-1) (RVal (V_wide (Semantics.min_int (S w) sign)))
        (Semantics.min_int (S w) sign) Low1 Stored Neg Fit
        ltac:(unfold fits_wide; lia) ltac:(discriminate) eq_refl ltac:(unfold fits_wide; lia))
        as (rs & [N e] & r & (g' & cs' & Changed & Later) & Outcome & Invoke & Lower).
      eapply recorded_step; [exact (Invoke _ _)|].
      cbn [memory next] in Changed, Later. subst N.
      unfold M1,s in *. cbn [memory] in *.
      rewrite !NativeUnrTableTree.update_cons_ne by lia.
      destruct Outcome as [->|(err & ->)]; cbn [ends].
      2: { apply recorded_pop. apply recorded_throw. cbn [app].
           rewrite app_nil_r. left. split; [exact Lower|eexists; reflexivity]. }
      set (N := update a (Cell g' (around h cs')) M).
      set (M2 := (d,Cell 0 B)::(n,Cell 1 (enc_expression [(ix,1%Z)] 0))::N).
      set (M3 := (S e,Cell 0 (V_wide 0))::M2).
      set (d3 := S (S (S e))).
      assert (Ty3 : fetch M3 ty = Some (type_value (S w) sign)).
      { unfold M3, M2, N, d1 in *. rewrite !NativeCxxLogic.fetch_there by lia.
        unfold fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Other. exact Ty. }
      pose proof (@maximum_passage Coefficients E (State M3 d3) _ _ _ Ty3 Width) as Maximum.
      eapply (recorded_step E _ _ []).
      * expose_source. apply pass_begin. expose_source.
        eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
        expose_source. apply pass_leave. expose_source.

        change (NativeCxxInteger.convert (KI 128) 0) with 0%Z.
        apply pass_begin. expose_source.

        apply pass_order. intro digit. cbv beta.
        lazymatch goal with |- @passage_in _ _ _ (Running (in_any_order ?n ?us ?fn ?k) _ _) _ =>
          let head := eval hnf in us in
          let args := lazymatch head with ?x :: ?tail =>
            let rest := eval hnf in tail in
            lazymatch rest with ?y :: ?rest' =>
              let last := eval hnf in rest' in
              lazymatch last with ?z :: ?endargs => constr:([x;y;z]) end end end in
          change us with args
        end.
        assert (One : digit mod 3 = 0 \/ digit mod 3 = 1 \/ digit mod 3 = 2)
          by (pose proof (Nat.mod_upper_bound digit 3 ltac:(discriminate)); lia).
        assert (Two : digit / 3 mod 2 = 0 \/ digit / 3 mod 2 = 1)
          by (pose proof (Nat.mod_upper_bound (digit/3) 2 ltac:(discriminate)); lia).
        unfold in_any_order. cbn [map List.length NativeCxxOperands.indexed NativeCxxOperands.ordered].
        destruct One as [-> | [-> | ->]]; cbn [NativeCxxOperands.taken_out];
          destruct Two as [-> | ->]; cbn [NativeCxxOperands.taken_out]; expose_source.
        all: lazymatch goal with |- @passage_in _ _ _ (Running (Invoke ?j _ _) _ _) _ => change j with 431%positive end.
        all: eapply (passage_join _ [] _ _ [] _ (Maximum _ _)); cbn [ends]; expose_source.

        all: rewrite (NativeCxxInteger.convert_in_kind _ _
          (proj2 (NativeKernelLinear.wide_in_kind (Semantics.max_int (S w) sign)) ltac:(unfold fits_wide; lia))).
        all: apply resting.
      * assert (Low3 : NativeCxxLogic.below d3 M3).
        { unfold M3, M2, N, d3. unfold d1 in Later.
          do 3 (apply NativeCxxLogic.below_cons; [|lia]).
          apply NativeCxxHeapLogic.below_update. eapply NativeCxxLogic.below_later; [exact Low|lia]. }
        set (z := Semantics.max_int (S w) sign).
        assert (Wide : fits_wide z) by (unfold fits_wide,z; lia).
        assert (Safe : fits_wide (z * -1)) by (unfold fits_wide,z; lia).
        eapply recorded_step; [exact (multiply_width 128 E M3 d3 (S e) z Low3
          (NativeCxxHeapLogic.lookup_cons_eq _ _ _) Wide Safe _ _)|].
        cbn [ends].
        unfold M3. rewrite NativeUnrTableTree.update_cons_eq.
        set (M4 := (S e, Cell 0 (V_wide (z * -1))) :: M2).
        set (d4 := S (S (S d3))).
        assert (Low4 : NativeCxxLogic.below d4 M4).
        { unfold M4, M2, N, d4, d3. unfold d1 in Later.
          do 3 (apply NativeCxxLogic.below_cons; [|lia]).
          apply NativeCxxHeapLogic.below_update. eapply NativeCxxLogic.below_later; [exact Low|lia]. }
        assert (Old4 : lookup a M4 = Some (Cell g' (around h cs'))).
        { unfold M4,M2,N. unfold d1 in Later.
          rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia.
          exact (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Old). }
        assert (Positive : fetch M4 (at_cell n) = Some (enc_expression [(ix,1%Z)] 0)).
        { unfold M4,M2. unfold d1 in Later.
          rewrite !NativeCxxLogic.fetch_there by (cbn [root at_cell]; lia).
          exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
        eapply (recorded_step E _ _ []).
        -- expose_source. apply pass_order. intro argument. cbv beta. binary_arguments.
           expose_source. eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
           expose_source. rewrite (NativeCxxInteger.convert_in_kind _ _
             (proj2 (NativeKernelLinear.wide_in_kind (z * -1)) Safe)).
           eapply pass_peek; [exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Old4)|reflexivity|].
           expose_source. apply resting.
        -- destruct (constrain_text E M4 (S d4) a h cs' g' (at_cell n) ix 1 (RVal (V_wide (z * -1)))
             (z * -1) (NativeCxxLogic.below_later _ _ _ Low4 (Nat.le_succ_diag_r _)) Old4 Positive Fit ltac:(unfold fits_wide; lia)
             ltac:(discriminate) eq_refl Safe)
             as (qs & [Q b] & v & (g'' & cs'' & Eq & _) & Out & Call & Upper).
           eapply recorded_step; [exact (Call _ _)|].
           cbn [memory] in Eq. subst Q. unfold M4,M2.
           unfold d1 in Later.
           rewrite !NativeUnrTableTree.update_cons_ne by lia.
           destruct Out as [->|(err & ->)]; cbn [ends].
           2: apply recorded_pop; apply recorded_pop; apply recorded_throw.
           apply recorded_leave. apply recorded_leave. apply recorded_return.
           all: cbn [app]; rewrite app_nil_r; right; exists rs,qs; exact (conj eq_refl (conj Lower Upper)).
Qed.
