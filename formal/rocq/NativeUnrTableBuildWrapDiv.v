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
From CppL Require NativeUnrTableIndexGuard NativeKernelTypes NativeKernelLinearStatic LinearCanonical Semantics NativeKernelLinearWrap NativeKernelLinearState Linear Normalize NativeUnrTablePathGuard NativeKernelLinearTranslation NativeKernelCheckRefinement NativeKernelLinearConstraints NativeUnrTablePathRecurse NativeUnrBufferFuel.
From CppL Require Import NativeUnrTableRegistrationInput.
From CppL Require Import NativeUnrTableScaleMultiply NativeUnrTableScaleProduct NativeUnrTableScaleText NativeUnrTableSubtractRange.
From CppL Require Import NativeUnrTableBuildWrapTools NativeUnrTableSubtractLoop.
From CppL Require Import NativeUnrTableBuildWrapRow NativeUnrTableBuildWrapProduct NativeUnrTableBuildWrapSums.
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
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry NativeUnrMarks.given_here.
Local Abbreviation converted x := (NativeCxxInteger.convert (KI 128) x).
Local Abbreviation fits x := (NativeCxxInteger.in_kind (KI 128) x).
Local Abbreviation power w := (2 ^ Z.of_nat w)%Z.
Local Abbreviation run_entry := NativeUnrRun.kernel_enter.
Local Abbreviation run_open := NativeUnrRun.kernel_open.

(* At a terminal call, a physical client path and the checked ordinary
   semantics have the same outcome. This lets the long-division loop
   keep just scalar types while using its existing arithmetic proof. *)
Lemma common_stop : forall E x es z,
  client_trace E x es z -> forall P o, leads E run_entry run_open P x (Stopped o) ->
  exists Q, leads E run_entry run_open Q z (Stopped o).
Proof.
  intros * Run. induction Run as [x | x e y fs z Plain Step Run IH].
  - intros P o End. now exists P.
  - intros P o End. inversion End as [|? ? ? _ All]; subst.
    + discriminate (Step 0).
    + exact (IH _ _ (All 0 e y (Step 0))).
Qed.

Lemma checked_answer : forall E j args depth s t r v u,
  kernel (NativeUnrRun.choosing_as E) j args depth s = Some (NativeUnrTableStack.returned t r) ->
  table_path E j args s [] u (Normal v) -> t = u /\ r = Normal v.
Proof.
  intros * Eval Steps.
  pose proof (evaluated_report E j args depth s t r Eval Return []) as Goal.
  assert (End : leads E run_entry run_open (fun _ => True) (Running (Invoke j args Return) [] s)
      (Stopped (NativeUnrTableStack.returned t r))).
  { eapply leads_trans; [exact Goal| |intros; exact I].
    destruct r; eapply leads_one with (P:=fun _ => True); [intro;reflexivity|exact I|intro;reflexivity|exact I]. }
  destruct (Steps Return [] (turn E)) as (es & Run & _).
  replace (NativeCxxOrderBridge.turning E (turn E)) with E in Run by (destruct E; reflexivity).
  assert (Last : client_trace E (ends Return [] u (Normal v)) [Action Control] (Stopped (Returned u v))).
  { econstructor; [exact (conj eq_refl (fun _ _ => conj I eq_refl))|intro; reflexivity|constructor]. }
  destruct (common_stop _ _ _ _ Run _ _ End) as [P Next].
  destruct (common_stop _ _ _ _ Last _ _ Next) as [Q Final].
  pose proof (stopped_leads _ _ _ _ _ _ Final) as Eq. destruct r; [injection Eq as -> ->; now split|discriminate Eq].
Qed.

Definition unsigned_wide x := VInt (KU 128) x.
Definition mag_cell n := LObj (RInt (KU 128)) (at_cell n).
Definition mag_env n q :=
  [("bit",LObj (RInt (KI 32)) (at_cell (S (S n))));
   ("rest",LRef (RInt (KU 128)) (at_cell (S q))); ("quotient",LRef (RInt (KU 128)) (at_cell q));
   ("denominator",mag_cell (S n)); ("numerator",mag_cell n)].
Definition mag_scope := Eval vm_compute in match kernel_function 497 with
  | Some f => scope_of f | _ => division_scope end.
Definition mag_body := Eval vm_compute in match kernel_function 497 with
  | Some f => match fn_body f with
    | Some (SBlock (SSeq _ (SSeq _ (SSeq _ (SFor _ _ _ a))))) => a
    | _ => SSkip end
  | None => SSkip end.
Definition mag_eval env :=
  NativeUnrSource.eval kernel_names kernel_global kernel_layout kernel_tables kernel_marks mag_scope env.
Definition mag_turn n q :=
  let env := mag_env n q in
  let body := NativeUnrSource.exec_stmt kernel_names kernel_global kernel_layout kernel_tables kernel_marks
       mag_scope (ByValue RUnit) None env mag_body (fun _ => done CNext) in
  mag_eval env (EBin BGe (EId "bit" []) (EInt 0 SufNone)) (fun r =>
    NativeUnrSource.truth (casts kernel_tables) r (fun go =>
    if go then body (fun ctl => match ctl with
       | CBreak => Turn (Some CNext)
       | CReturn v => Turn (Some (CReturn v))
       | _ => mag_eval env (EUn UPreDec (EId "bit" [])) (fun _ => Turn None)
       end)
    else Turn (Some CNext))).
Definition mag_pair (n : nat) x y M :=
  (S n,Cell 0 (unsigned_wide y))::(n,Cell 0 (unsigned_wide x))::M.
Definition bit_memory n q bit x y u v M :=
  (S (S n),Cell 0 (VInt (KI 32) bit))::mag_pair n x y (mag_pair q u v M).
Module MagnitudeSteps.
Ltac bit_get :=
  cbn [tick born memory next root at_cell]; try unfold bit_memory; try unfold mag_pair;
  repeat first [exact (NativeCxxLogic.fetch_here _ _ _ [] _)
               |rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell]; lia)].
Ltac mag_read := expose_source; eapply pass_load; [bit_get|reflexivity|reflexivity|].
Ltac mag_peek := expose_source; eapply pass_peek; [bit_get|reflexivity|].
Ltac bit_put :=
  cbn [tick born memory next root at_cell]; try unfold bit_memory; try unfold mag_pair;
  repeat first [solve [apply NativeCxxLogic.assign_here; reflexivity]
               |apply NativeCxxLogic.assign_there; [cbn [root at_cell]; lia|]].
Ltac mag_store := mag_peek; expose_source; eapply pass_write; [bit_get|reflexivity|bit_put|].
End MagnitudeSteps.
Import MagnitudeSteps.

Lemma scalar_segment : forall E x y c (finish : Z -> Z -> nat -> config),
  passage E [] x y ->
  (exists a b d, c <= d /\ passage E [] y (finish a b d)) ->
  exists a b d, c <= d /\ passage E [] x (finish a b d).
Proof.
  intros * First (a & b & d & Later & Last). exists a,b,d.
  exact (conj Later (passage_join _ [] _ _ [] _ First Last)).
Qed.

Lemma mag_advance : forall E M n q bit x y u v k K c,
  let code := mag_turn n q in let F := Turns code k::K in
  S q < n -> (0 <= bit < 128)%Z ->
  exists a b d, c <= d /\ passage E []
    (Running code F (State (bit_memory n q bit x y u v M) c))
    (Running code F (State (bit_memory n q (bit-1) x y a b M) d)).
Proof.
  intros * Before Range.
  assert (Signed : NativeCxxInteger.in_kind (KI 32) bit = true)
    by (apply NativeCxxLogic.in_range; change (-2147483648 <= bit <= 2147483647)%Z; lia).
  assert (Count : NativeCxxInteger.shift_count (KU 128) bit = true)
    by (apply andb_true_iff; split; [apply Z.leb_le|apply Z.ltb_lt]; lia).
  assert (Previous : NativeCxxInteger.in_kind (KI 32) (bit-1) = true)
    by (apply NativeCxxLogic.in_range; change (-2147483648 <= bit-1 <= 2147483647)%Z; lia).
  assert (Dec : NativeCxxInteger.arith BSub (KI 32) bit (KI 32) 1 = Some (KI 32,(bit-1)%Z)).
  { eapply NativeCxxLogic.arith_exact; [reflexivity|exact Signed|reflexivity|reflexivity|exact Previous|discriminate]. }
  eapply scalar_segment with (finish:=fun a b d =>
      Running code F (State (bit_memory n q (bit-1) x y a b M) d)).
  { mag_read. expose_source.
    change (Z.max 32 32) with 32%Z.
    rewrite (NativeCxxInteger.convert_in_kind _ _ Signed), (NativeCxxInteger.convert_in_kind (KI 32) 0 eq_refl), (proj2 (Z.leb_le 0 bit) (proj1 Range)).
    expose_source. eapply two_inputs.
    - intros h J. expose_source. apply NativeUnrTableIndexGuard.pass_remember. mag_read. expose_source.
      apply NativeUnrTableIndexGuard.pass_unchanged; [reflexivity|]. apply resting.
    - intros h J. expose_source. apply NativeUnrTableIndexGuard.pass_remember. mag_read. mag_read.
      expose_source. unfold NativeCxxInteger.arith.
      change (NativeCxxInteger.promote (KU 128)) with (Some (KU 128)).
      change (NativeCxxInteger.promote (KI 32)) with (Some (KI 32)).
      cbv beta iota. rewrite Count. expose_source.
      apply NativeUnrTableIndexGuard.pass_unchanged; [reflexivity|]. apply resting.
    - expose_source. mag_store. mag_read. mag_read. expose_source. apply resting. }
  lazymatch goal with |- context [Z.leb ?a ?b] => destruct (Z.leb a b) end.
  all: eexists _, _, (S c); split; [lia|].
  1: (mag_read; mag_read; mag_store;
    mag_read; expose_source;
    change (NativeCxxInteger.arith BShl (KU 128) 1 (KI 32) bit) with
      (if NativeCxxInteger.shift_count (KU 128) bit then
        Some (KU 128, NativeCxxInteger.convert (KU 128) (Z.shiftl 1 bit)) else None);
    rewrite Count; mag_read; mag_store).
  all: mag_read; expose_source; rewrite Dec; mag_peek; expose_source;
    rewrite (NativeCxxInteger.convert_in_kind _ _ Previous);
    eapply pass_write; [bit_get|reflexivity|bit_put|]; expose_source; step_control; apply resting.
Qed.

Lemma mag_digits : forall E M n q x y k K,
  S q < n -> forall digits u v c, digits <= 128 ->
  let code := mag_turn n q in let F := Turns code k::K in
  exists a b d, c <= d /\ passage E []
    (Running code F (State (bit_memory n q (Z.of_nat digits-1) x y u v M) c))
    (Running (k CNext) K (State (bit_memory n q (-1) x y a b M) d)).
Proof.
  intros * Before digits. induction digits as [|m IH]; intros u v c Count code F.
  - exists u,v,c. split; [lia|]. mag_read. expose_source. step_control. apply resting.
  - destruct (mag_advance E M n q (Z.of_nat (S m)-1) x y u v k K c Before ltac:(lia))
      as (a & b & d & Later & Step).
    replace (Z.of_nat (S m)-1-1)%Z with (Z.of_nat m-1)%Z in Step by lia.
    destruct (IH a b d ltac:(lia)) as (j & t & f & Done & Last).
    exists j,t,f. split; [lia|exact (passage_join _ [] _ _ [] _ Step Last)].
Qed.
