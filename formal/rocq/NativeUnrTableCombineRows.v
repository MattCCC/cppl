(* One accepted multiplier of Checker::contradiction. The terms and the
   constant advance the very same checked combination prefix. *)
From Stdlib Require Import Sorting.Sorted List String Bool ZArith Arith Lia Sorting.Permutation.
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
  NativeUnrTableSubtractBridge NativeUnrTableClientPath NativeUnrTableRegistrationConstrain.
From CppL Require Import NativeUnrTableSubtractReference NativeUnrTableSubtractDispatch NativeUnrTableRangeSteps NativeUnrTableSubtractResult
  NativeUnrTableSubtractLoop NativeUnrTableCoefficients NativeUnrTableCombination NativeUnrTableAccumulate NativeUnrTableConstant NativeUnrTableSumExit.
From CppL Require Import NativeKernelCertificate NativeArithmeticCertificate Certificate.
Import BodySteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.

Local Abbreviation kernel_marks := NativeUnrRun.kernel_marks.

Definition indexed_sum M a g rs c j :=
  (S (S a),Cell 0 (VInt (KU 64) (Z.of_nat j))) :: sum_heap M a g rs c.
Definition iteration_scope pos ix ty a sum this kind q m :=
  constant_scope pos ix (S a) ty a sum this kind q m.
Definition combine_row env ret := combine_run sum_kind None env inner_loop constant_command ret.
Definition combined act ms j rs c := exists out,
  checked_combination act (firstn j ms) [] 0 = Some (out,c) /\ tabulates rs out /\
  NativeKernelObjects.fits_wide c.

Lemma install_terms : forall M a g rs c j f ys,
  update a (table_cell f ys) (indexed_sum M a g rs c j) = indexed_sum M a f ys c j.
Proof.
  intros. unfold indexed_sum,sum_heap.
  rewrite !NativeCxxHeapLogic.update_cons_ne by lia.
  apply f_equal, f_equal, NativeCxxHeapLogic.update_cons_eq.
Qed.

Lemma install_sum : forall M a g rs c j k,
  update (S a) (Cell 0 (V_wide k)) (indexed_sum M a g rs c j) = indexed_sum M a g rs k j.
Proof.
  intros. unfold indexed_sum,sum_heap.
  rewrite NativeCxxHeapLogic.update_cons_ne by lia.
  apply f_equal, NativeCxxHeapLogic.update_cons_eq.
Qed.

Theorem checked_row : forall i u sigma own h K M a g rs c j n pos ix ty sum this kind q m ret
    full cq t keys act ms p y row acc,
  let N := indexed_sum M a g rs c j in
  let env := iteration_scope pos ix ty a sum this kind q m in
  let cmd := combine_row env ret in
  let initial := at_host i sigma own h cmd K in
  let origin := (sigma,Running cmd K (State N n)) in
  natural_table T_terms full cq 0 t keys -> rows t = enc_terms rs -> rows_fit rs ->
  tabulates rs acc -> checked_combination act (firstn j ms) [] 0 = Some (acc,c) ->
  nth_error ms j = Some (p,y) -> (0 < y)%Z -> nth_error act p = Some row ->
  root m <> a -> root q <> a -> fetch N m = Some (V_wide y) ->
  NativeKernelObjects.fits_wide y -> fetch N q = Some (enc_constraint row) ->
  constraint_fits row -> client_at i initial origin ->
  exists es events h' f saved tree ks gen ys v r,
    let target := (sigma,step_finish ret K (State (indexed_sum M a gen ys v j) f) r) in
    natural_table T_terms saved cq 0 tree ks /\ rows tree = enc_terms ys /\ rows_fit ys /\
    (match r with Normal CNext => combined act ms (S j) ys v
                | Normal ctl => ctl = sum_report | Thrown _ => True end) /\
    NativeUnrTableStack.charged (actual i) r (requests es) /\
    coefficient_course a cq full initial events saved (step_client i sigma own h' ret K r) /\ requests events = requests es /\
    through_call i origin (table_reply i u) es target /\ client_at i (step_client i sigma own h' ret K r) target.
Proof.
  intros * Table Rows Fit Tab Prev Item Pos Active Away Other Mul Y Ct Valid Here.
  assert (At : lookup a N = Some (table_cell g rs)).
  { cbn [N indexed_sum sum_heap lookup].
    rewrite (proj2 (Nat.eqb_neq a (S (S a))) ltac:(lia)),
      (proj2 (Nat.eqb_neq a (S a)) (Nat.neq_succ_diag_r a)),Nat.eqb_refl. reflexivity. }
  destruct (checked_constraint i u sigma own h K N n pos ix (LObj (RInt (KI 128)) (at_cell (S a)))
    ty a sum this kind q m row y constant_command ret full cq 0 t keys g rs acc
    Table Rows Fit At Tab Away Other Mul Y Ct Valid Here)
    as (pre & path & mid & d & saved & tree & ks & gen & ys & r &
        New & Enc & Good & Sorted & Result & Cost & Walk & Bill & Through & Back).
  destruct r as [ctl|err].
  2: { exists pre,path,mid,d,saved,tree,ks,gen,ys,c,(Thrown err).
       unfold N in Through,Back. rewrite install_terms in Through,Back.
       exact (conj New (conj Enc (conj Good (conj I
         (conj Cost (conj Walk (conj Bill (conj Through Back)))))))). }
  destruct ctl as [| | |r].
  2-4: try discriminate.
  2: { exists pre,path,mid,d,saved,tree,ks,gen,ys,c,(Normal (CReturn r)).
       unfold N in Through,Back. rewrite install_terms in Through,Back.
       exact (conj New (conj Enc (conj Good (conj Result
         (conj Cost (conj Walk (conj Bill (conj Through Back)))))))). }
  destruct Result as (out & Step & Sum).
  set (B := update a (table_cell gen ys) N).
  assert (Low : NativeCxxLogic.below d B) by
    exact (running_below i sigma own mid (constant_command env ret) K B d Back).
  assert (Cur : lookup (S a) B = Some (Cell 0 (V_wide c))).
  { unfold B. rewrite NativeCxxHeapLogic.lookup_update_other by lia.
    cbn [N indexed_sum sum_heap lookup].
    rewrite (proj2 (Nat.eqb_neq _ _) (Nat.neq_succ_diag_r (S a))),Nat.eqb_refl. reflexivity. }
  assert (Read : fetch B (NativeCxxValue.member q F_constant) = Some (V_wide (constant row))).
  { assert (ReadQ : fetch B q = Some (enc_constraint row)).
    { unfold B,fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Other. exact Ct. }
    exact (NativeCxxLogic.fetch_member _ _ F_constant _ _ ReadQ eq_refl). }
  assert (Kept : fetch B m = Some (V_wide y)).
  { unfold B,fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Away. exact Mul. }
  destruct (checked_constant (actual i) B d pos ix (S a) ty a sum this kind q m (constant row) y c ret K
    Low Cur Read Kept (proj2 (proj2 Valid)) Y) as (reqs & f & r & Pass & Charge & Result).
  set (v := added_constant c (constant row) y).
  set (L := indexed_sum M a gen ys v j).
  assert (Exit : passage (actual i) reqs (Running (constant_command env ret) K (State B d))
    (ends (sum_resumed ret r) K (State L f) (sum_reply r))).
  { replace L with (update (S a) (Cell 0 (V_wide v)) B)
      by (unfold B,N,L; rewrite install_terms,install_sum; reflexivity).
    destruct r; exact Pass. }
  destruct (client_progress i origin pre u sigma own mid (constant_command env ret) K B d
    (sum_resumed ret r) K (State L f) (sum_reply r) reqs Through Back Exit)
    as (es & events & last & Paid & Charged & Steps & Together & End).
  exists (pre ++ es),(path ++ events),last,f,saved,tree,ks,gen,ys,v,r.
  split; [exact New|]. split; [exact Enc|]. split; [exact Good|].
  split.
  { destruct r as [[| | |val]|e]; try exact Result.
    destruct Result as [Add FitV]. exists out. split.
    - exact (combination_step act ms j p y row acc c out v Item Prev Pos Active Step Add).
    - exact (conj Sum FitV). }
  split; [apply paid_tail; now rewrite Paid|].
  pose proof (coefficient_append _ _ _ _ _ _ _ _ _ _ Walk (coefficient_local _ _ _ _ _ _ Steps)) as All.
  split; [destruct r; exact All|]. split.
  - apply charges_app; [exact Bill|now rewrite Paid].
  - destruct r; exact (conj Together End).
Qed.
