From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableLogic NativeUnrTableSearch
  NativeUnrTablePicks NativeUnrTablePickedHost NativeUnrTableRangeSteps NativeUnrTableBuilder NativeUnrTableBirth
  NativeUnrTableArguments NativeUnrTableClientPath NativeUnrTableRegistrationConstrain
  NativeUnrTablePathStep NativeUnrTableBuildPrefix.
From CppL Require NativeUnrSource NativeUnrRun NativeUnrMarks NativeUnrBufferEndpoint NativeUnrBufferHost
  NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees Linear.
Import BodySteps ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class
  NativeUnrMarks.table_entry NativeUnrMarks.given_here.

From CppL Require Import NativeUnrTableBuildProposition NativeUnrTableBuildEqualityInputs
  NativeUnrTableBuildValue NativeUnrTableBuildLinks NativeUnrTableBuildOperand NativeUnrTableBuildRunFinish
  NativeUnrTableBuildEmpty NativeUnrTableBuildText NativeUnrTableSubtractText NativeUnrTableValueLookup
  NativeUnrTableRegistrationNext NativeUnrTablePathRanges NativeUnrTablePathCoverage NativeUnrTablePathRepeat
  NativeUnrTableBuildPrefixFlow NativeUnrTableRegistrationInput.
From CppL Require NativeUnrTableStack NativeKernelLinearMembers Syntax.
Local Abbreviation charged := NativeUnrTableStack.charged.
From CppL Require Import NativeUnrTableBuildFactOperands NativeUnrTableBuildFactReturn
  NativeUnrTableBuildEntry NativeUnrTableBuildRemainder NativeUnrTablePathConvertText NativeUnrTableRegistrationBound.
From CppL Require Import NativeUnrTableBuildNormalPair NativeUnrTablePathGuard NativeUnrTablePathReturn.
From CppL Require NativeUnrBufferStack.
Local Abbreviation actual_plan i := (turn (actual i)).

From CppL Require Import NativeUnrTableBuildQuotient.
Definition allocation_exit (result : ending rv) :=
  match result with
  | Normal _ => True
  | Thrown e => NativeCxxLogic.only_allocation e
  end.

Definition normalization_stopped result :=
  match result with
  | Normal v => exists err, v = RVal (VExp (RClass C_Term) (RClass C_CoreError) false err) /\ core_error err
  | Thrown _ => True
  end.
Lemma normalization_cases : forall ds limits x result,
  (match result with Normal v => normal_reply ds limits x v | Thrown e => NativeCxxLogic.only_allocation e end) ->
  normalization_stopped result \/ exists t, result = Normal (RVal (normalized t)) /\ NativeKernelTrees.term_fits t.
Proof.
  intros * Cases. destruct result as [v|e];[|now left].
  destruct Cases as [(t & -> & Sized & _)|Bad];[right;now exists t|now left].
Qed.

Lemma normal_declined : forall i sigma own h k K M n refute a p ds limits G r St x y
    pre picks entry q f (loc : option (nat * Syntax.term)) prior slot gen cq gq xc xg rc rg,
  let c := proposition_call refute a p k in let site := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in let P := Syntax.PEq (Syntax.TInt 1 false) x y in
  let where_ := option_map fst loc in
  let ret := normal_cont refute a p n where_ in let J := normal_frames where_ (equality_frame n (Caller k::K)) in
  let R := normal_locals loc (eq_store M n q 1 false) in
  let node := (picks,ends ret J (State R f) prior) in
  let point := response_point (actual i) picks own entry ret J prior 0 in
  owed i -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M p = Some (enc_of_prop P) -> root p <> a -> NativeKernelTrees.prop_fits P ->
  followed first pre point -> through_call i site (table_reply i (actual_plan i)) pre node ->
  client_at i point node -> normalization_stopped prior ->
  completed_unit i own site first k K M n a ds limits G r
     (proposition_post refute ds limits G St P) slot gen cq gq xc xg rc rg.
Proof.
  intros * Ow At Builder Input Away Size Copy Run Seen Early.
  set (F := normal_frames where_ (equality_frame n [])).
  assert (Frames : F ++ Caller k :: K = J) by (destruct loc as [[j t]|];reflexivity).
  assert (Scope : scope_on n (snd node)).
  { destruct prior;destruct loc as [[j t]|];cbn [node J where_ normal_frames option_map equality_frame ends snd
      scope_on NativeUnrBufferStack.automatics];first [now left|right;now left]. }
  assert (Stop : exists price t result,
    passage (actual i) price (ends ret F (State R f) prior) (ends Return [] t result) /\
    result <> Normal (accepted VUnit)).
  { destruct prior as [v|e].
    - destruct Early as (err & -> & Error).
      exists (rejection_cost f err),(State M (rejection_clock f err)),(rejected_type (actual i) f err).
      split;[exact (reject_normal refute _ a p n M q [] f err loc Error)|apply rejected_guard].
    - exists [],(State M f),(Thrown e). split;[|discriminate].
      destruct loc as [[d t]|];cbn [ends F R where_ option_map normal_frames normal_locals equality_frame
        eq_store eq_memory normal_slot]; repeat apply pass_drop;apply resting. }
  destruct Stop as (price & t & result & Exit & Bad).
  eapply (proposition_finish i sigma own h k K M n refute a p ds limits G r St 1 false x y
    (actual_plan i) pre picks entry ret F R f prior price t result);
    [exact Ow|exact At|exact Builder|exact Input|exact Away|exact Size|
     rewrite Frames;apply followed_copy;exact Copy|rewrite Frames;exact Run|rewrite Frames;exact Seen|
     rewrite Frames;exact Scope|exact Exit|intros Accept;contradiction].
Qed.

Local Abbreviation client_interval := (walk NativeUnrBufferEndpoint.point event non_table_step).
Definition failed_normal i first own k K M n refute a p :=
  exists picks out q f loc prior events,
    let where_ := option_map fst loc in
    let ret := normal_cont refute a p n where_ in
    let J := normal_frames where_ (equality_frame n (Caller k::K)) in
    let R := normal_locals loc (eq_store M n q 1 false) in
    let point := response_point (actual i) picks own out ret J prior 0 in
    client_interval first events point /\ client_at i point (picks,ends ret J (State R f) prior) /\
    n < f /\ normalization_stopped prior /\ allocation_exit prior.

Lemma normalized_operands : forall i sigma own h k K M n refute a p ds limits G r St x y
    slot gen cq gq xc xg rc rg,
  let c := proposition_call refute a p k in let site := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in let P := Syntax.PEq (Syntax.TInt 1 false) x y in
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M p = Some (enc_of_prop P) -> root p <> a -> NativeKernelTrees.prop_fits P ->
  (completed_unit i own site first k K M n a ds limits G r
     (proposition_post refute ds limits G St P) slot gen cq gq xc xg rc rg /\
   failed_normal i first own k K M n refute a p) \/
  exists cl hist tau held f d lhs rhs,
    let q := equality_part p cl in let N := eq_store M n q 1 false in
    let L := normal_slot f lhs N in let F := Automatic f :: equality_frame n (Caller k::K) in
    let cmd := boolean_rhs refute a p n f (RVal (normalized rhs)) in
    let target := (tau,Running cmd F (State L d)) in let last := at_host i tau own held cmd F in
    fetch M q = Some (eq_value 1 false x y) /\ S n < f /\ f < d /\
    NativeKernelTrees.term_fits lhs /\ NativeKernelTrees.term_fits rhs /\
    followed first hist last /\ through_call i site (table_reply i (actual_plan i)) hist target /\
    client_at i last target /\ exists events, client_interval first events last.
Proof.
  intros * Ow Fit At Builder Input Away Size.
  pose proof Size as (_ & X & Y).
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Obj).
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj Low) as Earlier.
  change (a < n) in Earlier.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Input Low) as Back.
  pose proof Input as Get. unfold fetch in Get.
  destruct (lookup (root p) M) as [cl|] eqn:Found;[|discriminate Get].
  destruct (current p cl) eqn:Live;[|discriminate Get].
  set (q := equality_part p cl).
  assert (Node : fetch M (NativeCxxValue.member p F_node) = Some (VAlt 0 (eq_value 1 false x y)))
    by (eapply NativeCxxLogic.fetch_member; [exact Input|reflexivity]).
  assert (EqObj : fetch M q = Some (eq_value 1 false x y))
    by (eapply NativeCxxLogic.fetch_extend;[exact Found|exact Node|reflexivity]).
  set (N := eq_store M n q 1 false).
  set (J := equality_frame n (Caller k::K)).
  assert (Model : NativeKernelLinear.builder_at N a ds limits G r St).
  { unfold N,eq_store,eq_memory. do 2 (apply builder_above;[|lia]). exact Builder. }
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as (fs & Read).
  assert (FetchEq : fetch N q = Some (eq_value 1 false x y)).
  { unfold N,eq_store,eq_memory. rewrite !NativeCxxLogic.fetch_there by (unfold q,equality_part;cbn [root NativeCxxValue.member extend];lia). exact EqObj. }
  pose proof (equality_enter (actual i) refute a p k K M n 1 false x y cl Back Found Live Input) as Test.
  pose proof (boolean_first (actual i) refute a p n M q J (S (S n)) fs Read) as Next.
  set (l := NativeCxxValue.member q F_lhs). set (t := NativeCxxValue.member q F_rhs).
  set (left := Invoke 438 [RLoc (at_cell a);RLoc l] (boolean_lhs refute a p n)).
  destruct (client_progress i site [] (actual_plan i) sigma own h c K M n (fun _ => left)
    J (State N (S (S n))) (Normal (RVal VUnit)) []
    ltac:(apply keep_course;[constructor|intros [Lost|Lost];discriminate]) At
    (passage_join _ _ _ _ _ _ Test Next)) as (pre & out & live & Free & Charge & Walk & Path & Seen).
  assert (Lhs : fetch N l = Some (enc_of_term x))
    by (eapply NativeCxxLogic.fetch_member;[exact FetchEq|reflexivity]).
  destruct (normal_operand i site first pre sigma own live (boolean_lhs refute a p n) J N (S (S n))
    a l ds limits G r St x Ow Fit (ex_intro _ out (conj (physical_client _ _ _ Walk) (eq_trans Charge (eq_sym Free))))
    Path Seen Model Lhs X) as (es & picks & top & f & prior & ToFirst & First & Ready & (fs1 & OnePath) & Time & One).
  pose proof (walks_together _ _ _ Walk _ _ OnePath) as Path1.
  destruct (normalization_cases _ _ _ _ One) as [Error|(lhs & -> & Left)].
  { left. split.
    - exact (normal_declined i sigma own h k K M n refute a p ds limits G r St x y
        es picks top q f None prior slot gen cq gq xc xg rc rg Ow At Builder Input Away Size ToFirst First Ready Error).
    - exists picks,top,q,f,None,prior,(out ++ fs1).
      split;[exact Path1|]. split;[exact Ready|]. split;[lia|]. split;[exact Error|].
      destruct prior;[exact I|exact One]. }
  set (L := normal_slot f lhs N). set (F := Automatic f :: J).
  pose proof (boolean_second (actual i) refute a p n M q J f lhs fs Read ltac:(lia) ltac:(lia)) as Text.
  set (cmd := Invoke 438 [RLoc (at_cell a);RLoc t] (boolean_rhs refute a p n f)).
  destruct (client_progress i site es (actual_plan i) picks own top _ J N f (fun _ => cmd) F (State L (S f))
    (Normal (RVal VUnit)) [] First Ready Text) as (extra & ev & H & A & B & Moves & More & Current).
  pose proof (follow_part _ _ _ _ _ _ ToFirst (physical_client _ _ _ Moves) (eq_trans B (eq_sym A))) as ToSecond.
  assert (Rhs : fetch L t = Some (enc_of_term y)).
  { unfold L,normal_slot. rewrite NativeCxxLogic.fetch_there by (change (root p <> f);lia).
    eapply NativeCxxLogic.fetch_member;[exact FetchEq|reflexivity]. }
  destruct (normal_operand i site first (es ++ extra) picks own H (boolean_rhs refute a p n f) F L (S f)
    a t ds limits G r St y Ow Fit ToSecond More Current
    (builder_above N a ds limits G r St f (Cell 0 (normalized lhs)) Model ltac:(lia)) Rhs Y)
    as (hist & tau & held & d & result & End & Run & Last & (fs2 & TwoPath) & Later & Two).
  pose proof (walks_together _ _ _ Path1 _ _ (walks_together _ _ _ Moves _ _ TwoPath)) as Path2.
  destruct (normalization_cases _ _ _ _ Two) as [Error|(rhs & -> & Right)].
  { left. split.
    - exact (normal_declined i sigma own h k K M n refute a p ds limits G r St x y
        hist tau held q d (Some (f,lhs)) result slot gen cq gq xc xg rc rg
        Ow At Builder Input Away Size End Run Last Error).
    - exists tau,held,q,d,(Some (f,lhs)),result,((out ++ fs1) ++ ev ++ fs2).
      split;[exact Path2|]. split;[exact Last|]. split;[lia|]. split;[exact Error|].
      destruct result;[exact I|exact Two]. }
  right. exists cl,hist,tau,held,f,d,lhs,rhs. split;[exact EqObj|].
  split;[lia|]. split;[exact Later|]. split;[exact Left|]. split;[exact Right|].
  split;[exact End|]. split;[exact Run|]. split;[exact Last|]. eexists. exact Path2.
Qed.

Theorem normalized_equation : forall i sigma own h k K M n refute a p ds limits G r St x y
    slot gen cq gq xc xg rc rg,
  let c := proposition_call refute a p k in let site := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in let P := Syntax.PEq (Syntax.TInt 1 false) x y in
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G r St -> builder_links a M slot gen cq gq xc xg rc rg ->
  fetch M p = Some (enc_of_prop P) -> root p <> a -> NativeKernelTrees.prop_fits P ->
  (completed_unit i own site first k K M n a ds limits G r
     (proposition_post refute ds limits G St P) slot gen cq gq xc xg rc rg /\
   failed_normal i first own k K M n refute a p) \/
  exists cl hist tau held f d lhs rhs,
    let q := equality_part p cl in let N := eq_store M n q 1 false in
    let L := normal_slot f lhs N in let F := Automatic f :: equality_frame n (Caller k::K) in
    let cmd := boolean_rhs refute a p n f (RVal (normalized rhs)) in
    let target := (tau,Running cmd F (State L d)) in let last := at_host i tau own held cmd F in
    fetch M q = Some (eq_value 1 false x y) /\ S n < f /\ f < d /\
    NativeKernelTrees.term_fits lhs /\ NativeKernelTrees.term_fits rhs /\
    followed first hist last /\ through_call i site (table_reply i (actual_plan i)) hist target /\
    client_at i last target /\ exists events, client_interval first events last.
Proof.
  intros * Ow Fit At Builder _ Input Away Size.
  exact (normalized_operands i sigma own h k K M n refute a p ds limits G r St x y
    slot gen cq gq xc xg rc rg Ow Fit At Builder Input Away Size).
Qed.
