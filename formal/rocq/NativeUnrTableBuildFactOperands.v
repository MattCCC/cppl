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

Lemma links_above : forall a M slot gen cq gq xc xg rc rg n cl,
  builder_links a M slot gen cq gq xc xg rc rg -> a < n ->
  builder_links a ((n,cl)::M) slot gen cq gq xc xg rc rg.
Proof.
  intros * (D & m & vt & B & tree & X & mx & xt & C & mc & ct & Links) Earlier.
  exists D,m,vt,B,tree,X,mx,xt,C,mc,ct.
  unfold variable_link,cache_link,range_link in *.
  setoid_rewrite NativeCxxLogic.fetch_there; [exact Links|..]; cbn;lia.
Qed.

Lemma linked_operand : forall i origin first base pre sigma own h cmd K M n
    k F N c a term ty ds limits G r St x w s slot gen cq gq xc xg rc rg extra,
  let node := (sigma,Running cmd K (State M n)) in
  let here := at_host i sigma own h cmd K in
  owed i -> fit (environment i) ->
  copy_walk (actual i) first pre here -> through_call i origin (table_reply i base) pre node ->
  client_at i here node ->
  passage (actual i) [] (Running cmd K (State M n))
    (Running (builder_value a term ty k) F (State N c)) ->
  NativeKernelLinear.builder_at N a ds limits G r St ->
  builder_links a N slot gen cq gq xc xg rc rg ->
  accounted St -> cache_room extra St -> (Z.of_nat extra <= 3 * 2 ^ 63)%Z ->
  fetch N term = Some (enc_of_term x) -> root term <> a -> NativeKernelTrees.term_fits x ->
  fetch N ty = Some (type_value w s) -> root ty <> a -> fits_width w ->
  complete_value i own origin first k F N c a ds limits G r St x w s slot gen cq gq xc xg rc rg.
Proof.
  intros i origin first base pre sigma own h cmd K M n k F N c a term ty ds limits G r St x w s
    slot gen cq gq xc xg rc rg extra node here Ow Fit Walk Path At Enter Builder
    (D & m & vt & B & tree & X & mx & xt & C & mc & ct & Vars & Div & Small & Get & Cache & Ranges)
    Acc Room Bound Read Off Size TypeOf Apart Width.
  set (call := builder_value a term ty k).
  destruct (client_progress i origin pre base sigma own h cmd K M n
    (fun _ => call) F (State N c) (Normal (RVal VUnit)) [] Path At Enter)
    as (es & out & live & Free & Charge & Steps & End & Seen).
  set (entry := (sigma, Running call F (State N c))).
  destruct (value_invoked i sigma own live k F N c a term ty ds limits G r St x w s
    D m slot gen vt B cq gq tree (State N c) 440 0 X mx xc xg xt C mc rc rg ct extra
    Ow Fit Seen Builder Acc Read Off Size TypeOf Apart Width Vars Div Small Get Cache Ranges Room Bound)
    as (plan & tail & tau & held & R & d & result & Copy & Run & Back & Paid & StateOk).
  exists (combine_turns entry base plan),((pre ++ es) ++ tail),tau,held,R,d,result.
  split.
  - eapply copy_join;[|exact Copy]. eapply copy_join;[exact Walk|]. apply followed_copy.
    exists out. exact (conj (physical_client _ _ _ Steps) (eq_trans Charge (eq_sym Free))).
  - split;[eapply join_same;[exact End|exact Run|destruct result;intros [Lost|Lost];discriminate Lost]|].
    split;[exact Back|]. split;[|exact StateOk].
    intros e Bad Fail. destruct (Paid e Bad Fail) as (j & t & ns & Present & Error).
    exists j,t,ns. split;[unfold requests;rewrite flat_map_app;apply in_or_app;now right|exact Error].
Qed.

From CppL Require Import NativeUnrTableBuildEntry NativeUnrTableBuildRemainder
  NativeUnrTableBuildLiteral NativeUnrTablePathConvertText NativeUnrTableRegistrationBound.
Definition equality_frame n K := Automatic (S n) :: Automatic n :: K.
Definition eq_callback refute a p n pos :=
  match pos with
  | LeftValue => proposition_lhs refute a p n
  | RightValue f _ _ => proposition_rhs refute a p n f
  end.
Definition eq_frames n K pos :=
  match pos with
  | LeftValue => equality_frame n K
  | RightValue f _ _ => Automatic f :: equality_frame n K
  end.

Lemma reject_expression : forall refute E a p n M q w s K f err pos,
  core_error err ->
  passage E (rejection_cost f err)
    (Running (eq_callback refute a p n pos (RVal (VExp (RClass C_Expression) (RClass C_CoreError) false err)))
      (eq_frames n K pos) (State (value_locals pos (eq_store M n q w s)) f))
    (ends Return K (State M (rejection_clock f err)) (rejected_type E f err)).
Proof.
  intros [] E a p n M q w s K f err []; revert err.
  1,3: reject_operand "lhs" 3.
  all: reject_operand "rhs" 4.
Qed.

Lemma equality_builder : forall M a n q w s ds limits G r St slot gen cq gq xc xg rc rg,
  NativeKernelLinear.builder_at M a ds limits G r St ->
  builder_links a M slot gen cq gq xc xg rc rg -> a < n ->
  let N := eq_store M n q w s in
  NativeKernelLinear.builder_at N a ds limits G r St /\ builder_links a N slot gen cq gq xc xg rc rg.
Proof.
  intros * Builder Links Earlier N. split.
  - apply builder_above;[apply builder_above;assumption|lia].
  - apply links_above;[apply links_above;assumption|lia].
Qed.

Definition lhs_execution i own origin first k K M n refute a p q c ds limits G r St x w s
    slot gen cq gq xc xg rc rg :=
  complete_value i own origin first (proposition_lhs refute a p n) (equality_frame n (Caller k::K))
    (eq_store M n q w s) (S c) a ds limits G r St x w s slot gen cq gq xc xg rc rg.

Lemma equality_lhs : forall i origin first base pre sigma own h k K M n refute a p q c ds limits G r St
    x y w s slot gen cq gq xc xg rc rg extra,
  let N := eq_store M n q w s in let F := equality_frame n (Caller k::K) in
  let cmd := eq_command refute a p n in
  let here := at_host i sigma own h cmd F in let node := (sigma,Running cmd F (State N c)) in
  owed i -> fit (environment i) -> copy_walk (actual i) first pre here ->
  through_call i origin (table_reply i base) pre node -> client_at i here node ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  builder_links a M slot gen cq gq xc xg rc rg -> a < n ->
  accounted St -> cache_room extra St -> (Z.of_nat extra <= 3 * 2 ^ 63)%Z ->
  fetch M q = Some (eq_value w s x y) -> root q <> a -> root q < n ->
  NativeKernelTrees.term_fits x -> fits_width w ->
  lhs_execution i own origin first k K M n refute a p q c ds limits G r St x w s slot gen cq gq xc xg rc rg.
Proof.
  intros * Ow Fit Copy Path At Builder Links Earlier Acc Room Bound EqObj Off Back Size Width.
  destruct (equality_builder _ _ _ q w s _ _ _ _ _ _ _ _ _ _ _ _ _ Builder Links Earlier) as [Model Kept].
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as [fields Obj].
  assert (Get : fetch N q = Some (eq_value w s x y)).
  { unfold N,eq_store,eq_memory. rewrite !NativeCxxLogic.fetch_there by lia. exact EqObj. }
  eapply (linked_operand i origin first base pre sigma own h cmd F N c _ F N (S c)
      a (NativeCxxValue.member q F_lhs) (at_cell (S n)) ds limits G r St x w s slot gen cq gq xc xg rc rg extra).
  - exact Ow.
  - exact Fit.
  - exact Copy.
  - exact Path.
  - exact At.
  - exact (NativeUnrTableBuildEqualityInputs.first_operand _ _ _ _ _ _ _ _ _ _ _ _ Obj).
  - exact Model.
  - exact Kept.
  - exact Acc.
  - exact Room.
  - exact Bound.
  - eapply NativeCxxLogic.fetch_member;[exact Get|reflexivity].
  - exact Off.
  - exact Size.
  - apply (NativeCxxLogic.fetch_here _ _ _ [] _).
  - cbn;lia.
  - exact Width.
Qed.

Lemma direct_equality_entry : forall E refute a p k K M n w s x y,
  root p < n -> fetch M p = Some (enc_of_prop (Syntax.PEq (Syntax.TInt w s) x y)) ->
  (Nat.eqb w 1 && negb s) = false ->
  exists cl, let q := equality_part p cl in
    lookup (root p) M = Some cl /\ fetch M q = Some (eq_value w s x y) /\
    passage E [] (Running (proposition_call refute a p k) K (State M n))
      (Running (eq_command refute a p n) (equality_frame n (Caller k::K))
        (State (eq_store M n q w s) (S (S n)))).
Proof.
  intros * Back Input Bit.
  pose proof Input as Get. unfold fetch in Get.
  destruct (lookup (root p) M) as [cl|] eqn:Found;[|discriminate Get].
  destruct (current p cl) eqn:Live;[|discriminate Get].
  set (q := equality_part p cl).
  assert (Node : fetch M (NativeCxxValue.member p F_node) = Some (VAlt 0 (eq_value w s x y)))
    by (eapply NativeCxxLogic.fetch_member; [exact Input|reflexivity]).
  assert (EqObj : fetch M q = Some (eq_value w s x y))
    by (eapply NativeCxxLogic.fetch_extend;[exact Found|exact Node|reflexivity]).
  exists cl. split;[reflexivity|]. split;[exact EqObj|].
  pose proof (equality_enter E refute a p k K M n w s x y cl Back Found Live Input) as Test.
  set (F := equality_frame n (Caller k::K)).
  pose proof (go_values E refute a p n M q w s F (S (S n)) Bit) as Next.
  exact (passage_join _ _ _ _ _ _ Test Next).
Qed.

Theorem equality_from_facts : forall i sigma own h k K M n refute a p ds limits G r St
    x y w s slot gen cq gq xc xg rc rg Fs,
  let cmd := proposition_call refute a p k in let origin := (sigma,Running cmd K (State M n)) in
  let first := at_host i sigma own h cmd K in
  owed i -> fit (environment i) -> client_at i first origin ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  builder_links a M slot gen cq gq xc xg rc rg ->
  fits_size (List.length Fs) ->
  NativeKernelLinear.eventually (fun d => Linear.facts (signature_of ds) (body_of ds) G
    (S (max_term_depth limits)) d Linear.empty Fs) St ->
  fetch M p = Some (enc_of_prop (Syntax.PEq (Syntax.TInt w s) x y)) -> root p <> a ->
  NativeKernelTrees.prop_fits (Syntax.PEq (Syntax.TInt w s) x y) ->
  (Nat.eqb w 1 && negb s) = false ->
  exists cl, let q := equality_part p cl in
    lookup (root p) M = Some cl /\ fetch M q = Some (eq_value w s x y) /\
    lhs_execution i own origin first k K M n refute a p q (S (S n))
      ds limits G r St x w s slot gen cq gq xc xg rc rg.
Proof.
  intros * Ow Fit At Builder Links Size Prefix Input Off (Width & X & Y) Bit.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Obj).
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj Low) as Earlier.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Input Low) as Back.
  destruct (direct_equality_entry (actual i) refute a p k K M n w s x y Back Input Bit)
    as (cl & Found & EqObj & Entry).
  set (q := equality_part p cl).
  exists cl. split;[exact Found|]. split;[exact EqObj|].
  set (F := equality_frame n (Caller k::K)).
  destruct (reads_client i (turn (actual i)) sigma own cmd K (State M n) (eq_command refute a p n) F
    (State (eq_store M n q w s) (S (S n))) Entry h At)
    as (pre & out & held & Walk & Free & Charge & Path & Seen).
  destruct (prefix_count _ _ _ _ _ _ Prefix) as (Acc & Room).
  assert (Bound : (Z.of_nat (3 * List.length Fs) <= 3 * 2 ^ 63)%Z).
  { unfold fits_size in Size. rewrite Nat2Z.inj_mul. lia. }
  eapply equality_lhs; [exact Ow|exact Fit| |exact Path|exact Seen|exact Builder|exact Links|exact Earlier|
    exact Acc|exact Room|exact Bound|exact EqObj|exact Off|exact Back|exact X|exact Width].
  apply followed_copy. exists out. exact (conj Walk (eq_trans Charge (eq_sym Free))).
Qed.

Lemma equality_rhs : forall i origin first plan pre sigma own h k K M n refute a p q c ds limits G r St
    x y w s slot gen cq gq xc xg rc rg extra L f lhs z,
  let N := eq_store M n q w s in let F := equality_frame n (Caller k::K) in
  let ret := proposition_lhs refute a p n in
  let here := at_host i sigma own h (ret (successful lhs z)) F in
  let node := (sigma,Running (ret (successful lhs z)) F (State L f)) in
  owed i -> fit (environment i) -> copy_walk (actual i) first pre here ->
  through_call i origin (table_reply i plan) pre node -> client_at i here node ->
  value_state (NativeKernelLinearMembers.value_good ds limits G St x w s)
    N (S c) a ds limits G r St slot gen cq gq xc xg rc rg L f (Normal (successful lhs z)) ->
  cache_room extra St -> (Z.of_nat (extra + 1) <= 3 * 2 ^ 63)%Z ->
  fetch M q = Some (eq_value w s x y) -> root q <> a -> root q < n -> a < n -> S n < c ->
  NativeKernelTrees.term_fits y -> fits_width w ->
  received_terms lhs z /\ exists U,
  complete_value i own origin first (proposition_rhs refute a p n f) (Automatic f :: F)
    (held_sub f lhs z L) (S (S f)) a ds limits G r U y w s slot gen cq gq xc xg rc rg.
Proof.
  intros * Ow Fit Copy Path At Post Room Bound EqObj Off Back Earlier Later Size Width.
  destruct (received_expression _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Post)
    as (Terms & U & Model & Acc & Growth & Links).
  split;[exact Terms|]. exists U.
  pose proof Post as (Time & (cl & Changed) & _).
  assert (Preserve : forall loc, root loc <> a -> fetch L loc = fetch N loc).
  { intros loc Apart. rewrite Changed. unfold fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Apart.
    reflexivity. }
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as [fields Obj].
  assert (Ptr : fetch L (at_cell n) = Some (VPtr (Some q))).
  { rewrite Preserve by (cbn;lia). unfold N,eq_store.
    rewrite NativeCxxLogic.fetch_there by (cbn;lia). apply (NativeCxxLogic.fetch_here _ _ _ [] _). }
  assert (Input : fetch (held_sub f lhs z L) q = Some (eq_value w s x y)).
  { unfold held_sub. rewrite NativeCxxLogic.fetch_there by lia. rewrite Preserve by exact Off.
    unfold N,eq_store,eq_memory. rewrite !NativeCxxLogic.fetch_there by lia. exact EqObj. }
  eapply (linked_operand i origin first plan pre sigma own h (ret (successful lhs z)) F L f
    _ (Automatic f :: F) (held_sub f lhs z L) (S (S f)) a (NativeCxxValue.member q F_rhs)
    (at_cell (S n)) ds limits G r U y w s slot gen cq gq xc xg rc rg (extra + 1)).
  - exact Ow.
  - exact Fit.
  - exact Copy.
  - exact Path.
  - exact At.
  - eapply second_operand;[exact Obj|exact Ptr|lia|lia].
  - apply builder_above;[exact Model|lia].
  - apply links_above;[exact Links|lia].
  - exact Acc.
  - exact (cache_after _ _ _ _ Room Growth).
  - exact Bound.
  - eapply NativeCxxLogic.fetch_member;[exact Input|reflexivity].
  - exact Off.
  - exact Size.
  - unfold held_sub. rewrite NativeCxxLogic.fetch_there by (cbn;lia).
    rewrite Preserve by (cbn;lia). apply (NativeCxxLogic.fetch_here _ _ _ [] _).
  - cbn;lia.
  - exact Width.
Qed.
