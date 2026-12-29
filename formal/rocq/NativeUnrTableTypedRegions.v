From Stdlib Require Import List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxSemantics NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeCxxHeapLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelLinearState NativeOrderedTable NativeKernelOrderedTable NativeKernelOrderedTableRotate
  NativeKernelOrderedTableHeights NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrKernelMembers NativeUnrAdaptive NativeUnrBufferMachine
  NativeUnrTableMachine NativeUnrTableLoan NativeUnrTablePickedHost NativeUnrTablePicks
  NativeUnrTableTree NativeUnrTableMembers NativeUnrTableSites NativeUnrTableStored NativeUnrTableAgreement
  NativeUnrTableProjection NativeUnrTableStorage NativeUnrTableRouting NativeUnrTableAllocation
  NativeUnrTableDonors NativeUnrTableAddressPath NativeUnrTableNaturalInsert.
From CppL Require NativeCxxMaps NativeUnrBufferSource.
From CppL Require NativeCxxFrames NativeUnrTableEnds.

From CppL Require Import NativeUnrTableReclamation NativeUnrTableOwnership NativeUnrTableOrigin NativeUnrTableRegionUpdate NativeUnrTableTermRegions
  NativeUnrTableReceivers NativeUnrScope NativeUnrEveryPlatform NativeUnrPlatforms NativeUnrTableAlive.
From CppL Require Import NativeUnrTableLogic NativeUnrTableCode NativeUnrTableSource NativeUnrTableDispatch
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableSubtractCalls NativeUnrTableExecution.
From CppL Require NativeUnrTableRecorded NativeUnrTableBirth NativeUnrTableValues.
From CppL Require Import NativeUnrTablePickedWalk NativeUnrTablePickedDivisions NativeUnrTablePickedPolicy
  NativeUnrTableInsertCalls NativeUnrTableParked NativeUnrTableCompared NativeUnrTableGrant NativeUnrTableValuesPhysical
  NativeUnrTableRegistrationNext NativeUnrTableRegistrationFlow NativeUnrTableTurns
  NativeUnrTablePathMove NativeUnrTablePathEmplace.
From CppL Require NativeUnrTableInsert NativeUnrTableRank NativeUnrBufferEvidence NativeUnrTableCallbacks NativeUnrTableStable NativeKernelLinearValues.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module C := NativeCxxLogic.
Module D := NativeUnrTableEnds.
Local Abbreviation field a f := (NativeCxxValue.member (at_cell a) f).
Local Abbreviation store R := (memory (space R)).
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation past_to i sigma pi d :=
  (reaches drawing reply event count (stepping i) pi (begun i sigma) d).
Local Abbreviation runs := (walk point event stepP).
Local Abbreviation body := (walk segment event segment_step).
Local Abbreviation at_host i tau own h cmd K :=
  ((actual i,(tau,H.PRunning cmd K own h)) : B.point).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).

Lemma drive_picks : forall i ks t M p q g c x ms y
  (Path : picked_walk (actual i) ks t M p q g c x ms y),
  C.below c M -> forall sigma, exists es tau, followed i Path sigma es tau.
Proof.
  intros i ks t M p q g c x ms y Path. induction Path as
    [c x es notes y Steps Def|c x es h a b k K z f r tail y Steps Def Cl Rank L R Le Typed Pick More IH]
    using NativeUnrTablePickedHost.picked_walk_dep;intros Low sigma.
  - exists es,sigma. constructor.
  - destruct (drawn_callback _ _ _ _ _ _ _ _ _ _ _ _ _ Low L R Pick sigma) as (body & mid & Real & Paid).
    destruct (IH (C.below_later _ f _ Low ltac:(lia)) mid) as (rest & tau & Later).
    exists (es ++ body ++ rest),tau. econstructor; eassumption.
Qed.

Lemma picked_store : forall i s sigma raw es t q w T id args initial n tree M p key g ms full r,
  let y := (actual i,(sigma,raw)) in
  let x := TRunning (TCall false T id args TReturn) [] initial in
  walk segment event segment_step (AtSite s y) es (AtClient t q) ->
  dispatch_site s y = Some (w,x) ->
  context_at s w = Some (Context n tree M p key g) ->
  C.below (next (client initial)) M -> NoDup (cells tree) ->
  picked_walk (actual i) (Auto (at_cell n)) tree M p key g (next (client initial)) x ms
    (lands TReturn [] full r) ->
  node_store t = blocks full /\ receiver t = object w /\ slot t = header w.
Proof.
  intros * Run Send Ctx Low Unique Path.
  destruct (drive_picks _ _ _ _ _ _ _ _ _ _ _ Path Low sigma) as (fs & tau & Taken).
  destruct (followed_driver _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Unique Taken) as (last & Steps).
  refine (driver_store _ _ _ _ _ _ _ Run Send full r _).
  intros ctx e z c Match First Clock. rewrite Ctx in Match. injection Match as <-.
  assert (Start : c = next (client initial)).
  { change (Some (Action Control,
       TRunning (kernel_special false T id args) [TCaller TReturn] initial) = Some (e,z)) in First.
    injection First as <- <-. now injection Clock. }
  rewrite Start. exists fs,last,tau. exact Steps.
Qed.

Lemma parked_change : forall R p cq gq t row J A n i initial full r s,
  owned_heap R -> blocks initial = space R ->
  addresses R p = Some cq -> ordinary p -> table_in (store R) cq gq t ->
  C.below (next (space R)) (store R) ->
  put_end made_answer cq gq t J A n i initial (Normal row) full r ->
  node_store s = blocks full -> ordinary_update R s cq.
Proof.
  intros * Own Init Addr Plain Table Low (_ & _ & _ & _ & _ & _ & _ & Touch & t' & Post & _ & Cells) After.
  rewrite Init in Touch,Cells. rewrite <- After in Post,Touch.
  apply (ordinary_saved _ _ _ _ _ _ _ _ Own Low Addr Plain Table Post).
  - intros c Here. rewrite Cells in Here. apply NativeCxxMaps.in_insert_at in Here.
    destruct Here as [->|Old];[right;apply Nat.le_refl|now left].
  - intros c Lt Away. apply Touch. intros [Eq|Bad];[subst c;exact (Nat.lt_irrefl _ Lt)|exact (Away Bad)].
Qed.

Theorem variable_region : forall i R sigma own h k K M c D m a cq gq t addr idx ix w sign v budget fields s es after back,
  let p := vars a in let key := at_cell addr in let number := at_cell idx in
  let cmd := Invoke 137 [RLoc p;RMove key;RLoc number] k in
  let y := at_host i sigma own h cmd K in
  let start := (sigma,Running cmd K (State M c)) in
  owned_heap R -> space R = State D m ->
  addresses R p = Some cq -> table_in D cq gq t -> C.below m D ->
  fetch M p = Some (map_value T_variables (rows t)) ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M key = Some (enc_typed w sign v) -> fetch M number = Some (V_index ix) -> fits_index ix ->
  variable_budget t budget -> NativeKernelLinearValues.key_fits (w,sign,v) ->
  B.observes i y start -> locate R y = Some s ->
  body (AtSite s y) es (AtClient after back) -> ordinary_update R after (slot after).
Proof.
  intros * Owned Mem Addr Table Low Read Builder Key Index Fit Budget Valid View Found Run.
  assert (Client : B.client_at i y start).
  { destruct View as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  pose proof (NativeUnrTableBirth.running_below _ _ _ _ _ _ _ _ Client) as Below.
  destruct (entering _ _ _ _ _ _ _ _ _ _ Client) as (_ & See & _).
  destruct (NativeUnrTableStable.current_map T_variables (rows t) (State M c) p eq_refl)
    as [[g Map]|Gone];[|contradiction].
  pose proof (budget_depth _ _ _ _ _ Table Budget) as Depth.
  destruct Budget as (names & Rows & FitKeys & _).
  pose proof (proj2 (proj1 (NoDup_cons_iff _ _) (proj1 (proj2 (proj2 Table))))) as Unique.
  pose proof (located_at R (actual i) sigma own h 137 [RLoc p;RMove key;RLoc number] k K p cq s eq_refl Addr Found) as Located.
  rewrite Located,Mem in Run.
  set (A := local_store s) in *.
  pose proof (dispatch_variable (actual i) sigma p cq A (State D m) (calls R) (claims R)
    g addr idx k K own h M c t Map See) as Send.
  assert (Setup : context_at (Site p cq A (State D m) (calls R) (claims R))
    (waiting_variable p cq g t A addr idx k K own h) = Some (Context addr t M p key g)).
  { unfold context_at,waiting_variable.
    cbn [node_store NativeUnrTableProjection.slot memory saved_call H.p_store H.p_args H.p_held at_cell].
    rewrite (read_table_exact _ _ _ _ Table),See. reflexivity. }
  destruct (variable_search (actual i) [] M c D m (calls R) (claims R) cq gq t names w sign v
    a addr number g TReturn [] Table Depth Rows FitKeys Valid Below Key Map) as (ms & z & Stop & Walk & _).
  pose proof (fun full r => picked_store i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ms full r Run Send Setup Below Unique) as Finish.
  destruct Stop as [ms j b C n2 FoundIt _ _|ms e C n2 Failed _ _|ms j C n2 e Miss _ Serve _|
    ms j C J n2 k1 K1 Miss Serve Fresh _ _ Up].
  - apply unchanged_ordinary;[exact Owned|].
    rewrite (proj1 (Finish _ _ (finish_return _ _ _ _ _ _ _ _ _ _ _ (Normal (NativeUnrTableInsertCalls.present b)) _ _ Walk))),Mem.
    reflexivity.
  - apply unchanged_ordinary;[exact Owned|].
    rewrite (proj1 (Finish _ _ (finish_return _ _ _ _ _ _ _ _ _ _ _ (Thrown e) _ _ Walk))),Mem. reflexivity.
  - apply unchanged_ordinary;[exact Owned|].
    rewrite (proj1 (Finish _ _ (finish_return _ _ _ _ _ _ _ _ _ _ _ (Thrown e) _ _ Walk))),Mem. reflexivity.

  - destruct (NativeUnrTableRegistrationFlow.moved_key M a addr idx _ ix fields Builder Key Index)
      as (P & MoveKey & Value & _).
    fold (enc_typed w sign v) in MoveKey.
    set (pre := HStore (tick C) (State (J ++ M) n2) (State D m) (calls R) (claims R)).
    set (moved := HStore (tick C) (State (J ++ P) n2) (State D m) (calls R) (claims R)).
    set (code := TRunning (row_of false T_variables (HMove (Auto key)) [HLoc (Auto number)] k1) K1 pre).
    set (Q := fun z => exists full r, z = lands TReturn [TCaller TReturn] full r /\
      (forall out, node_store out = blocks full -> ordinary_update R out cq)).
    pose proof (C.fetch_root _ _ _ _ Key Below) as Early.
    pose proof (C.fetch_root _ _ _ _ Index Below) as Also.
    assert (Open : opens (actual i) kernel_table T_variables code (fun ms z => ms = [] /\ Q z)).
    { apply (variables_parked (actual i) made_answer D m cq gq t [] c j TReturn [TCaller TReturn]
        J c n2 k1 K1 (tick C) M (calls R) (claims R) (Auto key) (Auto number) w sign v ix moved);
        [exact Up|exact Table|exact Low|exact Fresh|exact Early|exact I| | | |exact Fit|].
      - rewrite (NativeUnrTableInsert.fetch_outer_over _ _ _ _ _ c _ _ (Auto key) Early Fresh). exact Key.
      - cbn [spot_assign memory autos]. rewrite (assign_outer c J M key _ _ Early Fresh MoveKey). reflexivity.
      - unfold moved. rewrite (NativeUnrTableInsert.fetch_outer_over _ _ _ _ _ c _ _ (Auto number) Also Fresh).
        exact Value.
      - intros A2 full r Auto Put. apply OHere. split;[reflexivity|]. exists full,r. split;[reflexivity|].
        intros out Out. refine (parked_change R p cq gq t _ _ _ _ _ moved full r out Owned (eq_sym Mem) Addr
          ltac:(unfold ordinary,same_place;apply andb_false_r) _ _ Put Out);rewrite Mem;assumption. }
    destruct (open_table_transport _ _ _ _ Open) as [_ Lift].
    { intros marks z (_ & full & [r|e] & -> & _);[intro Bad;inversion Bad|exact I]. }
    destruct (quiet_finish (actual i) T_variables code Q ltac:(discriminate) Lift)
      as (fs & z & Steps & Defined & full & r & -> & Kept).
    destruct (Finish full r (finish_return _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (finish_walk _ _ _ _ _ _ _ _ _ _ _ Walk _ _ Steps Defined))) as (Space & _ & Slot).
    rewrite Slot. exact (Kept _ Space).
Qed.
