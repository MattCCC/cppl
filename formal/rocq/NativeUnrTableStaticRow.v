From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTablePickedHost NativeUnrTableCallbacks NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues NativeKernelLinearMembers
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeUnrTableRank NativeUnrTableValues NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeCxxOrderBridge NativeUnrCalls NativeUnrBufferTags.
From CppL Require Import NativeUnrTableDispatch NativeUnrTableSource
  NativeUnrTablePathStep NativeUnrTableClientPath NativeUnrTableRangeSteps.
From CppL Require Import NativeUnrTableSubtractRange NativeUnrTableSubtractText NativeUnrTableSubtractCopy NativeUnrTableQueries.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

From CppL Require Import NativeUnrTableBuildEmpty NativeUnrTableArguments.
From CppL Require Import NativeUnrTableStaticTypes NativeUnrTableStaticSites.
From CppL Require Linear Semantics.
From CppL Require Import NativeUnrTableStaticEntry NativeUnrTableStaticBounds.
From CppL Require NativeKernelLinearWrap.
From CppL Require NativeKernelLinearStatic NativeKernelLinearConstraints.
From CppL Require LinearCanonical.
From CppL Require Import NativeUnrTablePathRanges NativeUnrTableStaticMath.
Local Abbreviation actual i := (allocator (environment i)).
Local Opaque static_math static_found static_body narrowed_start bounds_command.

Lemma static_row : forall i u sigma own (A : state) B (m op j : nat) cq gq t
    M n a p donor ret K l h clock ds limits G r St ix x,
  let N := static_store n M l h in
  NativeKernelLinear.builder_at M a ds limits G r St ->
  range_link a M B m cq gq t ->
  NativeCxxLogic.below n M -> S (S n) <= clock ->
  fetch N donor = Some (VPair (V_index ix) (V_wide x)) -> fits_index ix -> fits_wide x ->
  exists d ll hh ctl,
    clock <= d /\ static_result ctl ll hh /\
    reads_to i u sigma own (static_body n (at_cell a) p donor ret) K (State N clock)
      (ret ctl) K (State (static_store n M ll hh) d).
Proof.
  intros i u sigma own A B m op j cq gq t M n a p donor ret K l h clock ds limits G r St ix x N
    Builder Link Below Later Pair Ix Fit.
  assert (Ext : NativeCxxLogic.extends M N) by (unfold N,static_store;
    do 2 (eapply NativeCxxLogic.extends_cons; [|exact Below|lia]); apply NativeCxxLogic.extends_refl).
  assert (Low : NativeCxxLogic.below (S clock) N) by (unfold N,static_store;
    do 2 (apply NativeCxxLogic.below_cons; [|lia]);
    eapply NativeCxxLogic.below_later; [exact Below|lia]).
  destruct Link as (Table & Small & Field).
  assert (Now : range_link a N B m cq gq t) by
    (split; [exact Table|]; split; [exact Small|]; eapply NativeCxxLogic.fetch_extends; eassumption).
  pose proof (NativeKernelLinearConstraints.builder_at_extends _ _ _ _ _ _ _ _ Builder Ext) as Current.
  destruct (range_ready _ _ _ _ _ _ _ _ _ _ _ _ Current Now)
    as (g & rt & Map & [Sorted _] & Rows & Keys & Ready).
  destruct Current as (vgen & b & pc & pl & lv & rv & qq & first & tab & before & tail & Lk & Bo & _).
  destruct Bo as (hints & vt & xt & dt & rt' & Length & -> & _ & _ & _ & _ & Sf & _).
  pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Sf))))))) as Types.
  set (vs := Linear.svars St) in *.
  assert (Size : fits_size (List.length vs)) by (unfold fits_size; pose proof (proj1 Sf); unfold vs; lia).
  assert (Sys : fetch N (member (at_cell a) F_system_) = Some (enc_system (known_rows vs hints)
    (map LinearCanonical.canonical (Linear.scons St)) (map LinearCanonical.canonical_pair (Linear.sdisj St)))).
  { eapply NativeCxxLogic.fetch_member; [exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Lk)|reflexivity]. }
  set (known := static_variable (at_cell a) vgen ix).
  pose proof (static_gate (actual i) N clock n a p donor ix x vs hints _ _ ret K _ Lk Pair Sys Length Ix Size) as Gate.
  unfold static_checked in Gate.
  destruct (nth_error vs ix) as [v|] eqn:Here.
  2: { exists (S clock),l,h,(CReturn (static_option None)). split; [lia|]. split; [reflexivity|].
       apply reads_client. exact Gate. }
  destruct (Linear.arole v) eqn:Role.
  2: { exists (S clock),l,h,(CReturn (static_option None)). split; [lia|]. split; [reflexivity|].
       apply reads_client. exact Gate. }
  set (w := Linear.aw v). set (sign := Linear.asg v).
  pose proof (NativeKernelObjects.every_nth _ _ _ _ _ Types Here) as OK.
  assert (Ty : fetch N (member known F_type) = Some (type_value w sign)).
  { destruct (nth_error hints ix) as [hint|] eqn:Hint;
      [|apply nth_error_None in Hint; assert (ix < List.length vs) by (apply nth_error_Some; rewrite Here; discriminate); lia].
    pose proof (NativeCxxLogic.fetch_member _ _ F_variables _ (VVec (RClass C_ArithmeticVariable) (known_rows vs hints)) Sys eq_refl) as Vars.
    assert (KnownRead : fetch N known = Some (enc_avar v hint)).
    { eapply (NativeCxxLogic.fetch_extend N (static_vector (at_cell a)) (PIdx ix) _ (enc_avar v hint) _ Lk Vars).
      cbn [step_get]. unfold known_rows. rewrite nth_error_map,
        (NativeKernelLinearStatic.nth_combine _ _ _ _ _ _ _ Here Hint). reflexivity. }
    exact (NativeCxxLogic.fetch_member _ _ F_type _ _ KnownRead eq_refl). }
  pose proof (NativeCxxLogic.fetch_member _ _ F_first _ (V_index ix) Pair eq_refl) as Read.
  pose proof (NativeCxxLogic.fetch_member _ _ F_second _ (V_wide x) Pair eq_refl) as Coeff.
  set (c := S clock). set (idx := static_rank rt ix). set (f := narrowed_clock w c).
  assert (OnMap : map_at T_ranges (map range_row rt) g (State N c) (static_narrow (at_cell a))) by apply Map.
  pose proof (static_find i u sigma own A B m op j cq gq t rt g _ N c _ ix
    (static_found n a p donor known ret) K Sorted Keys Table Rows Small Low OnMap Read Ix) as Find.
  pose proof (narrowed_guard i u sigma own A B m op j cq gq t rt g N c n a p donor known idx w sign
    ret K Table Rows OnMap Low Ty OK) as Guard.
  assert (Next : c < f) by (unfold f,narrowed_clock; destruct (Nat.eqb w 0); lia).
  destruct (unbounded_miss w idx rt) in Guard.
  1: { exists f,l,h,(CReturn (static_option None)). split; [lia|]. split; [reflexivity|].
       eapply reads_join; [apply reads_client; exact Gate|].
       eapply reads_join; [exact Find|exact Guard]. }
  set (T := narrowed_mem N a g idx c).
  assert (Smaller : NativeCxxLogic.below f T).
  { unfold T,narrowed_mem. apply NativeCxxLogic.below_cons; [|exact Next].
    eapply NativeCxxLogic.below_later; [exact Low|lia]. }
  assert (Typed : fetch T (member known F_type) = Some (type_value w sign)).
  { unfold T,narrowed_mem. rewrite NativeCxxLogic.fetch_there by
      exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Ty Low)). exact Ty. }
  assert (Live : map_at T_ranges (map range_row rt) g (State T f) (static_narrow (at_cell a))).
  { eapply fresh_map; [|exact OnMap]. exact (Nat.lt_neq _ _
      (NativeCxxLogic.fetch_root _ _ _ _ (map_fetch _ _ _ _ _ OnMap) Low)). }
  pose proof (static_bounds (actual i) T c f n a p donor known w sign ret (Automatic c :: K) Typed OK Smaller) as Bounds.
  assert (It : fetch T (at_cell c) = Some (narrowed_value a g idx))
    by exact (NativeCxxLogic.fetch_here _ _ _ [] _).
  assert (Bound : idx <= List.length rt)
    by (unfold idx; destruct (static_rank_case _ ix Sorted) as [Eq|[Lt _]]; lia).
  assert (Fits : forall v r, nth_error rt idx = Some (v,r) -> fits_wide (fst r) /\ fits_wide (snd r)).
  { intros key pair H. exact (proj2 (NativeKernelObjects.every_nth _ _ _ _ _ Ready H)). }
  set (lo := low_init w sign). set (hi := high_init w sign).
  pose proof (static_adjust i u sigma own A B m op j cq gq t rt g T c f n a p donor known idx lo hi ret
    (Automatic (S f)::Automatic f::Automatic c::K) Table Rows Small Live Smaller It Bound Fits) as Project.
  set (selected := selected_bounds rt idx lo hi).
  assert (Range : fits_wide (fst selected) /\ fits_wide (snd selected)).
  { unfold selected,selected_bounds. destruct (nth_error rt idx) as [[v' pair]|] eqn:Found.
    - exact (Fits _ _ eq_refl).
    - destruct (NativeKernelLinearWrap.admitted_bounds w sign OK) as [Min Max].
      unfold lo,hi,low_init,high_init,fits_wide. cbn [fst snd]. destruct (Nat.eqb w 0); split; lia. }
  destruct (static_math_runs (actual i) M n a p donor known c f (S (S (S f))) g idx ret K l h _ _ x
     Below ltac:(lia) Next ltac:(lia) Coeff Fit (proj1 Range) (proj2 Range))
    as (d & ll & hh & ctl & Le & Result & Done).
  exists d,ll,hh,ctl. split; [lia|]. split; [exact Result|].
  eapply reads_join; [apply reads_client; exact Gate|].
  eapply reads_join; [exact Find|].
  eapply reads_join; [exact Guard|].
  eapply reads_join; [apply reads_client; exact Bounds|].
  eapply reads_join; [exact Project|]. apply reads_client. exact Done.
Qed.
