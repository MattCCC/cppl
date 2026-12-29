From Stdlib Require Import List Arith Bool ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxLogic NativeCxxHeapLogic NativeCxxSemantics NativeCxxMachine NativeCxxPlatform
  NativeKernelProgram NativeKernelLinearState NativeKernelEncoding NativeKernelObjects NativeKernelOrderedTable
  NativeKernelOrderedTableRotate NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers
  NativeUnrPlatforms NativeUnrScope NativeUnrBufferMachine NativeUnrTableMachine
  NativeUnrTableLoan NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableTree NativeUnrTableSites
  NativeUnrTableProjection NativeUnrTableStorage NativeUnrTableRouting
  NativeUnrTableAllocation NativeUnrTableInput NativeUnrTableReceivers NativeUnrTableIterators NativeUnrTableAgreement.
From CppL Require NativeUnrBufferSource NativeUnrLibrary NativeUnrTableLogic.
From CppL Require Import NativeUnrTableAlive NativeUnrTableOwnership NativeUnrTableOrigin.
From CppL Require Import NativeUnrTableCompared NativeUnrTableHeaderFrame NativeUnrTableCopyFrame
  NativeUnrTableStored NativeUnrTableDonors NativeUnrTableCopyReceipt NativeUnrTableAddressPath NativeUnrTableReclamation
  NativeUnrTableRegionUpdate NativeUnrTableSecured.
From CppL Require Import NativeUnrTableChecking NativeUnrTableRevisit NativeUnrTableBufferFrame.
From CppL Require NativeKernelOrderedTableCopy NativeUnrTableSubtractText.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation runs := (walk point event stepP).
Local Abbreviation store R := (memory (space R)).

Lemma before_copy : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall pre r v e t w E mem l x ds, List.length pre < n ->
  runs (initial i sigma) pre (r,v) -> stepP (r,v) = Some (e,(t,w)) ->
  copying t w = Some (E,mem,l,x,ds) -> own_copy (fst t) mem l x ds.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs pre r v e t w E mem l x ds Lt Run Step Copy.
  destruct (snd t) as [[p j]|] eqn:From;[|unfold copying in Copy;rewrite From in Copy;discriminate].
  destruct (load_source _ _ _ _ _ _ _ Step From)
    as (b & site & a & notes & u & ticks & F & tau & q & f & K & own & h & z & -> & Read & Value).
  destruct (read_next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Read Value Step)
    as [Same [-> | ->]];unfold copying in Copy;rewrite From in Copy;[|discriminate].
  cbn [A.outside A.active fst snd] in Copy.
  destruct (f z) eqn:Call;try discriminate. injection Copy as <- <- <- <- <-.
  rewrite Same.
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Run [] (reply_at (actual i)) (begun i sigma)
    (Stay _ _ _ _) (Nat.lt_le_incl _ _ Lt) (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit))
    as (pi & before & Past & View & _).
  set (raw := (F,(tau,H.PRunning (Load q f) K own h))) in *.
  destruct ticks as [|m].
  - change (B.observes i a before /\ a = raw /\ notes = []) in View.
    destruct View as [Base [-> ->]].
    unfold raw in *. pose proof (proj1 Base) as Env. cbn [fst] in Env. subst F.
    pose proof (running_source i tau own h (Load q f) K before Base) as Eq. subst before.
    pose proof (prior_dispatch _ _ _ _ Earlier (Nat.lt_le_incl _ _ Lt)) as Short.
    assert (Previous : receivers_before i sigma (List.length pre)).
    { intros es Bound. exact (Inputs es (Nat.lt_trans _ _ _ Bound Lt)). }
    destruct (secured_before (storage_at_launch Empty) i sigma Ready Ow Fit pre r _ Previous Short Run)
      as [Owned _].
    apply (Inputs pre Lt pi r b site u tau (Load q f) K own h Run Past Base Short Owned z p j _ _ Read Value Call).
    intro Check. exact (no_input_copy _ _ _ _ _ _ _ _ _ _ Check Base Read Value).
  - change (a = raw /\ P.pending i raw (S m) before) in View.
    destruct (P.pending_tick _ _ _ _ (proj2 View)) as (y & Tick & _).
    apply non_table_step_exact in Tick. destruct Tick as [_ Bad].
    destruct (read_step F tau q f K own h z p j Read Value) as [Ok|Faulted];
      unfold raw in Bad;[rewrite Ok in Bad|rewrite Faulted in Bad];discriminate.
Qed.

Lemma acquired_rows : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall pre r v e u w E mem l x ds ev t y seq, List.length pre < n ->
  runs (initial i sigma) pre (r,v) -> stepP (r,v) = Some (e,(u,w)) ->
  copying u w = Some (E,mem,l,x,ds) -> stepP (u,w) = Some (ev,(t,y)) ->
  fetch (memory mem) l = Some (enc_expression seq x) ->
  serve E (next mem) 0 ds = None ->
  exists fresh keys, outgoing (fst t) = Some fresh /\
    rows fresh = enc_terms seq /\ keyed_by fresh keys.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs pre r v e u w E mem l x ds ev t y seq
    Lt Path Load Copy Acquire Get Success.
  destruct (before_copy Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ _ _ _ _ _ Lt Path Load Copy)
    as (rs & Read & Owner & Present & Ask).
  pose proof (one_more _ _ _ _ _ Path Load) as Prefix.
  destruct (located_rows _ _ _ _ _ _ (run_shape _ _ _ _ _ Prefix)
    (proj2 (numbered_run _ _ _ _ _ Prefix)) Read Owner Present Ask)
    as (h & loc & tree & Spot & Blocks & Clock & At & Held & Low & Own & Need).
  destruct (acquire_prepared _ _ _ _ _ _ _ _ _ _ Copy Acquire) as [_ [Prepare _]].
  unfold prepare in Prepare. rewrite Copy,Spot in Prepare. rewrite <- Blocks in Held,Low.
  pose proof (placed_copy _ _ _ _ _ _ _ _ At Held Low Prepare) as Built.
  unfold NativeUnrTableSubtractText.copy_refusal in Built. rewrite Own,Clock,<- Need,Success in Built.
  destruct Built as (fresh & Copied & Out & _).
  assert (Same : enc_terms rs = enc_terms seq).
  { rewrite Read in Get. injection Get. auto. }
  destruct Held as (_ & _ & _ & Rows & Fits & Inc).
  assert (Fresh : rows fresh = enc_terms rs).
  { rewrite (proj1 (NativeKernelOrderedTableCopy.copy_rows _ _ Copied)). exact Rows. }
  exists fresh,(map fst rs). split;[exact Out|]. split;[now rewrite <- Same|].
  split;[exact (terms_indexed _ _ Fresh)|]. split.
  - apply (sorted_mapped _ _ fst (fun a b => fst a < fst b));[reflexivity|exact Inc].
  - unfold rows_fit in Fits. rewrite every_forall in Fits. apply Forall_map.
    eapply Forall_impl;[|exact Fits]. intros r0 [H _]. exact H.
Qed.

(* A copy may have rows before the first insertion at its destination.
   Follow the successful allocation and the outgoing tree into Begin. *)
Definition copied_origin i sigma n R p rows :=
  exists prefix r v e u w E mem l x ds ev t y seq gap D pending b site c notes policy m F tau
      val k K own h clear j first after post z,
    let start := ((D,pending),(A.Point (b,AtClient site (F,(tau,H.PRunning (Begin val k) K own h)))
      c notes policy,m)) in
    List.length prefix + 2 + List.length gap + 1 + List.length post <= n /\
    runs (initial i sigma) prefix (r,v) /\ stepP (r,v) = Some (e,(u,w)) /\
    copying u w = Some (E,mem,l,x,ds) /\ stepP (u,w) = Some (ev,(t,y)) /\
    fetch (memory mem) l = Some (enc_expression seq x) /\ serve E (next mem) 0 ds = None /\
    runs (t,y) gap start /\ outgoing D = outgoing (fst t) /\
    expression (at_cell (next (client h))) val = Some (p,clear) /\
    stepP start = Some (j,(first,after)) /\ runs (first,after) post z /\ fst (fst z) = R /\
    passes_table p (next (space D)) (first,after) post /\ rows = enc_terms seq.

Lemma copied_rows : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall R p rs, copied_origin i sigma n R p rs ->
  exists slot t keys, addresses R p = Some slot /\ table_in (store R) slot 0 t /\
    keyed_by t keys /\ rows t = rs.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs R p rs
    (prefix & r & v & e & u & w & E & mem & l & x & ds & ev & t & y & seq & gap & D & pending &
     b & site & c & notes & policy & m & F & tau & val & k & K & own & h & clear & j & first &
     after & post & z & Size & Path & Load & Copy & Acquire & Get & Success & Skip & Remains & Place &
     Begin & Walk & <- & Safe & ->).
  destruct (acquired_rows Empty i sigma n Ready Ow Fit Earlier Inputs prefix _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ltac:(lia) Path Load Copy Acquire Get Success) as (fresh & keys & Out & Rows & Sorted).
  pose proof (routed_join _ _ _ _ _ (one_more _ _ _ _ _ (one_more _ _ _ _ _ Path Load) Acquire) Skip)
    as Reached.
  set (pre := ((prefix ++ [e]) ++ [ev]) ++ gap) in *.
  assert (Len : List.length pre + S (List.length post) <= n).
  { unfold pre. rewrite !length_app. cbn [List.length]. lia. }
  assert (Previous : receivers_before i sigma (List.length pre)).
  { intros fs Bound. exact (Inputs fs ltac:(lia)). }
  assert (Short : List.length pre <= n) by lia.
  pose proof (proj1 (secured_before (storage_at_launch Empty) i sigma Ready Ow Fit pre _ _
    Previous (prior_dispatch _ _ _ _ Earlier Short) Reached)) as Owned.
  pose proof (proj2 (numbered_run _ _ _ _ _ Reached)) as Small.
  destruct (placed_tree D p fresh Owned Small (eq_trans Remains Out)) as [Addr Held].
  assert (Here : addresses (fst first) p = Some (next (space D)) /\
      table_in (store (fst first)) (next (space D)) 0 fresh).
  { rewrite (proj2 (begin_committed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin)).
    unfold begin_cell. rewrite Place. unfold take_tree. rewrite Remains,Out. now split. }
  destruct (table_path_frame Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ Walk
    (pre ++ [j]) _ _ _ _ ltac:(rewrite length_app;cbn [List.length];lia)
    (one_more _ _ _ _ _ Reached Begin) Safe (proj1 Here) (proj2 Here))
    as [Kept [Table _]].
  exists (next (space D)),fresh,keys. exact (conj Kept (conj Table (conj Sorted Rows))).
Qed.
