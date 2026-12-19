(* Replay the entire post-copy loop and its error expression using
   one checker policy. In particular construction can throw before the
   local copy is released. *)
From Stdlib Require Import String List Sorting.Sorted ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxSemantics NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeKernelProgram NativeKernelFrameBuffer
  NativeKernelOrderedTable NativeKernelOrderedTableEqual NativeKernelOrderedTableRotate
  NativeKernelOrderedTableRemovePure NativeKernelOrderedTableRemoveErase
  NativeKernelOrderedTableStorage NativeKernelOrderedTableInsert NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory NativeKernelOrderedTableKeys
  NativeKernelOrderedTableSurvivors NativeKernelOrderedTableBorrow NativeKernelSubscriptRows NativeKernelSubscriptStep NativeKernelSubscriptBorrow
  NativeKernelSubscriptWrite NativeKernelSubscriptReplay NativeKernelSubscriptPlacement NativeWideSource
  NativeCxxMaps NativeKernelOrderedTableOutside NativeKernelSubscriptSubtract
  NativeKernelOrderedTableHeights NativeKernelOrderedTableRemoveSuccessor
  NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelLinear NativeKernelSubscriptAllocation
  NativeKernelSubscriptOperands NativeKernelOrderedTableEnd NativeKernelSubtractEntry NativeKernelSubtractSchedule NativeKernelSubtractTraversal NativeKernelSubtractLoop
  NativeKernelInterface NativeKernelSubtractExits NativeKernelSubtractDiagnostic NativeKernelSubtractReporting NativeKernelSubtractAgreement
  NativeKernelOrderedTableCopy NativeKernelSubtractCopy.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Lemma later_stores : forall E f a c b d g h t u M n V m j k,
  term_pair E f a c b d g h t u (State M n) (State V m) -> n <= j ->
  term_pair E f a c b d g h t u (State M j) (State V k).
Proof.
  intros E f a c b d g h t u M n V m j k Pair Time.
  destruct (later_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pair Time)
    as [A [B [L [[T R X Y] [U S W Z]]]]].
  split; [exact A|]. split; [exact B|]. split; [exact L|].
  split; constructor; assumption.
Qed.

Definition exit_policy E steps m j x y how :=
  match phase x y how with
  | None => replay_policy E steps
  | Some _ => report_policy E steps m j
  end.

Lemma one_exit_policy : forall E steps m n k l x y how,
  intervals m n steps -> bounded_log m n k l steps ->
  let p := after_clock how k in let q := after_clock how l in
  let F := exit_policy E steps p q x y how in
  Forall (routed F) steps /\
  (forall site, phase x y how = Some site -> text_request F p site = text_request E q site) /\
  forall w, delivered F p x y how w = delivered E q x y how w.
Proof.
  intros E steps m n k l x y how I B p q F.
  assert (Later : k <= p) by (unfold p; destruct how; cbn [after_clock]; lia).
  assert (Text : forall site, phase x y how = Some site -> text_request F p site = text_request E q site).
  { intros site H. unfold F, exit_policy. rewrite H. apply report_request. }
  split.
  - unfold F, exit_policy. destruct (phase x y how).
    + exact (report_rows E _ _ _ _ _ _ _ I B Later).
    + exact (one_policy E _ _ _ I).
  - split; [exact Text|]. intros w. unfold delivered.
    destruct how; cbn [phase] in Text |- *.
    + destruct (in_kind (KI 128) (x-y)); [reflexivity|].
      now rewrite (Text Constant eq_refl).
    + now rewrite (Text Coefficient eq_refl).
    + reflexivity.
Qed.

Definition output_ok E a c b d h u R D x y site_clock how s w :=
  exits E a c b d h u R D x y s w (after_constant x y how) /\
  (forall site, phase x y how = Some site ->
    match text_request E site_clock site with
    | Some e => only_allocation e
    | None => core_error (malformed (detail site))
    end).

Lemma diagnostic_status : forall E n site,
  match text_request E n site with
  | Some e => only_allocation e
  | None => core_error (malformed (detail site))
  end.
Proof.
  intros. destruct (text_request E n site) as [e|] eqn:Answer.
  - exact (serve_kind _ _ _ _ _ Answer).
  - exists 6%Z,(detail site). split; [lia|reflexivity].
Qed.

Definition managed_pair E address sc env a c b d h u M n V m R D x y :=
  exists steps pre view how s w,
    let j := after_clock how (next pre) in let k := after_clock how (next view) in
    let F := exit_policy E steps k j x y how in
    intervals m n steps /\ bounded_log m n (next view) (next pre) steps /\
    Forall (routed F) steps /\
    (forall site, phase x y how = Some site -> text_request F k site = text_request E j site) /\
    (exists z, n <= z /\ managed E address a c b d h u 0 (State M z) (State V m) steps) /\
    walk_result E a c b d h u R D steps pre view how /\
    j <= next s /\ k <= next w /\
    (phase x y how <> None -> j < next s /\ k < next w) /\
    ends (reported E E sc env x y (release_terms a) (source_loop E a b steps)) (State M n)
      (delivered E j x y how s) /\
    ends (reported E F sc env x y (free_cell c) (checker_loop E F c d h)) (State V m)
      (delivered E j x y how w) /\
    output_ok E a c b d h u R D x y j how s w.

Definition reported_pair E address := managed_pair E (prior_strategy address).

Theorem managed_report : forall E address sc env f a c b d g h t u M n V m R D x y,
  term_pair E f a c b d g h t u (State M n) (State V m) ->
  below m V -> rows t = enc_terms R -> rows_fit R ->
  rows u = enc_terms D -> rows_fit D -> fits_wide x -> fits_wide y ->
  managed_pair E address sc env a c b d h u M n V m R D x y.
Proof.
  intros E address sc env f a c b d g h t u M n V m R D x y Pair BV Rows Fit Donor Good X Y.
  pose proof Pair as [_ [_ [_ [[T _ _ _] _]]]].
  destruct (managed_loop E address _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pair BV Rows
    (live_increasing _ _ _ _ T Rows) Fit Donor Good)
    as (steps & [N l] & [W p] & how & Times & Bounds & Src & Left & Right & Post).
  cbn [next] in Bounds.
  pose (j := after_clock how l). pose (k := after_clock how p).
  pose (F := exit_policy E steps k j x y how).
  destruct (one_exit_policy E _ _ _ _ _ x y how Times Bounds) as [Route [Text Same]].
  destruct (failed_pair _ _ _ _ _ _ _ _ _ _ _ _ _ Post) as (f' & g' & last & Final).
  pose proof Final as [_ [_ [_ [[_ B _ _] _]]]].
  assert (BW : below p W).
  { destruct how.
    - exact (proj1 (proj2 Post)).
    - destruct Post as (? & ? & ? & ? & _ & _ & Bound & _). exact Bound.
    - destruct Post as (? & ? & ? & ? & _ & _ & _ & _ & Bound & _). exact Bound. }
  pose (N' := drop a (dropped last N)). pose (W' := drop c W).
  assert (Clean : forall z, l <= z ->
    ends (release_terms a) (State N z) (Returned (State N' z) tt)).
  { intros z Time. exact (proj1 (release_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (later_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ Final Time))). }
  assert (Free : forall z, p <= z ->
    ends (free_cell c) (State W z) (Returned (State W' z) tt)).
  { intros z Time. exact (proj1 (proj2 (release_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (later_stores _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z Final (le_n l))))). }
  destruct (delivery E E sc env x y _ _ _ _ _ _ how B Y Left Clean) as (l' & Lo & More & A).
  destruct (delivery E F sc env x y _ _ _ _ _ _ how BW Y (Right F Route) Free) as (p' & Hi & Next & C).
  exists steps,(State N l),(State W p),how,
    (State (kept (after_constant x y how) N N') l'),(State (kept (after_constant x y how) W W') p').
  cbn [next]. split; [exact Times|]. split; [exact Bounds|]. split; [exact Route|].
  split; [exact Text|]. split; [exact Src|]. split; [exact Post|].
  split; [exact Lo|]. split; [exact Hi|]. split; [intros H; auto|].
  split; [exact A|]. split; [rewrite <- Same; exact C|].
  split; [|intros; apply diagnostic_status].
  destruct (after_constant x y how) as [| |e] eqn:Decision.
  - destruct how; try discriminate. cbn [after_constant] in Decision.
    destruct (in_kind (KI 128) (x-y)) eqn:OK; [|discriminate].
    destruct Post as (_ & _ & f0 & g0 & t0 & P & Output & Fit').
    split; [now apply wide_in_kind|]. split; [exact Fit'|]. exists f0,g0,t0.
    split; [|exact Output]. eapply later_stores; [exact P|cbn [next after_clock] in Lo; lia].
  - destruct (release_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ Final) as (_ & _ & Kept & Map & _).
    exact (conj Kept (conj Map I)).
  - destruct (release_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ Final) as (_ & _ & Kept & Map & _).
    split; [exact Kept|]. split; [exact Map|].
    destruct how; cbn [after_constant] in Decision; try discriminate.
    + destruct (in_kind (KI 128) (x-y)); discriminate.
    + injection Decision as ->. destruct Post as (? & ? & ? & ? & _ & _ & Kind & _). exact Kind.
Qed.

Theorem subtract_reported : forall E address sc env f a c b d g h t u M n V m R D x y,
  term_pair E f a c b d g h t u (State M n) (State V m) ->
  below m V -> rows t = enc_terms R -> rows_fit R ->
  rows u = enc_terms D -> rows_fit D -> fits_wide x -> fits_wide y ->
  reported_pair E address sc env a c b d h u M n V m R D x y.
Proof. intros E address. exact (managed_report E (prior_strategy address)). Qed.

Theorem copy_then_report : forall E sc env f M n a b t u d h V m R D x y,
  table_holds index_domain index_less M a t ->
  table_rep E (RInt (KU 32)) (RInt (KI 128)) f index_domain index_less b d None h u
    (State M n) (State V m) ->
  below m V -> rows t = enc_terms R -> rows_fit R -> rows u = enc_terms D ->
  rows_fit D -> fits_wide x -> fits_wide y ->
  wp (copy_local E a)
    (fun s r => exists t',
      r = RVal (VObj s_table [(s_root,owner_of t')]) /\ copy_of t t' /\ rows t' = enc_terms R /\
      forall address proposals,
        copy_space E (copy_blocks E n f address) address (cells t') (cells u) = true ->
        let k := next s in
        let start := install_tree (memory s) k t' in
        let checker := install_map V m t' in
        reported_pair E proposals sc env k m b d h u (memory start) (S k)
          (memory checker) (S m) R D x y)
    (fun s e => memory s = M /\ only_allocation e) (State M n).
Proof.
  intros E sc env f M n a b t u d h V m R D x y T U BV Rows Fit Donor Good X Y.
  pose proof U as [_ B _ _].
  eapply wp_mono; [exact (table_copy_construct_spec E _ _ _ index_steady M n a t _ _
    T B (scalar_copyable _ _ Rows Fit))| |].
  - intros [W k] r (Time & Bound & t' & L & Return & Copy & Ext & Cells & Unique & Fresh & Nodes).
    cbn [memory next] in *.
    assert (NewRows : rows t' = enc_terms R) by (rewrite (proj1 (copy_rows _ _ Copy)); exact Rows).
    exists t'. split; [exact Return|]. split; [exact Copy|]. split; [exact NewRows|].
    intros address proposals Space.
    pose proof (copied_pair E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T U BV Time Bound Copy Ext Unique Fresh Nodes Space) as Pair.
    assert (Next : below (S m) (memory (install_map V m t'))).
    { apply below_cons; [eapply below_le; [exact BV|lia]|lia]. }
    exact (subtract_reported E proposals sc env _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Pair Next NewRows Fit Donor Good X Y).
  - intros s e [Store Bad]. exact (conj Store (scalar_copy_failure _ _ _ Rows Bad)).
Qed.

(* Both the prefix and any enclosing continuation can use the original
   allocator. This covers whole operations with arbitrarily many needs. *)
Lemma outside_log : forall steps m n k l op,
  intervals m n steps -> Forall (before_exit k l) steps ->
  op < m \/ k <= op -> request_log steps op = None.
Proof.
  induction steps as [|[A [[i j]|]] rest IH]; intros m n k l op Times Bounds Out; [reflexivity| |].
  all: apply Forall_cons_iff in Bounds as [Head Tail]; cbn [request_log].
  - destruct Times as [Start [_ Later]]. cbn [before_exit request_at] in Head.
    rewrite (proj2 (Nat.eqb_neq op i)) by lia.
    exact (IH _ _ _ _ op Later Tail ltac:(lia)).
  - exact (IH _ _ _ _ _ Times Tail Out).
Qed.

Lemma policy_away : forall E steps k j x y how op,
  request_log steps op = None -> (phase x y how <> None -> op <> k) ->
  let F := exit_policy E steps k j x y how in
  (forall d, demand_of F op d = demand_of E op d) /\
  (forall d a b, invalid_length F op d a b = invalid_length E op d a b) /\
  forall i r, refuses F op i r = refuses E op i r.
Proof.
  intros E steps k j x y how op No Other F. unfold F, exit_policy.
  destruct (phase x y how) as [site|].
  - assert (Skip : Nat.eqb op k = false) by (apply Nat.eqb_neq, Other; discriminate).
    split.
    + intros []; unfold demand_of, capacity_for, array, room, text_room;
        cbn [report_policy NativeCxxPlatform.grown object_size object_alignment max_size spare row_size row_alignment
          shared_size shared_alignment text_limit inline_text]; try rewrite Skip; reflexivity.
    + split; [intros []; reflexivity|]. intros i r. cbn [report_policy refuses].
      rewrite Skip. apply untouched_requests. auto.
  - split; [intros []; reflexivity|]. split; [intros []; reflexivity|].
    intros; apply untouched_requests; auto.
Qed.

Theorem exit_frame : forall E steps m n k l x y how op,
  intervals m n steps -> bounded_log m n k l steps ->
  let p := after_clock how k in let q := after_clock how l in
  let F := exit_policy E steps p q x y how in
  (op < m \/ k <= op) -> (phase x y how <> None -> op <> p) ->
  forall needs i, serve F op i needs = serve E op i needs.
Proof.
  intros E steps m n k l x y how op Times [Begin [_ End]] p q F Out Away.
  destruct (policy_away E steps p q x y how op (outside_log _ _ _ _ _ _ Times End Out) Away)
    as [Demand [Invalid Refusal]].
  induction needs as [|d needs IH]; intros i; [reflexivity|].
  cbn [serve]. unfold F. rewrite Demand. destruct (demand_of E op d).
  - now rewrite Invalid.
  - apply IH.
  - now rewrite Refusal, IH.
Qed.
