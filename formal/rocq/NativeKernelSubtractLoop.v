(* Start on the two stores after the local copy. Extract the iteration
   length from the map, the first cursor and sentinel from the tree.
   Return the resulting terms on success. On refusal or overflow the
   local copy is destroyed, including every node inserted by the loop. *)
From Stdlib Require Import List Sorting.Sorted ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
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
  NativeKernelSubscriptOperands NativeKernelOrderedTableEnd NativeKernelSubtractEntry NativeKernelSubtractSchedule NativeKernelSubtractTraversal.
Import ListNotations.
Local Open Scope nat_scope.

Local Open Scope exec_scope.

Definition source_loop E a b steps :=
  first <- term_method E tb_begin [RLoc (at_cell b)] ;
  last <- term_method E tb_end [RLoc (at_cell b)] ;
  match first, last with
  | RVal (VObj _ [(_,VPtr p)]), RVal (VObj _ [(_,VPtr None)]) =>
      source_rows E a steps p
  | _, _ => undefined
  end.

Definition checker_loop E F c d h :=
  donor <- load (at_cell d) ;
  match donor with
  | VMap _ _ _ xs => checker_rows E F c d h 0 (length xs)
  | _ => undefined
  end.

Theorem managed_loop : forall E address f a c b d g h t u M n V m R D,
  term_pair E f a c b d g h t u (State M n) (State V m) ->
  below m V -> rows t = enc_terms R -> increasing R -> rows_fit R ->
  rows u = enc_terms D -> rows_fit D ->
  exists steps s w how,
    intervals m n steps /\ bounded_log m n (next w) (next s) steps /\
    (exists k, n <= k /\ managed E address a c b d h u 0 (State M k) (State V m) steps) /\
    ends (source_loop E a b steps) (State M n) (exit_at s how) /\
    (forall F, Forall (routed F) steps -> ends (checker_loop E F c d h) (State V m) (exit_at w how)) /\
    walk_result E a c b d h u R D steps s w how.
Proof.
  intros E address f a c b d g h t u M n V m R D Pair BV Rows Inc Fit Donor Good.
  pose proof Pair as [_ [_ [_ [_ [U Bound _ Lookup]]]]].
  cbn [memory] in Lookup.
  destruct (begin_clock E (RInt (KU 32)) (RInt (KI 128)) _ index_steady M n b u _ _ U Bound)
    as [[[M1 n1] r| | |] [Begin Post]]; try contradiction.
  destruct Post as [Mem [Time ->]]. cbn [memory next] in Mem, Time. subst M1.
  destruct (end_clock E (RInt (KU 32)) (RInt (KI 128)) _ index_steady M n1 b)
    as [[[M2 n2] r| | |] [End Post]]; try contradiction.
  destruct Post as [Mem [Later ->]]. cbn [memory next] in Mem, Later. subst M2.
  destruct (managed_rows D E address f a c b d g h t u M n2 V m 0 R
    (later_pair _ _ _ _ _ _ _ _ _ _ _ _ _ n2 Pair ltac:(lia)) BV Rows Inc Fit Donor Good)
    as (steps & s & w & how & Times & Bounds & Src & Left & Right & Result).
  assert (Range : intervals m n steps).
  { cbn [next] in Times. eapply earlier_intervals; [exact Times|lia|lia]. }
  exists steps,s,w,how. split; [exact Range|]. split.
  { destruct Bounds as [M0 [N0 Tail]]. cbn [next] in M0,N0. split; [exact M0|]. split; [lia|exact Tail]. }
  split; [exists n2; split; [lia|exact Src]|]. split.
  - eapply completed_chain; [exact Begin|]. eapply completed_chain; [exact End|exact Left].
  - split; [|exact Result]. intros F Route.
    assert (Read : ends (load (at_cell d)) (State V m)
      (Returned (State V m) (VMap None (RInt (KU 32)) (RInt (KI 128)) (rows u)))).
    { exists 0. intros k _. unfold load. cbn [memory]. rewrite (fetch_cell _ _ _ _ Lookup). reflexivity. }
    eapply completed_chain; [exact Read|]. cbv beta iota. rewrite Donor, length_terms. exact (Right _ Route).
Qed.

Theorem subtract_loop_schedules : forall E address f a c b d g h t u M n V m R D,
  term_pair E f a c b d g h t u (State M n) (State V m) ->
  below m V -> rows t = enc_terms R -> increasing R -> rows_fit R ->
  rows u = enc_terms D -> rows_fit D ->
  exists steps s w how,
    intervals m n steps /\ bounded_log m n (next w) (next s) steps /\
    (exists k, n <= k /\ sourced E address a c b d h u 0 (State M k) (State V m) steps) /\
    ends (source_loop E a b steps) (State M n) (exit_at s how) /\
    (forall F, Forall (routed F) steps -> ends (checker_loop E F c d h) (State V m) (exit_at w how)) /\
    walk_result E a c b d h u R D steps s w how.
Proof. intros E address. exact (managed_loop E (prior_strategy address)). Qed.

Theorem subtract_loop : forall E address f a c b d g h t u M n V m R D,
  term_pair E f a c b d g h t u (State M n) (State V m) ->
  below m V -> rows t = enc_terms R -> increasing R -> rows_fit R ->
  rows u = enc_terms D -> rows_fit D ->
  exists steps s w how,
    intervals m n steps /\ Forall (routed (replay_policy E steps)) steps /\
    (exists k, n <= k /\ sourced E address a c b d h u 0 (State M k) (State V m) steps) /\
    ends (source_loop E a b steps) (State M n) (exit_at s how) /\
    ends (checker_loop E (replay_policy E steps) c d h) (State V m) (exit_at w how) /\
    walk_result E a c b d h u R D steps s w how.
Proof.
  intros E address f a c b d g h t u M n V m R D Pair BV Rows Inc Fit Donor Good.
  destruct (subtract_loop_schedules E address _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pair BV Rows Inc Fit Donor Good)
    as (steps & s & w & how & Times & _ & Src & Left & Right & Result).
  pose proof (one_policy E _ _ _ Times) as Route.
  exists steps,s,w,how. split; [exact Times|]. split; [exact Route|]. split; [exact Src|].
  split; [exact Left|]. split; [exact (Right _ Route)|exact Result].
Qed.

Definition release_terms a :=
  root_owner <- peek (member (at_cell a) s_root) ;
  deleting root_owner ;; free_cell a.

Definition discard_on_error (cleanup : exec unit) (body : exec bool) :=
  unwinding cleanup (ok <- body ; if ok then ret true else cleanup ;; ret false).

Lemma clean_exit : forall body cleanup s t u how, how <> Continue ->
  ends body s (exit_at t how) -> ends cleanup t (Returned u tt) ->
  ends (discard_on_error cleanup body) s (exit_at u how).
Proof.
  intros body cleanup s t u [| |e] Bad [i Run] [j Clean]; [contradiction| |].
  all: exists (i+j); intros k H; unfold discard_on_error, unwinding, chain;
    rewrite Run by lia; cbn [exit_at]; rewrite Clean by lia; reflexivity.
Qed.

Lemma release_pair : forall E f a c b d g h t u M n V m,
  term_pair E f a c b d g h t u (State M n) (State V m) ->
  let N := drop a (dropped t M) in let W := drop c V in
  ends (release_terms a) (State M n) (Returned (State N n) tt) /\
  ends (free_cell c) (State V m) (Returned (State W m) tt) /\
  table_holds index_domain index_less N b u /\
  lookup d W = Some (Cell h (VMap None (RInt (KU 32)) (RInt (KI 128)) (rows u))) /\
  touches (a :: cells t) M N /\ touches [c] V W.
Proof.
  intros E f a c b d g h t u M n V m [AB [CD [Live [[T _ _ Map] [U _ _ Right]]]]] N W.
  cbn [memory] in T, U, Map, Right.
  pose proof (owner_apart E _ _ _ _ _ _ _ _ _ T U (ex_intro _ f Live) AB) as Apart.
  destruct (table_object _ _ _ _ _ T) as [ga L].
  pose proof (table_owned _ _ _ _ _ T) as Unique. apply NoDup_cons_iff in Unique as [Out Nodes].
  assert (Frame : touches (a :: cells t) M N).
  { intros x H. unfold N. rewrite lookup_drop_other by (intros ->; apply H; now left).
    apply lookup_dropped_other. intros I. apply H. now right. }
  split.
  - assert (Run : wp (release_terms a) (fun s _ => s = State N n) (fun _ _ => False) (State M n)).
    { unfold release_terms. apply wp_chain. eapply wp_peek with (v := owner_of t).
      - eapply fetch_member; [exact (fetch_cell _ _ _ _ L)|reflexivity].
      - apply wp_chain. eapply delete_tree_spec; [exact (table_nodes _ _ _ _ _ T)|exact Nodes|].
        eapply wp_free_drop; [rewrite lookup_dropped_other by exact Out; exact L|reflexivity]. }
    destruct Run as [[s []| | |] [End Post]]; try contradiction. now subst s.
  - split.
    + exists 0. intros k _. unfold free_cell. cbn [memory next]. rewrite (remove_cell_drop _ _ _ Map). reflexivity.
    + split; [eapply table_frame; [exact U|intros x I; exact (Frame x (Apart x I))]|].
      split; [unfold W; rewrite lookup_drop_other by congruence; exact Right|].
      split; [exact Frame|]. intros x H. apply lookup_drop_other. intros ->. apply H. now left.
Qed.

Lemma failed_pair : forall E a c b d h u R D steps s w how,
  walk_result E a c b d h u R D steps s w how ->
  exists f g t, term_pair E f a c b d g h t u s w.
Proof.
  intros E a c b d h u R D steps s w [| |e] H.
  - destruct H as (_ & _ & f & g & t & Pair & _). now exists f,g,t.
  - destruct H as (? & ? & ? & ? & _ & _ & _ & f & g & t & Pair & _). now exists f,g,t.
  - destruct H as (? & ? & ? & ? & _ & _ & _ & _ & _ & f & g & t & Pair & _). now exists f,g,t.
Qed.
