(* The in-order walk has a different operation counter on each heap.
   Each trial records the platform at the source subscript and, only
   on a miss, the checker row counter and source allocation counter. *)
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
  NativeKernelSubscriptOperands NativeKernelOrderedTableEnd NativeKernelSubtractEntry.
Import ListNotations.
Local Open Scope nat_scope.

Local Open Scope exec_scope.

Record trial := Trial { allocator : platform; request_at : option (nat * nat) }.

Definition serves_row F m := serve F m 0 [Row (RInt (KU 32)) (RInt (KI 128))].
Definition serves_node A j := serve A j 0 [Object (RClass s_node)].

Definition routed F step :=
  match request_at step with
  | None => True
  | Some (m,j) => serves_row F m = serves_node (allocator step) j
  end.

Fixpoint intervals (m n : nat) (steps : list trial) : Prop :=
  match steps with
  | [] => True
  | Trial _ None :: tail => intervals m n tail
  | Trial _ (Some (i,j)) :: tail => m <= i /\ n <= j /\ intervals (S i) (S j) tail
  end.

Lemma earlier_intervals : forall steps m n i j,
  intervals i j steps -> m <= i -> n <= j -> intervals m n steps.
Proof.
  induction steps as [|[A [[p q]|]] steps IH]; intros m n i j H L R; cbn [intervals] in *; auto.
  destruct H as [? [? T]]. split; [lia|]. split; [lia|exact T].
  eapply IH; eassumption.
Qed.

Fixpoint request_log (steps : list trial) (op : nat) : option bool :=
  match steps with
  | [] => None
  | Trial _ None :: tail => request_log tail op
  | Trial A (Some (m,j)) :: tail =>
      if Nat.eqb op m then Some (refuses A j 0 (node_request A)) else request_log tail op
  end.

Definition replay_policy E steps :=
  allocation_policy E (fun op i r =>
    match request_log steps op, i with
    | Some denied, 0 => denied
    | _, _ => refuses E op i r
    end).

Lemma untouched_requests : forall E steps op i r,
  request_log steps op = None \/ i <> 0 ->
  refuses (replay_policy E steps) op i r = refuses E op i r.
Proof.
  intros E steps op i r H. cbn [replay_policy allocation_policy refuses].
  destruct (request_log steps op), i; intuition discriminate.
Qed.

Lemma one_policy : forall E steps m n,
  intervals m n steps -> Forall (routed (replay_policy E steps)) steps.
Proof.
  intros E steps.
  assert (Log : forall xs m n, intervals m n xs ->
    forall F : platform,
      (forall i denied, m <= i -> request_log xs i = Some denied ->
         forall r, refuses F i 0 r = denied) -> Forall (routed F) xs).
  { induction xs as [|[A [[i j]|]] xs IH]; intros m n H F Agree; [constructor| |].
    - cbn [intervals] in H. destruct H as [Mi [Nj Tail]]. constructor.
      + specialize (Agree i _ Mi ltac:(cbn [request_log]; rewrite Nat.eqb_refl; reflexivity)).
        cbn [routed request_at allocator]. unfold serves_node, serves_row.
        cbn [serve demand_of bytes]. rewrite (proj2 (Z.ltb_ge _ _) (proj2 (row_positive F _ _))).
        rewrite (proj2 (Z.ltb_ge _ _) (object_bounded A _)), Agree. reflexivity.
      + eapply IH; [exact Tail|]. intros k denied Later Log r. apply Agree; [lia|].
        cbn [request_log]. rewrite (proj2 (Nat.eqb_neq k i)) by lia. exact Log.
    - constructor; [exact I|eapply IH; eassumption]. }
  intros m n Times. eapply Log; [exact Times|].
  intros i denied _ Found r. cbn [replay_policy allocation_policy refuses]. now rewrite Found.
Qed.

Lemma replay_row : forall E F c g R v V m out,
  index_domain (V_index v) -> increasing R ->
  lookup c V = Some (Cell g (VMap None (RInt (KU 32)) (RInt (KI 128)) (enc_terms R))) ->
  (has_key v R = false -> serves_row F m = serves_row E m) ->
  ends (checker_subscript E c v) (State V m) out ->
  ends (checker_subscript F c v) (State V m) out.
Proof.
  intros E F c g R v V m out D Inc L Same End.
  let t := constr:(subscript_rows_after (has_key v R) (below_count v R) (V_index v) (wide 0) (enc_terms R)) in
    pose (rs := t).
  pose (result := fun P =>
    if has_key v R then Returned (State V m) (RLoc (mapped_place c g (below_count v R)))
    else match serves_row P m with
         | None => Returned (State (update c (Cell (S g)
             (VMap None (RInt (KU 32)) (RInt (KI 128)) rs)) V) (S m))
             (RLoc (mapped_place c (S g) (below_count v R)))
         | Some e => Raised (State V (S m)) e end).
  assert (Run : forall P, ends (checker_subscript P c v) (State V m) (result P)).
  { intros P.
    assert (W : wp (checker_subscript P c v) (fun u y => result P = Returned u y)
        (fun u e => result P = Raised u e) (State V m)).
    { eapply subscript_rows with (xv := wide 0);
        [exact L|exact (scalar_key _ D)|reflexivity|exact (term_position R v _ Inc)| |].
      - intros xs u Ready _. unfold result, serves_row, u, subscript_store.
        destruct (has_key v R); [reflexivity|]. rewrite (Ready eq_refl). reflexivity.
      - intros e Miss Fail _. unfold result, serves_row. now rewrite Miss, Fail. }
    destruct W as [[u y|u e| |] [Done Post]]; try contradiction; rewrite Post; exact Done. }
  rewrite (same_end _ _ _ _ _ End (Run E)).
  replace (result E) with (result F); [apply Run|].
  unfold result. destruct (has_key v R); [reflexivity|now rewrite (Same eq_refl)].
Qed.

Definition donor_key d h i := member (extend h (at_cell d) (PRow i)) s_first.

Lemma load_index : forall V m d h rs i v y,
  lookup d V = Some (Cell h (VMap None (RInt (KU 32)) (RInt (KI 128)) rs)) ->
  nth_error rs i = Some (V_index v,wide y) ->
  ends (load (donor_key d h i)) (State V m) (Returned (State V m) (V_index v)).
Proof.
  intros V m d h rs i v y L R.
  assert (F : fetch V (donor_key d h i) = Some (V_index v)).
  { eapply fetch_member with (v := VPair (V_index v) (wide y)); [|reflexivity].
    exact (fetch_extend V (at_cell d) (PRow i) _ _ _ L (fetch_cell _ _ _ _ L)
      ltac:(cbn [step_get]; rewrite R; reflexivity)). }
  exists 0. intros k _. unfold load. cbn [memory]. rewrite F. reflexivity.
Qed.

Definition source_entry E A a z :=
  r <- term_subscript A a z ;
  match r with
  | RLoc p => change_entry E p (node_mapped z) (erase_entry E a z)
  | _ => undefined
  end.

Definition map_entry E F c d h i :=
  k <- load (donor_key d h i) ;
  r <- map_subscript F kernel_layout natural_order (at_cell c) k ;
  match r with
  | RLoc q => change_entry E q (mapped_place d h i) (map_erase kernel_layout natural_order (at_cell c) k)
  | _ => undefined
  end.

Inductive progress := Continue | Overflow | Failed (e : exception_kind).

Definition exit_at s how : outcome state bool :=
  match how with Continue => Returned s true | Overflow => Returned s false | Failed e => Raised s e end.

Lemma interrupted_chain : forall A B (op : exec A) (f : A -> exec B) s t e,
  ends op s (Raised t e) -> ends (chain op f) s (Raised t e).
Proof. intros A B op f s t e [k H]. exists k. intros j J. unfold chain. now rewrite H. Qed.

Definition advances m n (s w : state) event :=
  match event with
  | None => m < next w /\ n < next s
  | Some (i,j) => m <= i < next w /\ n <= j < next s
  end.

Definition entry_exit E a c b d h u R v y s w how :=
  match how with
  | Continue => after_entry E a c b d h u R v y s w true
  | Overflow => after_entry E a c b d h u R v y s w false
  | Failed e => only_allocation e /\ has_key v R = false
  end.

Theorem run_entry : forall E address f a c b d g h t u M n V m R i z v y,
  term_pair E f a c b d g h t u (State M n) (State V m) ->
  below m V -> rows t = enc_terms R -> increasing R -> rows_fit R ->
  nth_error (cells u) i = Some z -> nth_error (rows u) i = Some (V_index v,wide y) ->
  fits_index v -> fits_wide y ->
  let A := terms_policy E address f t u in
  exists event s w how,
    advances m n s w event /\
    ends (source_entry E A a z) (State M n) (exit_at s how) /\
    (forall F, routed F (Trial A event) -> ends (map_entry E F c d h i) (State V m) (exit_at w how)) /\
    entry_exit E a c b d h u R v y s w how /\
    match how with
    | Failed e => memory s = M /\ w = State V (S m) /\
        exists j, event = Some (m,j) /\ serves_node A j = Some e
    | _ => True
    end.
Proof.
  intros E address f a c b d g h t u M n V m R i z v y Pair BV Rows Inc Fit C Row Iv Y A.
  destruct (donor_reads _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pair C Row) as (_ & _ & _ & Borrow).
  pose proof Pair as [_ [_ [_ [[_ _ _ Map] [U _ _ Right]]]]].
  rewrite Rows in Map.
  pose proof (load_index _ m _ _ _ _ _ _ Right Row) as Key.
  pose proof (table_keys _ _ _ _ _ U) as Keys.
  apply Forall_forall with (x := (V_index v,wide y)) in Keys; [|exact (nth_error_In _ _ Row)].
  change (index_domain (V_index v)) in Keys.
  destruct (open_entry E address _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pair BV Rows Inc Borrow)
    as [[s r|s e| |] [Source Post]]; try contradiction.
  2: { destruct Post as [Keep [Miss [j [Time [Fail [Storage Replay]]]]]].
       exists (Some (m,j)),s,(State V (S m)),(Failed e).
       split; [split; [cbn [next]; lia|exact Time]|].
       split; [eapply interrupted_chain; exact Source|]. split.
       - intros F Route. eapply completed_chain; [exact Key|]. eapply interrupted_chain.
         eapply replay_row; [exact Keys|exact Inc|exact Map| |exact Replay].
         intros _. unfold serves_row at 2. rewrite node_view_request. exact Route.
       - split; [exact (conj Storage Miss)|]. split; [exact Keep|]. split; [reflexivity|].
         exists j. auto. }
  destruct Post as [Ns [P [p [Grant [-> [[w checkref| | |] [Run Post]]]]]]]; try contradiction.
  destruct Post as [Time Ready].
  pose proof Ready as (f' & g' & t' & q & _ & -> & _ & _ & _ & _).
  destruct (subtract_entry E a c b d h u R v s w _ _ i z y Ready Inc Fit Iv Y C Row)
    as (s' & w' & done & Left & RightRun & Later & Next & After).
  assert (Policy : exists event, advances m n s' w' event /\
    forall F, routed F (Trial A event) -> has_key v R = false -> serves_row F m = serves_row P m).
  { unfold replay_for in Grant. destruct (has_key v R) eqn:Found.
    - exists None. split; [cbn [advances subscript_generation] in *; lia|intros; discriminate].
    - destruct Grant as [j [[Lo Hi] [_ ->]]].
      assert (B : p < next s).
      { destruct Ready as (f0 & g0 & t0 & node_id & Loc & _ & At & _ & _ & _ & _ & _ & [T Bound _ _] & _).
        unfold node_mapped, member, at_cell in Loc. injection Loc as <-.
        exact (nodes_cells_below _ _ _ _ _ (table_nodes _ _ _ _ _ T) Bound (nth_error_In _ _ At)). }
      exists (Some (m,j)). split; [cbn [advances subscript_generation] in *; lia|].
      intros F Route _. unfold serves_row at 2. rewrite node_view_request. exact Route. }
  destruct Policy as [event [Clock Route]].
  exists event,s',w',(if done then Continue else Overflow). split; [exact Clock|].
  split.
  - eapply completed_chain; [exact Source|]. destruct done; exact Left.
  - split.
    + intros F Use. eapply completed_chain; [exact Key|].
      eapply completed_chain; [eapply replay_row; [exact Keys|exact Inc|exact Map|exact (Route F Use)|exact Run]|].
      destruct done; exact RightRun.
    + destruct done; split; auto.
Qed.
