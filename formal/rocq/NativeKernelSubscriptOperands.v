(* Select the row from its in-order number. Neither the old coefficient
   nor the success of the lookup is an input to the replay. *)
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
  NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelLinear NativeKernelSubscriptAllocation.
Import ListNotations.
Local Open Scope nat_scope.


Definition term_pair E f a c b d g h t u :=
  paired_tables E (RInt (KU 32)) (RInt (KI 128)) f index_domain index_less a c b d None g h t u.

Definition terms_policy E address f t u :=
  node_allocator E (RInt (KU 32)) (RInt (KI 128)) (map f (cells t ++ cells u)) address.

Lemma reprice_pair : forall E deny f a c b d g h t u s v,
  term_pair E f a c b d g h t u s v ->
  term_pair (allocation_policy E deny) f a c b d g h t u s v.
Proof.
  intros E deny f a c b d g h t u s v [A [B [L [[T N X V] [U _ Y W]]]]].
  split; [exact A|]. split; [exact B|]. split; [exact L|].
  split; constructor; assumption.
Qed.

Lemma restore_pair : forall E deny f a c b d g h t u s v,
  term_pair (allocation_policy E deny) f a c b d g h t u s v ->
  term_pair E f a c b d g h t u s v.
Proof.
  intros E deny f a c b d g h t u s v [A [B [L [[T N X V] [U _ Y W]]]]].
  split; [exact A|]. split; [exact B|]. split; [exact L|].
  split; constructor; assumption.
Qed.

Lemma scalar_key : forall x, index_domain x -> native_key (RInt (KU 32)) x.
Proof. intros x [z [-> D]]. constructor. exact D. Qed.

Lemma term_position : forall R v s, increasing R ->
  ends (position natural_order (V_index v) (enc_terms R) 0) s
    (Returned s (below_count v R,has_key v R)).
Proof.
  intros R v s I.
  destruct (wp_position_increasing R v 0 (fun u x => u = s /\ x = (below_count v R,has_key v R))
    (fun _ _ => False) s I (conj eq_refl eq_refl)) as [[u x| | |] [End Post]]; try contradiction.
  destruct Post as [-> ->]. exact End.
Qed.

Lemma same_end : forall A (op : exec A) s x y, ends op s x -> ends op s y -> x = y.
Proof.
  intros A op s x y [i X] [j Y]. specialize (X (i+j) ltac:(lia)).
  specialize (Y (i+j) ltac:(lia)). congruence.
Qed.

Lemma combine_outcomes : forall A (op : exec A) s P X Q Y,
  wp op P X s -> wp op Q Y s ->
  wp op (fun t r => P t r /\ Q t r) (fun t e => X t e /\ Y t e) s.
Proof.
  intros A op s P X Q Y [x [R H]] [y [S K]].
  pose proof (same_end _ _ _ _ _ R S). subst y. exists x. split; [exact R|].
  destruct x; auto.
Qed.

Definition term_subscript E a z :=
  table_run E (RInt (KU 32)) (RInt (KI 128)) natural_order tb_subscript
    [RLoc (at_cell a); RLoc (node_key z)].

Definition checker_subscript E c v :=
  map_subscript E kernel_layout natural_order (at_cell c) (V_index v).

(* Even if the checker would have granted a differently sized request,
   the source refusal at j supplies its exact exception and first counter. *)
Definition missed E c n V m v s e :=
  exists j, n <= j < next s /\ serve E j 0 [Object (RClass s_node)] = Some e /\
    only_allocation e /\ ends (checker_subscript (node_view E m j) c v)
      (State V m) (Raised (State V (S m)) e).

Lemma index_failure : forall E a c z t M n V m g R v s e,
  table_holds index_domain index_less M a t -> rows t = enc_terms R -> increasing R ->
  index_domain (V_index v) ->
  lookup c V = Some (Cell g (VMap None (RInt (KU 32)) (RInt (KI 128)) (rows t))) ->
  insert_error E n index_less t (RLoc (node_key z)) (V_index v) [] (wide 0) M M s e ->
  memory s = M /\ has_key v R = false /\ missed E c n V m v s e.
Proof.
  intros E a c z t M n V m g R v s e T Rows Inc D L [Miss [[Keep [Fault|[_ Bad]]]|[_ Bad]]].
  2: specialize (Bad eq_refl); discriminate.
  2: contradiction.
  destruct Fault as [j [Time Fail]].
  pose proof (table_keys _ _ _ _ _ T) as Keys.
  pose proof (hinsert_rows _ _ _ _ (wide 0) 0 t 0 index_order D Keys
    (sorted_strongly _ _ _ _ index_order Keys (table_sorted _ _ _ _ _ T))) as H.
  destruct (hinsert index_less (V_index v) (wide 0) 0 t) as [[t' p] [|]]; [|discriminate].
  destruct H as [_ [i [Locate _]]].
  pose proof (position_locate _ _ _ _ _ 0 (State V m) index_order D Keys) as P.
  rewrite Locate, Rows in P.
  pose proof (same_end _ _ _ _ _ P (term_position R v (State V m) Inc)) as Eq.
  injection Eq as Ix Hit. split; [exact Keep|]. split; [symmetry; exact Hit|].
  exists j. split; [exact Time|]. split; [exact Fail|]. split; [exact (serve_kind _ _ _ _ _ Fail)|].
  rewrite Rows in L.
  assert (W : wp (checker_subscript (node_view E m j) c v) (fun _ _ => False)
    (fun u err => u = State V (S m) /\ err = e) (State V m)).
  { eapply subscript_rows with (xv := wide 0); [exact L|exact (scalar_key _ D)|reflexivity|exact P| |].
    - intros rs u Ready _. specialize (Ready eq_refl). rewrite node_view_request, Fail in Ready. discriminate.
    - intros err _ Refusal _. rewrite node_view_request, Fail in Refusal. injection Refusal as <-. auto. }
  destruct W as [[|u err| |] [End Post]]; try contradiction. destruct Post as [-> ->]. exact End.
Qed.

Definition opened_rows R v :=
  if has_key v R then R else insert_at (below_count v R) (v,0%Z) R.

Lemma old_entry : forall R v, increasing R ->
  exists x, nth_error (opened_rows R v) (below_count v R) = Some (v,x) /\
    forall y, let changed := replace_at (below_count v R) (v,(x-y)%Z) (opened_rows R v) in
      subtract_row v y R = if (x-y =? 0)%Z then remove_at (below_count v R) changed else changed.
Proof.
  intros R v Inc. unfold opened_rows. destruct (has_key v R) eqn:Found.
  - destruct (found_row _ _ Inc Found) as [x At]. exists x. split; [exact At|].
    intros. now apply subtract_row_found.
  - exists 0%Z. split; [apply nth_insert_at, below_count_le|].
    intros. now apply subtract_row_missing.
Qed.

Lemma checker_opened : forall F c g R v V m,
  index_domain (V_index v) -> increasing R -> below m V ->
  lookup c V = Some (Cell g (VMap None (RInt (KU 32)) (RInt (KI 128)) (enc_terms R))) ->
  wp (checker_subscript F c v)
    (fun u w => below (next u) (memory u) /\
      next u = subscript_generation (has_key v R) m /\
      w = RLoc (mapped_place c (subscript_generation (has_key v R) g) (below_count v R)) /\
      lookup c (memory u) = Some (Cell (subscript_generation (has_key v R) g)
        (VMap None (RInt (KU 32)) (RInt (KI 128)) (enc_terms (opened_rows R v)))))
    (fun _ _ => True) (State V m).
Proof.
  intros F c g R v V m D Inc Bound L.
  eapply subscript_rows with (xv := wide 0);
    [exact L|exact (scalar_key _ D)|reflexivity|exact (term_position R v _ Inc)| |auto].
  intros rs u _ Map. split.
  - unfold u, subscript_store. destruct (has_key v R); [exact Bound|].
    cbn [next memory]. apply NativeCxxHeapLogic.below_update. eapply below_le; [exact Bound|lia].
  - split; [unfold u, subscript_store; destruct (has_key v R); reflexivity|].
    split; [reflexivity|]. unfold opened_rows. unfold rs, subscript_rows_after in Map.
    destruct (has_key v R); [exact Map|]. rewrite insert_terms in Map. exact Map.
Qed.

Definition ready_entry E a c b d h u R v s r w y :=
  exists f' g' t' z,
    r = RLoc (node_mapped z) /\ y = RLoc (mapped_place c g' (below_count v R)) /\
    nth_error (cells t') (below_count v R) = Some z /\ rows t' = enc_terms (opened_rows R v) /\
    below (next w) (memory w) /\ term_pair E f' a c b d g' h t' u s w.

Lemma open_entry : forall E address f a c b d g h t u M n V m R v z,
  term_pair E f a c b d g h t u (State M n) (State V m) ->
  below m V -> rows t = enc_terms R -> increasing R ->
  In (node_key z,V_index v) (borrowed_keys u) ->
  let A := terms_policy E address f t u in
  wp (term_subscript A a z)
    (fun s r => n <= next s /\ exists F p,
      replay_for A n m (has_key v R) p F /\ r = RLoc (node_mapped p) /\
      wp (checker_subscript F c v)
        (fun w y => next w = subscript_generation (has_key v R) m /\
          ready_entry E a c b d h u R v s r w y)
        (fun _ _ => False) (State V m))
    (fun s e => memory s = M /\ has_key v R = false /\ missed A c n V m v s e)
    (State M n).
Proof.
  intros E address f a c b d g h t u M n V m R v z Pair BV Rows Inc InU A.
  pose proof Pair as [AB [CD [Live [[T B Blocks L] [U _ _ _]]]]].
  pose proof (owner_apart E _ _ _ _ _ _ _ _ _ T U (ex_intro _ f Live) AB) as Apart.
  pose proof (borrowed_external _ _ _ _ _ _ _ _ U Apart scalar_key) as Keys.
  apply Forall_forall with (x := (node_key z,V_index v)) in Keys; [|exact InU].
  destruct Keys as (Read & Away & D & Key).
  destruct (key_storage _ _ Key) as [Sk Ck].
  assert (PairA : term_pair A f a c b d g h t u (State M n) (State V m)) by now apply reprice_pair.
  pose proof (borrowed_replay A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (node_key z)
    (V_index v) (wide 0) index_steady index_order scalar_key PairA InU eq_refl) as Replay.
  pose proof (table_subscript_trace A (RInt (KU 32)) (RInt (KI 128)) natural_order index_steady
    M n a t index_domain index_less _ (V_index v) (wide 0) index_order T B
    (placed_rows E _ _ _ (ex_intro _ f Blocks)) D Read ltac:(congruence) (proj1 Sk) eq_refl Away) as Trace.
  eapply wp_mono; [exact (combine_outcomes _ _ _ _ _ _ _ Replay Trace)| |].
  2: { intros s e [_ Err]. exact (index_failure _ _ _ _ _ _ _ _ _ _ _ _ _ _ T Rows Inc D L Err). }
  intros s r [[Time [F [i [found [p [[Pos _] [Ret [Grant Check]]]]]]]] _].
  rewrite Rows in Pos, L.
  pose proof (same_end _ _ _ _ _ Pos (term_position R v _ Inc)) as Eq. injection Eq as -> ->.
  split; [exact Time|]. exists F, p. split; [exact Grant|]. split; [exact Ret|].
  eapply wp_mono; [exact (combine_outcomes _ _ _ _ _ _ _ Check (checker_opened F c g R v V m D Inc BV L))| |].
  2: intros ? ? [[] _].
  intros w y [[Result Right] [Bw [Clock [Y Map]]]]. split; [exact Clock|].
  destruct (subscript_placement A F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ PairA Result Right)
    as (j & q & t' & hit & Loc & Ref & CellAt & Place).
  rewrite Y in Ref. unfold mapped_place, member, extend, at_cell in Ref.
  cbn [is_dynamic version root path app] in Ref. injection Ref as Gen Idx. subst j.
  assert (After : exists f', term_pair A f' a c b d (subscript_generation hit g) h t' u s w).
  { destruct hit.
    - exists f. exact (proj2 Place).
    - destruct Place as [Fresh [_ Put]].
      destruct (allocated_node E _ _ _ _ address _ _ Live Fresh) as (op & _ & _ & Fits & _).
      eexists. exact (proj2 (Put _ Fits)). }
  destruct After as [f' New].
  pose proof New as [_ [_ [_ [[_ _ _ Lookup] _]]]].
  rewrite Gen, Lookup in Map. injection Map as Row.
  exists f', (subscript_generation hit g), t', q.
  split; [exact Loc|]. split; [rewrite <- Gen; exact Y|]. split; [exact CellAt|].
  split; [exact Row|]. split; [exact Bw|]. eapply restore_pair. exact New.
Qed.
