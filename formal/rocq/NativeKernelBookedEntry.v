(* Check every charge against the live pair at that donor position.
   External blocks can include the original source table and other
   objects. A repeated key needs no free space. *)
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
From CppL Require Import NativeKernelSubtractResources NativeKernelSubtractOutcome.
From CppL Require Import NativeKernelNodeSearch NativeKernelNodePacking NativeKernelPhysicalNodes.
From CppL Require Import NativeKernelAutomaticSubtract NativeKernelImagePacking NativeKernelAllocationTickets NativeKernelAllocationState NativeKernelAllocationRetirement NativeKernelAllocationLog NativeKernelAllocationFrame NativeKernelNodeReservations NativeKernelGrantOwnership NativeKernelGrantUnwind NativeKernelGrantPrefix NativeKernelCellTickets.
From CppL Require Import NativeKernelTableInventory.
From CppL Require Import NativeKernelOpenInventory.
From CppL Require Import NativeKernelLoggedSubscript.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition booked_entry E reserve n t u heap lower tag loc a c b d g h R v s r w y :=
  exists t' z full tag' loc' actions,
    r = RLoc (node_mapped z) /\
    y = RLoc (mapped_place c (subscript_generation (has_key v R) g) (below_count v R)) /\
    nth_error (cells t') (below_count v R) = Some z /\ rows t' = enc_terms (opened_rows R v) /\
    below (next w) (memory w) /\
    term_pair E loc' a c b d (subscript_generation (has_key v R) g) h t' u s w /\
    open_log E reserve n t u heap tag loc (has_key v R) z (below_count v R) t' full tag' loc' actions /\
    replay_events heap actions = Some full /\ two_tables full lower reserve tag' loc' t' u.

Lemma booking_ready_entry : forall E reserve n t u heap lower tag loc a c b d g h R v s r w y,
  booked_entry E reserve n t u heap lower tag loc a c b d g h R v s r w y ->
  ready_entry E a c b d h u R v s r w y.
Proof.
  intros * (t' & z & full & tag' & loc' & actions & P & Q & At & Rows & B & Pair & _).
  exists loc',(subscript_generation (has_key v R) g),t',z.
  exact (conj P (conj Q (conj At (conj Rows (conj B Pair))))).
Qed.

Lemma generation_injective : forall a b g, subscript_generation a g = subscript_generation b g -> a = b.
Proof. intros [] [] g H;try reflexivity;cbn [subscript_generation] in H;lia. Qed.

Theorem matching_open : forall E reserve n t u heap lower tag loc a c b d g h R v s r w y,
  open_transition E reserve n t u heap lower tag loc a c b d g h s r w y ->
  below (next w) (memory w) ->
  y = RLoc (mapped_place c (subscript_generation (has_key v R) g) (below_count v R)) ->
  lookup c (memory w) = Some (Cell (subscript_generation (has_key v R) g)
    (VMap None (RInt (KU 32)) (RInt (KI 128)) (enc_terms (opened_rows R v)))) ->
  booked_entry E reserve n t u heap lower tag loc a c b d g h R v s r w y.
Proof.
  intros * (i & z & t' & found & full & tag' & loc' & actions & Loc & Ref & At & Pair & Log & Run & Frame)
    Bound Place Map.
  rewrite Place in Ref. unfold mapped_place,member,extend,at_cell in Ref.
  cbn [is_dynamic version root path app] in Ref. injection Ref as Gen Idx. subst i.
  apply generation_injective in Gen. subst found.
  pose proof Pair as [_ [_ [_ [[_ _ _ Lookup] _]]]].
  rewrite Lookup in Map. injection Map as Rows.
  exists t',z,full,tag',loc',actions.
  exact (conj Loc (conj Place (conj At (conj Rows (conj Bound (conj Pair (conj Log (conj Run Frame)))))))).
Qed.

Definition booked_refusal E reserve heap loc t u c n V m v s e :=
  exists j, n <= j < next s /\
    serves_node (charged_policy E reserve loc t u) j = Some e /\
    only_allocation e /\
    ends (checker_subscript (node_view (charged_policy E reserve loc t u) m j) c v)
      (State V m) (Raised (State V (S m)) e) /\
    (serves_node E j <> None \/ ~space_for E (inventory heap) 1).

Theorem diagnose_open : forall E reserve heap lower tag loc t u c n V m v s e,
  two_tables heap lower reserve tag loc t u ->
  missed (charged_policy E reserve loc t u) c n V m v s e ->
  booked_refusal E reserve heap loc t u c n V m v s e.
Proof.
  intros * Frame (j & Time & Fail & Storage & Check).
  exists j. split;[exact Time|]. split;[exact Fail|]. split;[exact Storage|].
  split;[exact Check|]. destruct (serves_node E j) eqn:Raw.
  - left. discriminate.
  - right. intros (p & Fits & _).
    pose proof (proj2 (two_capacity E heap lower reserve tag loc t u j Frame)
      (conj Raw (ex_intro _ p Fits))) as Grant.
    unfold serves_node in Grant. congruence.
Qed.

Theorem open_booked : forall E f a c b d g h t u M n V m R v z heap lower reserve tag,
  term_pair E f a c b d g h t u (State M n) (State V m) ->
  two_tables heap lower reserve tag f t u ->
  below m V -> rows t = enc_terms R -> increasing R ->
  In (node_key z,V_index v) (borrowed_keys u) ->
  let A := charged_policy E reserve f t u in
  wp (term_subscript A a z)
    (fun s r => n <= next s /\ exists F p,
      replay_for A n m (has_key v R) p F /\ r = RLoc (node_mapped p) /\
      wp (checker_subscript F c v)
        (fun w y => next w = subscript_generation (has_key v R) m /\
          booked_entry E reserve n t u heap lower tag f a c b d g h R v s r w y)
        (fun _ _ => False) (State V m))
    (fun s e => memory s = M /\ has_key v R = false /\
      booked_refusal E reserve heap f t u c n V m v s e) (State M n).
Proof.
  intros * Pair Frame BV Rows Inc Key A.
  pose proof Pair as [AB [CD [Live [[T B Blocks L] [U _ _ _]]]]].
  pose proof (owner_apart E _ _ _ _ _ _ _ _ _ T U (ex_intro _ f Live) AB) as Apart.
  pose proof (borrowed_external _ _ _ _ _ _ _ _ U Apart scalar_key) as Keys.
  apply Forall_forall with (x := (node_key z,V_index v)) in Keys;[|exact Key].
  destruct Keys as (Read & Away & D & _).
  pose proof (logged_subscript E f a c b d g h t u M n V m v z heap lower reserve tag Pair Frame Key) as Runs.
  pose proof (open_entry E (local_address E reserve f t u) f a c b d g h t u M n V m R v z
    Pair BV Rows Inc Key) as Ordinary.
  eapply wp_mono;[exact (combine_outcomes _ _ _ _ _ _ _ Runs Ordinary)| |].
  2: { intros s e [_ [Store [Missed Cause]]].
       exact (conj Store (conj Missed (diagnose_open _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame Cause))). }
  intros s r [[Time [F [i [found [p [[Pos _] [Ret [Grant Check]]]]]]]] _].
  rewrite Rows in Pos,L.
  pose proof (same_end _ _ _ _ _ Pos (term_position R v _ Inc)) as Eq. injection Eq as -> ->.
  split;[exact Time|]. exists F,p. split;[exact Grant|]. split;[exact Ret|].
  eapply wp_mono;[exact (combine_outcomes _ _ _ _ _ _ _ Check (checker_opened F c g R v V m D Inc BV L))| |].
  2: intros ? ? [[] _].
  intros w y [Book [Bw [Clock [Y Map]]]]. split;[exact Clock|].
  exact (matching_open E reserve n t u heap lower tag f a c b d g h R v s r w y Book Bw Y Map).
Qed.
