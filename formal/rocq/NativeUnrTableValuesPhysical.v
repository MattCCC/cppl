From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTableCompared NativeUnrTablePickedPolicy NativeUnrTablePickedWalk NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions
  NativeUnrTableMembers NativeUnrTableInsertCalls NativeUnrTableParked NativeUnrTableSites NativeUnrTableCode
  NativeUnrTableTurns.
From CppL Require NativeCxxLogic NativeKernelLinearValues NativeUnrRun NativeUnrTableDispatch
  NativeUnrTableInsert NativeCxxOrderBridge NativeUnrTableSource.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation compare_key := (NativeUnrTableDispatch.key_order C_TypedTermOrder).
Local Abbreviation turning := NativeCxxOrderBridge.turning.
Local Abbreviation entry := NativeUnrRun.kernel_enter.
Local Abbreviation opening := NativeUnrRun.kernel_open.

(* Insert the two lvalues in Builder::value. The physical expression
   contains the root of its terms tree. In the source the same cell
   contains the corresponding list of rows. *)
Definition values_start C A c B m op j cq key expr k K :=
  TRunning (TCall false T_values 137
    [HLoc (Slot (at_cell cq)); HLoc (Auto key); HLoc (Auto expr)] k) K
    (HStore (State C c) (State A c) (State B m) op j).

Module VKeys := NativeKernelLinearValues.

Lemma values_started : forall E C M A c B m op j cq gq t rs names w s u p addr expr g k K,
  let key := at_cell addr in let kv := enc_typed w s u in
  let ks := Auto key in let vs := Auto expr in
  let h0 := HStore (State C c) (State A c) (State B m) op j in
  let x := values_start C A c B m op j cq key expr k K in
  let X := eq (Some kv) in
  let R := insert_stop E T_values A c B m op j ks X cq gq t (HLoc ks) (HLoc vs) TReturn (TCaller k :: K) in
  table_in B cq gq t -> (depth t < 2 ^ 28)%Z -> values_kept B t rs ->
  map fst rs = map VKeys.enc_key names -> every VKeys.key_fits names -> VKeys.key_fits (w,s,u) ->
  NativeCxxLogic.below c M -> fetch M key = Some kv -> fetch A key = Some kv ->
  map_at T_values rs g (State M c) p ->
  exists ms y, R ms y /\ picked_walk E ks t M p key g c x ms y /\
    forall pre ns res d, picked_stop ks X t ms y pre ns res d ->
      search_leads E ks t M p key g c pre res d.
Proof.
  intros E C M A c B m op j cq gq t rs names w s u p addr expr g k K key kv ks vs h0 x X R
    Table Depth Held Names Fit Key Low Read Phys Map.
  assert (Both : key_at_both h0 ks M key) by (exists (w,s,u); exact (conj Key (conj Phys Read))).
  pose proof (entry_table_keys T_values h0 ks t M p key g expression_shown rs names Both Low
    (proj1 (proj2 Table)) (proj1 Held) Map Names Fit) as Data.
  pose proof (insert_called E T_values (State C c) A c B m op j ks X cq gq t (HLoc ks) (HLoc vs)
    "emplace" 137 k K (or_introl (conj eq_refl eq_refl)) (fun _ => ex_intro _ vs (or_introl eq_refl))
    ltac:(discriminate) ltac:(discriminate) Table Depth (or_introl eq_refl)
    (NativeCxxLogic.fetch_root _ _ _ _ Read Low) (fun _ => eq_sym Phys)) as Run.
  pose proof (searching_insert E T_values x (State C c) A c B m op j ks X cq gq t
    (HLoc ks) (HLoc vs) TReturn (TCaller k :: K) M p key g eq_refl eq_refl Data Run) as Search.
  destruct (finish_insert E T_values x h0 ks X t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Search (fun v Same => eq_trans Phys Same)) as (ms & y & Stop & Walk).
  exists ms,y. split; [exact Stop|]. split; [exact Walk|]. intros pre ns res d (-> & Res & Fin).
  refine (picked_source E T_values h0 ks X t _ _ _ _ _ x pre ns y res d Data I _ eq_refl Res Walk Fin).
  exact (proj2 (proj1 (NoDup_cons_iff _ _) (proj1 (proj2 (proj2 Table))))).
Qed.

(* Once the row is granted, all remaining marks are notes of the
   physical machine. No further user comparator is invoked. *)
Lemma recorded_tail : forall E x K (Q : list note -> hstore -> ending hrv -> Prop),
  opens E NativeUnrTableSource.kernel_table T_values x (fun ms y => exists ns t r,
    ms = noting ns /\ y = lands TReturn K t r /\ Q ns t r) ->
  exists es ns t r, truns E kernel_special x es ns (lands TReturn K t r) /\
    Forall defined es /\ Q ns t r.
Proof.
  intros E x K Q Open.
  destruct (NativeUnrTableDispatch.open_table_transport _ _ _ _ Open) as [_ Lift].
  { intros ms y (ns & t & [v|e] & _ & -> & _); [intro Bad; inversion Bad|exact I]. }
  destruct (opens_next _ _ _ _ _ Lift ltac:(discriminate)) as (es & ns & y & Steps & Def & Exit).
  destruct Exit as [(ms & t & r & Equal & -> & Hit)|(o & a & b & k & J & h & _ & _ & Yes & _)].
  - apply (f_equal notes_of) in Equal. rewrite !notes_of_noting in Equal. subst ms.
    exists es,ns,t,r. exact (conj Steps (conj Def Hit)).
  - destruct (opens_has_result _ _ _ _ _ (Yes (client h) true)) as (ms & z & ns' & t & r & Equal & _).
    unfold noting in Equal. assert (Bad : In (Asked a b (spot_fetch h a) (spot_fetch h b) true) (map Note ns')).
    { rewrite <- Equal. apply in_or_app. right. now left. }
    apply in_map_iff in Bad as (m & Bad & _). discriminate.
Qed.

Lemma finish_notes : forall E ks t M p q g c x ms y,
  picked_walk E ks t M p q g c x ms y -> forall es ns z, truns E kernel_special y es ns z ->
  Forall defined es -> picked_walk E ks t M p q g c x (ms ++ noting ns) z.
Proof.
  intros E ks t M p q g c x ms y Walk.
  induction Walk as [c x fs us y Run Def|c x fs h a b k K z d r tail y Steps Def Clock Rank L R Le Typed Pick More IH];
    intros es ns last S Yes.
  - unfold noting. rewrite <- map_app. eapply WalkEnd; [exact (truns_trans _ _ _ _ _ _ _ _ _ Run S)|].
    apply Forall_app. exact (conj Def Yes).
  - exact (WalkAsk _ _ _ _ _ _ _ _ _ fs h a b k K z d r _ last Steps Def Clock Rank L R Le Typed Pick (IH _ _ _ S Yes)).
Qed.

Local Open Scope prog_scope.
Definition copy_entries key expr p rs j :=
  row <- library_row T_values (RLoc key) (obtain (RLoc expr)) ;
  library_rest T_values compare_key p rs j row.
Local Close Scope prog_scope.

(* The exact parked configuration comes from InsertGrant, including
   the private cells above the two argument locations. *)
Lemma values_granted : forall E u B m cq gq t c j K J n k1 K1 C A op q addr idx w s v te rows x rs g M p f,
  let key := at_cell addr in let expr := at_cell idx in
  let ks := Auto key in let vs := Auto expr in
  let kv := enc_typed w s v in let ex := enc_expression rows x in
  let begin := TRunning (row_of false T_values (HLoc ks) [HLoc vs] k1) K1
    (HStore C (State (J ++ A) n) (State B m) op q) in
  let clock := after ex (after kv (next C)) in
  NativeUnrTableInsert.ascends E T_values made_answer B cq gq s_table [] [] s_root None
    t [] c j TReturn K J n k1 K1 ->
  table_in B cq gq t -> NativeCxxLogic.below m B -> j <= List.length (cells t) -> values_kept B t rs ->
  Forall (fun a : nat * cell => c <= fst a) J ->
  NativeCxxLogic.below c M -> fetch A key = Some kv -> fetch A expr = Some (expression_at te x) ->
  holds_terms B te rows -> fetch M key = Some kv -> fetch M expr = Some ex ->
  map_at T_values rs g (State M c) p -> own_object p ->
  settles (turning E u) (List.length (cells t)) (State M clock) (State M f) ->
  exists rq N d r events ns final physical,
    arrives (turning E u) entry opening (copy_entries key expr p rs j)
      (State M (next C)) rq (State N d) r /\
    truns E kernel_special begin events ns (lands TReturn K final physical) /\
    Forall defined events /\ memory (autos final) = A /\ c <= next (autos final) /\
    NativeCxxLogic.below (next (blocks final)) (memory (blocks final)) /\
    wanted ns = flat_map (one_by_one E) rq /\
    (match physical with Normal _ => next (client final) = clock | Thrown _ => True end) /\
    (forall donor ys, holds_terms B donor ys -> holds_terms (memory (blocks final)) donor ys) /\
    put_ends values_kept T_values cq gq t rs g j (kv, ex) p M f final physical (State N d) r.
Proof.
  intros * Up Table Bound Len Held Fresh Low PhysKey PhysExpr Terms Read Value Map Own Quiet.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Read Low) as Early.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Value Low) as Earlier.
  destruct (values_put_timed E (turning E u) entry opening B m cq gq t [] c j TReturn K J n k1 K1 C A op q
    ks vs w s v te rows x rs compare_key g (State M (next C)) p key expr (State M f)
    (fun _ _ _ => eq_refl) Up Table Bound Len Held) as (rq & [N d] & r & Lib & Open).
  - rewrite (NativeUnrTableInsert.fetch_outer_over _ _ _ _ _ c _ _ ks Early Fresh). exact PhysKey.
  - rewrite (NativeUnrTableInsert.fetch_outer_over _ _ _ _ _ c _ _ vs Earlier Fresh). exact PhysExpr.
  - exact Terms.
  - reflexivity.
  - exact Read.
  - exact Value.
  - exact (map_clock _ _ _ _ _ _ Map).
  - exact Own.
  - exact Quiet.
  - destruct (recorded_tail _ _ _ _ Open)
      as (events & ns & final & physical & Run & Safe & _ & Au & Cost & Le & Bound' & Time & Result).
    exists rq,N,d,r,events,ns,final,physical.
    exact (conj Lib (conj Run (conj Safe (conj Au (conj Le (conj Bound' (conj Cost (conj Time Result)))))))).
Qed.
