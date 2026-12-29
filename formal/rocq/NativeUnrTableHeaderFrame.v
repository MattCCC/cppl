From Stdlib Require Import List ZArith Arith Bool.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxSemantics NativeKernelProgram
  NativeKernelEncoding NativeKernelLinearState NativeKernelObjects NativeKernelOrderedTable
  NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers
  NativeUnrPlatforms NativeUnrScope NativeUnrAnswering NativeUnrBufferJoin NativeUnrBufferMachine
  NativeUnrTableMachine NativeUnrTableLoan NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableProjection NativeUnrTableTree NativeUnrTableSites
  NativeUnrTableAgreement NativeUnrTableStored NativeUnrTableCompared NativeUnrTableStorage
  NativeUnrTableRouting NativeUnrTableChecking NativeUnrTableAllocation NativeUnrTableDonors NativeUnrTableReceivers
  NativeUnrTableNaturalInsert NativeUnrTableCopyReceipt.
From CppL Require NativeCxxLogic NativeUnrTableEnds NativeUnrBufferSource NativeKernelLinearConstraints
  NativeKernelOrderedTableRotate NativeUnrTableBuilder NativeUnrBufferClient.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module C := NativeCxxLogic.
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Local Abbreviation here b site a rs u n E tau c K own h :=
  ((A.Point (b,AtClient site (E,(tau,H.PRunning c K own h))) a rs u,n) : P.point).

Lemma map_extended : forall T rows g s p t,
  map_at T rows g s p -> C.extends (memory s) (memory t) -> map_at T rows g t p.
Proof.
  intros * (v & Read & Rest) More. exists v. exact (conj (More _ _ Read) Rest).
Qed.

Lemma table_extended : forall M N q g t, C.extends M N ->
  table_in M q g t -> table_in N q g t.
Proof.
  intros * More (Read & Nodes & Rest). split;[exact (More _ _ Read)|]. split;[|exact Rest].
  eapply nodes_in_frame;[|exact Nodes].
  intros a In. destruct (NativeKernelOrderedTableRotate.nodes_in_cells _ _ _ _ Nodes In) as [v Got].
  rewrite Got. exact (More _ _ Got).
Qed.

Lemma terms_extended : forall M N t rs, C.extends M N ->
  holds_terms M t rs -> holds_terms N t rs.
Proof.
  intros * More Held. apply (holds_frame M);[|exact Held].
  intros a In. destruct (NativeKernelOrderedTableRotate.nodes_in_cells _ _ _ _ (proj1 Held) In) as [v Got].
  rewrite Got. exact (More _ _ Got).
Qed.

Lemma cache_extended : forall M N t rs, C.extends M N ->
  values_kept M t rs -> values_kept N t rs.
Proof.
  intros * More [Shown Owned]. split.
  - exact (shown_again _ _ _ _ (fun u r => terms_extended _ _ u r More) Shown).
  - exact (NativeUnrTableEnds.owned_over M N t More Owned).
Qed.

Lemma inserted_extended : forall T M N id args raw x, C.extends M N ->
  insert_arguments T M id args raw x -> insert_arguments T N id args raw x.
Proof.
  intros * More Args. destruct Args.
  - now apply EmplaceValue.
  - apply EmplaceLocal;[eapply C.fetch_extends|];eassumption.
  - now apply TryValue.
  - eapply TryPair;eassumption.
Qed.

Lemma expression_root : forall v l p flag,
  expression l v = Some (p,flag) -> root p = root l.
Proof.
  fix IH 1. intros v l p flag Eq. destruct v;try discriminate.
  - destruct fields as [|[key val] rest];[discriminate|].
    destruct val;try discriminate. cbn [expression] in Eq. destruct (_ && _);[|discriminate].
    injection Eq as <- _. reflexivity.
  - destruct o as [body|];[exact (IH body _ p flag Eq)|discriminate].
  - destruct good;[exact (IH v _ p flag Eq)|discriminate].
Qed.

Lemma header_older : forall r a v p,
  root p < a -> addresses (begin_cell r a v) p = addresses r p.
Proof.
  intros * Before. assert (Diff : forall q, root q = a -> same_place q p = false).
  { intros q Root. unfold same_place. rewrite Root,Nat.eqb_sym,(proj2 (Nat.eqb_neq _ _) (Nat.lt_neq _ _ Before)).
    reflexivity. }
  unfold begin_cell,addresses. destruct (expression (at_cell a) v) as [[q clear]|] eqn:Eq.
  - pose proof (expression_root _ _ _ _ Eq) as Root.
    unfold take_tree. destruct (outgoing r);[|destruct clear];try reflexivity;
      cbn [install place_tree headers find fst];now rewrite (Diff q Root).
  - destruct v;try reflexivity.
    + destruct (Pos.eqb _ _);[|reflexivity].
      cbn [builder headers find fst]. repeat rewrite Diff by reflexivity. reflexivity.
    + destruct rows;[|reflexivity]. cbn [install place_tree headers find fst].
      now rewrite (Diff (at_cell a) eq_refl).
Qed.

Lemma space_older : forall r a v,
  C.below (next (space r)) (memory (space r)) ->
  C.extends (memory (space r)) (memory (space (begin_cell r a v))).
Proof.
  intros * Low.
  assert (Fresh : forall t, C.extends (memory (space r))
    ((next (space r),Cell 0 (table_object t)) :: memory (space r))).
  { intro t. exact (C.extends_cons _ _ _ _ _ (C.extends_refl _) Low (Nat.le_refl _)). }
  unfold begin_cell. destruct (expression (at_cell a) v) as [[p clear]|].
  - unfold take_tree. destruct (outgoing r);[|destruct clear];first [apply C.extends_refl|apply Fresh].
  - destruct v;try apply C.extends_refl.
    + destruct (Pos.eqb _ _);[|apply C.extends_refl].
      unfold builder. cbn [space]. generalize 4. intro k. induction k.
      * apply C.extends_refl.
      * cbn [Nat.iter]. apply (C.extends_cons _ _ _ _ _ IHk Low).
        clear IHk. induction k;[apply Nat.le_refl|]. cbn [Nat.iter placed blocks next].
        exact (Nat.le_trans _ _ _ IHk (Nat.le_succ_diag_r _)).
    + destruct rows;[apply Fresh|apply C.extends_refl].
Qed.

(* A fresh automatic can add a table, four Builder headers or the
   transferred header of an Expression. Existing operands keep both
   their C++ locations and their concrete trees in all cases. *)
Theorem linked_extended : forall R R' M N c c' D D' cmd,
  C.below c M -> C.extends M N -> C.extends D D' ->
  (forall p, root p < c -> addresses R' p = addresses R p) ->
  linked R M c D cmd -> linked R' N c' D' cmd.
Proof.
  intros * Low More Storage Same Link.
  destruct Link as
    [T rs g p id t slot tag k Addr Id Size Map Table
    |T rs g p id t slot tag k x index Addr Id Plain Size Map Table Valid It
    |T g p q v t keys slot tag k Addr Order Key Table Keys Map Got Fit
    |T same rs slot tag t w sign v p n g k Addr Order Key Table Shown Keys Fit Got Map
    |T slot tag t keys g p q ix id args raw x k Addr Order Key Tabled Keys Map Object Got Fit Args Coerce
    |slot tag t dt key p g k Addr Table Depth Rows Keys Fit Map Object
    |a slot tag t addr idx ix w sign v budget fields k Addr Tabled Read Obj Key Index Fit Limit Valid
    |a ds L G budget st rs slot tag t w sign v addr idx g x te seq limit k q tg Addr Terms
        Physical Builder Room Bound Table Kept Map Fit Key Expr Held
    |slot tag t keys g p q ix seq k Addr Tabled Keys Map Object Got Fit Rows
    |slot tag t keys g seq a env q s kind cur ret v y acc p scope cont Addr Tabled Keys Map Rows Tab Bind Std Other Got Fit Scaled FitY
    |slot tag t keys g seq a env donor kind cur ret v y p q cont Addr Tabled Keys Map Rows Other Pair Fit FitY].
  all: try pose proof (C.fetch_root _ _ _ _ (map_fetch _ _ _ _ _ Map) Low) as Older.
  7: pose proof (C.fetch_root _ _ _ _ Read Low) as Older.
  8: rewrite <- (Same (NativeCxxValue.member (at_cell idx) F_terms) (C.fetch_root _ _ _ _ Expr Low)) in Terms.
  all: rewrite <- (Same _ Older) in Addr.
  4: eapply (AtTypedFind _ _ _ _ T (fun _ x y => same D x y));[exact Addr|exact Order|exact Key|
      exact (table_extended _ _ _ _ _ Storage Table)|exact Shown|exact Keys|exact Fit|
      exact (C.fetch_extends _ _ _ _ Got More)|exact (map_extended _ _ _ _ _ (State N c') Map More)].
  10: eapply AtSubtraction.
  9: eapply AtAddition.
  8: eapply AtErase.
  7: eapply AtValue.
  6: eapply AtVariable.
  5: eapply AtDivision.
  4: eapply AtNumericInsert.
  3: eapply AtNumericFind.
  2: eapply AtCursor.
  1: eapply AtQuery.
  all: first [eassumption | eapply table_extended;[exact Storage|eassumption] |
    eapply map_extended;[eassumption|exact More] | eapply C.fetch_extends;[eassumption|exact More] |
    eapply inserted_extended;[exact More|eassumption] | eapply terms_extended;[exact Storage|eassumption] |
    eapply cache_extended;[exact Storage|eassumption] |
    eapply NativeKernelLinearConstraints.builder_at_extends;[eassumption|exact More] |
    intro Eq;exact (C.fetch_extends _ _ _ _ (It Eq) More)].
Qed.

Lemma copy_extended : forall R R' s t p x ds,
  C.below (next s) (memory s) -> C.extends (memory s) (memory t) ->
  C.extends (memory (space R)) (memory (space R')) ->
  (forall l, root l < next s -> addresses R' l = addresses R l) ->
  own_copy R s p x ds -> own_copy R' t p x ds.
Proof.
  intros * Low More Storage Same (rows & Read & Owner & Rest).
  exists rows. split;[exact (C.fetch_extends _ _ _ _ Read More)|]. split;[|exact Rest].
  pose proof (C.fetch_root _ _ _ _ Read Low) as Older.
  destruct Owner as [(q & tag & tree & Addr & Table & Held)|
    (a & g & j & q & tag & tree & entries & -> & Addr & Table & Kept & Map)].
  - left. exists q,tag,tree. rewrite (Same (NativeCxxValue.member p F_terms) Older).
    exact (conj Addr (conj (table_extended _ _ _ _ _ Storage Table) (terms_extended _ _ _ _ Storage Held))).
  - right. exists a,g,j,q,tag,tree,entries. split;[reflexivity|].
    rewrite (Same (NativeCxxValue.member (at_cell a) F_values_) Older).
    exact (conj Addr (conj (table_extended _ _ _ _ _ Storage Table)
      (conj (cache_extended _ _ _ _ Storage Kept) (map_extended _ _ _ _ _ t Map More)))).
Qed.

Theorem prior_operands : forall i R a v M cmd,
  C.below a M -> C.below (next (space R)) (memory (space R)) ->
  (match cmd with Load p _ => root p < a | _ => True end) ->
  attached i R cmd (State M a) ->
  attached i (begin_cell R a v) cmd (born v (State M a)).
Proof.
  intros * Low Blocks Earlier Had.
  pose proof (space_older R a v Blocks) as Storage.
  assert (Growth : C.extends M (memory (born v (State M a)))).
  { exact (C.extends_cons _ _ _ _ _ (C.extends_refl _) Low (Nat.le_refl _)). }
  destruct cmd;try exact I.
  - intros z l x ds cont Read Expr Call.
    apply (copy_extended _ _ (State M a) _ _ _ _ Low Growth Storage (header_older R a v)).
    refine (Had z l x ds cont _ Expr Call).
    unfold fetch in Read. cbn [born memory next lookup] in Read.
    rewrite (proj2 (Nat.eqb_neq _ _) (Nat.lt_neq _ _ Earlier)) in Read.
    exact Read.
  - intros Mark Check. exact (linked_extended _ _ _ _ _ (S a) _ _ _ Low Growth Storage
      (header_older R a v) (Had Mark Check)).
Qed.

Theorem declaration_frame : forall i sigma es R old b s a rs u n tau val k K own h e t w,
  let c := Begin val k in let E := allocator (environment i) in
  let v := here b s a rs u n E tau c K own h in
  let state := src own h in
  walk point event stepP (initial i sigma) es ((R,old),v) ->
  B.observes i (E,(tau,H.PRunning c K own h)) (tau,Running c K state) ->
  stepP ((R,old),v) = Some (e,(t,w)) ->
  forall cmd, (match cmd with Load p _ => root p < next state | _ => True end) ->
    attached i R cmd state ->
    attached i (fst t) cmd (src own (NativeUnrBufferClient.declared val h)).
Proof.
  intros * Run (_ & _ & _ & [_ Seen] & _) Step cmd Previous Good.
  cbn [snd] in Seen.
  assert (Clean : H.tidy E own h) by (inversion Seen;assumption).
  pose proof (NativeUnrTableBuilder.caller_below E own h (memory state) (next state)
    Clean eq_refl) as Low.
  rewrite NativeUnrBufferClient.declared_view by exact (proj1 (H.tidy_declared E own val h Clean)).
  rewrite (proj2 (begin_committed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Step)).
  exact (prior_operands i R (next state) val (memory state) cmd Low
    (proj2 (numbered_run _ _ _ _ _ Run)) Previous Good).
Qed.
