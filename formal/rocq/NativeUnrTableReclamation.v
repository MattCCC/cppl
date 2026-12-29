From Stdlib Require Import List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeCxxHeapLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelLinearState NativeKernelOrderedTable NativeKernelOrderedTableRotate
  NativeUnrTarget NativeUnrMachine NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLogic
  NativeUnrTableTree NativeUnrTableSites NativeUnrTableStored NativeUnrTableCompared
  NativeUnrTableAgreement NativeUnrTableProjection NativeUnrTableStorage NativeUnrTableRouting NativeUnrTableDonors NativeUnrTableAddressPath NativeUnrTableReceivers.
From CppL Require NativeUnrTableEnds NativeUnrTableSource NativeUnrTableLibrary
  NativeUnrBufferAgreement NativeUnrTableSubtractCopy.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module D := NativeUnrTableEnds.
Local Abbreviation dropped := NativeKernelOrderedTable.dropped.

Lemma read_terms : forall M t rs, holds_terms M t rs ->
  read_nodes M (List.length M) None (owner_of t) = Some t.
Proof.
  intros * Held. apply (read_nodes_exact _ _ _ (proj1 Held)).
  rewrite <- (length_map fst M).
  apply (NoDup_incl_length (NativeUnrTableSubtractCopy.unique_terms _ _ _ Held)).
  intros c Here. destruct (nodes_in_cells _ _ _ _ (proj1 Held) Here) as (v & Read).
  exact (in_map fst _ (c,v) (NativeUnrBufferAgreement.lookup_in _ _ _ Read)).
Qed.

Lemma sweep_frame : forall cs names M, Permutation cs names -> touches names M (D.swept cs M).
Proof.
  intros cs names M P c Away. apply D.lookup_swept_other.
  exact (fun Here => Away (Permutation_in _ P Here)).
Qed.

Lemma cache_sweep : forall t ts M, Forall2 (D.nested M) (rows t) ts ->
  NoDup (cells t ++ flat_map cells ts) ->
  exists cs, Permutation cs (cells t ++ flat_map cells ts) /\ clear_values t M = D.swept cs M.
Proof.
  induction t as [|l L a key v hh r R];intros ts M Nested Distinct.
  - inversion Nested;subst. exists []. now split.
  - cbn [rows] in Nested. apply Forall2_app_inv_l in Nested as (tl & ts' & Left & Right & ->).
    inversion Right as [|row te rest tr [_ (es & x & Value & Held)] Tail];subst.
    cbn [snd] in Value. subst v. cbn [cells] in Distinct |- *.
    rewrite flat_map_app in Distinct |- *. cbn [flat_map] in Distinct |- *.
    set (Cr := cells r ++ flat_map cells tr).
    set (Cl := cells l ++ flat_map cells tl).
    assert (P : Permutation (Cr ++ Cl ++ cells te ++ [a])
      ((cells l ++ a :: cells r) ++ flat_map cells tl ++ cells te ++ flat_map cells tr)).
    { unfold Cr,Cl. D.counted. }
    apply (Permutation_NoDup (Permutation_sym P)) in Distinct.
    pose proof (nodup_app_right _ _ Distinct) as U.
    destruct (R _ _ Tail (nodup_app_left _ _ Distinct)) as (cr & Pr & Er).
    pose proof (sweep_frame _ _ M Pr) as Fr.
    assert (Apart : forall c, In c (Cl ++ cells te ++ [a]) -> ~ In c Cr).
    { intros c InC InR. exact (nodup_app_apart _ _ c Distinct InR InC). }
    assert (Still : Forall2 (D.nested (D.swept cr M)) (rows l) tl).
    { apply (D.nested_frame M);[|exact Left]. intros c InC. apply Fr,Apart.
      apply in_or_app. left. apply in_or_app. now right. }
    destruct (L _ _ Still (nodup_app_left _ _ U)) as (cl & Pl & El).
    pose proof (sweep_frame _ _ (D.swept cr M) Pl) as Fl.
    assert (Terms : holds_terms (D.swept cl (D.swept cr M)) te es).
    { apply (holds_frame M);[|exact Held]. intros c InC.
      assert (InT : In c (cells te ++ [a])) by (apply in_or_app;now left).
      rewrite Fl;[apply Fr,Apart,in_or_app;now right|].
      intro InL. exact (nodup_app_apart _ _ c U InL InT). }
    exists (cr ++ cl ++ D.leaving te ++ [a]). split.
    + rewrite Pr,Pl,D.leaving_cells. exact P.
    + cbn [clear_values expression_at NativeUnrTableLibrary.planted]. rewrite Er,El,!D.swept_app.
      rewrite (read_terms _ _ _ Terms), D.dropped_swept. reflexivity.
Qed.

Lemma drop_commutes : forall a b M, drop b (drop a M) = drop a (drop b M).
Proof.
  intros a b M. destruct (Nat.eq_dec a b) as [->|Ne];[reflexivity|].
  induction M as [|[c v] M IH];[reflexivity|].
  cbn [drop]. destruct (Nat.eqb_spec a c) as [Eq|Na];
    destruct (Nat.eqb_spec b c) as [Eb|Nb];cbn [drop].
  - congruence.
  - rewrite (proj2 (Nat.eqb_eq _ _) Eq). reflexivity.
  - rewrite (proj2 (Nat.eqb_eq _ _) Eb). reflexivity.
  - rewrite (proj2 (Nat.eqb_neq _ _) Na),(proj2 (Nat.eqb_neq _ _) Nb). now rewrite IH.
Qed.

Lemma sweep_same : forall cs names, Permutation cs names -> forall M, D.swept cs M = D.swept names M.
Proof.
  intros * P. induction P as [|c xs ys Eq IH|a b xs|xs ys zs P IH Q J];intro M.
  - reflexivity.
  - exact (IH (drop c M)).
  - change (D.swept xs (drop a (drop b M)) = D.swept xs (drop b (drop a M))).
    now rewrite drop_commutes.
  - exact (eq_trans (IH _) (J _)).
Qed.

(* The directory implementation frees exactly the cells freed by the
   captured destructor, including all terms in each cached Expression. *)
Theorem cache_destructor : forall E h t,
  nodes_in (memory (blocks h)) None t -> D.owned (memory (blocks h)) t ->
  twp E NativeUnrTableSource.kernel_table (NativeUnrTableLibrary.delete (table_object t)) h
    (fun ns final r => ns = [] /\ r = Normal tt /\
       final = D.with_storage (clear_values t (memory (blocks h))) h).
Proof.
  intros E h t Nodes (ts & Nested & Unique) k K.
  destruct (cache_sweep _ _ _ Nested Unique) as (cs & P & Eq).
  eapply reach_mono;[exact (D.values_end E t ts h Nodes Nested Unique k K)|].
  intros ns y (final & r & -> & -> & -> & order & Q & ->).
  rewrite Eq,(sweep_same _ _ (Permutation_trans P (Permutation_sym Q))).
  eexists _,_. repeat split;reflexivity.
Qed.

(* A header owns the slot, its nodes, and only for values_ the terms in
   each row. The slots are the ones in the live directory. *)
Local Abbreviation field a f := (NativeCxxValue.member (at_cell a) f).
Definition footprint M (entry : place * nat) cs :=
  let '(p,q) := entry in
  exists g t, table_in M q g t /\
    if same_place p (field (root p) F_values_) then
      exists ts, Forall2 (D.nested M) (rows t) ts /\ cs = q :: cells t ++ flat_map cells ts
    else cs = q :: cells t.

Lemma frame_slot : forall M N q g t, table_in M q g t ->
  (forall c, In c (q :: cells t) -> lookup c N = lookup c M) ->
  table_in N q g t.
Proof.
  intros * [Read [Nodes Rest]] Same.
  rewrite <- (Same q (or_introl eq_refl)) in Read.
  split;[exact Read|]. split;[|exact Rest].
  apply (nodes_in_frame _ M);[|exact Nodes]. intros c InC. apply Same. now right.
Qed.

Lemma footprint_frame : forall M N entry cs, footprint M entry cs ->
  (forall c, In c cs -> lookup c N = lookup c M) -> footprint N entry cs.
Proof.
  intros M N [p q] cs (g & t & Table & How) Same.
  exists g,t. destruct (same_place p (field (root p) F_values_)) eqn:Is in How.
  - destruct How as (ts & Nested & ->). split.
    + apply (frame_slot _ _ _ _ _ Table). intros c [Eq|InC];apply Same;[now left|].
      right. apply in_or_app. now left.
    + rewrite Is. exists ts. split;[|reflexivity].
      apply (D.nested_frame M);[|exact Nested]. intros c InC. apply Same. right. apply in_or_app. now right.
  - subst cs. split;[exact (frame_slot _ _ _ _ _ Table Same)|]. now rewrite Is.
Qed.

Lemma swept_cons : forall q cs M, D.swept (q :: cs) M = drop q (D.swept cs M).
Proof.
  intros. pose proof (Permutation_middle cs [] q) as P. rewrite app_nil_r in P.
  rewrite (sweep_same _ _ P),D.swept_app. reflexivity.
Qed.

Lemma reclaim_sweep : forall M p q cs, footprint M (p,q) cs -> NoDup cs ->
  reclaim (root p) M (p,q) = D.swept cs M.
Proof.
  intros M p q cs (g & t & Table & How) Unique.
  cbn [reclaim]. rewrite Nat.eqb_refl,(read_table_exact _ _ _ _ Table).
  destruct (same_place p (field (root p) F_values_)) eqn:Is.
  - destruct How as (ts & Nested & ->). apply NoDup_cons_iff in Unique as [_ Distinct].
    destruct (cache_sweep _ _ _ Nested Distinct) as (ns & P & ->).
    rewrite swept_cons,(sweep_same _ _ P). reflexivity.
  - subst cs. rewrite D.dropped_swept,(sweep_same _ _ (D.leaving_cells t)).
    now rewrite swept_cons.
Qed.

Definition kept_entry a (entry : place * nat) := negb (Nat.eqb (root (fst entry)) a).

Lemma reclaim_all : forall a M entries regions,
  Forall2 (footprint M) entries regions -> NoDup (concat regions) ->
  exists gone kept, Permutation (concat regions) (gone ++ concat kept) /\
    Forall2 (footprint M) (filter (kept_entry a) entries) kept /\
    forall N, (forall c, In c (concat regions) -> lookup c N = lookup c M) ->
      fold_left (reclaim a) entries N = D.swept gone N.
Proof.
  intros a M entries regions Layout. induction Layout as [|[p q] cs entries regions Item Tail IH];
    intros Unique.
  - exists [],[]. split;[constructor|]. split;[constructor|reflexivity].
  - cbn [concat] in Unique. destruct (IH (nodup_app_right _ _ Unique)) as (gone & kept & P & Keep & Claim).
    cbn [filter]. unfold kept_entry. cbn [fst]. destruct (Nat.eqb_spec (root p) a) as [Eq|Other].
    + subst a. exists (cs ++ gone),kept. split.
      * cbn [concat]. rewrite <- app_assoc,P. reflexivity.
      * split;[exact Keep|]. intros N Fr.
        assert (Slot : footprint N (p,q) cs).
        { apply (footprint_frame _ _ _ _ Item). intros c InC. apply Fr,in_or_app. now left. }
        cbn [fold_left]. rewrite (reclaim_sweep _ _ _ _ Slot (nodup_app_left _ _ Unique)),D.swept_app.
        apply Claim. intros c InC. rewrite D.lookup_swept_other.
        -- apply Fr,in_or_app. now right.
        -- intro Bad. exact (nodup_app_apart _ _ c Unique Bad InC).
    + exists gone,(cs::kept). split.
      * cbn [concat]. rewrite P. apply Permutation_app_swap_app.
      * split;[constructor;assumption|]. intros N Fr.
        cbn [fold_left reclaim]. rewrite (proj2 (Nat.eqb_neq _ _) Other).
        apply Claim. intros c InC. apply Fr,in_or_app. now right.
Qed.

Lemma regions_frame : forall M N entries regions,
  Forall2 (footprint M) entries regions ->
  (forall c, In c (concat regions) -> lookup c N = lookup c M) ->
  Forall2 (footprint N) entries regions.
Proof.
  intros * Layout. induction Layout as [|entry cs entries regions Slot Tail IH];intro Frame;constructor.
  - apply (footprint_frame _ _ _ _ Slot). intros c InC. apply Frame,in_or_app. now left.
  - apply IH. intros c InC. apply Frame,in_or_app. now right.
Qed.

Definition separated (R : NativeUnrTableStorage.heap) :=
  exists regions, Forall2 (footprint (memory (space R))) (headers R) regions /\ NoDup (concat regions).

Theorem end_separated : forall R a, separated R ->
  separated (end_cell R a) /\
  exists gone kept, Forall2 (footprint (memory (space R))) (headers (end_cell R a)) kept /\
    NoDup (gone ++ concat kept) /\ memory (space (end_cell R a)) = D.swept gone (memory (space R)).
Proof.
  intros R a (regions & Layout & Unique).
  destruct (reclaim_all a _ _ _ Layout Unique) as (gone & kept & P & Keep & Claim).
  pose proof (Permutation_NoDup P Unique) as Apart.
  specialize (Claim _ (fun _ _ => eq_refl)).
  split.
  - exists kept. split;[|exact (nodup_app_right _ _ Apart)].
    apply (regions_frame _ _ _ _ Keep). intros c Here.
    cbn [end_cell space memory]. rewrite Claim. apply D.lookup_swept_other.
    intro Gone. exact (nodup_app_apart _ _ c Apart Gone Here).
  - exists gone,kept. exact (conj Keep (conj Apart Claim)).
Qed.

Lemma located : forall R p q M regions, addresses R p = Some q ->
  Forall2 (footprint M) (headers R) regions ->
  exists l cs, same_place l p = true /\ In cs regions /\ footprint M (l,q) cs.
Proof.
  intros * Addr Layout. unfold addresses in Addr.
  destruct (find _ _) as [[l slot]|] eqn:Got;[|discriminate]. injection Addr as ->.
  apply find_some in Got as [Here Eq]. exists l.
  clear -Layout Here Eq. induction Layout as [|entry cs rest regions Slot Tail IH];[contradiction|].
  destruct Here as [->|Here].
  - exists cs. exact (conj Eq (conj (or_introl eq_refl) Slot)).
  - destruct (IH Here) as (xs & Same & InX & How).
    exists xs. exact (conj Same (conj (or_intror InX) How)).
Qed.

Theorem receiver_table : forall R p q, separated R -> addresses R p = Some q ->
  exists g t, table_in (memory (space R)) q g t.
Proof.
  intros R p q (regions & Layout & _) Addr.
  destruct (located _ _ _ _ _ Addr Layout) as (l & cs & _ & _ & g & t & Have & _).
  now exists g,t.
Qed.

Lemma end_slot : forall R p q a, separated R -> addresses R p = Some q -> root p <> a ->
  let M := memory (space R) in let N := memory (space (end_cell R a)) in
  exists l cs, same_place l p = true /\ footprint M (l,q) cs /\ NoDup cs /\
    forall c, In c cs -> lookup c N = lookup c M.
Proof.
  intros * Packed Addr Other M N.
  destruct (end_separated _ a Packed) as [_ (gone & kept & Keep & Unique & Exact)].
  rewrite <- (end_spares R a p Other) in Addr.
  destruct (located _ _ _ _ _ Addr Keep) as (l & cs & Eq & Here & Slot).
  exists l,cs. split;[exact Eq|]. split;[exact Slot|]. split.
  { apply nodup_app_right in Unique. apply in_split in Here as (left & right & ->).
    rewrite concat_app in Unique. exact (nodup_app_left _ _ (nodup_app_right _ _ Unique)). }
  intros c Used.
  unfold N. rewrite Exact. apply D.lookup_swept_other. intro Gone.
  apply (nodup_app_apart _ _ c Unique Gone). apply in_concat. now exists cs.
Qed.

Theorem end_table : forall R p q a g t, separated R ->
  addresses R p = Some q -> root p <> a ->
  table_in (memory (space R)) q g t ->
  addresses (end_cell R a) p = Some q /\ table_in (memory (space (end_cell R a))) q g t.
Proof.
  intros * Packed Addr Other Table. split;[now rewrite end_spares|].
  destruct (end_slot _ _ _ _ Packed Addr Other) as (l & cs & _ & (gen & tree & Slot & How) & _ & Fr).
  pose proof (read_table_exact _ _ _ _ Slot) as Read.
  rewrite (read_table_exact _ _ _ _ Table) in Read. injection Read as <-.
  apply (frame_slot _ _ _ _ _ Table). intros c Here. apply Fr.
  destruct (same_place _ _) eqn:Val in How.
  - destruct How as (ts & _ & ->). destruct Here;[now left|right;apply in_or_app;now left].
  - now subst cs.
Qed.

Lemma values_frame : forall M N ts t rs,
  Forall2 (D.nested M) (rows t) ts -> NoDup (cells t ++ flat_map cells ts) ->
  (forall c, In c (flat_map cells ts) -> lookup c N = lookup c M) ->
  shown expression_shown M t rs -> values_kept N t rs.
Proof.
  intros * Nested Unique Fr Shown. split.
  - clear Unique. unfold shown in *. revert rs Shown.
    induction Nested as [|[k v] te rows ts [_ (es & x & Value & Held)] Tail IH];intros rs Shown.
    + inversion Shown;constructor.
    + inversion Shown as [|left right l r [Same (u & ys & y & Actual & Target & Terms)] Rest];subst.
      constructor.
      * split;[exact Same|]. exists u,ys,y. split;[exact Actual|]. split;[exact Target|].
        cbn [snd] in Value,Actual. rewrite Value in Actual.
        assert (Eq : owner_of te = owner_of u) by (injection Actual;auto).
        pose proof (read_terms _ _ _ Held) as Read. rewrite Eq,(read_terms _ _ _ Terms) in Read.
        injection Read as ->. apply (holds_frame M);[|exact Terms].
        intros c Here. apply Fr,in_or_app. now left.
      * apply IH;[|exact Rest]. intros c Here. apply Fr,in_or_app. now right.
  - exists ts. exact (conj (D.nested_frame _ _ _ _ Fr Nested) Unique).
Qed.

Theorem end_cache : forall R x q a g t rs, separated R ->
  addresses R (field x F_values_) = Some q -> x <> a ->
  table_in (memory (space R)) q g t -> values_kept (memory (space R)) t rs ->
  values_kept (memory (space (end_cell R a))) t rs.
Proof.
  intros * Packed Addr Other Table [Shown _].
  destruct (end_slot _ _ _ _ Packed Addr Other) as (l & cs & Same & (gen & tree & Slot & How) & Unique & Fr).
  pose proof (read_table_exact _ _ _ _ Slot) as Read.
  rewrite (read_table_exact _ _ _ _ Table) in Read. injection Read as <-.
  rewrite (same_root _ _ Same) in How. change (root (field x F_values_)) with x in How.
  rewrite Same in How. destruct How as (ts & Nested & ->).
  eapply values_frame;[exact Nested| | |exact Shown].
  - exact (proj2 (proj1 (NoDup_cons_iff _ _) Unique)).
  - intros c Here. apply Fr. right. apply in_or_app. now right.
Qed.

Lemma released_lookup : forall a s z c, release a s = Some z -> c <> a ->
  lookup c (memory z) = lookup c (memory s).
Proof.
  intros a [[|[b v] M] n] z c Step Other;[discriminate|].
  cbn [release memory] in Step. destruct (Nat.eqb_spec a b) as [->|];[|discriminate].
  injection Step as <-. symmetry. exact (lookup_cons_ne _ _ _ _ Other).
Qed.

Lemma end_owner : forall R s p rs a z,
  separated R -> owner R s p rs -> root p <> a -> release a s = Some z ->
  owner (end_cell R a) z p rs.
Proof.
  intros * Packed Owned Other Step.
  destruct Owned as [(q & g & t & Addr & Table & Held)|
    (x & g & j & q & tag & t & entries & -> & Addr & Table & Cache & v & Read & Rest)].
  - destruct (end_table _ _ _ _ _ _ Packed Addr Other Table) as [Next Slot].
    left. exists q,g,t. split;[exact Next|]. split;[exact Slot|].
    exact (conj (proj1 (proj2 Slot)) (proj2 Held)).
  - destruct (end_table _ _ _ _ _ _ Packed Addr Other Table) as [Next Slot].
    right. exists x,g,j,q,tag,t,entries. split;[reflexivity|]. split;[exact Next|]. split;[exact Slot|].
    split;[exact (end_cache _ _ _ _ _ _ _ Packed Addr Other Table Cache)|].
    exists v. split;[|exact Rest]. exact (eq_trans (released_lookup _ _ _ x Step Other) Read).
Qed.

Lemma load_root : forall v p l x, expression_load p v = Some (l,x) -> root l = root p.
Proof.
  fix IH 1. intros v p l x Load. destruct v;try discriminate Load.
  - destruct fields as [|[key val] rest];[discriminate Load|].
    destruct val;try discriminate Load.
    destruct rest as [|[name w] tail];[discriminate Load|].
    destruct w;try discriminate Load. destruct tail;[|discriminate Load].
    cbn [expression_load] in Load. destruct (Pos.eqb _ _) eqn:Test;[|discriminate Load].
    injection Load as <- _. reflexivity.
  - destruct o as [body|];[exact (IH body _ _ _ Load)|discriminate].
  - destruct good;[exact (IH v _ _ _ Load)|discriminate].
Qed.

Theorem end_load : forall i R s p k a z, separated R ->
  root p <> a -> release a s = Some z ->
  attached i R (Load p k) s -> attached i (end_cell R a) (Load p k) z.
Proof.
  intros * Packed Other Step Had v l x ds next Read Expr Acquire.
  unfold fetch in Read. rewrite (released_lookup _ _ _ _ Step Other) in Read.
  destruct (Had v l x ds next Read Expr Acquire) as (rs & Value & Own & Rest).
  assert (Kept : root l <> a) by now rewrite (load_root _ _ _ _ Expr).
  exists rs. split.
  - unfold fetch. now rewrite (released_lookup _ _ _ _ Step Kept).
  - exact (conj (end_owner _ _ _ _ _ _ Packed Own Kept Step) Rest).
Qed.
