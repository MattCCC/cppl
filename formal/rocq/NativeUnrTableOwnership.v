From Stdlib Require Import List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeCxxHeapLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelLinearState NativeOrderedTable NativeKernelOrderedTable NativeKernelOrderedTableRotate
  NativeKernelOrderedTableHeights NativeUnrTarget NativeUnrMachine NativeUnrAdaptive NativeUnrBufferMachine
  NativeUnrTableMachine NativeUnrTableLoan NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableTree NativeUnrTableSites NativeUnrTableStored
  NativeUnrTableProjection NativeUnrTableStorage NativeUnrTableRouting NativeUnrTableAllocation
  NativeUnrTableDonors NativeUnrTableCopyReceipt NativeUnrTableHeaderFrame NativeUnrTableAddressPath.
From CppL Require NativeUnrTableEnds NativeUnrTableSubtractCopy NativeUnrTableCopyRun.
From CppL Require Import NativeUnrTableReclamation NativeUnrTableCopyFrame NativeUnrTableAlive.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module C := NativeCxxLogic.
Module CP := NativeUnrTableCopyRun.
Module D := NativeUnrTableEnds.
Local Abbreviation field a f := (NativeCxxValue.member (at_cell a) f).
Local Abbreviation store R := (memory (space R)).
Module AT := NativeUnrTableAlive.

Definition detached R := match outgoing R with Some t => t | None => Leaf end.
Definition intact M t := nodes_in M None t /\ heights_ok t /\ avl_balanced (NativeKernelOrderedTableHeights.shape t).
Definition owned_heap R :=
  exists regions, Forall2 (footprint (store R)) (headers R) regions /\
    NoDup (cells (detached R) ++ concat regions) /\ intact (store R) (detached R).

Lemma initially_owned : owned_heap empty.
Proof.
  exists []. split;[constructor|]. split;[constructor|]. repeat split;exact I.
Qed.

Lemma directory_owned : forall R, owned_heap R -> separated R.
Proof.
  intros R (regions & Layout & Unique & _). exists regions.
  exact (conj Layout (nodup_app_right _ _ Unique)).
Qed.

Lemma region_read : forall M entries regions,
  Forall2 (footprint M) entries regions -> forall c, In c (concat regions) ->
  exists v, lookup c M = Some v.
Proof.
  intros * Layout. induction Layout as [|[p q] cs entries regions (g & t & Table & How) Tail IH];
    intros c Used;[contradiction|].
  apply in_app_or in Used as [Here|There];[|exact (IH c There)].
  destruct Table as [Header [Nodes _]].
  destruct (same_place _ _) eqn:Values in How.
  - destruct How as (ts & Nested & ->).
    destruct Here as [<-|Here];[eexists;exact Header|].
    apply in_app_or in Here as [At|At].
    + exact (nodes_in_cells _ _ _ _ Nodes At).
    + exact (D.nested_held _ _ _ _ Nested At).
  - subst cs. destruct Here as [<-|Here];[eexists;exact Header|].
    exact (nodes_in_cells _ _ _ _ Nodes Here).
Qed.

Lemma layout_extended : forall M N entries regions, C.extends M N ->
  Forall2 (footprint M) entries regions -> Forall2 (footprint N) entries regions.
Proof.
  intros * More Layout. apply (regions_frame _ _ _ _ Layout). intros c Used.
  destruct (region_read _ _ _ Layout c Used) as [v Read]. rewrite Read. exact (More _ _ Read).
Qed.

Lemma detached_frame : forall M N t, intact M t ->
  (forall c, In c (cells t) -> lookup c N = lookup c M) -> intact N t.
Proof.
  intros * [Nodes Rest] Fr. exact (conj (nodes_in_frame _ _ _ _ Fr Nodes) Rest).
Qed.

Lemma owned_end : forall R a, owned_heap R -> owned_heap (end_cell R a).
Proof.
  intros R a (regions & Layout & Unique & Loose).
  destruct (reclaim_all a _ _ _ Layout (nodup_app_right _ _ Unique))
    as (gone & kept & P & Keep & Claim).
  specialize (Claim _ (fun _ _ => eq_refl)).
  rewrite P in Unique.
  apply (Permutation_NoDup (Permutation_app_swap_app _ _ _)) in Unique.
  assert (Same : forall c, In c (cells (detached R) ++ concat kept) ->
    lookup c (store (end_cell R a)) = lookup c (store R)).
  { intros c Here. cbn [end_cell space memory]. rewrite Claim. apply D.lookup_swept_other.
    intro Gone. exact (nodup_app_apart _ _ c Unique Gone Here). }
  exists kept. split.
  - apply (regions_frame _ _ _ _ Keep). intros c Here. apply Same,in_or_app. now right.
  - split;[exact (nodup_app_right _ _ Unique)|].
    apply (detached_frame _ _ _ Loose). intros c Here. apply Same,in_or_app. now left.
Qed.

Lemma copied_tree : forall E r h l after fresh, CP.copied E r h l = Some after ->
  outgoing after = Some fresh -> exists rows, holds_terms (store after) fresh rows.
Proof.
  intros * Step Owner.
  destruct (copied_argument _ _ _ _ _ Step) as (tree & rs & x & Read & Held & Low).
  destruct (CP.carried_copy E r _ _ _ _ _ Read Held Low) as (y & R & Done & Ok & Outcome).
  rewrite Step in Ok. injection Ok as <-.
  match type of Outcome with context [match ?r with _ => _ end] => destruct r as [err|] end.
  - destruct Outcome as (_ & _ & _ & NoneAt). congruence.
  - destruct Outcome as (full & q & other & _ & Out & _ & _ & Space & Transferred).
    rewrite Owner in Out. injection Out as <-. exists rs. rewrite Space.
    exact (proj1 (proj2 (proj2 (proj2 Transferred)))).
Qed.

Lemma owned_prepared : forall u v R, prepare u v = Some R -> owned_heap (fst u) -> owned_heap R.
Proof.
  intros * Prepared Before.
  pose proof (prepared_headers _ _ _ Prepared) as Headers.
  unfold prepare in Prepared. destruct (copying u v) as [[[[[E src] p] x] ds]|];
    [|now injection Prepared as <-].
  destruct (source_spot _ _ _ _) as [[h l]|] eqn:Found;[|discriminate].
  destruct (copied_argument _ _ _ _ _ Prepared) as (tree & rs & z & _ & _ & Low).
  destruct (copy_storage _ _ _ _ _ Prepared) as (More & Le & Fresh).
  rewrite (numbered_donor _ _ _ _ _ _ Found) in Low,More,Fresh.
  destruct Before as (regions & Layout & Unique & _).
  exists regions. rewrite Headers. split;[exact (layout_extended _ _ _ _ More Layout)|].
  unfold detached. destruct (outgoing R) as [t|] eqn:Owner.
  - destruct (copied_tree _ _ _ _ _ _ Prepared Owner) as [rows Held].
    split.
    + apply nodup_app_iff. split;[exact (NativeUnrTableSubtractCopy.unique_terms _ _ _ Held)|].
      split;[exact (nodup_app_right _ _ Unique)|]. intros c New Old.
      destruct (region_read _ _ _ Layout c Old) as [val Read].
      exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ (Low _ _ Read) (proj1 (Fresh _ eq_refl _ New)))).
    + destruct Held as (Nodes & Height & Avl & _). exact (conj Nodes (conj Height Avl)).
  - split;[exact (nodup_app_right _ _ Unique)|]. repeat split;exact I.
Qed.

Lemma occupied : forall R regions, Forall2 (footprint (store R)) (headers R) regions ->
  intact (store R) (detached R) -> C.below (next (space R)) (store R) ->
  forall c, In c (cells (detached R) ++ concat regions) -> c < next (space R).
Proof.
  intros * Layout Loose Low c Used. apply in_app_or in Used as [Here|Here].
  - destruct (nodes_in_cells _ _ _ _ (proj1 Loose) Here) as [v Got]. exact (Low _ _ Got).
  - destruct (region_read _ _ _ Layout _ Here) as [v Got]. exact (Low _ _ Got).
Qed.

Lemma grow : forall R p t regions,
  Forall2 (footprint (store R)) (headers R) regions ->
  intact (store R) (detached R) -> intact (store R) t ->
  NoDup (cells (detached R) ++ cells t ++ concat regions) ->
  C.below (next (space R)) (store R) ->
  (same_place p (field (root p) F_values_) = true -> t = Leaf) ->
  owned_heap (place_tree R p t).
Proof.
  intros R p t regions Layout Loose Tree Unique Low Cache.
  set (q := next (space R)). set (B := (q,Cell 0 (table_object t)) :: store R).
  assert (Fresh : ~ In q (cells (detached R) ++ cells t ++ concat regions)).
  { rewrite (Permutation_app_swap_app _ _ _). intro Used.
    apply in_app_or in Used as [Here|Here].
    - destruct (nodes_in_cells _ _ _ _ (proj1 Tree) Here) as [v Got].
      exact (Nat.lt_irrefl _ (Low _ _ Got)).
    - exact (Nat.lt_irrefl _ (occupied _ _ Layout Loose Low q Here)). }
  assert (More : C.extends (store R) B).
  { exact (C.extends_cons _ _ _ _ _ (C.extends_refl _) Low (Nat.le_refl _)). }
  assert (Names : NoDup (cells (detached R) ++ (q :: cells t) ++ concat regions)).
  { apply (Permutation_NoDup (Permutation_middle _ _ _)). now constructor. }
  exists ((q :: cells t) :: regions). split.
  - constructor;[|exact (layout_extended _ _ _ _ More Layout)].
    exists 0,t. split.
    + split;[apply lookup_cons_eq|]. split;[exact (nodes_in_cons _ _ _ _ _ (proj1 Tree) Low)|].
      exact (conj (nodup_app_left _ _ (nodup_app_right _ _ Names)) (proj2 Tree)).
    + destruct (same_place _ _) eqn:Here;[|reflexivity].
      rewrite (Cache eq_refl). exists []. split;[constructor|reflexivity].
  - split;[exact Names|]. split;[|exact (proj2 Loose)].
    exact (nodes_in_cons _ _ _ _ _ (proj1 Loose) Low).
Qed.

Lemma owned_install : forall R p,
  owned_heap R -> C.below (next (space R)) (store R) ->
  owned_heap (install R p) /\ C.below (next (space (install R p))) (store (install R p)).
Proof.
  intros R p (regions & Layout & Unique & Loose) Low. split.
  - exact (grow R p Leaf regions Layout Loose (conj I (conj I I)) Unique Low (fun _ => eq_refl)).
  - apply C.below_cons;[|apply Nat.lt_succ_diag_r].
    intros c v Read. exact (Nat.lt_lt_succ_r _ _ (Low c v Read)).
Qed.

Lemma owned_builder : forall R a,
  owned_heap R -> C.below (next (space R)) (store R) -> owned_heap (builder R a).
Proof.
  intros * Before Low.
  destruct (owned_install _ (field a F_divisions_) Before Low) as [Div L1].
  destruct (owned_install _ (field a F_variables_) Div L1) as [Var L2].
  destruct (owned_install _ (field a F_values_) Var L2) as [Cache L3].
  destruct (owned_install _ (field a F_ranges_) Cache L3) as [(regions & Layout & Unique & Loose) _].
  cbn [install place_tree headers] in Layout.
  inversion Layout as [|? ranges ? ? Ranges Rest];subst.
  inversion Rest as [|? values ? ? Values Rest1];subst.
  inversion Rest1 as [|? vars ? ? Vars Rest2];subst.
  inversion Rest2 as [|? divs ? older Divs Tail];subst.
  exists (ranges::divs::values::vars::older). split.
  - constructor;[exact Ranges|]. constructor;[exact Divs|].
    constructor;[exact Values|]. constructor;[exact Vars|exact Tail].
  - split;[|exact Loose].
    apply (Permutation_NoDup (l := cells (detached R) ++ concat (ranges::values::vars::divs::older)));
      [|exact Unique].
    change (Permutation (cells (detached R) ++ concat (ranges::values::vars::divs::older))
      (cells (detached R) ++ concat (ranges::divs::values::vars::older))).
    cbn [concat]. D.counted.
Qed.

Lemma terms_not_values : forall l,
  same_place (NativeCxxValue.member l F_terms) (field (root l) F_values_) = false.
Proof.
  intros l. destruct (same_place _ _) eqn:Eq;[|reflexivity].
  pose proof (place_paths _ _ Eq) as Bad.
  change (NativeCxxValue.path l ++ [PField F_terms] = [] ++ [PField F_values_]) in Bad.
  apply app_inj_tail in Bad. destruct Bad as [_ Bad]. discriminate.
Qed.

Lemma expression_place : forall v l p flag, expression l v = Some (p,flag) ->
  exists base, p = NativeCxxValue.member base F_terms.
Proof.
  fix IH 1. intros v l p flag Eq. destruct v;try discriminate.
  - destruct fields as [|[key val] rest];[discriminate|].
    destruct val;try discriminate. cbn [expression] in Eq. destruct (_ && _) eqn:Found;[|discriminate].
    apply andb_true_iff in Found as [_ Same]. apply Pos.eqb_eq in Same. subst key.
    injection Eq as <- _. now exists l.
  - destruct o as [body|];[exact (IH body _ p flag Eq)|discriminate].
  - destruct good;[exact (IH v _ p flag Eq)|discriminate].
Qed.

Lemma owned_begin : forall R a v, owned_heap R ->
  C.below (next (space R)) (store R) -> owned_heap (begin_cell R a v).
Proof.
  intros * Before Low. unfold begin_cell.
  destruct (expression (at_cell a) v) as [[p clear]|] eqn:Expr.
  - destruct (expression_place _ _ _ _ Expr) as [l ->].
    unfold take_tree. destruct (outgoing R) as [t|] eqn:Out.
    + destruct Before as (regions & Layout & Unique & Loose).
      unfold detached in Unique,Loose. rewrite Out in Unique,Loose.
      apply (grow (Heap (headers R) (space R) (calls R) (claims R) None)
        (NativeCxxValue.member l F_terms) t regions Layout (conj I (conj I I)) Loose Unique Low).
      change (same_place (NativeCxxValue.member l F_terms) (field (root l) F_values_) = true -> t = Leaf).
      rewrite terms_not_values. discriminate.
    + destruct clear;[exact (proj1 (owned_install _ _ Before Low))|exact Before].
  - destruct v;try exact Before.
    + destruct (Pos.eqb _ _);[exact (owned_builder R a Before Low)|exact Before].
    + destruct rows;[exact (proj1 (owned_install _ _ Before Low))|exact Before].
Qed.

Lemma keep_regions : forall M entries regions test,
  Forall2 (footprint M) entries regions -> forall used, NoDup (used ++ concat regions) ->
  exists kept, Forall2 (footprint M) (filter test entries) kept /\ NoDup (used ++ concat kept).
Proof.
  intros * Layout. induction Layout as [|entry cs entries regions Item Tail IH];intros used U.
  - exists []. split;[constructor|exact U].
  - cbn [concat] in U. cbn [filter]. destruct (test entry).
    + rewrite app_assoc in U.
      destruct (IH _ U) as (kept & Kept & Unique).
      exists (cs::kept). split;[now constructor|]. cbn [concat]. now rewrite app_assoc.
    + apply (Permutation_NoDup (Permutation_app_swap_app _ _ _)) in U.
      exact (IH _ (nodup_app_right _ _ U)).
Qed.

Lemma take_region : forall M entries regions l p q,
  Forall2 (footprint M) entries regions -> NoDup (concat regions) ->
  In (l,q) entries -> same_place l p = true ->
  exists cs kept, footprint M (l,q) cs /\
    Forall2 (footprint M) (filter (fun entry => negb (same_place (fst entry) p)) entries) kept /\
    NoDup (cs ++ concat kept).
Proof.
  intros * Layout Unique Here Same.
  apply in_split in Here as (before & after & ->).
  apply Forall2_app_inv_l in Layout as (left & rest & Prefix & Suffix & ->).
  inversion Suffix as [|? cs ? right Item Tail];subst.
  rewrite concat_app in Unique. cbn [concat] in Unique.
  apply (Permutation_NoDup (Permutation_app_swap_app _ _ _)) in Unique.
  rewrite <- concat_app in Unique.
  destruct (keep_regions M _ _ (fun entry => negb (same_place (fst entry) p))
    (Forall2_app Prefix Tail) _ Unique) as (kept & Kept & U).
  exists cs,kept. split;[exact Item|]. split;[|exact U].
  rewrite filter_app in Kept |- *. cbn [filter fst]. now rewrite Same.
Qed.

Lemma owned_vacate : forall R p, owned_heap R -> owned_heap (vacate R (NativeCxxValue.member p F_terms)).
Proof.
  intros R p Before. unfold vacate.
  destruct (addresses _ _) as [q|] eqn:Addr;[|exact Before].
  destruct (read_table _ _) as [t|] eqn:Read;[|exact Before].
  destruct (directory_owned _ Before) as (regions & Layout & Unique).
  unfold addresses in Addr. destruct (find _ _) as [[l slot]|] eqn:At;[|discriminate].
  injection Addr as ->. apply find_some in At as [Here Same]. cbn [fst] in Same.
  destruct (take_region _ _ _ _ _ _ Layout Unique Here Same) as (cs & kept & (g & tree & Table & How) & Kept & U).
  rewrite (read_table_exact _ _ _ _ Table) in Read. injection Read as ->.
  assert (Ordinary : same_place l (field (root l) F_values_) = false).
  { destruct (same_place l (field (root l) F_values_)) eqn:Eq;[|reflexivity].
    pose proof (place_paths _ _ Same) as A. pose proof (place_paths _ _ Eq) as B.
    rewrite A in B.
    change (NativeCxxValue.path p ++ [PField F_terms] = [] ++ [PField F_values_]) in B.
    apply app_inj_tail in B as [_ Bad]. discriminate. }
  rewrite Ordinary in How. subst cs. apply NoDup_cons_iff in U as [Out U].
  exists kept. split.
  - apply (regions_frame _ _ _ _ Kept). intros c Used. apply lookup_drop_other.
    intro Eq. subst c. apply Out,in_or_app. now right.
  - split;[exact U|].
    destruct Table as (_ & Nodes & _ & Rest). apply (detached_frame _ _ t (conj Nodes Rest)).
    intros c Used. apply lookup_drop_other. intro Eq. subst c. apply Out,in_or_app. now left.
Qed.

Lemma owned_moved : forall v R p, owned_heap R -> owned_heap (moved R p v).
Proof.
  fix IH 1. intros v R p Own. destruct v;try exact Own;try apply owned_vacate;try exact Own.
  - destruct o as [body|];[exact (IH body _ _ Own)|exact Own].
  - destruct good;[exact (IH v _ _ Own)|exact Own].
Qed.

Lemma owned_event : forall R p e, owned_heap R -> C.below (next (space R)) (store R) ->
  owned_heap (client_event R p e).
Proof.
  intros R [E [tau raw]] e Own Low. unfold client_event. cbn [snd].
  destruct raw;try exact Own;destruct e;try exact Own;try (apply owned_end;exact Own);
    try (apply owned_begin;assumption);destruct b;try exact Own;apply owned_moved;exact Own.
Qed.

Definition writes_site (v : P.point) e (w : P.point) s :=
  exists q, snd (A.active (fst w)) = AtClient s q /\
    match A.active (fst v) with
    | (_,AtText E waiting ctx st) =>
        exists final, table_step E ctx st = Some (e,final) /\ receive E waiting final = Some (s,q)
    | (true,AtClient old p) =>
        exists l x, e = ChangeCell false l x /\ at_table p = false /\
          B.stepP p = Some (e,q) /\ write_through old l x = Some s
    | _ => False end.

Definition edited R (v : P.point) e w T :=
  T = R \/
  (exists b s y, A.active (fst v) = (b,AtClient s y) /\ T = client_event R y e) \/
  exists s, writes_site v e w s /\ T = save R s.

Lemma commit_edit : forall R v e w, P.stepP v = Some (e,w) ->
  edited R v e w (commit R v e w).
Proof.
  intros R v e w Step.
  pose proof (loan_transition _ _ _ Step) as Loan.
  unfold edited,writes_site,commit. clear Step.
  destruct (A.active (fst v)) as [b [s p|E waiting ctx st|s p]];
    destruct (A.active (fst w)) as [b' [t q|E' waiting' ctx' st'|t q]];cbn [snd];try (left;reflexivity).
  - right. right. exists t. split;[|reflexivity]. exists q. split;[reflexivity|].
    cbn [loan_step segment_step] in Loan.
    destruct (table_step E ctx st) as [[j final]|] eqn:One;[|discriminate].
    unfold deliver in Loan. destruct (receive E waiting final) as [[x y]|] eqn:Back;[|discriminate].
    injection Loan as -> _ -> ->. destruct b;exists final;now split.
  - right. destruct b;[|left;exists false,s,p;now split].
    destruct e;try (left;exists true,s,p;now split).
    destruct b;[left;exists true,s,p;now split|].
    right. exists t. split;[|reflexivity]. exists q. split;[reflexivity|].
    destruct (AT.off_table _ _ _ _ _ _ _ Loan) as [Off Move].
    cbn [loan_step] in Loan. rewrite Off,Move in Loan.
    destruct (write_through _ _ _) as [x|] eqn:Write;[|discriminate].
    injection Loan as _ ->. eexists _,_. exact (conj eq_refl (conj Off (conj Move Write))).
Qed.

Lemma owned_commit : forall R v e w,
  owned_heap R -> C.below (next (space R)) (store R) -> P.stepP v = Some (e,w) ->
  owned_heap (commit R v e w) \/
  exists s, writes_site v e w s /\ commit R v e w = save R s.
Proof.
  intros * Own Low Step.
  destruct (commit_edit R _ _ _ Step) as [->|[(b & site & y & _ & ->)|Write]].
  - now left.
  - left. exact (owned_event _ _ _ Own Low).
  - now right.
Qed.

Lemma step_edit : forall r v e t w, stepP (r,v) = Some (e,(t,w)) ->
  (exists E src p x ds, copying r v = Some (E,src,p,x,ds)) \/
  (exists l site p, snd (snd r) = Some l /\
    snd (A.active (fst v)) = AtClient site p /\ e = EndCell (root l) /\
    fst t = end_cell (moved (fst r) l VMoved) (root l)) \/
  edited (fst r) v e w (fst t).
Proof.
  intros * Step. destruct (copying r v) as [[[[[E src] p] x] ds]|] eqn:Copy.
  { left. exists E,src,p,x,ds. reflexivity. }
  right. unfold stepP in Step.
  destruct (select _ _) as [a|] eqn:Pick;[|discriminate].
  destruct (P.stepP _) as [[j y]|] eqn:One;[|discriminate].
  unfold prepare in Step. rewrite Copy in Step. injection Step as <- <- <-.
  cbn [fst]. unfold finish_event.
  destruct (returning_local _ _ _) as [l|] eqn:Returned.
  { left. destruct (returning_end _ _ _ _ Returned) as (-> & site & p & Now).
    assert (Marked : snd (snd r) = Some l).
    { unfold returning_local in Returned. rewrite Now in Returned.
      destruct (snd (snd r)) as [q|];[|discriminate].
      destruct p as [E [tau raw]]. destruct raw;try discriminate. destruct c;try discriminate.
      destruct (Nat.eqb _ _) eqn:Eq;[exact Returned|discriminate]. }
    unfold select in Pick. destruct (calling v) as [z|] eqn:Call.
    - destruct (called _ _ Call) as (b & old & c & rs & u & Eq & _). rewrite Eq.
      exists l,old,z. exact (conj Marked (conj eq_refl (conj eq_refl eq_refl))).
    - injection Pick as <-. exists l,site,p. exact (conj Marked (conj Now (conj eq_refl eq_refl))). }
  right. pose proof (commit_edit (fst r) _ _ _ One) as Edit.
  unfold select in Pick. destruct (calling v) as [z|] eqn:Call;[|now injection Pick as <-].
  destruct (locate _ _) as [start|];[|discriminate]. injection Pick as <-.
  destruct Edit as [Eq|[(b & s & p & Bad & Act)|(s & (q & _ & Bad) & _)]].
  - now left.
  - injection Bad as <- <- <-.
    destruct (called _ _ Call) as (b & old & c & rs & u & -> & _).
    right. left. exists b,old,z. exact (conj eq_refl Act).
  - contradiction.
Qed.

Theorem ownership_step : forall r v e t w,
  stepP (r,v) = Some (e,(t,w)) ->
  owned_heap (fst r) -> (NoDup (map fst (store (fst r))) /\ C.below (next (space (fst r))) (store (fst r))) ->
  owned_heap (fst t) \/ exists s, writes_site v e w s /\ fst t = save (fst r) s.
Proof.
  intros * Step Own Apart.
  destruct (step_edit _ _ _ _ _ Step) as [(E & src & p & x & ds & Copy)|
    [(l & site & p & _ & _ & _ & Eq)|[Eq|[(b & s & y & _ & Eq)|Write]]]].
  - left. exact (owned_prepared _ _ _
      (proj1 (proj2 (acquire_prepared _ _ _ _ _ _ _ _ _ _ Copy Step))) Own).
  - left. rewrite Eq. apply owned_end. now apply owned_moved.
  - left. now rewrite Eq.
  - left. rewrite Eq. exact (owned_event _ _ _ Own (proj2 Apart)).
  - now right.
Qed.

(* The only remaining ownership steps occur at an actual return from
   table text or a write through the live reference from operator[]. *)
Theorem ownership_run : forall i sigma es r v,
  walk point event stepP (initial i sigma) es (r,v) ->
  (forall pre u x e t w s, List.length pre < List.length es ->
     walk point event stepP (initial i sigma) pre (u,x) ->
     stepP (u,x) = Some (e,(t,w)) ->
     writes_site x e w s -> fst t = save (fst u) s ->
     owned_heap (fst u) -> owned_heap (save (fst u) s)) ->
  owned_heap (fst r) /\ forall p q, addresses (fst r) p = Some q ->
    exists g t, table_in (store (fst r)) q g t.
Proof.
  intros * Run Save.
  assert (Kept : forall x fs y, walk point event stepP x fs y ->
    forall pre, walk point event stepP (initial i sigma) pre x ->
      List.length pre + List.length fs <= List.length es ->
      owned_heap (fst (fst x)) -> owned_heap (fst (fst y))).
  { intros * Path. induction Path as [x|[u a] e [t w] fs y One Tail IH];
      intros pre Before Len Own;[exact Own|].
    cbn [List.length] in Len.
    apply (IH _ (one_more _ _ _ _ _ Before One));[rewrite length_app;cbn [List.length];lia|].
    destruct (ownership_step _ _ _ _ _ One Own (numbered_run _ _ _ _ _ Before))
      as [Done|(s & Wrote & Eq)];[exact Done|].
    cbn [fst]. rewrite Eq. exact (Save pre u a e t w s ltac:(lia) Before One Wrote Eq Own). }
  pose proof (Kept _ _ _ Run [] (Stay _ _ _ _) (Nat.le_refl _) initially_owned) as Own.
  split;[exact Own|]. intros p q Addr. exact (receiver_table _ _ _ (directory_owned _ Own) Addr).
Qed.
