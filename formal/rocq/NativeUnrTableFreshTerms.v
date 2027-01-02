From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxSemantics
  NativeCxxMachine NativeCxxPlatform NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelLinearState NativeKernelOrderedTable NativeUnrTarget NativeUnrMachine NativeUnrLibrary
  NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers NativeUnrPlatforms
  NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableTree NativeUnrTablePickedHost
  NativeUnrTablePicks NativeUnrTableStored NativeUnrTableOrigin NativeUnrTableOwnership
  NativeUnrTableBufferFrame NativeUnrTableProjection NativeUnrTableStorage NativeUnrTableRouting NativeUnrTableAgreement
  NativeUnrTableClientPath NativeUnrTableAlive NativeUnrTableReceivers NativeUnrTableRowAccess
  NativeUnrTableSumRequest NativeUnrTableRequests NativeUnrTableRevisit.
From CppL Require NativeCxxLogic NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferSource.
From CppL Require Import NativeUnrTableNaturalInsert NativeUnrTableRegistrationInput
  NativeUnrTableRegistrationFlow NativeUnrTableRegistrationHost NativeUnrTableSites
  NativeUnrTableSubtractReference NativeUnrTableSubtractText NativeUnrTableArguments
  NativeUnrTableBuildReturn NativeUnrTableBuildCacheRead.
From CppL Require Import NativeUnrTableAddressPath NativeUnrBufferJoin NativeUnrBufferStoreSites
  NativeUnrTableBuilderFrame NativeUnrTableSumCalls NativeUnrTableBirth.
From CppL Require NativeCxxHeapLogic NativeUnrBufferEvidence NativeUnrTableBuilder NativeUnrOpaque
  NativeUnrTableCacheTag NativeUnrTableCombination.
From CppL Require Import NativeUnrTableWriteFrame NativeUnrTableFieldFrame NativeUnrTableSecured
  NativeUnrTableRegionUpdate NativeUnrTableCopiedRows NativeUnrTableChangedStep
  NativeUnrTableAddressPath NativeUnrTableLoanGuard NativeUnrTableLoan NativeUnrTableAllocation
  NativeUnrTableHeaderFrame NativeUnrTableReclamation NativeUnrTableCacheTag NativeUnrTableExpressionFrame.
From CppL Require Import NativeUnrTableBuildPoly.
From CppL Require NativeUnrTableStable NativeUnrTableCopyReceipt NativeUnrBufferAgreement.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Local Abbreviation runs := (walk NativeUnrTableRouting.point event NativeUnrTableRouting.stepP).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation store_of := NativeUnrOpaque.store_of.
Local Abbreviation body := (walk segment event segment_step).
Local Abbreviation store R := (memory (space R)).
Local Abbreviation field a f := (NativeCxxValue.member (at_cell a) f).

Lemma rows_returned : forall M D a q tag t T back v old,
  fresh_footprint M D (client_memory back) q (terms a) ->
  table_in D q tag old -> lookup a (response_memory back) = Some (Cell 0 v) ->
  fetch (response_memory back) (terms a) = Some (map_value T (rows t)) -> rows t = rows old.
Proof.
  intros * Fresh Prior Read Row.
  assert (Eq : client_memory back = response_memory back).
  { unfold client_memory,response_memory in *. destruct (snd (snd back));try reflexivity;discriminate. }
  rewrite Eq in Fresh.
  destruct (Fresh a v eq_refl Read) as (Same & g & tree & ty & Header & Before).
  pose proof (read_table_exact _ _ _ _ Prior) as Table.
  rewrite (read_table_exact _ _ _ _ Header) in Table. injection Table as ->.
  rewrite Same,Before in Row. unfold map_value in Row. now injection Row.
Qed.

Lemma empty_rows : forall t, rows t = rows Leaf -> t = Leaf.
Proof.
  intros [|l a k v h r] Empty;[reflexivity|].
  cbn [rows] in Empty. apply app_eq_nil in Empty as [_ False]. discriminate.
Qed.

Lemma leaf_returned : forall M D a q tag t T back v,
  fresh_footprint M D (client_memory back) q (terms a) ->
  table_in D q tag Leaf -> lookup a (response_memory back) = Some (Cell 0 v) ->
  fetch (response_memory back) (terms a) = Some (map_value T (rows t)) -> t = Leaf.
Proof.
  intros * Fresh Table Read Row.
  exact (empty_rows _ (rows_returned _ _ _ _ _ _ _ _ _ _ Fresh Table Read Row)).
Qed.

Lemma rows_at_slot : forall i w d t back D M a q tag out T tree post v old,
  P.observes i w d -> store_of (snd d) = Some post ->
  lookup a (memory post) = Some (Cell 0 v) ->
  snd (A.active (fst w)) = AtClient t back ->
  fresh_footprint M D (client_memory back) q (terms a) ->
  table_in D q tag old ->
  fetch (response_memory back) (terms a) = Some (map_value T (rows tree)) ->
  table_in (memory (node_store t)) q out tree ->
  exists h current, table_in (memory (node_store t)) q h current /\ rows current = rows old.
Proof.
  intros * View End Read After Fresh Table Row Result.
  destruct (response_at _ _ _ _ _ _ _ View After Row) as (s & At & Eq & _).
  rewrite End in At. injection At as <-. rewrite Eq in Read.
  exists out,tree. exact (conj Result (rows_returned _ _ _ _ _ _ _ _ _ _ Fresh Table Read Row)).
Qed.

Lemma leaf_at_slot : forall i w d t back D M a q tag out T tree post v,
  P.observes i w d -> store_of (snd d) = Some post ->
  lookup a (memory post) = Some (Cell 0 v) ->
  snd (A.active (fst w)) = AtClient t back ->
  fresh_footprint M D (client_memory back) q (terms a) ->
  table_in D q tag Leaf ->
  fetch (response_memory back) (terms a) = Some (map_value T (rows tree)) ->
  table_in (memory (node_store t)) q out tree ->
  exists h, table_in (memory (node_store t)) q h Leaf.
Proof.
  intros * View End Read After Fresh Table Row Result.
  destruct (rows_at_slot _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ View End Read After Fresh Table Row Result)
    as (g & current & Held & Same).
  rewrite (empty_rows _ Same) in Held. now exists g.
Qed.

Lemma rows_reply : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall prefix u node tau own h K id args k site fs returned back a q tag old,
  let cmd := Invoke id args k in let y := at_host i tau own h cmd K in
  let R := fst u in let p := terms a in
  List.length prefix < n -> runs (initial i init) prefix (u,node) -> calling node = Some y ->
  locate R y = Some site -> body (AtSite site y) fs (AtClient returned back) ->
  addresses R p = Some q -> table_in (store R) q tag old ->
  mutates cmd = true -> writes_at (memory (src own h)) cmd p ->
  exists g current T, table_in (memory (node_store returned)) q g current /\
    fetch (response_memory back) p = Some (map_value T (rows current)).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Lt Run Call Site Body Addr Table Mut Write.
  destruct (prior_link (storage_at_launch launched_cache) _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ _ _ _ _ _ _
    Lt Run Call) as (pi & Past & Base & Owned & Link).
  pose proof (launched_cache _ _ Ready _ _ _ _ _ _ _ _ _ Run Call Past Base
    (prior_dispatch _ _ _ _ Earlier (Nat.lt_le_incl _ _ Lt)) Owned Link) as Typed.
  pose proof (proj2 (numbered_run _ _ _ _ _ Run)) as Small.
  unfold R,p,cmd,y in *.
  destruct Write as [[_ [(j & key & tail & done & ix & Eq & Key)|
    [(key & done & Eq)|(c & addr & ix & done & Bad & _)]]]|(c & addr & ix & done & Bad & _)];try discriminate Bad.
  - injection Eq as -> -> ->.
    destruct (src own h) as [M c] eqn:Client. destruct (space (fst u)) as [D m] eqn:Heap.
    destruct (indexed_reply i (fst u) tau own h K M c D m j (terms a) key tail done ix site fs returned back
      returned (response_memory back) Owned Heap Small Base Typed Link Mut Key Site Body (or_introl (conj eq_refl eq_refl)))
      as (slot & g & t & keys & T & Slot & Result & _ & Row).
    rewrite Addr in Slot. injection Slot as ->.
    do 3 eexists. exact (conj Result Row).
  - injection Eq as -> -> ->.
    destruct (src own h) as [M c] eqn:Client. destruct (space (fst u)) as [D m] eqn:Heap.
    destruct (typed_reply i (fst u) init pi tau own h K M c D m _ (terms a) T_divisions site fs returned back
      Ready Heap Small Link eq_refl Base Past Site Body) as (slot & g & t & Slot & Result & Row).
    rewrite Addr in Slot. injection Slot as ->.
    do 3 eexists. exact (conj Result Row).
Qed.

Lemma rows_member : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall prefix u node tau own h K id args k site fs returned back a q tag w d post v old,
  let cmd := Invoke id args k in let y := at_host i tau own h cmd K in
  let R := fst u in let p := terms a in
  List.length prefix < n -> runs (initial i init) prefix (u,node) -> calling node = Some y ->
  locate R y = Some site -> body (AtSite site y) fs (AtClient returned back) ->
  addresses R p = Some q -> table_in (store R) q tag old ->
  mutates cmd = true -> writes_at (memory (src own h)) cmd p ->
  fresh_footprint (memory (src own h)) (store R) (client_memory back) q p ->
  P.observes i w d -> store_of (snd d) = Some post ->
  lookup a (memory post) = Some (Cell 0 v) -> snd (A.active (fst w)) = AtClient returned back ->
  exists g current, table_in (memory (node_store returned)) q g current /\ rows current = rows old.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Lt Run Call Site Body Addr Table Mut Write Fresh End Get Read After.
  destruct (rows_reply _ _ _ Ready Ow Fit Earlier Prior
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lt Run Call Site Body Addr Table Mut Write)
    as (g & current & T & Result & Row).
  exact (rows_at_slot _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Get Read After Fresh Table Row Result).
Qed.

Lemma leaf_member : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall prefix u node tau own h K id args k site fs returned back a q tag w d post v,
  let cmd := Invoke id args k in let y := at_host i tau own h cmd K in
  let R := fst u in let p := terms a in
  List.length prefix < n -> runs (initial i init) prefix (u,node) -> calling node = Some y ->
  locate R y = Some site -> body (AtSite site y) fs (AtClient returned back) ->
  addresses R p = Some q -> table_in (store R) q tag Leaf ->
  mutates cmd = true -> writes_at (memory (src own h)) cmd p ->
  fresh_footprint (memory (src own h)) (store R) (client_memory back) q p ->
  P.observes i w d -> store_of (snd d) = Some post ->
  lookup a (memory post) = Some (Cell 0 v) -> snd (A.active (fst w)) = AtClient returned back ->
  exists g, table_in (memory (node_store returned)) q g Leaf.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Lt Run Call Site Body Addr Table Mut Write Fresh End Get Read After.
  destruct (rows_member _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Lt Run Call Site Body Addr Table Mut Write Fresh End Get Read After) as (g & current & Held & Same).
  rewrite (empty_rows _ Same) in Held. now exists g.
Qed.

Definition empty_terms_at depth R a :=
  exists q tag, addresses R (terms_at depth a) = Some q /\ table_in (store R) q tag Leaf.
Definition empty_terms := empty_terms_at 0.

Lemma rows_loan : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre r v e w old p out q tag before, List.length pre < n ->
  runs (initial i init) pre (r,v) ->
  A.active (fst v) = (true,AtClient old p) -> writes_site v e w out ->
  table_in (store (fst r)) q tag before ->
  saves_except (fst r) out (slot out) /\
  (slot out = q -> exists z l val, In z (cells before) /\ e = ChangeCell false l val /\
    write_through old l val = Some out /\
    table_in (memory (node_store out)) q tag (remapped z val before)).
Proof.
  intros * Ready Ow Fit Earlier Inputs. intros * Lt Run On (back & After & How) Table.
  rewrite On in How. destruct How as (l & val & Eq & _ & _ & Put).
  assert (Prev : receivers_before i init (List.length pre)).
  { intros es Bound. exact (Inputs es (Nat.lt_trans _ _ _ Bound Lt)). }
  destruct (secured_before (storage_at_launch launched_cache) i init Ready Ow Fit pre r v Prev
    (prior_dispatch _ _ _ _ Earlier (Nat.lt_le_incl _ _ Lt)) Run) as [Owned Guard].
  rewrite On in Guard. destruct (Guard eq_refl) as [(Got & Plain & _) Space].
  split.
  - exact (proj1 (write_owned _ _ _ _ _ Owned (proj2 (numbered_run _ _ _ _ _ Run)) Got Plain Space Put)).
  - intro Same. destruct (receiver_table _ _ _ (directory_owned _ Owned) Got) as (g & tree & Header).
    rewrite <- Space in Header.
    destruct (write_nodes _ _ _ _ _ _ Put Header) as (z & InTree & _ & _ & Slot).
    rewrite <- Same,Slot,<- Space in Table.
    destruct (write_nodes _ _ _ _ _ _ Put Table) as (addr & Used & AfterWrite & _).
    rewrite <- Slot,Same in AfterWrite. exists addr,l,val. exact (conj Used (conj Eq (conj Put AfterWrite))).
Qed.

Lemma leaf_loan : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre r v e w old p out q tag, List.length pre < n ->
  runs (initial i init) pre (r,v) ->
  A.active (fst v) = (true,AtClient old p) -> writes_site v e w out ->
  table_in (store (fst r)) q tag Leaf ->
  slot out <> q /\ saves_except (fst r) out (slot out).
Proof.
  intros * Ready Ow Fit Earlier Inputs. intros * Lt Run On Write Table.
  destruct (rows_loan _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ _ _ _ _ _ Lt Run On Write Table)
    as [Kept New].
  split;[|exact Kept]. intro Same. destruct (New Same) as (z & l & val & Impossible & _). contradiction.
Qed.

Lemma inside_edit : forall r v e t w b s E tau m x,
  stepP (r,v) = Some (e,(t,w)) ->
  A.active (fst v) = (b,AtClient s (E,(tau,H.PInside m x))) ->
  fst t = fst r \/
    (b = true /\ exists out, writes_site v e w out /\ fst t = save (fst r) out).
Proof.
  intros * Step On.
  assert (Pick : select (fst r) v = Some v).
  { unfold select,calling. destruct v as [[active client notes policy] num].
    cbn [fst A.active] in On. subst active. now destruct num. }
  assert (Prep : prepare r v = Some (fst r)).
  { unfold prepare,copying. rewrite On. now destruct (fst (snd r)) as [[l y]|]. }
  unfold stepP in Step. rewrite Pick,Prep in Step.
  destruct (P.stepP v) as [[j y]|] eqn:Move;[|discriminate].
  injection Step as -> <- <-. cbn [fst].
  assert (No : returning_local (snd (snd r)) v e = None).
  { unfold returning_local. rewrite On. now destruct e,(snd (snd r)). }
  unfold finish_event. rewrite No.
  destruct (commit_edit (fst r) _ _ _ Move) as [Eq|[(b' & old & p & Same & Eq)|(out & Wrote & Eq)]].
  - now left.
  - left. rewrite On in Same. injection Same as <- <- <-. exact Eq.
  - right. destruct b.
    + split;[reflexivity|]. exists out. now split.
    + destruct Wrote as (pt & _ & How). rewrite On in How. contradiction.
Qed.

Lemma client_loan_save : forall r v e t w,
  stepP (r,v) = Some (e,(t,w)) ->
  (forall out, writes_site v e w out -> exists old p, A.active (fst v) = (true,AtClient old p)) ->
  (forall out, ~ writes_site v e w out) \/
  exists out old p, A.active (fst v) = (true,AtClient old p) /\
    writes_site v e w out /\ fst t = save (fst r) out.
Proof.
  intros * Step Client.
  assert (Skip : (forall old p q val, A.active (fst v) = (true,AtClient old p) ->
        at_table p = false -> e = ChangeCell false q val -> False) ->
      forall out, ~ writes_site v e w out).
  { intros Safe out Write. destruct (Client out Write) as (old & p & On).
    destruct Write as (back & After & How). rewrite On in How.
    destruct How as (q & val & Eq & Off & _). exact (Safe old p q val On Off Eq). }
  destruct (A.active (fst v)) as [[] [s p|E wait ctx st|old p]] eqn:Here;
    try solve [left;apply Skip;intros * H;discriminate].
  destruct (at_table p) eqn:Ordinary.
  { left. apply Skip. intros * Match. injection Match as <- <-. congruence. }
  destruct e;try solve [left;apply Skip;intros * _ _ Bad;discriminate].
  destruct b;[left;apply Skip;intros * _ _ Bad;discriminate|].
  assert (Select : select (fst r) v = Some v).
  { unfold select,calling. destruct v as [[active back notes policy] num].
    cbn [fst A.active] in Here. subst active. destruct num;[now rewrite Ordinary|reflexivity]. }
  destruct (picked _ _ _ _ _ Step) as (x & Pick & Move).
  rewrite Select in Pick. injection Pick as <-.
  pose proof (loan_transition _ _ _ Move) as Loan.
  rewrite Here in Loan. cbn [loan_step] in Loan. rewrite Ordinary in Loan.
  destruct (B.stepP p) as [[event back]|] eqn:Off;[|discriminate Loan].
  destruct event;try discriminate Loan.
  match type of Loan with context [match ?b with true => _ | false => _ end] => destruct b end;
    try discriminate Loan.
  match type of Loan with context [write_through old ?dest ?value] =>
    destruct (write_through old dest value) as [out|] eqn:Put end;[|discriminate].
  injection Loan as -> -> Last.
  assert (Prep : prepare r v = Some (fst r)).
  { unfold prepare. destruct (copying _ _) as [[[[[E source] l] x] ds]|] eqn:Copy;[|reflexivity].
    discriminate (proj1 (NativeUnrTableCopyReceipt.acquire_prepared _ _ _ _ _ _ _ _ _ _ Copy Step)). }
  right. exists out,old,p. split;[reflexivity|]. split.
  - exists back. rewrite <- Last,Here. split;[reflexivity|]. do 2 eexists.
    exact (conj eq_refl (conj Ordinary (conj Off Put))).
  - unfold stepP in Step. rewrite Select,Move,Prep in Step. injection Step as <-.
    cbn [fst]. unfold finish_event,returning_local,commit. rewrite Here,<- Last. reflexivity.
Qed.

Definition loan_write q old v e w current :=
  exists site p out z l val, A.active (fst v) = (true,AtClient site p) /\
    writes_site v e w out /\ slot out = q /\ In z (cells old) /\
    e = ChangeCell false l val /\ write_through site l val = Some out /\ current = remapped z val old.

Definition same_rows q old v e w T :=
  exists tag current, table_in (store T) q tag current /\
    (rows current = rows old \/ loan_write q old v e w current).

Lemma saved_rows_loan : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre r v e w old p out field q tag before, List.length pre < n ->
  runs (initial i init) pre (r,v) -> A.active (fst v) = (true,AtClient old p) ->
  writes_site v e w out -> addresses (fst r) field = Some q -> table_in (store (fst r)) q tag before ->
  same_rows q before v e w (save (fst r) out).
Proof.
  intros * Ready Ow Fit Earlier Inputs. intros * Lt Run On Write Addr Table.
  destruct (rows_loan _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ _ _ _ _ _ Lt Run On Write Table)
    as [Kept New].
  destruct (Nat.eq_dec (slot out) q) as [Slot|Other].
  - destruct (New Slot) as (z & l & val & Inside & Eq & Put & Held).
    exists tag,(remapped z val before). split;[exact Held|right].
    exists old,p,out,z,l,val. exact (conj On (conj Write (conj Slot (conj Inside
      (conj Eq (conj Put eq_refl)))))).
  - exists tag,before. split;[|now left].
    exact (saved_table _ _ _ _ _ _ _ Kept Addr (not_eq_sym Other) Table).
Qed.

Lemma same_rows_leaf : forall q v e w R, same_rows q Leaf v e w R ->
  exists tag, table_in (store R) q tag Leaf.
Proof.
  intros * (tag & current & Held & [Rows|(s & p & out & z & l & val & _ & _ & _ & Inside & _)]);
    [|contradiction].
  rewrite (empty_rows _ Rows) in Held. now exists tag.
Qed.

Lemma rows_inside : forall depth i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre r v e t w a b s E tau m x q tag tree, List.length pre < n ->
  runs (initial i init) pre (r,v) -> stepP (r,v) = Some (e,(t,w)) ->
  A.active (fst v) = (b,AtClient s (E,(tau,H.PInside m x))) ->
  addresses (fst r) (terms_at depth a) = Some q -> table_in (store (fst r)) q tag tree ->
  addresses (fst t) (terms_at depth a) = Some q /\ same_rows q tree v e w (fst t).
Proof.
  intros * Ready Ow Fit Earlier Inputs. intros * Lt Run Step On Addr Table.
  destruct (inside_edit _ _ _ _ _ _ _ _ _ _ _ Step On) as [Eq|[-> (out & Wrote & Eq)]];
    rewrite Eq;split;try exact Addr.
  - exists tag,tree. split;[exact Table|now left].
  - exact (saved_rows_loan _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ _ _ _ _ _ _ Lt Run On Wrote Addr Table).
Qed.

Lemma leaf_inside : forall depth i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre r v e t w a b s E tau m x, List.length pre < n ->
  runs (initial i init) pre (r,v) -> stepP (r,v) = Some (e,(t,w)) ->
  A.active (fst v) = (b,AtClient s (E,(tau,H.PInside m x))) ->
  empty_terms_at depth (fst r) a -> empty_terms_at depth (fst t) a.
Proof.
  intros * Ready Ow Fit Earlier Inputs. intros * Lt Run Step On (q & tag & Addr & Table).
  destruct (rows_inside depth _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Lt Run Step On Addr Table) as [End Same].
  destruct (same_rows_leaf _ _ _ _ _ Same) as [g Kept]. exists q,g. now split.
Qed.

Definition term_reply i init n a q old v e w R :=
  exists prefix u node tau own h K id args k site fs returned back tag g current T,
    let cmd := Invoke id args k in let y := at_host i tau own h cmd K in
    List.length prefix < n /\ runs (initial i init) prefix (u,node) /\
    calling node = Some y /\ locate (fst u) y = Some site /\
    body (AtSite site y) fs (AtClient returned back) /\ writes_site v e w returned /\
    addresses (fst u) (terms a) = Some q /\ table_in (store (fst u)) q tag old /\
    mutates cmd = true /\ writes_at (memory (src own h)) cmd (terms a) /\
    fresh_footprint (memory (src own h)) (store (fst u)) (client_memory back) q (terms a) /\
    snd (A.active (fst w)) = AtClient returned back /\
    addresses R (terms a) = Some q /\ table_in (store R) q g current /\
    fetch (response_memory back) (terms a) = Some (map_value T (rows current)).

Lemma rows_step_with : forall depth i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre r v e t w a d post generation x q tag tree,
  List.length pre < n -> runs (initial i init) pre (r,v) ->
  stepP (r,v) = Some (e,(t,w)) -> P.observes i w d ->
  store_of (snd d) = Some post -> lookup a (memory post) = Some (Cell generation x) ->
  leaves_entry (terms_at depth a) v e ->
  addresses (fst r) (terms_at depth a) = Some q -> table_in (store (fst r)) q tag tree ->
  (addresses (fst t) (terms_at depth a) = Some q /\ same_rows q tree v e w (fst t)) \/
  (depth = 0 /\ 0 < generation /\ term_reply i init n a q tree v e w (fst t)).
Proof.
  intros * Ready Ow Fit Earlier Inputs. intros * Lt Run Step View At Read Idle Start Table.
  assert (Kept : (forall site, writes_site v e w site ->
      slot site <> q \/ memory (node_store site) = store (fst r)) ->
      addresses (fst t) (terms_at depth a) = Some q /\ same_rows q tree v e w (fst t)).
  { intro Other. destruct (table_step_frame launched_cache _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ _ _ _ _
      Lt Run Step Start Table (conj (or_introl Idle) Other)) as [Addr [Safe _]].
    split;[exact Addr|]. exists tag,tree. split;[exact Safe|now left]. }
  destruct (client_or_member _ _ _ _ _ Step) as [[_ [_ Client]]|(s & Write & Save & b & E & wait & ctx & st & Text)].
  { left. destruct (client_loan_save _ _ _ _ _ Step Client) as [NoneHere|(out & old & p & On & Wrote & Eq)].
    - apply Kept. intros out Write. contradiction (NoneHere out Write).
    - rewrite Eq. split;[exact Start|].
      exact (saved_rows_loan _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ _ _ _ _ _ _ Lt Run On Wrote Start Table). }
  destruct (Nat.eq_dec (slot s) q) as [Slot|Apart].
  2: { left. apply Kept. intros out Wrote. left.
       destruct Write as (pt & After & _). destruct Wrote as (other & End & _).
       rewrite After in End. injection End as <- _. exact Apart. }
  pose proof (text_origin _ _ _ Ready Ow Fit Earlier _ _ _ (Nat.lt_le_incl _ _ Lt) Run) as Source.
  pose proof Write as Writes.
  destruct Write as (back & After & How).
  unfold in_text in Source. rewrite Text in Source,How.
  assert (Receive : exists final, table_step E ctx st = Some (e,final) /\
         receive E wait final = Some (s,back)) by (destruct b;exact How).
  destruct Receive as (final & One & Back).
  assert (End : segment_step (AtText E wait ctx st) = Some (e,AtClient s back)).
  { cbn [segment_step]. rewrite One. unfold deliver. now rewrite Back. }
  destruct Source as (prefix & u & node & site & events & Short & Head & Mem & Call & Found & Course).
  destruct (prior_call (storage_at_launch launched_cache) _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ Short Head Call)
    as (pi & tau & own & h & K & id & args & k & Caller & Past & Base & Owned & Link).
  rewrite Caller in Call,Found,Course,Base.
  pose proof (include_return _ _ _ _ _ Course End) as Path.
  rewrite <- Mem in Start,Found,Save,Table.
  destruct (mutates (Invoke id args k)) eqn:Mut.
  - destruct (write_at_generation i (fst u) tau own h K _ _ _ _ site events E wait ctx st final s back
      Base Link Mut Found Course Back) as (p & Addr & Obj & Fresh & Edit & Rest).
    rewrite Slot in Addr,Fresh.
    destruct depth as [|depth].
    2: { pose proof (slot_unique _ _ _ _ (directory_owned _ Owned) Start Addr) as Same.
         pose proof (NativeUnrTableDonors.place_paths _ _ Same) as Nested.
         destruct Obj as [_ Direct]. rewrite Nested in Direct.
         inversion Direct as [|? ? [f Impossible] _]. discriminate. }
    change (addresses (fst u) (terms a) = Some q) in Start.
    pose proof (slot_field _ _ _ _ _ Owned Start Addr Obj) as Same. subst p.
    destruct (rows_reply _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Short Head Call Found Path Start Table Mut Edit) as (g & current & T & Result & Row).
    destruct generation as [|generation].
    + left. destruct (rows_at_slot _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ View At Read After Fresh Table Row Result)
        as (stamp & tree' & Live & Match).
      rewrite Save. split;[exact Start|]. exists stamp,tree'. split;[exact Live|now left].
    + right. split;[reflexivity|]. split;[lia|].
      exists prefix,u,node,tau,own,h,K,id,args,k,site,(events ++ [e]),s,back,tag,g,current,T.
      refine (conj Short (conj Head (conj Call (conj Found (conj Path (conj Writes
        (conj Start (conj Table (conj Mut (conj Edit (conj Fresh (conj After _)))))))))))).
      rewrite Save. exact (conj Start (conj Result Row)).
  - left. pose proof (proj2 (numbered_run _ _ _ _ _ Head)) as Small.
    destruct (src own h) as [M c] eqn:Client. destruct (space (fst u)) as [D m] eqn:Heap.
    destruct (read_return_memory _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Base Heap Small Link Mut Found Path) as [Nodes _].
    rewrite Save. split;[exact Start|]. exists tag,tree. split;[|now left].
    cbn [store space save]. rewrite Nodes. exact Table.
Qed.

Lemma rows_step : forall depth i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre r v e t w a d post x q tag tree,
  List.length pre < n -> runs (initial i init) pre (r,v) ->
  stepP (r,v) = Some (e,(t,w)) -> P.observes i w d ->
  store_of (snd d) = Some post -> lookup a (memory post) = Some (Cell 0 x) ->
  leaves_entry (terms_at depth a) v e ->
  addresses (fst r) (terms_at depth a) = Some q -> table_in (store (fst r)) q tag tree ->
  addresses (fst t) (terms_at depth a) = Some q /\ same_rows q tree v e w (fst t).
Proof.
  intros * Ready Ow Fit Earlier Inputs. intros * Lt Run Step View At Read Idle Start Table.
  destruct (rows_step_with depth _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Lt Run Step View At Read Idle Start Table) as [Kept|[_ [Impossible _]]];[exact Kept|lia].
Qed.

Lemma leaf_step : forall depth i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre r v e t w a d post x,
  List.length pre < n -> runs (initial i init) pre (r,v) ->
  stepP (r,v) = Some (e,(t,w)) -> P.observes i w d ->
  store_of (snd d) = Some post -> lookup a (memory post) = Some (Cell 0 x) ->
  leaves_entry (terms_at depth a) v e -> empty_terms_at depth (fst r) a -> empty_terms_at depth (fst t) a.
Proof.
  intros * Ready Ow Fit Earlier Inputs. intros * Lt Run Step View At Read Idle (q & tag & Start & Table).
  destruct (rows_step depth _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ _ _ _ _ _ _ _
    Lt Run Step View At Read Idle Start Table) as [End Same].
  destruct (same_rows_leaf _ _ _ _ _ Same) as [g Kept]. exists q,g. now split.
Qed.

Local Abbreviation past_to i sigma pi d :=
  (reaches drawing reply event count (stepping i) pi (begun i sigma) d).
Local Abbreviation via i pi := (course drawing reply event count (stepping i) pi).
Local Ltac dispatch_cases Step :=
  repeat lazymatch type of Step with
  | (match ?w with _ => _ end = _) => destruct w
  | (None = Some _) => discriminate Step
  end.

Lemma dispatch_action : forall s p e w z, launch_site s p = Some (e,w,z) -> exists op, e = Action op.
Proof.
  intros * Step. unfold launch_site in Step.
  destruct (dispatch_site s p) as [[m y]|] eqn:Dispatch;[|discriminate].
  unfold dispatch_site in Dispatch. dispatch_cases Dispatch.
  all: try unfold iterator_site in Dispatch;try unfold insert_site in Dispatch;
    try unfold query_site in Dispatch;try unfold term_site in Dispatch;
    cbn [snd] in Dispatch;dispatch_cases Dispatch.
  all: injection Dispatch as _ <-; injection Step as <- _ _;eexists;reflexivity.
Qed.

Lemma fresh_client_step : forall depth i init pi p d e q fs z a,
  ready i -> past_to i init pi d -> B.observes i p d ->
  B.stepP p = Some (e,q) -> via i (B.policy p) d fs z ->
  (fs = [] -> B.smaller q p) ->
  (forall m x, snd (snd p) <> H.PInside m x) ->
  a < count d -> ~ In (EndCell a) fs -> Forall (leaves_at depth a) fs ->
  forall s b c rs u num, leaves_entry (terms_at depth a) (A.Point (b,AtClient s p) c rs u,num) e.
Proof.
  intros * Ready Past View Step Path Quiet Outside Old Live Spare. intros *.
  destruct (H.outside join (snd (snd p))) eqn:Out.
  - destruct (client_pace _ _ _ _ _ _ _ Ready Past View Out Step) as (G & d' & Lead & Pace & _).
    inversion Path as [|? j ? es ? First];subst.
    { destruct (Quiet eq_refl) as (E & x & y & InP & _).
      destruct p as [E' [tau y']]. destruct y';try discriminate InP;discriminate Out. }
    rewrite Pace in First. injection First as <- _.
    inversion Spare;subst.
    destruct e;try exact I.
    + change (a < B.clock p). rewrite <- (B.on_time _ _ _ View);exact Old.
    + change (a <> n). intro Eq. apply Live. left. now subst.
    + destruct b0;[exact I|assumption].
  - destruct p as [E [tau [op K own h| | |]]];try discriminate Out;try discriminate Step.
    2: { exfalso. exact (Outside m x eq_refl). }
    destruct op;try discriminate Out. cbn [snd H.outside] in Out.
    destruct (join own i0 args) eqn:J;try discriminate Out.
    unfold B.stepP,B.advance,H.ppace in Step. cbn [fst snd H.pstep H.pperform] in Step.
    rewrite J in Step. injection Step as <- <-. exact I.
Qed.

Lemma leaf_entry : forall depth i init pi r v d e t w fs z a,
  ready i -> past_to i init pi d -> P.observes i v d ->
  stepP (r,v) = Some (e,(t,w)) -> via i (P.policy v) d fs z ->
  (fs = [] -> P.below w v) ->
  a < count d -> ~ In (EndCell a) fs -> Forall (leaves_at depth a) fs ->
  leaves_entry (terms_at depth a) v e \/
  exists b s E tau m x, A.active (fst v) = (b,AtClient s (E,(tau,H.PInside m x))).
Proof.
  intros * Ready Past View Step Path Quiet Old Live Spare.
  destruct (picked _ _ _ _ _ Step) as (x & Pick & One).
  pose proof (loan_transition _ _ _ One) as Loan.
  destruct w as [[[b' target] y notes replies] ticks].
  unfold select in Pick. destruct (calling v) as [p|] eqn:Call.
  - destruct (locate _ _) as [s|] eqn:Found;[|discriminate]. injection Pick as <-.
    destruct (called _ _ Call) as (b & old & c & rs & u & Eq & Table).
    cbn [launch A.outside fst A.active loan_step] in Loan. rewrite Table in Loan.
    cbn [segment_step] in Loan.
    destruct (launch_site s p) as [[[j wait] ctx]|] eqn:Go;[|discriminate].
    pose proof (dispatch_action _ _ _ _ _ Go) as [op ->].
    destruct (context_at s wait);[|discriminate].
    match type of Loan with context [match ?r with _ => _ end] => destruct r end;[|discriminate].
    injection Loan as <- _ _. subst v. left. exact I.
  - injection Pick as <-.
    destruct v as [[[b [s p|E wait ctx st|s p]] c rs u] m];try (left;exact I).
    pose proof (no_pending_call _ _ _ _ _ _ _ _ _ View Call) as Off.
    destruct (A.outside_move _ _ _ _ _ _ Off Loan) as (site & q & -> & Move).
    destruct m as [|m].
    + assert (Eq : c = p) by exact (proj1 (proj2 View)). subst c.
      destruct p as [E [tau raw]].
      assert (Cases : (forall k x, raw <> H.PInside k x) \/ exists k x, raw = H.PInside k x).
      { destruct raw;try (left;intros;discriminate). right. do 2 eexists;reflexivity. }
      destruct Cases as [Outside|(k & x & ->)].
      * left. refine (fresh_client_step depth _ _ _ _ _ _ _ _ _ _ Ready Past (proj1 View) Move Path _ Outside Old Live Spare _ _ _ _ _ _).
        intro Nil. exact (proj2 (Quiet Nil)).
      * right. do 6 eexists. reflexivity.
    + destruct (P.pending_tick _ _ _ _ (proj2 View)) as (h & Ticked & _).
      destruct (non_table_step_exact _ _ _ Ticked) as [_ Act].
      rewrite Act in Move. injection Move as <- <-. left. exact I.
Qed.

(* Trace the surviving generation backwards to the declaration. Then carry
   its empty header forwards through client, buffer and table steps. *)
(* The same live generation at both endpoints rules out moves out of
   every enclosing payload. The client can carry any frame property that
   follows from the resulting restriction on individual writes. *)
Definition expression_guard i init a depth target (stable : drawing -> nat -> Prop) :=
  forall pi d route events last G s post g val k v,
    past_to i init pi d -> led i G d ->
    course drawing reply event count (stepping i) route d events last ->
    a < count d -> ~ NativeUnrTableStable.retired a (snd last) ->
    store_of (snd d) = Some s -> store_of (snd last) = Some post ->
    lookup a (memory s) = Some (Cell g val) -> lookup a (memory post) = Some (Cell k v) ->
    g <= k -> k <= target -> stable d g ->
    stable last k /\ (g < k -> outside_at depth v = false ->
      outside_at depth val = false /\ Forall (leaves_at depth a) events).

Lemma expression_interval_with : forall depth i init n,
  ready i -> owed i -> earlier i init n ->
  forall x es z, runs x es z -> forall pre pi d a target stable (keep : point -> Prop),
  expression_guard i init a depth target stable ->
  runs (initial i init) pre x -> List.length pre + List.length es <= n ->
  past_to i init pi d -> P.observes i (snd x) d -> a < count d ->
  (forall last, P.observes i (snd z) last -> ~ NativeUnrTableStable.retired a (snd last) /\
    exists post v, store_of (snd last) = Some post /\ lookup a (memory post) = Some (Cell target v) /\
      outside_at depth v = false) ->
  (forall front r v e t w last post k val,
     List.length pre <= List.length front -> List.length front < n ->
     runs (initial i init) front (r,v) -> stepP (r,v) = Some (e,(t,w)) ->
     P.observes i w last -> store_of (snd last) = Some post ->
     lookup a (memory post) = Some (Cell k val) -> stable last k ->
     (leaves_entry (terms_at depth a) v e \/
       exists b site E tau m x, A.active (fst v) = (b,AtClient site (E,(tau,H.PInside m x)))) ->
     keep (r,v) -> keep (t,w)) ->
  ~ NativeUnrTableStable.retired a (snd d) /\
  exists s g v, store_of (snd d) = Some s /\ lookup a (memory s) = Some (Cell g v) /\ g <= target /\
    (stable d g -> outside_at depth v = false /\ (keep x -> keep z)).
Proof.
  intros * Ready Ow Earlier x es z Run.
  induction Run as [x|[r y] e [t w] fs z Step Tail IH];
    intros pre pi d a target stable keep Guard Prefix Len Past View Low Last Advance.
  - destruct (Last d View) as (Alive & s & v & Image & Found & Valid).
    split;[exact Alive|]. exists s,target,v. split;[exact Image|]. split;[exact Found|]. auto.
  - cbn [List.length] in Len.
    destruct (taken _ _ _ _ _ _ _ _ _ Ready Past View Step
      (Earlier pi pre r y d ltac:(lia) Prefix Past View)) as (events & d' & Path & Next & Quiet).
    destruct (continued _ _ _ _ _ _ _ Ready Past Path) as [Le [theta Moved]].
    destruct (IH _ _ _ a target stable keep Guard (one_more _ _ _ _ _ Prefix Step) ltac:(rewrite length_app;cbn [List.length];lia)
      Moved Next (Nat.lt_le_trans _ _ _ Low Le) Last
      ltac:(intros front * After;apply Advance;rewrite length_app in After;lia))
      as (Alive & post & k & v & After & Read & Bound & Later).
    assert (Reach : exists G, led i G d).
    { clear -Past. induction Past as [|x j y Start [G Lead] Edge].
      - eexists;constructor.
      - eexists. eapply LedNext;[exact Lead|exact Edge]. }
    destruct Reach as [G Lead].
    pose proof (NativeUnrTableStable.retired_along _ _ _ _ _ Path G a Ow Lead) as Gone.
    assert (Here : ~ NativeUnrTableStable.retired a (snd d)) by (intro H;exact (Alive (Gone (or_intror H)))).
    assert (Live : ~ In (EndCell a) events) by (intro H;exact (Alive (Gone (or_introl H)))).
    assert (Image : exists s, store_of (snd d) = Some s).
    { destruct (snd d);[eexists;reflexivity|eexists;reflexivity|exact (False_rect _ (Here I))]. }
    destruct Image as [s Before].
    destruct (expression_course depth _ _ _ _ _ Path G s post a k v Ow Lead Before After Low Live Read)
      as (g & val & Found & Small & Kept).
    split;[exact Here|]. exists s,g,val. split;[exact Before|]. split;[exact Found|]. split;[lia|].
    intros Safe.
    destruct (Guard _ _ _ _ _ _ _ _ _ _ _ _ Past Lead Path Low Alive Before After Found Read Small Bound Safe)
      as [Safe' Write].
    destruct (Later Safe') as [Expr Lift].
    assert (Hold : outside_at depth val = false /\ Forall (leaves_at depth a) events).
    { destruct (Nat.eq_dec g k) as [Same|Changed];[exact (Kept Same Expr)|apply Write;[lia|exact Expr]]. }
    destruct Hold as [Obj Leaves]. split;[exact Obj|].
    intro First. apply Lift.
    exact (Advance pre r y e t w d' post k v (Nat.le_refl _) ltac:(lia) Prefix Step Next After Read Safe'
      (leaf_entry depth _ _ _ _ _ _ _ _ _ _ _ _ Ready Past View Step Path Quiet Low Live Leaves) First).
Qed.

Lemma equal_generation_guard : forall i init a depth target,
  expression_guard i init a depth target (fun _ g => g = target).
Proof.
  intros *. unfold expression_guard. intros * _ _ _ _ _ _ _ _ _ Small Bound Same. split;[lia|intros;lia].
Qed.

Lemma expression_interval : forall depth i init n,
  ready i -> owed i -> earlier i init n ->
  forall x es z, runs x es z -> forall pre pi d a target (keep : point -> Prop),
  runs (initial i init) pre x -> List.length pre + List.length es <= n ->
  past_to i init pi d -> P.observes i (snd x) d -> a < count d ->
  (forall last, P.observes i (snd z) last -> ~ NativeUnrTableStable.retired a (snd last) /\
    exists post v, store_of (snd last) = Some post /\ lookup a (memory post) = Some (Cell target v) /\
      outside_at depth v = false) ->
  (forall front r v e t w last post val,
     List.length pre <= List.length front -> List.length front < n ->
     runs (initial i init) front (r,v) -> stepP (r,v) = Some (e,(t,w)) ->
     P.observes i w last -> store_of (snd last) = Some post ->
     lookup a (memory post) = Some (Cell target val) ->
     (leaves_entry (terms_at depth a) v e \/
       exists b site E tau m x, A.active (fst v) = (b,AtClient site (E,(tau,H.PInside m x)))) ->
     keep (r,v) -> keep (t,w)) ->
  ~ NativeUnrTableStable.retired a (snd d) /\
  exists s g v, store_of (snd d) = Some s /\ lookup a (memory s) = Some (Cell g v) /\ g <= target /\
    (g = target -> outside_at depth v = false /\ (keep x -> keep z)).
Proof.
  intros * Ready Ow Earlier. intros * Run. intros * Prefix Len Past View Low Last Advance.
  refine (expression_interval_with depth _ _ _ Ready Ow Earlier _ _ _ Run _ _ _ a target
    (fun _ g => g = target) keep (equal_generation_guard _ _ _ _ _) Prefix Len Past View Low Last _).
  intros front r v e t w last post k val L Short Start Tick Observed Saved Lookup ->.
  exact (Advance _ _ _ _ _ _ _ _ _ L Short Start Tick Observed Saved Lookup).
Qed.

Lemma remapped_keys : forall z w t,
  map fst (rows (remapped z w t)) = map fst (rows t).
Proof.
  intros z w t. induction t as [|l Left b k v h r Right];[reflexivity|].
  cbn [remapped]. destruct (Nat.eqb z b);cbn [rows];rewrite !map_app;cbn [map fst].
  - reflexivity.
  - now rewrite Left,Right.
Qed.

Definition term_assignment i init start n a q base :=
  exists front r v e t w tag before g after,
    start <= List.length front < n /\ runs (initial i init) front (r,v) /\
    stepP (r,v) = Some (e,(t,w)) /\
    addresses (fst r) (terms a) = Some q /\ table_in (store (fst r)) q tag before /\
    rows before = rows base /\ loan_write q before v e w after /\
    addresses (fst t) (terms a) = Some q /\ table_in (store (fst t)) q g after.

Definition retained_rows i init start n a q base R :=
  addresses R (terms a) = Some q /\
  exists tag current, table_in (store R) q tag current /\
    map fst (rows current) = map fst (rows base) /\
    (rows current = rows base \/ term_assignment i init start n a q base).

Definition changed_terms i init start n a q base :=
  exists front r v e t w tag before,
    start <= List.length front < n /\ runs (initial i init) front (r,v) /\
    stepP (r,v) = Some (e,(t,w)) /\
    addresses (fst r) (terms a) = Some q /\ table_in (store (fst r)) q tag before /\
    rows before = rows base /\ term_reply i init n a q before v e w (fst t).

Definition term_change i init start n a q base :=
  term_assignment i init start n a q base \/ changed_terms i init start n a q base.

Lemma rows_progress_with : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall start pre r v e t w a d post generation x q tree,
  start <= List.length pre -> List.length pre < n -> runs (initial i init) pre (r,v) ->
  stepP (r,v) = Some (e,(t,w)) -> P.observes i w d ->
  store_of (snd d) = Some post -> lookup a (memory post) = Some (Cell generation x) ->
  (leaves_entry (terms a) v e \/
    exists b site E tau m x, A.active (fst v) = (b,AtClient site (E,(tau,H.PInside m x)))) ->
  retained_rows i init start n a q tree (fst r) ->
  retained_rows i init start n a q tree (fst t) \/
  (0 < generation /\ term_change i init start n a q tree).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Low Lt Run Step View At Read Idle
    [Addr (tag & before & Table & Keys & Previous)].
  assert (Kept : (addresses (fst t) (terms a) = Some q /\ same_rows q before v e w (fst t)) \/
    (0 < generation /\ term_reply i init n a q before v e w (fst t))).
  { destruct Idle as [Spare|(b & site & E & tau & m & code & On)].
    - destruct (rows_step_with 0 _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lt Run Step
        View At Read Spare Addr Table) as [Kept|[_ Reply]];[now left|now right].
    - left. exact (rows_inside 0 _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lt
        Run Step On Addr Table). }
  destruct Kept as [Kept|[More Reply]].
  2: { right. split;[exact More|]. destruct Previous as [First|Paid];[right|now left].
       exists pre,r,v,e,t,w,tag,before.
       exact (conj (conj Low Lt) (conj Run (conj Step (conj Addr (conj Table (conj First Reply)))))). }
  left. destruct Kept as [Found (g & after & Live & [Same|Write])].
  - split;[exact Found|]. exists g,after. split;[exact Live|]. rewrite Same. now split.
  - split;[exact Found|]. exists g,after. split;[exact Live|]. split.
    + destruct Write as (site & p & out & z & l & val & _ & _ & _ & _ & _ & _ & ->).
      now rewrite remapped_keys.
    + right. destruct Previous as [First|Paid];[|exact Paid].
      exists pre,r,v,e,t,w,tag,before,g,after.
      exact (conj (conj Low Lt) (conj Run (conj Step (conj Addr (conj Table
        (conj First (conj Write (conj Found Live)))))))).
Qed.

Lemma rows_progress : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall start pre r v e t w a d post x q tree,
  start <= List.length pre -> List.length pre < n -> runs (initial i init) pre (r,v) ->
  stepP (r,v) = Some (e,(t,w)) -> P.observes i w d ->
  store_of (snd d) = Some post -> lookup a (memory post) = Some (Cell 0 x) ->
  (leaves_entry (terms a) v e \/
    exists b site E tau m x, A.active (fst v) = (b,AtClient site (E,(tau,H.PInside m x)))) ->
  retained_rows i init start n a q tree (fst r) -> retained_rows i init start n a q tree (fst t).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Low Lt Run Step View At Read Idle Before.
  destruct (rows_progress_with _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Low Lt Run Step View At Read Idle Before) as [Kept|[Impossible _]];[exact Kept|lia].
Qed.

Definition direct_history i init start n a T U :=
  forall q tag tree, addresses T (terms a) = Some q -> table_in (store T) q tag tree ->
    retained_rows i init start n a q tree U.

Theorem rows_path : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall x es z, runs x es z -> forall pre pi d a,
  runs (initial i init) pre x -> List.length pre + List.length es <= n ->
  past_to i init pi d -> P.observes i (snd x) d -> a < count d ->
  (forall last, P.observes i (snd z) last -> ~ NativeUnrTableStable.retired a (snd last) /\
    exists post v, store_of (snd last) = Some post /\ lookup a (memory post) = Some (Cell 0 v) /\
      outside_at 0 v = false) ->
  direct_history i init (List.length pre) n a (fst (fst x)) (fst (fst z)).
Proof.
  intros * Ready Ow Fit Earlier Prior x es z Run pre pi d a Prefix Len Past View Low Last q tag tree Addr Table.
  destruct (expression_interval 0 _ _ _ Ready Ow Earlier x es z Run pre pi d a 0
    (fun y => retained_rows i init (List.length pre) n a q tree (fst (fst y)))
    Prefix Len Past View Low Last)
    as (_ & s & g & val & Before & Found & Small & Kept).
  - intros front r y e t w last post v.
    exact (rows_progress _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ _ _ _ _ _ _ _ _ _).
  - assert (g = 0) by lia. subst g. apply (proj2 (Kept eq_refl)).
    split;[exact Addr|]. exists tag,tree. split;[exact Table|]. split;[reflexivity|now left].
Qed.

Lemma leaf_path : forall depth i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall x es z, runs x es z -> forall pre pi d a,
  runs (initial i init) pre x -> List.length pre + List.length es <= n ->
  past_to i init pi d -> P.observes i (snd x) d -> a < count d ->
  (forall last, P.observes i (snd z) last -> ~ NativeUnrTableStable.retired a (snd last) /\
    exists post v, store_of (snd last) = Some post /\ lookup a (memory post) = Some (Cell 0 v) /\
      outside_at depth v = false) ->
  ~ NativeUnrTableStable.retired a (snd d) /\
  (exists s v, store_of (snd d) = Some s /\ lookup a (memory s) = Some (Cell 0 v) /\
      outside_at depth v = false) /\
  (empty_terms_at depth (fst (fst x)) a -> empty_terms_at depth (fst (fst z)) a).
Proof.
  intros * Ready Ow Fit Earlier Prior x es z Run pre pi d a Prefix Len Past View Low Last.
  destruct (expression_interval depth _ _ _ Ready Ow Earlier x es z Run pre pi d a 0
    (fun y => empty_terms_at depth (fst (fst y)) a) Prefix Len Past View Low Last)
    as (Here & s & g & val & Before & Found & Small & Kept).
  - intros front r y e t w last post v _ Lt Start Step Next After Read
      [Safe|(b & site & E & tau & m & code & On)] First.
    + exact (leaf_step depth _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ _ _ _ _ _ _ Lt
        Start Step Next After Read Safe First).
    + exact (leaf_inside depth _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ _ _ _ _ _ _ _ _ _ Lt
        Start Step On First).
  - assert (g = 0) by lia. subst g. destruct (Kept eq_refl) as [Obj Carry].
    split;[exact Here|]. split;[exists s,val;exact (conj Before (conj Found Obj))|exact Carry].
Qed.

Definition factor_declaration i init es K :=
  forall d F, K = expression_stack d F ->
  exists pre data site tau own h J k y tail,
    let start := at_host i tau own h (Begin (enc_expression [] 0) k) J in
    let x := (data,(A.outside false site start,0)) in
    let e := BeginCell (enc_expression [] 0) in
    es = pre ++ e :: tail /\ runs (initial i init) pre x /\
    stepP x = Some (e,y) /\ next (client h) = S d /\ clock y = S (S d).

Lemma declared_factor : forall i init es z pre data site first events mid post dest d F
    rho owner saved cmd M,
  let last := at_host i rho owner saved cmd (expression_stack d F) in
  let x := (data,(A.outside false site first,0)) in
  es = pre ++ events ++ post -> runs (initial i init) pre x ->
  runs x events mid -> runs mid post z -> calling (snd z) = Some dest ->
  expression_launch i first events last d ->
  client_at i last (rho,Running cmd (expression_stack d F) (State M (S (S d)))) ->
  factor_declaration i init es (expression_stack d F).
Proof.
  intros * Split Beg Run More End (front & picks & held & before & J & k & Cut & Walk & Step & Clock) At.
  intros j G Eq. injection Eq as E1 E2 E3. subst d F. subst events.
  set (init_expr := at_host i picks held before (Begin (enc_expression [] 0) k) J).
  set (e := BeginCell (enc_expression [] 0)).
  pose proof (routed_join _ _ _ _ _ Run More) as Full.
  destruct (client_prefix _ _ _ Walk data site _ _ _ Full End)
    as (r & after & _ & Skip & _).
  pose proof (drop_walk _ _ _ _ _ Skip [e] mid Run) as Birth.
  inversion Birth as [|? ev y ? ? Tick Tail];subst. inversion Tail;subst.
  exists (pre ++ front),r,site,picks,held,before,J,k,mid,post.
  split;[now rewrite <- app_assoc, <- app_assoc|].
  split;[exact (routed_join _ _ _ _ _ Beg Skip)|]. split;[exact Tick|]. split;[exact Clock|].
  destruct mid as [t v].
  pose proof (unarmed_step _ _ _ _ _ _ _ Step Tick) as Point. subst v.
  change (next (client saved) + 0 = S (S j)). rewrite <- (NativeUnrBufferHost.view_next owner saved).
  change (next (src owner saved) + 0 = S (S j)).
  rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At). cbn [next]. lia.
Qed.

Lemma installed_empty : forall i init es,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall depth a data site tau own h cmd K M c v pre r st rho held saved J k t w tail val,
  let p := at_host i tau own h cmd K in
  let z := (data,(A.outside false site p,0)) in
  let y := (r,(A.outside false st (at_host i rho held saved (Begin val k) J),0)) in
  es = pre ++ BeginCell val :: tail ->
  runs (initial i init) pre y -> stepP y = Some (BeginCell val,(t,w)) ->
  next (client saved) = a -> a < clock (t,w) ->
  installed_count (fst r) a val (terms_at depth a) 0 ->
  runs (initial i init) es z -> client_at i p (tau,Running cmd K (State M c)) ->
  lookup a M = Some (Cell 0 v) -> outside_at depth v = false -> empty_terms_at depth (fst data) a.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Split Start Step Clock Born Count Run At Read Expr.
  assert (Lt : List.length pre < List.length es) by (rewrite Split,length_app;cbn [List.length];lia).
  assert (Previous : receivers_before i init (List.length pre)).
  { intros fs Bound. exact (Prior fs (Nat.lt_trans _ _ _ Bound Lt)). }
  destruct (secured_before (storage_at_launch launched_cache) i init Ready Ow Fit pre r _ Previous
    (prior_dispatch _ _ _ _ Earlier (Nat.lt_le_incl _ _ Lt)) Start) as [Owned _].
  assert (Empty : empty_terms_at depth (fst t) a).
  { destruct r as [R pending]. destruct (NativeUnrTableCopyReceipt.begin_committed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Step) as [_ ->].
    rewrite Clock.
    destruct (placed_count _ _ _ _ _ Owned (proj2 (numbered_run _ _ _ _ _ Start)) Count)
      as (slot & tree & Addr & Stored & Size).
    exists slot,0. split;[exact Addr|]. destruct tree;[exact Stored|].
    cbn [cells] in Size. rewrite length_app in Size. cbn [List.length] in Size. lia. }
  pose proof (one_more _ _ _ _ _ Start Step) as Prefix.
  assert (Post : runs (t,w) tail z).
  { eapply drop_walk;[exact Prefix|]. rewrite <- app_assoc. rewrite Split in Run. exact Run. }
  assert (Len : List.length (pre ++ [BeginCell val]) + List.length tail <= List.length es)
    by (rewrite Split,!length_app;cbn [List.length];lia).
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Prefix [] (reply_at (actual i)) (begun i init)
    (Stay _ _ _ _) ltac:(cbn [List.length];lia) (Reached _ _ _ _ _ _ _)
    (P.first _ _ _ Ow Fit)) as (pi & x & Past & View & _).
  assert (Low : a < count x).
  { rewrite (P.on_time _ _ _ View). change (a < clock (t,w)). lia. }
  refine (proj2 (proj2 (leaf_path depth _ _ _ Ready Ow Fit Earlier Prior _ _ _ Post _ _ _ _ Prefix Len Past View Low _)) Empty).
  intros last Observed.
  assert (Base : B.observes i p last) by exact (proj1 Observed).
  rewrite (running_source i tau own h cmd K last Base).
  rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At).
  split.
  - intros [_ Gone]. apply Gone.
    exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Read)).
  - exists (State M c),v. exact (conj eq_refl (conj Read Expr)).
Qed.

Theorem declared_empty : forall i init es,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall d F data site tau own h cmd K M c,
  let p := at_host i tau own h cmd K in
  let z := (data,(A.outside false site p,0)) in
  factor_declaration i init es (expression_stack d F) ->
  runs (initial i init) es z -> client_at i p (tau,Running cmd K (State M c)) ->
  lookup (S d) M = Some (Cell 0 (enc_expression [] 0)) ->
  prior_tree i init es d \/ empty_terms (fst data) (S d).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Beg Run At Read.
  destruct (Beg d F eq_refl) as (pre & r & st & rho & held & saved & J & k & [t w] & tail &
    Split & Start & Step & Clock & Born).
  destruct (detached (fst r)) eqn:Detached.
  2: { left. exists pre,tail,r,st,rho,held,saved,J,k.
       split;[exact Split|]. split;[exact Start|]. split;[exact Clock|congruence]. }
  right.
  refine (installed_empty i init es Ready Ow Fit Earlier Prior 0 (S d) data site tau own h cmd K M c _
    pre r st rho held saved J k t w tail _ Split Start Step Clock ltac:(lia) _ Run At Read eq_refl).
  unfold installed_count. cbn [expression enc_expression]. split;[reflexivity|].
  unfold detached in Detached. destruct (outgoing (fst r));[subst;reflexivity|now split].
Qed.

From CppL Require Import NativeUnrTableBuildPrefix NativeUnrTableBuildPrefixKey NativeUnrTableBuildPrefixExit
  NativeUnrTableBuildPrefixFlow NativeUnrTableBuildMonomials NativeUnrTablePathState
  NativeUnrTablePathFind NativeUnrTablePathBorrow NativeUnrTablePathProduct NativeUnrTablePathConvertText.
From CppL Require NativeUnrTablePathValue NativeKernelLinear NativeKernelLinearValues Normalize Linear.

(* Before the first value, failed literal tests may have already
   appended constraints. All four tables are still empty. *)
Definition constraints_only cs := Linear.mkS [] [] [] [] [] cs [].

Definition factor_site_by prefix_rows (carry : nat -> Normalize.poly -> nat -> list NativeUnrMachine.frame -> nat -> NativeCxxLogic.heap -> Prop) i init (es : list event) a tick k K ty w sign parts :=
  factor_declaration i init es K /\
  exists pre x armed site tau own h M d term n f key F cf ms v ds limits G t,
    let poly := ((parts,cf)::ms,v) in let L := expression_cells M d w sign poly 0 [] 0 in
    let env := prepared_env a term ty n f key in let q := factor_slot (NativeUnrTablePathValue.item_at d 0 0) in
    let cmd := borrow_call a ty q k in let first := at_host i tau own h cmd K in
    List.length pre <= List.length es /\ runs (initial i init) pre x /\ snd x = (A.outside armed site first,0) /\
    client_at i first (tau,Running cmd K (State L tick)) /\
    NativeKernelLinear.builder_at L a ds limits G (Nat.pred fuel_bound) (constraints_only prefix_rows) /\
    fetch L ty = Some (type_value w sign) /\ root ty <> a /\ Syntax.int_ty_ok w sign = true /\
    parts <> [] /\ NativeKernelLinear.polynomial_fits w sign poly /\
    K = expression_stack d F /\ k = factor_callback env (prepared_exit n) d w 0 (first_route poly d) /\
    a < d /\ key < d /\ NativeCxxLogic.below d M /\
    NativeKernelLinearValues.key_fits (w,sign,t) /\ fetch M (at_cell key) = Some (enc_typed w sign t) /\
    fetch M ty = Some (type_value w sign) /\ forall cl, carry key poly n F f (update a cl M).

Definition factor_site_with prefix_rows (carry : nat -> list NativeUnrMachine.frame -> nat -> NativeCxxLogic.heap -> Prop) :=
  factor_site_by prefix_rows (fun _ _ => carry).
Definition factor_site prefix_rows := factor_site_with prefix_rows (fun _ _ _ _ => True).

From CppL Require NativeKernelTrees.
Definition normalized_slot (f : nat) M :=
  exists t, NativeKernelTrees.term_fits t /\ fetch M (at_cell f) = Some (norm_value t).

Definition normalized_site prefix_rows := factor_site_with prefix_rows (fun _ _ => normalized_slot).

Lemma normalized_slot_kept : forall M a f ds limits G r St t,
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M (at_cell f) = Some (norm_value t) -> NativeKernelTrees.term_fits t ->
  forall cl, normalized_slot f (update a cl M).
Proof.
  intros * Builder Norm Fit cl. exists t. split;[exact Fit|].
  assert (Other : f <> a).
  { intros ->. destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as [fields Read].
    rewrite Read in Norm. discriminate. }
  unfold fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Other. exact Norm.
Qed.
