From Stdlib Require Import List String Arith Bool ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxLogic NativeCxxHeapLogic NativeCxxSemantics NativeCxxMachine NativeCxxPlatform
  NativeKernelProgram NativeKernelLinearState NativeKernelEncoding NativeKernelObjects NativeKernelOrderedTable
  NativeKernelOrderedTableRotate NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers
  NativeUnrPlatforms NativeUnrScope NativeUnrBufferMachine NativeUnrTableMachine
  NativeUnrTableLoan NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableTree NativeUnrTableSites
  NativeUnrTableProjection NativeUnrTableStorage NativeUnrTableRouting
  NativeUnrTableAllocation NativeUnrTableInput NativeUnrTableReceivers NativeUnrTableIterators NativeUnrTableAgreement.
From CppL Require NativeUnrBufferSource NativeUnrLibrary NativeUnrTableLogic.
From CppL Require Import NativeUnrTableAlive NativeUnrTableOwnership NativeUnrTableOrigin.
From CppL Require Import NativeUnrTableCompared NativeUnrTableHeaderFrame NativeUnrTableCopyFrame
  NativeUnrTableStored NativeUnrTableDonors NativeUnrTableCopyReceipt NativeUnrTableAddressPath NativeUnrTableReclamation
  NativeUnrTableRegionUpdate NativeUnrTableSecured NativeUnrTableTermRegions NativeUnrTableNaturalInsert.
From CppL Require Import NativeCxxSyntax NativeCxxParser NativeUnrTableCoefficients
  NativeArithmeticCertificate NativeKernelCertificate.
From CppL Require NativeUnrTableSubtractLoop.
From CppL Require Import NativeUnrTableRevisit NativeUnrTableRegistrationFlow
  NativeUnrTablePathMove NativeUnrTableRegistrationNext NativeUnrTableVariableDelivery.
From CppL Require NativeUnrTableBirth NativeUnrTableEndpoint.
From CppL Require NativeUnrTablePathCoverage NativeKernelLinear NativeKernelLinearMembers NativeUnrTableRecorded.
From CppL Require Import NativeUnrTableSubtractDispatch NativeUnrTableSubtractBridge NativeUnrTableSubtractCalls.
From CppL Require NativeUnrTableCacheTag NativeUnrTableCache NativeUnrTableCacheRegions NativeKernelLinearValues.
From CppL Require NativeKernelObjectMatch NativeUnrRun NativeUnrMarks NativeUnrSource.
From CppL Require Import NativeUnrTableLastCache NativeUnrTableFieldFrame
  NativeUnrTableWriteFrame NativeUnrTableChangedStep NativeUnrTableBufferFrame NativeUnrBufferJoin.
From CppL Require NativeUnrOpaque NativeUnrTableStable NativeUnrTableCacheOrigin NativeUnrTableBuilder.
From CppL Require Import NativeUnrTableBuilderFrame NativeUnrTableCopiedRows.
From CppL Require NativeUnrBufferAgreement NativeUnrBufferDefinitions.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation past_to i sigma pi d :=
  (reaches drawing reply event count (stepping i) pi (begun i sigma) d).
Local Abbreviation runs := (walk point event stepP).
Local Abbreviation body := (walk segment event segment_step).
Local Abbreviation at_host i tau own h cmd K :=
  ((actual i,(tau,H.PRunning cmd K own h)) : B.point).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Local Abbreviation field a f := (NativeCxxValue.member (at_cell a) f).
Local Abbreviation store R := (memory (space R)).
Lemma write_term_row : forall p A full slot tag t keys g M c g' j v out N,
  natural_table T_terms full slot tag t keys ->
  map_at T_terms (rows t) g (State M c) p -> own_object p ->
  write_through (loan_site p slot A full) (referenced_term p g' j) v = Some out ->
  assign false M (referenced_term p g' j) v = Some N ->
  exists tree, table_in (memory (node_store out)) slot tag tree /\
    keyed_by tree keys /\ fetch N p = Some (map_value T_terms (rows tree)).
Proof.
  intros * Table Map Object Write Assigned.
  assert (Eq : g' = g).
  { destruct Map as (base & Here & _). cbn [memory] in Here.
    unfold assign,current in Assigned.
    cbn [version root referenced_term NativeCxxValue.member row_at stamped] in Assigned.
    rewrite Here in Assigned. cbn [generation] in Assigned.
    destruct (Nat.eqb g' g) eqn:Now;[now apply Nat.eqb_eq|discriminate]. }
  subst g'.
  pose proof (proj1 (proj2 (proj2 Table))) as Stored.
  assert (Hit : exists n, nth_error (cells t) j = Some n).
  { unfold write_through in Write. cbn [loan_site receiver] in Write.
    assert (Path : NativeCxxValue.path (referenced_term p g j) =
       NativeCxxValue.path p ++ [PRow j;PField s_second]).
    { unfold referenced_term,NativeCxxValue.member,row_at,stamped. cbn [NativeCxxValue.path].
      now rewrite <- app_assoc. }
    rewrite Path,skipn_app,skipn_all,Nat.sub_diag in Write.
    change (version (referenced_term p g j)) with (Some g) in Write.
    cbn [skipn app] in Write.
    rewrite (NativeCxxFrames.same_place_paths _ _ eq_refl eq_refl) in Write.
    cbn [loan_site node_store NativeUnrTableProjection.slot] in Write.
    rewrite (read_table_exact _ _ _ _ Stored) in Write.
    destruct (nth_error (cells t) j);[now eexists|discriminate]. }
  destruct Hit as [n At].
  destruct (mapped_write_agrees _ _ _ _ _ _ _ _ _ _ _ v Table Map Object At)
    as (updated & post & Physical & _ & _ & (_ & _ & After & Sorted & _) & _ & Logical & Reach).
  rewrite (write_through_exact p slot A full tag t j n g v updated Stored At Physical) in Write.
  injection Write as <-. unfold referenced_term in Assigned. cbn [memory] in Logical.
  rewrite Logical in Assigned. injection Assigned as <-.
  exists (remapped n v t). exact (conj After (conj Sorted (map_fetch _ _ _ _ _ Reach))).
Qed.

Lemma loan_recorded : forall returned before out after p v,
  loan_step (true,AtClient returned before) = Some (ChangeCell false p v,(false,AtClient out after)) ->
  write_through returned p v = Some out.
Proof.
  intros * Step. cbn [loan_step] in Step.
  destruct (at_table before) eqn:Call.
  - cbn [segment_step] in Step. destruct (launch_site _ _) as [[[e wait] body]|];[|discriminate].
    destruct (context_at _ _),(NativeUnrTableQuestions.table_clock body);discriminate.
  - destruct (B.stepP before) as [[e q]|];[|discriminate].
    destruct e;try discriminate. destruct b;[discriminate|].
    destruct (write_through _ _ _) as [site|] eqn:Write;[|discriminate].
    injection Step as <- <- <- <-. exact Write.
Qed.

Lemma term_rows : forall i R tau own h K M c D m p q ix k site es returned back out N
    erase slot tag t keys g,
  let cmd := Invoke (term_id erase) [RLoc p;RLoc q] k in
  let y := at_host i tau own h cmd K in
  space R = State D m -> NativeCxxLogic.below m D ->
  B.observes i y (tau,Running cmd K (State M c)) -> addresses R p = Some slot ->
  table_in D slot tag t -> keyed_by t keys -> map_at T_terms (rows t) g (State M c) p ->
  own_object p -> fetch M q = Some (V_index ix) -> fits_index ix ->
  (erase = true -> rows_inert (actual i) t) -> locate R y = Some site ->
  body (AtSite site y) es (AtClient returned back) ->
  row_finish (term_id erase) p returned back out N ->
  exists slot tag t keys T, addresses R p = Some slot /\
    table_in (memory (node_store out)) slot tag t /\ keyed_by t keys /\
    fetch N p = Some (map_value T (rows t)).
Proof.
  intros * Mem Small View Addr Table Keys Map Object Read Fit Inert Found Run Done.
  assert (Client : B.client_at i y (tau,Running cmd K (State M c))).
  { destruct View as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  pose proof (located_at R (actual i) tau own h (term_id erase) [RLoc p;RLoc q] k K
    p slot site ltac:(destruct erase;reflexivity) Addr Found) as Site.
  rewrite Site,Mem in Run.
  destruct (term_segment i tau (local_store site) tau own h k K M c D m (calls R) (claims R)
    slot tag t keys g p q ix erase (conj eq_refl (conj eq_refl (conj Table (conj Keys Small))))
    Map Object Read Fit Inert Client)
    as (full & physical & fs & steps & saved & M' & f & r & tree & keys' & g' &
      Raw & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Back & New & Last & _).
  destruct (NativeUnrTableRecorded.one_receipt _ _ _ Run eq_refl _ _ Raw eq_refl) as [_ Eq].
  injection Eq as -> ->.
  assert (Seen : response_memory (response_point (actual i) tau own
    (NativeUnrTableCallbacks.at_clock saved f) k K r 0) = M').
  { destruct Back as [[_ See] _]. destruct r;inversion See;reflexivity. }
  destruct Done as [[-> ->]|(_ & stamp & j & value & before & after & M0 & Loan & Keep & Assigned)].
  - rewrite Seen. exists slot,tag,tree,keys',T_terms.
    destruct New as (_ & _ & Table' & Sorted & _).
    exact (conj Addr (conj Table' (conj Sorted (map_fetch _ _ _ _ _ Last)))).
  - assert (ReadNow : fetch M0 p = Some (map_value T_terms (rows tree))).
    { apply (Keep Object). rewrite Seen. exact (map_fetch _ _ _ _ _ Last). }
    destruct (fetched_rows (State M0 f) p (i_order T_terms) (i_key T_terms) (i_value T_terms)
      (rows tree) ReadNow) as (nowG & MapNow).
    destruct (write_term_row p (local_store site) full slot tag tree keys' nowG M0 f stamp j value out N
      New MapNow Object (loan_recorded _ _ _ _ _ _ Loan) Assigned) as (updated & Table' & Sorted & Read').
    exists slot,tag,updated,keys',T_terms. exact (conj Addr (conj Table' (conj Sorted Read'))).
Qed.

Lemma indexed_reply : forall i R tau own h K M c D m id p q args k ix site es returned back out N,
  let cmd := Invoke id (inserting p q args) k in
  let y := at_host i tau own h cmd K in
  owned_heap R -> space R = State D m -> NativeCxxLogic.below m D ->
  B.observes i y (tau,Running cmd K (State M c)) ->
  (putting cmd = true -> NativeUnrTableCacheRegions.empty_cache M cmd) -> linked R M c D cmd -> mutates cmd = true ->
  fetch M q = Some (V_index ix) -> locate R y = Some site ->
  body (AtSite site y) es (AtClient returned back) -> row_finish id p returned back out N ->
  exists slot tag t keys T, addresses R p = Some slot /\
    table_in (memory (node_store out)) slot tag t /\ keyed_by t keys /\
    fetch N p = Some (map_value T (rows t)).
Proof.
  intros * Own Mem Small View Cache Link Put Get Found Run Done.
  remember cmd as op eqn:Eq in Link,Put.
  destruct Link as
    [ | | | |T slot tag t keys g l r j id' args' raw z k' Addr Order Key Tabled Keys Map Object Got Fit Args Coerce
    | | |a ds L G budget st rs slot tag t w sign v u m' g x te seq limit k' q' tg Addr Terms
        Physical Builder Room Bound Table Kept Map Fit Key Expr Held
    |slot tag t keys g l r j seq k' Addr Table Keys Map Object Read Fit Rows
    |slot tag t keys g seq a env r scale kind cur ret v' y' acc l scope cont Addr Table Keys Map Rows Tab Bind Std Apart Read Fit Scaled FitY
    |slot tag t keys g seq a env donor kind cur ret v' y' l r cont Addr Table Keys Map Rows Apart Pair Fit FitY];
    try discriminate Eq;try discriminate Put.
  - unfold cmd,inserting in Eq. injection Eq as -> -> -> -> ->.
    assert (Stored : table_in (store R) slot tag t) by (rewrite Mem;exact Tabled).
    specialize (Cache ltac:(destruct Args;reflexivity)).
    pose proof (NativeUnrTableCacheRegions.numeric_ordinary _ _ _ _ _ _ _ _ _ _ Own Addr Stored Keys Map Order Cache) as Plain.
    destruct Done as [[-> ->]|[Eq _]].
    2: { destruct Args;discriminate. }
    destruct (numeric_return i R tau own h k K M c D m T slot tag t keys g p q j id args raw z site es returned back
      Own Mem Addr Plain ltac:(rewrite Mem;exact (conj Order (conj Key (conj Tabled (conj Keys Small))))) Map Object Got Fit Args Coerce
      View Found Run) as [_ (tree & ns & After & Sorted & At)].
    exists slot,tag,tree,ns,T. exact (conj Addr (conj After (conj Sorted At))).
  - unfold cmd,inserting in Eq. injection Eq as _ _ <- _ _. rewrite Key in Get. discriminate.
  - unfold cmd,inserting in Eq. injection Eq as <- <- <- <- <-.
    exact (term_rows i R tau own h K M c D m l r j k' site es returned back out N true slot tag t keys g
      Mem Small View Addr Table Keys Map Object Read Fit (fun _ => terms_inert _ _ _ Rows) Found Run Done).
  - unfold cmd,inserting in Eq. injection Eq as <- <- <- <- <-.
    exact (term_rows i R tau own h K M c D m l r v' cont site es returned back out N false slot tag t keys g
      Mem Small View Addr Table Keys Map (conj eq_refl (Forall_nil _)) Read Fit ltac:(discriminate) Found Run Done).
  - unfold cmd,inserting in Eq. injection Eq as <- <- <- <- <-.
    pose proof (NativeCxxLogic.fetch_member _ _ F_first _ (V_index v') Pair eq_refl) as Read.
    exact (term_rows i R tau own h K M c D m l r v' cont site es returned back out N false slot tag t keys g
      Mem Small View Addr Table Keys Map
      ltac:(split;[reflexivity|constructor;[eexists;reflexivity|constructor]]) Read Fit ltac:(discriminate) Found Run Done).
Qed.

Definition direct_rows i sigma n R s p T rs :=
  ((rs = [] /\ empty_source i sigma n R s p) \/
  copied_origin i sigma n R p rs \/
  exists prefix u v tau own h K id key ix args k site fs returned back after N pre x es z,
    let cmd := Invoke id (inserting p key args) k in
    let start := at_host i tau own h cmd K in
    List.length prefix < n /\ runs (initial i sigma) prefix (u,v) /\ calling v = Some start /\
    mutates cmd = true /\ fetch (memory (src own h)) key = Some (V_index ix) /\
    locate (fst u) start = Some site /\ body (AtSite site start) fs (AtClient returned back) /\
    delivered_rows i sigma n (fst u) id p returned back after N x /\
    List.length pre + List.length es <= n /\
    runs (initial i sigma) pre x /\
    runs x es z /\ fst (fst z) = R /\
    row_transfer i (fst u) x es z s p N T rs).

(* A move consumes the old header. Induction follows the provenance
   of this one table, even across nested optional and expected values. *)
Inductive indexed_source i sigma n : heap -> state -> place -> instance -> list (value * value) -> Prop :=
| IndexedHere : forall R s p T rs, direct_rows i sigma n R s p T rs ->
    indexed_source i sigma n R s p T rs
| IndexedMove : forall U old l R s p rs,
    indexed_source i sigma n U old l T_terms rs ->
    fetch (memory old) l = Some (map_value T_terms rs) ->
    moved_origin i sigma n U old l R p ->
    indexed_source i sigma n R s p T_terms rs.

Definition indexed_history i sigma n R s p T rs :=
  fetch (memory s) p = Some (map_value T rs) /\ indexed_source i sigma n R s p T rs.

Lemma indexed_table : empty_at_launch -> forall i sigma n,
  ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall R s p T rs, indexed_history i sigma n R s p T rs ->
  exists slot tag t keys g, addresses R p = Some slot /\
    table_in (store R) slot tag t /\ keyed_by t keys /\
    map_at T (rows t) g s p /\ rows t = rs.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs R s p T rs [Get From].
  induction From as [R s p [keyT valT order] rs From|U old l R s p rs Origin IH Before Move].
  2: { destruct (IH Before) as (slot & tag & t & keys & g & Addr & Header & Sorted & _ & Rows).
       destruct (moved_rows Empty i sigma n Ready Ow Fit Earlier Inputs _ _ _ _ _ _ _ _ Move Addr Header)
         as (q & Live & Table).
       destruct (fetched_rows s p (i_order T_terms) (i_key T_terms) (i_value T_terms) rs Get) as (gen & Map).
       exists q,0,t,keys,gen. rewrite Rows. exact (conj Live (conj Table (conj Sorted (conj Map eq_refl)))). }
  destruct (fetched_rows s p order keyT valT rs Get) as (gen & Map).
  destruct From as [[-> First]|From].
  { destruct (initial_leaf Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ First Get)
      as (slot & tag & Addr & Table).
    exists slot,tag,Leaf,[],gen. split;[exact Addr|]. split;[exact Table|].
    split;[repeat split;constructor|exact (conj Map eq_refl)]. }
  destruct From as [Copy|From].
  { destruct (copied_rows Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ Copy)
      as (slot & t & keys & Addr & Header & Sorted & Rows).
    exists slot,0,t,keys,gen. rewrite Rows. exact (conj Addr (conj Header (conj Sorted (conj Map eq_refl)))). }
  destruct From as (prefix & u & v & tau & own & h & K & id & key & ix & args & k & site & fs &
    returned & back & after & N & pre & x & es & z & Lt & Run & Call & Put & Key & Site & Path & Done & Bound & Prefix &
    Walk & <- & Transfer).
  destruct (delivered_finish Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ _ _ Done)
    as [Finish Saved].
  destruct (prior_link (storage_at_launch Empty) _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ _ _ _ _ Lt Run Call)
    as (pi & Past & Base & Owned & Link).
  pose proof (Empty _ _ Ready _ _ _ _ _ _ _ _ _ Run Call Past Base
    (prior_dispatch _ _ _ _ Earlier (Nat.lt_le_incl _ _ Lt)) Owned Link) as Typed.
  pose proof (proj2 (numbered_run _ _ _ _ _ Run)) as Small.
  destruct (src own h) as [M c] eqn:Start.
  destruct (space (fst u)) as [D m] eqn:Heap.
  destruct (indexed_reply i (fst u) tau own h K M c D m id p key args k ix site fs returned back after N
    Owned Heap Small Base Typed Link Put Key Site Path Finish) as
    (slot & tag & t & keys & T & Addr & Table & Sorted & At).
  destruct (transfer_rows Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ _ _ _ _ _ _ _
    Bound Prefix Walk Addr Transfer At Get) as [Safe Response].
  rewrite Response in At. unfold map_value in At. injection At as _ _ _ ->.
  assert (Begin : addresses (fst (fst x)) p = Some slot) by (rewrite Saved;exact Addr).
  assert (Here : table_in (store (fst (fst x))) slot tag t) by (rewrite Saved;exact Table).
  destruct (table_path_frame Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ Walk _ _ _ _ _ Bound
    Prefix Safe Begin Here) as (Next & Held & _).
  exists slot,tag,t,keys,gen. exact (conj Next (conj Held (conj Sorted (conj Map eq_refl)))).
Qed.

Lemma indexed_order : forall t keys rs,
  keyed_by t keys -> rows t = enc_terms rs -> LinearCanonical.increasing rs.
Proof.
  intros * (Keys & Sorted & _) Rows.
  pose proof (indexed_rise _ _ Keys Sorted) as Rise. rewrite Rows in Rise.
  exact (proj2 (sorted_mapped _ _ (fun r : nat * Z => (V_index (fst r),V_wide (snd r)))
    (fun a b => fst a < fst b)
    (fun a b => (NativeUnrTableRank.key_of a < NativeUnrTableRank.key_of b)%Z) rs
    (fun a b => Nat2Z.inj_lt _ _)) Rise).
Qed.

Lemma indexed_terms : forall M q tag t keys rs,
  table_in M q tag t -> keyed_by t keys ->
  rows t = enc_terms rs -> rows_fit rs -> holds_terms M t rs.
Proof.
  intros * (_ & Nodes & _ & Height & Balanced) Keys Rows Fit.
  split;[exact Nodes|]. split;[exact Height|]. split;[exact Balanced|].
  split;[exact Rows|]. split;[exact Fit|].
  exact (indexed_order _ _ _ Keys Rows).
Qed.

Lemma indexed_coefficients : forall t keys rs,
  keyed_by t keys -> rows t = enc_terms rs -> tabulates rs rs.
Proof.
  intros * Keys Rows. pose proof (indexed_order _ _ _ Keys Rows) as Sorted.
  split;[exact Sorted|]. clear -Sorted.
  assert (Unique : NoDup (map fst rs)).
  { induction Sorted as [|[a x] tail Order IH Larger].
    - constructor.
    - constructor;[|exact IH]. intro Bad. apply in_map_iff in Bad as (entry & Same & Here).
      rewrite Forall_forall in Larger. specialize (Larger entry Here). lia. }
  split;[exact Unique|]. intros v z. split.
  - intro Here. split;[exact (in_map fst _ _ Here)|].
    clear Sorted. induction rs as [|[u w] tail IH];[contradiction|].
    inversion Unique as [|? ? Fresh Rest];subst.
    cbn [coeff_at]. destruct Here as [Eq|Here].
    + injection Eq as -> ->. now rewrite Nat.eqb_refl.
    + destruct (Nat.eqb_spec u v) as [->|Other].
      * exfalso. apply Fresh. exact (in_map fst _ _ Here).
      * exact (IH Rest Here).
  - intros [Here <-]. exact (coeff_at_in _ _ Here).
Qed.

Definition adjusting s cmd p T rs :=
  T = T_terms /\ exists seq, rs = enc_terms seq /\
    ((exists a env q scale kind cur ret v y,
      let scope := with_scaled env scale in
      let cont := after_coefficient kind cur scope (fun _ => NativeUnrLibrary.done CNext) ret in
      p = at_cell a /\ cmd = Invoke 138 [RLoc p;RLoc q] cont /\
      coefficient_bindings scope p q /\ assoc "std::unexpected" env = None /\ root scale <> a /\
      fetch (memory s) q = Some (V_index v) /\ fits_index v /\
      fetch (memory s) scale = Some (V_wide y) /\ NativeKernelObjects.fits_wide y) \/
     exists a env donor kind cur ret v y,
      let q := NativeUnrTableSubtractLoop.variable_field donor in
      let cont := NativeUnrTableSubtractLoop.after_subscript a env donor kind cur ret in
      p = NativeUnrTableSubtractLoop.result_terms a /\ cmd = Invoke 138 [RLoc p;RLoc q] cont /\
      root donor <> a /\ fetch (memory s) donor = Some (VPair (V_index v) (V_wide y)) /\
      fits_index v /\ NativeKernelObjects.fits_wide y).

Lemma adjust_at_receiver : forall i R s p T rs cmd slot tag t keys g,
  addresses R p = Some slot -> table_in (store R) slot tag t -> keyed_by t keys ->
  map_at T (rows t) g s p -> rows t = rs -> adjusting s cmd p T rs ->
  local_attachment i R cmd s.
Proof.
  intros * Addr Table Keys Map <- (-> & seq & Rows & Use).
  destruct s as [M c].
  destruct Use as [(a & env & q & scale & kind & cur & ret & v & y & -> & -> &
      Bind & Std & Apart & Read & Fit & Scaled & Wide)|
    (a & env & donor & kind & cur & ret & v & y & -> & -> & Apart & Read & Fit & Wide)];
    intros _ _ _ _.
  - exact (AtAddition _ _ _ _ slot tag t keys g seq a env q scale kind cur ret v y seq
      Addr Table Keys Map Rows (indexed_coefficients _ _ _ Keys Rows) Bind Std Apart Read Fit Scaled Wide).
  - exact (AtSubtraction _ _ _ _ slot tag t keys g seq a env donor kind cur ret v y
      Addr Table Keys Map Rows Apart Read Fit Wide).
Qed.

Definition uses_index s cmd p T rs :=
  (i_order T = None /\ i_key T = RInt (KU 32) /\
   exists q ix, fetch (memory s) q = Some (V_index ix) /\ fits_index ix /\
   ((exists k, cmd = Invoke 135 [RLoc p;RLoc q] k) \/
    (own_object p /\ exists id args k raw x, cmd = Invoke id (inserting p q args) k /\
      insert_arguments T (memory s) id args raw x /\
      coerce kernel_layout conversion_depth (i_value T) raw = Some x))) \/
  (T = T_terms /\ own_object p /\ exists q ix k seq, cmd = Invoke 139 [RLoc p;RLoc q] k /\
    fetch (memory s) q = Some (V_index ix) /\ fits_index ix /\ rs = enc_terms seq).

Lemma use_index : empty_at_launch -> forall i sigma n,
  ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall R s p T rs cmd, indexed_history i sigma n R s p T rs ->
  (uses_index s cmd p T rs \/ adjusting s cmd p T rs) -> local_attachment i R cmd s.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs R s p T rs cmd History Use.
  destruct (indexed_table Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ History)
    as (slot & tag & t & keys & g & Addr & Table & Keys & Map & <-).
  destruct Use as [Use|Edit].
  2: { exact (adjust_at_receiver _ _ _ _ _ _ _ _ _ _ _ _ Addr Table Keys Map eq_refl Edit). }
  destruct s as [M c].
  destruct Use as [(Order & Index & q & ix & Read & Fits & [(k & ->)|
      (Object & id & args & k & raw & x & -> & Args & Coerce)])|
    (-> & Object & q & ix & k & seq & -> & Read & Fits & Rows)];intros _ _ _ _.
  - exact (AtNumericFind _ _ _ _ T g p q ix t keys slot tag k Addr Order Index Table Keys Map Read Fits).
  - exact (AtNumericInsert _ _ _ _ T slot tag t keys g p q ix id args raw x k
      Addr Order Index Table Keys Map Object Read Fits Args Coerce).
  - exact (AtErase _ _ _ _ slot tag t keys g p q ix seq k Addr Table Keys Map Object Read Fits Rows).
Qed.

Definition expression_source i sigma n R s l seq x :=
  fetch (memory s) l = Some (enc_expression seq x) /\ rows_fit seq /\
  indexed_source i sigma n R s (NativeCxxValue.member l F_terms) T_terms (enc_terms seq).

Lemma expression_table : empty_at_launch -> forall i sigma n,
  ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall R s l seq x, expression_source i sigma n R s l seq x ->
  exists q tag t, addresses R (NativeCxxValue.member l F_terms) = Some q /\
    table_in (store R) q tag t /\ holds_terms (store R) t seq.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs R s l seq x [Fetch [Fits Source]].
  pose proof (NativeCxxLogic.fetch_member _ _ F_terms _ (map_value T_terms (enc_terms seq)) Fetch eq_refl) as At.
  destruct (indexed_table Empty _ _ _ Ready Ow Fit Earlier Inputs R s _ _ _ (conj At Source))
    as (q & tag & t & keys & g & Addr & Table & Keys & _ & Rows).
  exists q,tag,t. split;[exact Addr|]. split;[exact Table|].
  exact (indexed_terms _ _ _ _ _ _ Table Keys Rows Fits).
Qed.

(* Both headers at the call to values_.emplace come from the same
   routed heap. The caller supplies only the logical expression,
   Builder bounds and keys, and the operations at their sources. *)
Definition saving_value i sigma n R s cmd :=
  exists a addr idx k w sign v seq x ds L G budget st limit,
    cmd = Invoke 137 [RLoc (field a F_values_);RLoc (at_cell addr);RLoc (at_cell idx)] k /\
    cache_access i sigma n R s a /\ expression_source i sigma n R s (at_cell idx) seq x /\
    NativeKernelLinear.builder_at (memory s) a ds L G budget st /\
    NativeUnrTablePathCoverage.cache_room limit st /\ (Z.of_nat limit <= 3 * 2 ^ 63)%Z /\
    NativeKernelLinearValues.key_fits (w,sign,v) /\
    fetch (memory s) (at_cell addr) = Some (enc_typed w sign v).

Theorem save_at_receiver : empty_at_launch -> forall i sigma n,
  ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall R s cmd, saving_value i sigma n R s cmd -> local_attachment i R cmd s.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs R s cmd
    (a & addr & idx & k & w & sign & v & seq & x & ds & L & G & budget & st & limit &
     -> & History & Source & Builder & Room & Bound & Valid & Key).
  destruct (NativeKernelLinearMembers.builder_cell _ _ _ _ _ _ _ Builder) as [cell Here].
  apply (cache_from_access Empty _ _ _ Ready Ow Fit Earlier Inputs) in History.
  2: { exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Here)). }
  destruct (cached_table Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ History)
    as (slot & tag & t & rs & g & Addr & Table & Values & Keys & Map).
  destruct (expression_table Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ Source)
    as (q & tg & te & Terms & Physical & Held).
  intros _ _ _ _. destruct s as [M c].
  exact (AtValue _ _ _ _ a ds L G budget st rs slot tag t w sign v addr idx g x te seq limit k q tg
    Addr Terms Physical Builder Room Bound Table Values Map Valid Key (proj1 Source) Held).
Qed.

Definition copying_terms i sigma n R s cmd :=
  exists p seq y f next, cmd = Load p f /\ expression_source i sigma n R s p seq y /\
    f (enc_expression seq y) = NativeUnrLibrary.copy (enc_expression seq y) next /\
    (seq = [] -> forall ds after, next (enc_expression [] y) <> Acquire ds after).

Lemma copy_at_receiver : empty_at_launch -> forall i sigma n,
  ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall R s cmd, copying_terms i sigma n R s cmd -> local_attachment i R cmd s.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs R s cmd (p & seq & y & f & next & -> & Source & Copy & EmptyCase).
  intros z l x ds after Read Expr Asked _.
  rewrite (proj1 Source) in Read. injection Read as <-.
  destruct (expression_table Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ Source)
    as (q & tg & te & Terms & Physical & Held).
  refine (expression_owner _ _ _ _ _ _ _ _ _ _ _ (proj1 Source) _ Copy Expr (fun Eq => EmptyCase Eq ds after) Asked).
  left. exists q,tg,te. exact (conj Terms (conj Physical Held)).
Qed.

Definition typed_target cmd :=
  match cmd with
  | Invoke id (RLoc p :: RVal _ :: _) _ => if Pos.eqb id 136 then Some (p,T_divisions) else None
  | Invoke id (RLoc p :: RMove _ :: _) _ => if Pos.eqb id 137 then Some (p,T_variables) else None
  | _ => None
  end.

Lemma typed_reply : forall i R init pi sigma own h K M c D m cmd p T s es out back,
  ready i -> space R = State D m -> NativeCxxLogic.below m D ->
  linked R M c D cmd -> typed_target cmd = Some (p,T) ->
  let y := at_host i sigma own h cmd K in
  let start := (sigma,Running cmd K (State M c)) in
  B.observes i y start -> past_to i init pi start ->
  locate R y = Some s -> body (AtSite s y) es (AtClient out back) ->
  exists cq gq t, addresses R p = Some cq /\
    table_in (memory (node_store out)) cq gq t /\
    fetch (response_memory back) p = Some (map_value T (rows t)).
Proof.
  intros * Ready Mem Low Link Shape.
  destruct Link as
    [T' rs g l id |T' rs g l id | | |T' slot tag t keys g l r ix id
    |cq gq t dt key l g k Addr Table Depth Rows Fit Key Map Obj
    |a cq gq t addr idx ix w sign v budget fields k Addr Table Get Builder Key Index Fit Budget Valid
    | | | | ];try discriminate Shape.
  - destruct (iterator_arg id x (stamped g l) index);discriminate Shape.
  - injection Shape as <- <-. intros y start View _ Found Run.
    assert (Client : B.client_at i y start).
    { destruct View as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
    pose proof (NativeUnrTableBirth.running_below _ _ _ _ _ _ _ _ Client) as Below.
    pose proof (located_at R (actual i) sigma own h 136 (division_args l key) k K l cq s eq_refl Addr Found) as Located.
    rewrite Located,Mem in Run. destruct (local_store s) as [A n].
    destruct (divisions_picks i A n D m (calls R) (claims R) cq gq t dt key M c l g
      Table Low Depth Rows Fit Key Below Map Obj (turn (actual i))) as
      (pre & ns & res & d & full & r & tree & keys & N & g' & f & r' & u & steps &
        _ & _ & _ & _ & _ & _ & _ & _ & _ & At & _ & Finish).
    destruct (Finish sigma k K own h Client) as (fs & tau & events & saved & _ & _ & _ & Path &
      _ & _ & _ & _ & _ & _ & Last & _ & After & _).
    destruct (NativeUnrTableRecorded.one_receipt _ _ _ Run eq_refl _ _ Path eq_refl) as [_ Back].
    injection Back as -> ->. exists cq,gq,tree.
    split;[exact Addr|]. split;[exact After|].
    rewrite (NativeUnrTableCacheRegions.response_seen _ _ _ _ _ _ _ _ _ _ Last).
    exact (map_fetch _ _ _ _ _ At).
  - injection Shape as <- <-. intros y start View Past Found Run.
    pose proof (located_at R (actual i) sigma own h 137 [RLoc (vars a);RMove (at_cell addr);RLoc (at_cell idx)]
      k K (vars a) cq s eq_refl Addr Found) as Located.
    rewrite Located,Mem in Run.
    destruct (variables_return i sigma own h k K M c a (local_store s) D m (calls R) (claims R)
      cq gq t addr idx ix w sign v budget fields init pi Ready View Past
      (conj Table (conj Low Get)) Builder Key Index Fit Budget Valid)
        as (saved & N & f & r & full & tree & tau & events & fs & _ & _ & [Path _] &
          _ & _ & [After [_ Next]] & _ & [End _] & _).
    destruct (NativeUnrTableRecorded.one_receipt _ _ _ Run eq_refl _ _ Path eq_refl) as [_ Back].
    injection Back as -> ->. exists cq,gq,tree.
    split;[exact Addr|]. split;[exact After|].
    destruct End as (_ & _ & _ & Raw & Track).
    rewrite (NativeUnrTableCacheRegions.response_seen i tau own saved k K r f N (next (client full))
      ltac:(destruct r;exact (conj Raw (conj Track I)))).
    exact Next.
Qed.

Definition typed_history i sigma n R s p T rs :=
  fetch (memory s) p = Some (map_value T rs) /\
  ((rs = [] /\ empty_source i sigma n R s p) \/
  exists prefix u v tau own h K id args k site fs returned back pre x es z,
    let cmd := Invoke id args k in let start := at_host i tau own h cmd K in
    List.length prefix < n /\ runs (initial i sigma) prefix (u,v) /\ calling v = Some start /\
    typed_target cmd = Some (p,T) /\
    locate (fst u) start = Some site /\ body (AtSite site start) fs (AtClient returned back) /\
    List.length pre + List.length es <= n /\
    runs (initial i sigma) pre x /\ fst (fst x) = save (fst u) returned /\
    runs x es z /\ fst (fst z) = R /\
    row_transfer i (fst u) x es z s p (response_memory back) T rs).

Lemma typed_table : empty_at_launch -> forall i sigma n,
  ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall R s p T rs, typed_history i sigma n R s p T rs ->
  exists slot tag t g, addresses R p = Some slot /\
    table_in (store R) slot tag t /\ map_at T (rows t) g s p /\ rows t = rs.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs R s p [keyT valT order] rs [Get From].
  destruct (fetched_rows s p order keyT valT rs Get) as (gen & Map).
  destruct From as [[-> First]|From].
  { destruct (initial_leaf Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ First Get)
      as (slot & tag & Addr & Table).
    exists slot,tag,Leaf,gen. exact (conj Addr (conj Table (conj Map eq_refl))). }
  destruct From as (prefix & u & v & tau & own & h & K & id & args & k & site & fs & returned &
    back & pre & x & es & z & Lt & Run & Call & Put & Site & Path & Bound & Prefix &
    Saved & Walk & <- & Transfer).
  destruct (prior_link (storage_at_launch Empty) _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ _ _ _ _ Lt Run Call)
    as (pi & Past & Base & Owned & Link).
  pose proof (proj2 (numbered_run _ _ _ _ _ Run)) as Small.
  destruct (src own h) as [M c] eqn:Start. destruct (space (fst u)) as [D m] eqn:Heap.
  destruct (typed_reply i (fst u) sigma pi tau own h K M c D m _ p _ site fs returned back
    Ready Heap Small Link Put Base Past Site Path) as (slot & tag & t & Addr & Table & At).
  destruct (transfer_rows Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ _ _ _ _ _ _ _
    Bound Prefix Walk Addr Transfer At Get) as [Safe Response].
  rewrite Response in At. unfold map_value in At. injection At as ->.
  assert (Begin : addresses (fst (fst x)) p = Some slot) by (rewrite Saved;exact Addr).
  assert (Here : table_in (store (fst (fst x))) slot tag t) by (rewrite Saved;exact Table).
  destruct (table_path_frame Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ Walk _ _ _ _ _ Bound
    Prefix Safe Begin Here) as (Next & Held & _).
  exists slot,tag,t,gen. exact (conj Next (conj Held (conj Map eq_refl))).
Qed.

Definition uses_typed s cmd p T rs :=
  (T = T_divisions /\ own_object p /\ (Z.of_nat (List.length rs) <= 2^62)%Z /\
    exists dt key k, cmd = Invoke 136 (division_args p key) k /\
      rs = map division_row dt /\ every NativeKernelLinearValues.key_fits dt /\
      NativeKernelLinearValues.key_fits key) \/
  (T = T_variables /\ exists names addr w sign v,
    rs = map var_row names /\ every NativeKernelLinearValues.key_fits (map key_of names) /\
    fetch (memory s) (at_cell addr) = Some (enc_typed w sign v) /\
    NativeKernelLinearValues.key_fits (w,sign,v) /\
    ((exists k, cmd = Invoke 135 [RLoc p;RLoc (at_cell addr)] k) \/
     (exists a idx ix fields k, p = vars a /\
       cmd = Invoke 137 [RLoc p;RMove (at_cell addr);RLoc (at_cell idx)] k /\
       fetch (memory s) (at_cell a) = Some (VObj C_Builder fields) /\
       fetch (memory s) (at_cell idx) = Some (V_index ix) /\ fits_index ix /\
       (Z.of_nat (List.length rs) <= 2^32 + 4096)%Z))).


Lemma field_response : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall prefix x post z t back a f T rows s q,
  runs (initial i sigma) prefix x -> runs x post z ->
  List.length prefix + List.length post <= n ->
  snd (A.active (fst (snd x))) = AtClient t back ->
  fetch (response_memory back) (field a f) = Some (map_value T rows) ->
  (forall last, P.observes i (snd z) last -> NativeUnrOpaque.store_of (snd last) = Some s /\
    ~ NativeUnrTableStable.retired a (snd last)) ->
  field_window a f q x post ->
  fetch (memory s) (field a f) = Some (map_value T rows) \/ field_write i sigma n z a f.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs prefix x post z t back a f T rows s q
    Start Tail Bound Here Get End [Safe Kept].
  destruct (NativeUnrTableStable.current_map T rows s (field a f) eq_refl) as [[g Map]|Lost].
  { left. exact (map_fetch _ _ _ _ _ Map). }
  right.
  destruct (response_change Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ t back (field a f)
    T rows s Start Tail Bound Here eq_refl Get End Lost)
    as (pre & y & e & out & rest & Split & Before & Change & Client & Run).
  assert (Step : stepP y = Some (e,out)).
  { destruct Change as (? & ? & ? & ? & ? & ? & ? & _ & _ & One & _). exact One. }
  pose proof Client as Cases.
  destruct Cases as (b & site & r & After & _ & Read & Bad & _ &
    [(b0 & E & wait & ctx & st & final & Text & _)|(b0 & start & pi & d & Active & _)]).
  - specialize (Kept _ _ _ _ _ Split Before Step). unfold field_kept in Kept.
    rewrite Text,After in Kept. exfalso. exact (Bad (Kept _ _ Read)).
  - exists (prefix ++ pre),y,e,out,rest,b0,start,T,rows.
    assert (Size : List.length (prefix ++ pre) + S (List.length rest) <= n).
    { rewrite Split,length_app in Bound. rewrite length_app. cbn [List.length] in Bound. lia. }
    pose proof (routed_join _ _ _ _ _ Start Before) as Whole.
    split;[exact Size|]. split;[exact Whole|]. split;[exact Step|]. split;[exact Run|]. split;[exact Active|].
    split;[exact Change|]. split.
    { destruct Client as (? & ? & ? & _ & _ & _ & _ & Zero & _). exact Zero. }
    exact (client_assignment i sigma n Ready Ow Fit Earlier (prefix ++ pre) y e out a f T rows
      ltac:(lia) Whole Change Client b0 start Active).
Qed.

Definition field_rows i sigma n R s p T rows :=
  indexed_history i sigma n R s p T rows \/
  (i_order T <> None /\ typed_history i sigma n R s p T rows).

(* Keep the physical frame and the member's actual response together.
   A size observation does not need equality of every row payload. *)
Definition field_image i sigma n x post (z : point) a f :=
  exists site back q T rows,
    snd (A.active (fst (snd x))) = AtClient site back /\
    fetch (response_memory back) (field a f) = Some (map_value T rows) /\
    field_window a f q x post /\
    forall s, fetch (memory s) (field a f) = Some (map_value T rows) ->
      field_rows i sigma n (fst (fst z)) s (field a f) T rows.

Lemma rows_at_image : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall pre x post z a f s,
  runs (initial i sigma) pre x -> runs x post z ->
  List.length pre + List.length post <= n ->
  field_image i sigma n x post z a f ->
  (forall last, P.observes i (snd z) last -> NativeUnrOpaque.store_of (snd last) = Some s /\
    ~ NativeUnrTableStable.retired a (snd last)) ->
  (exists T rows, field_rows i sigma n (fst (fst z)) s (field a f) T rows) \/
  field_write i sigma n z a f.
Proof.
  intro Empty. intros * Ready Ow Fit Earlier Inputs. intros * Start Tail Bound
    (site & back & q & T & rows & Here & After & Window & Stored) Live.
  destruct (field_response Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ _ _ _ _ _ _
    Start Tail Bound Here After Live Window) as [Get|Changed];[left|now right].
  exists T,rows. exact (Stored s Get).
Qed.

Lemma saved_image : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall pre x post z back a f q, f <> F_values_ ->
  runs (initial i sigma) pre x -> runs x post z ->
  List.length pre + List.length post <= n ->
  member_saved i sigma n (field a f) (fst (fst x)) (snd x) back ->
  addresses (fst (fst x)) (field a f) = Some q -> field_window a f q x post ->
  field_image i sigma n x post z a f.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs pre x post z back a f q Other Begin Walk Bound
    (prefix & u & v & tau & own & h & K & id & args & k & site & fs & returned &
      Lt & Run & Call & Found & Path & Put & Edit & End & Saved) Addr Window.
  assert (Safe : forall r, addresses (fst u) (field a f) = Some r -> passes_table (field a f) r x post).
  { intros r Got. rewrite Saved in Addr. change (addresses (fst u) (field a f) = Some q) in Addr.
    rewrite Got in Addr. injection Addr as ->. exact (proj1 Window). }
  destruct (prior_link (storage_at_launch Empty) _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ _ _ _ _ Lt Run Call)
    as (pi & Past & Base & Owned & Link).
  pose proof (Empty _ _ Ready _ _ _ _ _ _ _ _ _ Run Call Past Base
    (prior_dispatch _ _ _ _ Earlier (Nat.lt_le_incl _ _ Lt)) Owned Link) as Cache.
  pose proof (proj2 (numbered_run _ _ _ _ _ Run)) as Small.
  destruct (src own h) as [M c] eqn:Start.
  destruct (space (fst u)) as [D m] eqn:Heap.
  destruct Edit as [[_ [Index|Typed]]|(b & addr & idx & cont & Eq & _)].
  - destruct Index as (op & key & tail & cont & ix & Eq & Key). injection Eq as -> -> ->.
    pose proof (or_introl (conj eq_refl eq_refl) : row_finish op (field a f) returned back
      returned (response_memory back)) as Done.
    destruct (indexed_reply i (fst u) tau own h K M c D m op (field a f) key tail cont ix
      site fs returned back returned (response_memory back) Owned Heap Small Base Cache Link Put Key Found Path Done)
      as (slot & tag & t & keys & T & _ & _ & _ & At).
    exists returned,back,q,T,(rows t).
    split;[exact End|]. split;[exact At|]. split;[exact Window|]. intros s Get. left. split;[exact Get|]. apply IndexedHere. right. right.
    exists prefix,u,v,tau,own,h,K,op,key,ix,tail,cont,site,fs,returned,back,
      returned,(response_memory back),pre,x,post,z.
    cbn zeta. rewrite Start.
    exact (conj Lt (conj Run (conj Call (conj Put (conj Key (conj Found (conj Path
      (conj (or_introl (conj (or_introl (conj eq_refl eq_refl)) Saved))
        (conj Bound (conj Begin (conj Walk (conj eq_refl (or_introl (conj Safe At)))))))))))))).
  - assert (Tag : exists T, i_order T <> None /\ typed_target (Invoke id args k) = Some (field a f,T)).
    { destruct Typed as [(key & cont & Eq)|(b & ad & idx & cont & _ & Eq)];rewrite Eq.
      - exists T_divisions. split;[discriminate|reflexivity].
      - exists T_variables. split;[discriminate|reflexivity]. }
    destruct Tag as (T & Order & Shape).
    destruct (typed_reply i (fst u) sigma pi tau own h K M c D m _ (field a f) T site fs returned back
      Ready Heap Small Link Shape Base Past Found Path) as (slot & tag & t & _ & _ & At).
    exists returned,back,q,T,(rows t).
    split;[exact End|]. split;[exact At|]. split;[exact Window|]. intros s Get. right. split;[exact Order|]. split;[exact Get|]. right.
    exists prefix,u,v,tau,own,h,K,id,args,k,site,fs,returned,back,pre,x,post,z.
    exact (conj Lt (conj Run (conj Call (conj Shape (conj Found (conj Path
      (conj Bound (conj Begin (conj Saved (conj Walk (conj eq_refl (or_introl (conj Safe At))))))))))))).
  - exfalso. apply Other. now injection Eq.
Qed.

Lemma saved_rows : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall pre x post z back a f s q, f <> F_values_ ->
  runs (initial i sigma) pre x -> runs x post z ->
  List.length pre + List.length post <= n ->
  member_saved i sigma n (field a f) (fst (fst x)) (snd x) back ->
  addresses (fst (fst x)) (field a f) = Some q -> field_window a f q x post ->
  (forall last, P.observes i (snd z) last -> NativeUnrOpaque.store_of (snd last) = Some s /\
    ~ NativeUnrTableStable.retired a (snd last)) ->
  (exists T rows, field_rows i sigma n (fst (fst z)) s (field a f) T rows) \/
  field_write i sigma n z a f.
Proof.
  intro Empty. intros * Ready Ow Fit Earlier Inputs. intros * Other Begin Walk Bound Found Addr Window Live.
  refine (rows_at_image Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ _
    Begin Walk Bound _ Live).
  exact (saved_image Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ _ _
    Other Begin Walk Bound Found Addr Window).
Qed.

Definition other_table f := f = F_divisions_ \/ f = F_variables_ \/ f = F_ranges_.

(* Follow the actual Builder address until the last return to that field.
   A table loan cannot reach these slots. *)
Lemma builder_image_at : empty_at_launch ->
  forall i sigma, ready i -> owed i -> fit (environment i) ->
  forall es z s a f, earlier i sigma (List.length es) -> receivers_before i sigma (List.length es) ->
  builder_lifetime i sigma es z s a -> other_table f ->
  (exists pre x post, es = pre ++ post /\ runs (initial i sigma) pre x /\
    runs x post z /\ field_image i sigma (List.length es) x post z a f) /\
  ((forall R v back, ~ member_saved i sigma (List.length es) (field a f) R v back) ->
   forall T, fetch (memory s) (field a f) = Some (map_value T []) ->
   known_read i sigma (List.length es) (fst (fst z)) s (field a f)).
Proof.
  intros Empty i sigma Ready Ow Fit es z s a f Earlier Inputs Builder Kind.
  pose proof (proj1 (proj2 (builder_field _ _ _ _ _ _ Ready Ow Fit Earlier Builder))) as Live.
  destruct Builder as (pre & R & old & b & site & c & notes & policy & m & E & tau &
    pc & pl & q & first & amount & k & K & own & h & e & t & w & post &
    r & b' & site' & u' & tau' & cmd & K' & own' & h' & Split & Prefix & Step & Tail & _ & _ & -> & _).
  set (a := next (client h)) in *.
  set (val := NativeUnrTableBuilder.empty_builder pc pl q first amount) in *.
  pose proof (one_more _ _ _ _ _ Prefix Step) as Through.
  assert (Len : List.length (pre ++ [e]) + List.length post <= List.length es)
    by (rewrite Split,!length_app;cbn [List.length];lia).
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Prefix [] (reply_at (actual i)) (begun i sigma)
    (Stay _ _ _ _) ltac:(rewrite length_app in Len;cbn [List.length];lia)
    (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit)) as (pi & d & Past & View & _).
  destruct (taken _ _ _ _ _ _ _ _ _ Ready Past View Step
    (Earlier pi pre _ _ d ltac:(rewrite Split,length_app;cbn [List.length];lia) Prefix Past View))
    as (events & d' & Way & Next & Quiet).
  destruct (continued _ _ _ _ _ _ _ Ready Past Way) as [_ [theta Moved]].
  assert (Old : a < count d').
  { rewrite (P.on_time _ _ _ Next). exact (declaration_time _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Step). }
  destruct (begin_committed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Step) as [Started Born].
  assert (Addr : exists slot, addresses (fst t) (field a f) = Some slot).
  { rewrite Born. destruct (builder_slots R a) as (D & V & _ & L).
    destruct Kind as [->|[->| ->]];eexists;first [exact D|exact V|exact L]. }
  destruct Addr as [slot Addr].
  assert (Away : f <> F_terms) by (destruct Kind as [->|[->| ->]];discriminate).
  destruct (field_interval Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ Tail
    _ _ _ a f slot Through Len Moved Next Old Away (fun last End => proj2 (Live last End)) Addr)
    as [Safe|(prior & y & rest & back & Parts & Reach & Run & Found & Receipt & Safe)].
  2: { split;[|intro No;exfalso;exact (No _ _ _ Receipt)].
       assert (Other : f <> F_values_) by (destruct Kind as [->|[->| ->]];discriminate).
       exists ((pre ++ [e]) ++ prior),y,rest.
       assert (To : runs (initial i sigma) ((pre ++ [e]) ++ prior) y)
         by exact (routed_join _ _ _ _ _ Through Reach).
       split;[rewrite Split,Parts,<- !app_assoc;reflexivity|]. split;[exact To|]. split;[exact Run|].
       exact (saved_image Empty i sigma (List.length es) Ready Ow Fit Earlier Inputs
         ((pre ++ [e]) ++ prior) y rest z back a f slot Other To Run
         ltac:(rewrite Parts,(length_app prior rest) in Len;rewrite (length_app (pre ++ [e]) prior);lia) Receipt Found Safe). }
  assert (AtBirth : forall s T, fetch (memory s) (field a f) = Some (map_value T []) ->
      known_read i sigma (List.length es) (fst (fst z)) s (field a f)).
  { intros s0 T Fetch.
    exists (pre ++ [e]),(t,w),post,z.
    split;[exact Len|]. split;[exact Through|]. split;[exact Tail|]. split;[reflexivity|]. split.
    - right. intros j SomeJ. change (addresses (fst t) (field a f) = Some j) in SomeJ.
      rewrite Addr in SomeJ. injection SomeJ as <-. exact (proj1 Safe).
    - right. exists pre,(R,old),b,site,E,tau,val,k,K,own,h,c,notes,policy,m,e,
        (i_order T),(i_key T),(i_value T),[].
      split;[rewrite Split,length_app;cbn [List.length];lia|].
      split;[exact Prefix|]. split;[exact Step|]. split;[exact Fetch|].
      split;[reflexivity|]. split;[reflexivity|]. destruct Kind as [->|[->| ->]];cbn [In];auto. }
  split;[|intros _;exact (AtBirth s)].
  assert (Is : NativeUnrTableCacheOrigin.declared_at (field a f)
    (A.Point (b,AtClient site (E,(tau,H.PRunning (Begin val k) K own h))) c notes policy,m) e).
  { exists b,site,E,tau,K,own,h. unfold val,NativeUnrTableBuilder.empty_builder,enc_builder in Started.
    eexists _,k. exact (conj eq_refl (conj eq_refl Started)). }
  destruct (declared_field_value _ _ _ _ _ _ _ a f View Step Is) as (fs & out & back & Start & Active & Get).
  rewrite Started in Start. unfold val,NativeUnrTableBuilder.empty_builder,enc_builder in Start.
  injection Start as <-.
  assert (Initial : exists T, fetch (response_memory back) (field a f) = Some (map_value T [])).
  { rewrite Get. destruct Kind as [->|[->| ->]].
    - exists T_divisions. reflexivity.
    - exists T_variables. reflexivity.
    - exists T_ranges. reflexivity. }
  destruct Initial as [T Init].
  exists (pre ++ [e]),(t,w),post. split;[rewrite Split,<-app_assoc;reflexivity|].
  split;[exact Through|]. split;[exact Tail|]. exists out,back,slot,T,[].
  split;[exact Active|]. split;[exact Init|]. split;[exact Safe|].
  intros state Fetch. left. split;[exact Fetch|]. apply IndexedHere. left. split;[reflexivity|]. left.
  exact (AtBirth state T Fetch).
Qed.

Theorem builder_rows : empty_at_launch ->
  forall i sigma, ready i -> owed i -> fit (environment i) ->
  forall es z s a f, earlier i sigma (List.length es) -> receivers_before i sigma (List.length es) ->
  builder_lifetime i sigma es z s a -> other_table f ->
  ((exists T rows, field_rows i sigma (List.length es) (fst (fst z)) s (field a f) T rows) \/
  field_write i sigma (List.length es) z a f) /\
  ((forall R v back, ~ member_saved i sigma (List.length es) (field a f) R v back) ->
   forall T, fetch (memory s) (field a f) = Some (map_value T []) ->
   known_read i sigma (List.length es) (fst (fst z)) s (field a f)).
Proof.
  intro Empty. intros * Ready Ow Fit. intros * Earlier Inputs Builder Kind.
  destruct (builder_image_at Empty _ _ Ready Ow Fit _ _ _ _ _ Earlier Inputs Builder Kind)
    as [(pre & x & post & Cut & Start & Path & Stored) Fresh].
  split;[|exact Fresh].
  exact (rows_at_image Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ _
    Start Path ltac:(rewrite Cut,length_app;lia) Stored
    (proj1 (proj2 (builder_field _ _ _ _ _ _ Ready Ow Fit Earlier Builder)))).
Qed.

Lemma physical_rows : empty_at_launch -> forall i sigma n,
  ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall R s p T rs,
  indexed_history i sigma n R s p T rs \/ typed_history i sigma n R s p T rs ->
  exists slot tag t g, addresses R p = Some slot /\
    table_in (store R) slot tag t /\ map_at T (rows t) g s p /\ rows t = rs.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs R s p T rs [Index|Typed].
  - destruct (indexed_table Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ Index)
      as (slot & tag & t & keys & g & Addr & Table & _ & Map & Rows).
    exists slot,tag,t,g. exact (conj Addr (conj Table (conj Map Rows))).
  - exact (typed_table Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ Typed).
Qed.

Lemma use_typed_rows : empty_at_launch -> forall i sigma n,
  ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall R s p T rs cmd, (indexed_history i sigma n R s p T rs \/ typed_history i sigma n R s p T rs) ->
  uses_typed s cmd p T rs -> local_attachment i R cmd s.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs R s p T rs cmd History Use.
  destruct (physical_rows Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ History)
    as (slot & tag & t & g & Addr & Table & Map & <-).
  destruct s as [M c].
  destruct Use as [(-> & Obj & Bound & dt & key & k & -> & Rows & Keys & Good)|
    (-> & names & addr & w & sign & v & Rows & Keys & Get & Good & [(k & ->)|
      (a & idx & ix & fields & k & -> & -> & Builder & Index & Fits & Bound)])];intros _ _ _ _.
  - destruct (proj2 (proj2 (proj2 Table))) as [Height Balance].
    exact (AtDivision _ _ _ _ slot tag t dt key p g k Addr Table
      (compared_depth t Height Balance Bound) Rows Keys Good Map Obj).
  - refine (AtTypedFind _ _ _ _ T_variables plain_shown (rows t) slot tag t w sign v p addr g k
      Addr eq_refl eq_refl Table (proj2 (shown_plain _ _ _) eq_refl) _ Good Get Map).
    exists (map key_of names). rewrite Rows. exact (conj (NativeKernelLinearValues.var_rows_keys _) Keys).
  - refine (AtVariable _ _ _ _ a slot tag t addr idx ix w sign v 0 fields k Addr Table
      (map_fetch _ _ _ _ _ Map) Builder Get Index Fits _ Good).
    exists names. split;[exact Rows|]. split;[exact Keys|]. now rewrite Z.add_0_r.
Qed.

Lemma use_typed : empty_at_launch -> forall i sigma n,
  ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall R s p T rs cmd, typed_history i sigma n R s p T rs ->
  uses_typed s cmd p T rs -> local_attachment i R cmd s.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs R s p T rs cmd History.
  exact (use_typed_rows Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ cmd (or_intror History)).
Qed.

Lemma query_visible : forall i sigma pi tau K s p j k,
  ready i -> past_to i sigma pi (tau,Running (Invoke j [RLoc p] k) K s) ->
  j = 132%positive \/ j = 133%positive \/ j = 134%positive ->
  exists v, fetch (memory s) p = Some v.
Proof.
  intros * Ready Past Id. pose proof (admitted_entry _ _ _ _ _ _ _ _ _ Past) as Entry.
  assert (Get : exists f, NativeUnrRun.kernel_enter j [RLoc p] = Load p f).
  { destruct Id as [->|[->| ->]].
    all: let num := match goal with |- context[NativeUnrRun.kernel_enter ?id _] => id end in
         let u := eval vm_compute in (NativeUnrMarks.table_at NativeUnrRun.kernel_marks num) in
         lazymatch u with Some ?m => rewrite (NativeUnrRun.kernel_tabled num m _ eq_refl) end;
         eexists;reflexivity. }
  destruct Get as [f Eq]. rewrite Eq in Entry.
  destruct (reached_read _ _ _ _ _ _ _ _ Ready Entry) as (v & Fetch & _). now exists v.
Qed.

Lemma observed_visible : forall i sigma pi tau K s cmd p,
  ready i -> past_to i sigma pi (tau,Running cmd K s) ->
  observed_receiver s cmd = Some p ->
  exists v, fetch (memory s) p = Some v.
Proof.
  intros * Ready Past Hit.
  unfold observed_receiver in Hit. destruct cmd;try discriminate.
  destruct args as [|[v|x|x] [|a rest]];try discriminate.
  - destruct (Pos.eqb i0 123 || Pos.eqb i0 125);[|discriminate].
    unfold indexed_receiver in Hit. destruct v;try discriminate.
    match type of Hit with context[match ?l with Place _ _ _ => _ end] =>
      destruct l as [idx [g|] trail];[|discriminate] end.
    match type of Hit with context[fetch _ ?l] =>
      destruct (fetch (memory s) l) as [v|] eqn:Read;[|discriminate] end.
    injection Hit as <-.
    unfold fetch,NativeUnrSource.row_at,stamped in Read |- *.
    cbn [current root version NativeCxxValue.path] in Read |- *.
    destruct (lookup idx (memory s));[|discriminate].
    destruct (Nat.eqb _ _) in Read;[|discriminate].
    rewrite NativeCxxLogic.path_get_app in Read.
    destruct (path_get trail _) eqn:Visible;[now eexists|discriminate].
  - destruct (Pos.eqb i0 124) eqn:Arrow.
    + apply Pos.eqb_eq in Arrow. subst i0.
      unfold arrow_receiver in Hit.
      destruct (fetch (memory s) x) as [v|] eqn:It;[|discriminate].
      destruct v;try discriminate.
      match type of It with _ = Some (VIter ?l _) =>
        destruct l as [a [g|] trail];[|discriminate] end.
      match type of Hit with context[k ?e] => destruct (k e) eqn:Next;try discriminate end.
      destruct (NativeKernelObjectMatch.place_dec _ _) as [Eq|];[|discriminate].
      injection Hit as <-.
      destruct (arrow_read _ _ _ _ _ _ _ (Place a None trail) g _ _ Ready Past It) as [v Read].
      unfold fetch,stamped in Read |- *. cbn [root version current NativeCxxValue.path] in Read |- *.
      destruct (lookup a (memory s));[|discriminate].
      destruct (Nat.eqb _ _) in Read;[now exists v|discriminate].
    + destruct (Pos.eqb i0 132 || Pos.eqb i0 133 || Pos.eqb i0 134) eqn:Query;[|discriminate].
      rewrite !orb_true_iff,!Pos.eqb_eq in Query. injection Hit as <-.
      exact (query_visible _ _ _ _ _ _ _ _ _ Ready Past ltac:(tauto)).
Qed.

Lemma cache_visible : forall i sigma pi tau K s cmd a,
  ready i -> past_to i sigma pi (tau,Running cmd K s) ->
  uses_cache s cmd a -> In a (map fst (memory s)).
Proof.
  intros * Ready Past Use.
  assert (Seen : forall p v, fetch (memory s) p = Some v -> root p = a -> In a (map fst (memory s))).
  { intros p v Get Root. unfold fetch in Get. rewrite Root in Get.
    destruct (lookup a (memory s)) as [c|] eqn:Here;[|discriminate].
    exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Here)). }
  destruct Use as [Read|[(idx & w & sign & v & k & -> & _)|(g & j & k & ret & Load & ->)]].
  - destruct (observed_visible _ _ _ _ _ _ _ _ Ready Past Read) as [v Fetch].
    exact (Seen _ _ Fetch eq_refl).
  - destruct (searched_map _ _ _ _ _ _ _ _ _ _ _ Ready Past (or_introl eq_refl) I)
      as (order & ty & val & rs & Fetch).
    exact (Seen _ _ Fetch eq_refl).
  - destruct (Load (NativeUnrSource.row_at (stamped g (field a F_values_)) j)) as (next & Eq & _).
    rewrite Eq in Past. destruct (reached_read _ _ _ _ _ _ _ _ Ready Past) as (v & Fetch & _).
    exact (Seen _ _ Fetch eq_refl).
Qed.

Definition builder_use i sigma n R cmd s :=
  exists es z a f, let p := field a f in
    List.length es = n /\ fst (fst z) = R /\
    (builder_lifetime i sigma es z s a \/ declaration_path i sigma es z s a) /\
    (~ field_write i sigma n z a f \/ ~ targeted i sigma n z a f \/ untouched_since i sigma n z a f) /\
    ((other_table f \/ f = F_values_) /\ observed_receiver s cmd = Some p \/
     other_table f /\ exists T rs, fetch (memory s) p = Some (map_value T rs) /\
       (uses_index s cmd p T rs \/ uses_typed s cmd p T rs)).

Lemma outside_load : forall i sigma n R q k s,
  builder_use i sigma n R (Load q k) s -> False.
Proof.
  intros * (es & z & a & f & _ & _ & _ & _ & [[_ Read]|[_ (T & rs & Get & Call)]]);
    [discriminate|].
  destruct Call as [[[Ord [Key (p & ix & Lookup & Bound & [(r & E)|[_ (id & args & r & raw & x & E & _)]] )]]|
    [_ [_ (p & ix & r & seq & E & _)]]]|[[_ [_ [_ (dt & key & r & E & _)]]]|
     [_ (names & addr & w & sign & v & _ & _ & _ & _ & [(r & E)|(a' & idx & ix & fields & r & _ & E & _)])]]];
    discriminate.
Qed.

Lemma use_builder : empty_at_launch -> forall i sigma n,
  ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall pi tau K R s cmd, past_to i sigma pi (tau,Running cmd K s) ->
  builder_use i sigma n R cmd s -> local_attachment i R cmd s.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs pi tau K R s cmd Past At.
  enough (Prove : NativeUnrBufferDefinitions.checking i -> local_attachment i R cmd s).
  { destruct cmd;try exact I.
    - exact (False_rect _ (outside_load _ _ _ _ _ _ _ At)).
    - intros Mark Check. exact (Prove Check Mark Check). }
  intro Check. destruct At as (es & z & a & f & <- & <- & Start & Writes & Use).
  assert (Visible : exists v, fetch (memory s) (field a f) = Some v).
  { destruct Use as [[_ Read]|[_ (T & rs & Get & _)]].
    - exact (observed_visible _ _ _ _ _ _ _ _ Ready Past Read).
    - eexists;exact Get. }
  destruct Visible as (v & Read).
  assert (Life : builder_lifetime i sigma es z s a).
  { destruct Start as [Given|Path];[exact Given|].
    apply (lifetime_at_call _ _ _ _ _ _ Ready Ow Fit Earlier). split;[exact Path|].
    unfold fetch in Read. change (root (field a f)) with a in Read.
    destruct (lookup a (memory s)) as [cell|] eqn:Here;[|discriminate].
    exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Here)). }
  assert (Safe : protected_at i sigma es z s a f).
  { destruct Writes as [Apart|[Away|Guard]];[now left| |].
    2: { left. exact (untouched_field _ _ _ Ready Ow Fit Earlier _ _ _ Guard). }
    right.
    exact (conj Check (conj (ex_intro _ f (ex_intro _ v Read)) Away)). }
  clear Read v Check.
  destruct Use as [[[Field|Eq] Read]|[Field Call]].
  2: { subst f. apply (use_cache Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ a Past).
       - apply (cache_from_builder Empty _ _ _ Ready Ow Fit Earlier Inputs).
         right. exists es,z. exact (conj eq_refl (conj eq_refl (conj (or_introl Life) Safe))).
       - now left. }
  all: destruct (proj1 (builder_rows Empty _ _ Ready Ow Fit _ _ _ _ _ Earlier Inputs Life Field))
    as [(T & rs & Origin)|Bad].
  all: try solve [exfalso;exact (preserved_field _ _ _ _ _ _ _ Ready Ow Fit Earlier Life Safe Bad)].
  all: assert (History : indexed_history i sigma (List.length es) (fst (fst z)) s (field a f) T rs \/
       typed_history i sigma (List.length es) (fst (fst z)) s (field a f) T rs)
    by (destruct Origin as [Index|[_ Typed]];[now left|now right]).
  - destruct (physical_rows Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ History)
      as (slot & tag & t & g & Addr & Table & Map & <-).
    assert (Size : read_size (fst (fst z)) (memory s) (next s) (field a f)).
    { destruct s. exists T,(rows t),g,slot,tag,t. exact (conj Addr (conj Map (conj Table (eq_sym (cells_length t))))). }
    pose proof (observed_link _ _ _ _ _ _ _ _ _ Ready Past Read Size) as Link.
    destruct cmd;try discriminate Read. intros _ _ _ _. exact Link.
  - destruct Call as (U & rows & Get & Call).
    assert (Match : fetch (memory s) (field a f) = Some (map_value T rs))
      by (destruct History as [H|H];exact (proj1 H)).
    rewrite Get in Match. destruct T as [kt vt ord], U as [kt' vt' ord'].
    unfold map_value in Match. cbn [i_order i_key i_value] in Match.
    injection Match as -> -> -> ->.
    destruct Call as [Index|Typed].
    + destruct Origin as [Known|[Order _]].
      * exact (use_index Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ Known (or_introl Index)).
      * exfalso. apply Order. destruct Index as [[Eq _]|[Eq _]];[exact Eq|now rewrite Eq].
    + exact (use_typed_rows Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ History Typed).
Qed.

Definition row_origin i sigma n R cmd s :=
  (local_attachment i R cmd s \/ exists a, cache_access i sigma n R s a /\ uses_cache s cmd a) \/
  (exists p T rs, indexed_history i sigma n R s p T rs /\
    (uses_index s cmd p T rs \/ adjusting s cmd p T rs)) \/
  saving_value i sigma n R s cmd \/ copying_terms i sigma n R s cmd \/
  (exists p T rs, typed_history i sigma n R s p T rs /\ uses_typed s cmd p T rs) \/
  builder_use i sigma n R cmd s \/
  (exists p, observed_receiver s cmd = Some p /\
    (after_read i sigma n R s p \/ exists l T rs, same_place l p = true /\
      (indexed_history i sigma n R s l T rs \/ typed_history i sigma n R s l T rs))).

Definition row_origins := first_with row_origin.

Lemma receive_row : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
    earlier i sigma n -> receivers_before i sigma n ->
    forall pi tau K R s cmd, past_to i sigma pi (tau,Running cmd K s) ->
    row_origin i sigma n R cmd s -> local_attachment i R cmd s.
Proof.
  intro Empty.
  intros i sigma n Ready Ow Fit Earlier Inputs pi tau K R s cmd Past
    [Known|[(p & T & rs & Hist & Use)|[Save|[Copy|[(p & T & rs & Hist & Use)|[Build|(p & Read & Source)]]]]]].
  - destruct Known as [Done|(a & Contents & Use)];[exact Done|].
    exact (use_cache Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ _ Past
      (cache_from_access Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ Contents
        (cache_visible _ _ _ _ _ _ _ _ Ready Past Use)) Use).
  - exact (use_index Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ Hist Use).
  - exact (save_at_receiver Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ Save).
  - exact (copy_at_receiver Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ Copy).
  - exact (use_typed Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ Hist Use).
  - exact (use_builder Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ Past Build).
  - assert (Size : read_size R (memory s) (next s) p).
    { destruct (observed_visible _ _ _ _ _ _ _ _ Ready Past Read) as [v Visible].
      destruct Source as [Again|(l & T & rs & Same & Hist)].
      { exact (known_size Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _
          (reobserved Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ Again Visible)). }
      refine (read_size_same _ _ _ _ _ Same _ Visible).
      destruct (physical_rows Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ Hist)
        as (slot & tag & t & g & Addr & Table & Map & <-).
      destruct s. exists T,(rows t),g,slot,tag,t. exact (conj Addr (conj Map (conj Table (eq_sym (cells_length t))))). }
    pose proof (observed_link _ _ _ _ _ _ _ _ _ Ready Past Read Size) as Link.
    destruct cmd;try discriminate Read. intros _ _ _ _. exact Link.
Qed.

Theorem table_refined_from_rows : row_origins -> m7 host.
Proof.
  intro Sites. apply NativeUnrTableCacheTag.table_refined_from_ownership.
  pose proof NativeUnrTableCacheTag.launched_cache as Empty.
  exact (attached_from_cases _ Empty (receive_row Empty) Sites).
Qed.
