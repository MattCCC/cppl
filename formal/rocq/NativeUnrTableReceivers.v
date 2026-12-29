From Stdlib Require Import List String Bool ZArith Arith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelOrderedTable
  NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeUnrTarget
  NativeUnrLibrary NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers
  NativeUnrPlatforms NativeUnrScope NativeUnrBufferMachine NativeUnrTableStored NativeUnrTableMachine
  NativeUnrTableProjection NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableLoan
  NativeUnrTableSites NativeUnrTableSearch NativeUnrTableAgreement NativeUnrTableLogic NativeUnrTableTree
  NativeUnrTableSubtractCalls NativeUnrTableSubtractBridge NativeUnrTableSubtractDispatch NativeUnrTableRangeSteps
  NativeUnrTableCoefficients NativeKernelCertificate NativeArithmeticCertificate Certificate
  NativeUnrTableIterators NativeUnrTableNaturalInsert NativeUnrTableCompared
  NativeUnrTableRegistrationNext NativeUnrTableRegistrationFlow NativeUnrTablePathMove
  NativeUnrTablePathFind NativeUnrTableValuesDispatch
  NativeUnrTableStorage NativeUnrTableRouting NativeUnrTableChecking NativeUnrTableDonors NativeUnrTableAllocation
  NativeUnrTableInput.
From CppL Require NativeUnrTableCallbacks NativeUnrBufferSource NativeUnrTableSubtractLoop NativeCxxLogic NativeUnrTableBirth
  NativeUnrBufferClosed NativeUnrBufferJoin NativeUnrBufferDefinitions NativeUnrAnswering
  NativeKernelLinear NativeKernelLinearValues NativeUnrTablePathCoverage NativeUnrTableBorrowers.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,H.PRunning cmd K own h)) : B.point).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).

Module F := NativeUnrTableSubtractLoop.
Module V := NativeKernelLinearValues.
Local Abbreviation stored R M c D m :=
  (HStore (State [] c) (State M c) (State D m) (calls R) (claims R)).
Local Abbreviation link R p slot := (addresses R p = Some slot).
Local Abbreviation within := NativeCxxLogic.below.
(* Pure facts at the receiver. Neither a client step nor a successful
   return of the member occurs in these premises. *)
Inductive linked (R : heap) (M : NativeCxxLogic.heap) (c : nat) (D : NativeCxxLogic.heap)
  : command -> Prop :=
| AtQuery : forall T rs g p id t slot tag k,
    link R p slot -> (id = 132%positive \/ id = 133%positive \/ id = 134%positive) ->
    List.length rs = List.length (cells t) -> map_at T rs g (State M c) p ->
    table_in D slot tag t -> linked R M c D (Invoke id [RLoc p] k)
| AtCursor : forall T rs g p id t slot tag k x index,
    link R p slot -> (id = 123%positive \/ id = 124%positive \/ id = 125%positive) ->
    version p = None -> List.length rs = List.length (cells t) -> map_at T rs g (State M c) p ->
    table_in D slot tag t -> index < List.length rs ->
    (id = 124%positive -> fetch M x = Some (VIter (stamped g p) index)) ->
    linked R M c D (Invoke id [iterator_arg id x (stamped g p) index] k)
| AtNumericFind : forall T g p q v t keys slot tag k,
    link R p slot -> i_order T = None -> i_key T = RInt (KU 32) ->
    table_in D slot tag t -> keyed_by t keys ->
    map_at T (rows t) g (State M c) p -> fetch M q = Some (V_index v) -> fits_index v ->
    linked R M c D (Invoke 135 [RLoc p; RLoc q] k)
| AtTypedFind : forall T same rs slot tag t w sign v p n g k,
    link R p slot -> i_order T = Some C_TypedTermOrder -> i_key T = RClass C_TypedTerm ->
    table_in D slot tag t -> shown same D t rs ->
    (exists keys, map fst rs = map V.enc_key keys /\ every V.key_fits keys) ->
    V.key_fits (w,sign,v) -> fetch M (at_cell n) = Some (enc_typed w sign v) ->
    map_at T rs g (State M c) p ->
    linked R M c D (Invoke 135 [RLoc p;RLoc (at_cell n)] k)
| AtNumericInsert : forall T slot tag t keys g p q ix id args raw x k,
    link R p slot -> i_order T = None -> i_key T = RInt (KU 32) ->
    table_in D slot tag t -> keyed_by t keys ->
    map_at T (rows t) g (State M c) p -> own_object p ->
    fetch M q = Some (V_index ix) -> fits_index ix ->
    insert_arguments T M id args raw x ->
    coerce kernel_layout conversion_depth (i_value T) raw = Some x ->
    linked R M c D (Invoke id (inserting p q args) k)
| AtDivision : forall slot tag t dt key p g k,
    link R p slot -> table_in D slot tag t -> (depth t < 2 ^ 28)%Z ->
    rows t = map division_row dt -> every V.key_fits dt -> V.key_fits key ->
    map_at T_divisions (rows t) g (State M c) p -> own_object p ->
    linked R M c D (Invoke 136 (division_args p key) k)
| AtVariable : forall a slot tag t addr idx ix w sign v budget fields k,
    link R (vars a) slot -> table_in D slot tag t ->
    fetch M (vars a) = Some (map_value T_variables (rows t)) ->
    fetch M (at_cell a) = Some (VObj C_Builder fields) ->
    fetch M (at_cell addr) = Some (enc_typed w sign v) ->
    fetch M (at_cell idx) = Some (V_index ix) -> fits_index ix ->
    variable_budget t budget -> V.key_fits (w,sign,v) ->
    linked R M c D (Invoke 137 [RLoc (vars a);RMove (at_cell addr);RLoc (at_cell idx)] k)
| AtValue : forall a ds L G budget st rs slot tag t w sign v addr idx g x te seq limit k q tg,
    link R (values_field a) slot -> link R (NativeCxxValue.member (at_cell idx) F_terms) q ->
    table_in D q tg te ->
    NativeKernelLinear.builder_at M a ds L G budget st ->
    NativeUnrTablePathCoverage.cache_room limit st -> (Z.of_nat limit <= 3 * 2 ^ 63)%Z ->
    table_in D slot tag t -> values_kept D t rs ->
    map_at T_values rs g (State M c) (values_field a) ->
    V.key_fits (w,sign,v) -> fetch M (at_cell addr) = Some (enc_typed w sign v) ->
    fetch M (at_cell idx) = Some (enc_expression seq x) -> holds_terms D te seq ->
    linked R M c D (Invoke 137 [RLoc (values_field a);RLoc (at_cell addr);RLoc (at_cell idx)] k)
| AtErase : forall slot tag t keys g p q ix seq k,
    link R p slot -> table_in D slot tag t -> keyed_by t keys ->
    map_at T_terms (rows t) g (State M c) p -> own_object p ->
    fetch M q = Some (V_index ix) -> fits_index ix -> rows t = enc_terms seq ->
    linked R M c D (Invoke 139 [RLoc p;RLoc q] k)
| AtAddition : forall slot tag t keys g seq a env q s kind cur ret v y acc,
    let p := at_cell a in let scope := with_scaled env s in
    let cont := after_coefficient kind cur scope (fun _ => done CNext) ret in
    link R p slot -> table_in D slot tag t -> keyed_by t keys ->
    map_at T_terms (rows t) g (State M c) p -> rows t = enc_terms seq -> tabulates seq acc ->
    coefficient_bindings scope p q -> assoc "std::unexpected" env = None -> root s <> a ->
    fetch M q = Some (V_index v) -> fits_index v ->
    fetch M s = Some (V_wide y) -> NativeKernelObjects.fits_wide y ->
    linked R M c D (Invoke 138 [RLoc p;RLoc q] cont)
| AtSubtraction : forall slot tag t keys g seq a env donor kind cur ret v y,
    let p := F.result_terms a in let q := F.variable_field donor in
    let cont := F.after_subscript a env donor kind cur ret in
    link R p slot -> table_in D slot tag t -> keyed_by t keys ->
    map_at T_terms (rows t) g (State M c) p ->
    rows t = enc_terms seq -> root donor <> a -> fetch M donor = Some (VPair (V_index v) (V_wide y)) ->
    fits_index v -> NativeKernelObjects.fits_wide y ->
    linked R M c D (Invoke 138 [RLoc p;RLoc q] cont).

Local Abbreviation site_of R p slot L D m :=
  (Site p slot L (State D m) (calls R) (claims R)).

Theorem dispatch_linked : forall i init old R sigma own h K M c D m cmd,
  let start := (sigma,Running cmd K (State M c)) in
  let here := at_host i sigma own h cmd K in
  ready i -> reaches drawing reply event count (stepping i) old (begun i init) start ->
  B.observes i here start -> space R = State D m -> within m D ->
  linked R M c D cmd -> served i R here start.
Proof.
  intros i init old R sigma own h K M c D m cmd start here Ready Past View Mem Small Link.
  assert (Client : B.client_at i here start).
  { destruct View as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  pose proof (NativeUnrTableBirth.running_below _ _ _ _ _ _ _ _ Client) as Low.
  assert (Same : src own h = State M c).
  { destruct Client as [[_ See] _]. cbn [here start snd] in See. inversion See. reflexivity. }
  unfold here,start in *. clear here start.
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
  - exists (site_of R p slot (src own h) D m). split.
    + destruct Id as [-> | [-> | ->]];cbn [locate snd target locals];now rewrite Addr,Mem.
    + split;[|intros Test;destruct Id as [-> | [-> | ->]];discriminate].
      apply P.immediate;[destruct Id as [-> | [-> | ->]];reflexivity|].
      exact (A.query_progress i sigma T rs g p M c id t slot tag (src own h) D m (calls R)
        (claims R) k K own h Id Size Map Table View).
  - assert (Unstamp : Place (root p) None (NativeCxxValue.path p) = p).
    { destruct p;cbn in Plain;now subst. }
    rewrite Size in Valid. apply (proj2 (nth_error_Some _ _)) in Valid.
    destruct (nth_error (cells t) index) as [node|] eqn:Nth;[|contradiction].
    exists (site_of R p slot (src own h) D m). split.
    + destruct Id as [-> | [-> | ->]];cbn [locate snd target locals iterator_arg Pos.eqb].
      all: try rewrite Same;cbn [memory];try rewrite (It eq_refl).
      all: cbn [owner_at stamped root NativeCxxValue.path];now rewrite Unstamp,Addr,Mem.
    + split;[|intros Test;destruct Id as [-> | [-> | ->]];discriminate].
      apply P.immediate;[destruct Id as [-> | [-> | ->]];reflexivity|].
      exact (A.iterator_progress i sigma T rs g p M c id t slot tag (src own h) D m (calls R)
        (claims R) k K own h x index node Id Size Map Small Table Nth It View).
  - exists (site_of R p slot (src own h) D m). split.
    + cbn [locate snd target locals]. now rewrite Addr,Mem.
    + split;[|intros Test;discriminate]. apply P.immediate;[reflexivity|].
      exact (A.natural_progress i sigma T g p M c q v t keys slot tag (src own h) D m (calls R)
        (claims R) k K own h Order Key Table Keys Small Low Map Got Fit View).
  - exists (site_of R p slot (src own h) D m). split.
    + cbn [locate snd target locals]. now rewrite Addr,Mem.
    + split;[|intros Test;discriminate]. apply P.immediate;[reflexivity|].
      exact (A.typed_progress i T same rs (src own h) M c D m (calls R) (claims R)
        slot tag t w sign v p n g sigma own h k K Order Key Table Shown Keys Fit Got Map View).
  - pose proof (map_fetch _ _ _ _ _ Map) as At. cbn [memory] in At.
    assert (Table : natural_table T (stored R M c D m) slot tag t keys)
      by exact (conj Order (conj Key (conj Tabled (conj Keys Small)))).
    exists (site_of R p slot (State M c) D m). split.
    + destruct Args;cbn [inserting locate snd target locals];rewrite Same,Addr,Mem;try reflexivity.
      destruct a as [a [v|] [|j rest]];try reflexivity.
      cbn [memory]. rewrite At. unfold map_value. now rewrite Order.
    + split;[|intros Test;destruct Args;discriminate].
      apply P.immediate.
      * exact (eq_trans (P.put_mode i sigma own h k K M c id p (RLoc q :: args) T (rows t) View At)
          ltac:(rewrite Order;destruct (Pos.eqb id 136 || Pos.eqb id 137);reflexivity)).
      * exact (A.insert_progress i (State M c) T sigma own h k K M c D m (calls R)
          (claims R) slot tag t keys g p q ix id args raw x Table Map Object Got Fit Args Coerce View).
  - exists (site_of R p slot (State M c) D m). split.
    + cbn [division_args locate snd target locals]. now rewrite Addr,Mem,Same.
    + split;[|intros Test;discriminate].
      exact (P.division_progress i M c D m (calls R) (claims R) slot tag t dt key M c p g
        sigma k K own h init old Ready View Past Table Small Depth Rows Keys Fit Map Object).
  - assert (Table : variable_link a M D m slot tag t) by exact (conj Tabled (conj Small Read)).
    exists (site_of R (vars a) slot (src own h) D m). split.
    + cbn [locate snd target locals]. now rewrite Addr,Mem.
    + split;[|intros Test;discriminate].
      exact (P.variables_progress i sigma own h k K M c a (src own h) D m (calls R) (claims R)
        slot tag t addr idx ix w sign v budget fields init old Ready View Past Table Obj Key Index Fit Limit Valid).
  - exists (site_of R (values_field a) slot (State (expression_locals M idx te x) c) D m). split.
    + cbn [locate snd target locals at_cell]. rewrite Same,Addr,Mem.
      pose proof (map_fetch _ _ _ _ _ Map) as At. cbn [memory] in At |- *.
      rewrite At. cbn [map_value T_values i_order i_key i_value].
      rewrite Terms,Expr. cbn [enc_expression]. now rewrite (read_table_exact _ _ _ _ Physical).
    + split;[|intros Test;discriminate].
      exact (P.values_progress i a ds L G budget st rs M c D m (calls R) (claims R) slot tag t
        w sign v addr idx g x te seq sigma own h k K limit init old Builder Room Bound Table Kept
        Map Small Fit Key Expr Held Ready View Past).
  - apply (NativeUnrTableBorrowers.term_served i R sigma own h k K M c D m slot tag t keys g p q ix true
      Addr Mem (conj eq_refl (conj eq_refl (conj Tabled (conj Keys Small)))) Map Object Got Fit (fun _ => terms_inert (actual i) t seq Rows) View).
    intros Test. discriminate.
  - exact (NativeUnrTableBorrowers.addition_served i R sigma own h K M c D m slot tag t keys g seq
      a env q s kind cur ret v y acc Addr Mem (conj eq_refl (conj eq_refl (conj Tabled (conj Keys Small)))) Map Rows Tab Bind Std Other Got Fit Scaled FitY View).
  - exact (NativeUnrTableBorrowers.subtraction_served i R sigma own h K M c D m slot tag t keys g seq
      a env donor kind cur ret v y Addr Mem (conj eq_refl (conj eq_refl (conj Tabled (conj Keys Small)))) Map Rows Other Pair Fit FitY View).
Qed.
Local Abbreviation reached i pi sigma d :=
  (reaches drawing reply event count (stepping i) pi (begun i sigma) d).

(* Simulation of the already taken prefix only needs member dispatch.
   Allocation progress is needed at a stop, so the load that precedes a
   copy has a source observation independently of the copy obligation. *)
Lemma observed_prefix : member_sites -> forall i sigma es r v, ready i -> owed i -> fit (environment i) ->
  walk point event stepP (initial i sigma) es (r,v) ->
  exists pi d, reached i pi sigma d /\ P.observes i v d.
Proof.
  intros Sites i sigma es r v Ready Ow Fit Run.
  set (entry := initial i sigma).
  assert (To : forall y fs z, walk point event stepP y fs z ->
      gets point event stepP entry y -> gets point event stepP entry z).
  { intros * Path. induction Path as [y|y e w tail z Step Rest IH];intro Start.
    - exact Start.
    - apply IH. econstructor;[exact Start|exact Step]. }
  destruct (gets_run _ _ _ _ _ (To _ _ _ Run (Got _ _ _ _))) as (k & Nth).
  unshelve epose proof (NativeUnrAdaptive.prefix drawing reply event count (stepping i)
    (NativeUnrAnswering.amiss NativeUnrBufferJoin.strays) point event stepP
    (fun y => P.observes i (snd y)) clock policy below reflects
    (NativeUnrAnswering.local NativeUnrBufferJoin.strays i)
    (fun y => P.on_time i (snd y)) entry (begun i sigma) _ _ _ k)
    as PrefixOk.
  - intros pi before [u a] d e [t w] Prefix Reach Seen Step.
    apply (simulated i u a d e t w Seen Step).
    exact (dispatch_checks Sites i sigma Ready pi before u a d Prefix Reach Seen).
  - apply P.first;assumption.
  - intros pi d Reach [Lost|Bad].
    + exact (proj2 (call_paces i sigma Ready pi) d Reach Lost).
    + exact (NativeUnrBufferClosed.buffer_stays i sigma pi d Ready Reach Bad).
  - destruct PrefixOk as (_ & (d & View & Past) & _). rewrite Nth in View. eexists. exists d. exact (conj Past View).
Qed.
Definition attached i R cmd s :=
  match cmd with
  | Invoke id _ _ =>
      table_member id = true -> NativeUnrBufferDefinitions.checking i ->
      linked R (memory s) (next s) (memory (space R)) cmd
  | Load q f => forall z l x ds k,
      fetch (memory s) q = Some z -> expression_load q z = Some (l,x) ->
      f z = Acquire ds k -> own_copy R s l x ds
  | _ => True
  end.

Definition receivers := forall i sigma, ready i ->
  forall pi es r b site u tau cmd K own h,
  let p := at_host i tau own h cmd K in
  let d := (tau,Running cmd K (src own h)) in
  walk point event stepP (initial i sigma) es (r,(A.Point (b,AtClient site p) p [] u,0)) ->
  reached i pi sigma d -> B.observes i p d -> attached i (fst r) cmd (src own h).

Lemma running_source : forall i tau own h cmd K d,
  B.observes i (at_host i tau own h cmd K) d -> d = (tau,Running cmd K (src own h)).
Proof.
  intros * (_ & _ & _ & [Pick Seen] & _). destruct d. cbn [fst snd] in Pick,Seen.
  subst. inversion Seen. reflexivity.
Qed.

Theorem receiver_members : receivers -> member_sites.
Proof.
  intros All i sigma Ready Check pi es r d b s u tau j args k K own h p Id Run Past View.
  pose proof (running_source _ _ _ _ _ _ _ View) as Eq. subst d.
  pose proof (All i sigma Ready pi es r b s u tau (Invoke j args k) K own h
    Run Past View Id Check) as Link.
  destruct (src own h) as [M c] eqn:Client.
  pose proof (proj2 (numbered_run _ _ _ _ _ Run)) as Small.
  destruct (space (fst r)) as [D m] eqn:Heap.
  cbn [memory next] in Link.
  exact (dispatch_linked i sigma pi (fst r) tau own h K M c D m _ Ready Past View Heap Small Link).
Qed.
Theorem receiver_loads : receivers -> loaded_owners.
Proof.
  intros All i sigma Ready pi es r d b s a rs u n tau q f K own h z l x ds k E state
    Run Read Value Call Past (_ & Ow & Fit & _).
  destruct (observed_prefix (receiver_members All) i sigma _ _ _ Ready Ow Fit Run)
    as (prior & before & Reach & View).
  set (p := at_host i tau own h (Load q f) K) in *.
  destruct n as [|n].
  - change (B.observes i a before /\ a = p /\ rs = []) in View.
    destruct View as [Base [-> ->]].
    pose proof (running_source _ _ _ _ _ _ _ Base) as Eq. subst before.
    exact (All i sigma Ready prior es r b s u tau (Load q f) K own h Run Reach Base
      z l x ds k Read Value Call).
  - change (a = p /\ P.pending i p (S n) before) in View.
    destruct (P.pending_tick _ _ _ _ (proj2 View)) as (w & Tick & _).
    apply non_table_step_exact in Tick. destruct Tick as [_ Step].
    change (B.stepP (E,(tau,H.PRunning (Load q f) K own h)) = Some (NativeUnrTarget.Tick,w)) in Step.
    destruct (read_step E tau q f K own h z l x Read Value) as [Ok|Faulted];
      [rewrite Ok in Step|rewrite Faulted in Step];discriminate.
Qed.

(* Eliminate malformed calls and parameter payloads before looking for a
   physical owner. The reverse implication keeps the original obligation
   available verbatim for constructions that already know the owner. *)
Definition local_attachment i R cmd s :=
  match cmd with
  | Invoke id args _ =>
      table_member id = true -> NativeUnrBufferDefinitions.checking i ->
      operands id args -> search_receiver i s id args ->
      linked R (memory s) (next s) (memory (space R)) cmd
  | Load q f => forall z l x ds k,
      fetch (memory s) q = Some z -> expression_load q z = Some (l,x) ->
      f z = Acquire ds k ->
      (NativeUnrBufferDefinitions.checking i -> ~ NativeUnrBufferCountOrigin.argument_slot i q) ->
      own_copy R s l x ds
  | _ => True
  end.

Theorem receiver_cases : receivers <->
  forall i sigma, ready i -> forall pi es r b site u tau cmd K own h,
  let p := at_host i tau own h cmd K in
  let d := (tau,Running cmd K (src own h)) in
  walk point event stepP (initial i sigma) es (r,(A.Point (b,AtClient site p) p [] u,0)) ->
  reached i pi sigma d -> B.observes i p d ->
  local_attachment i (fst r) cmd (src own h).
Proof.
  split;intros All i sigma Ready pi es r b site u tau cmd K own h p d Run Past View.
  - pose proof (All _ _ Ready _ _ _ _ _ _ _ _ _ _ _ Run Past View) as AllAt.
    destruct cmd;try exact I.
    + intros z l x ds cont Read Value Call _. exact (AllAt z l x ds cont Read Value Call).
    + intros Mark Check _ _. exact (AllAt Mark Check).
  - pose proof (All _ _ Ready _ _ _ _ _ _ _ _ _ _ _ Run Past View) as Here.
    destruct cmd;try exact I.
    + intros z l x ds cont Read Value Call. apply (Here z l x ds cont Read Value Call).
      intro Check. exact (no_input_copy _ _ _ _ _ _ _ _ _ _ Check View Read Value).
    + intros Mark Check.
      destruct (receiver_input _ _ _ _ _ _ _ _ _ _ Ready Past View Mark Check) as [Form Search].
      exact (Here Mark Check Form Search).
Qed.

Theorem from_receivers : receivers -> m7 host.
Proof.
  intro Sites. exact (from_owners (receiver_members Sites) (receiver_loads Sites)).
Qed.
