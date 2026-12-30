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
  NativeUnrTableSubtractReference NativeUnrTableSubtractText NativeUnrTableInitialBuilder
  NativeUnrTableConstraintReturn NativeUnrTableArguments NativeUnrTableCacheMiss.
From CppL Require Import NativeUnrTableAddressPath NativeUnrBufferJoin NativeUnrBufferStoreSites
  NativeUnrTableBuilderFrame NativeUnrTableSumCalls NativeUnrTableBirth.
From CppL Require NativeCxxHeapLogic NativeUnrBufferEvidence NativeUnrTableBuilder NativeUnrOpaque
  NativeUnrTableCacheTag NativeUnrTableCombination.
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

(* A nonstructural write at the root cannot leave an Expression in that cell.
   In particular the moved-from form of a class is retained only for pairs. *)
Definition outside_expression := object_test (fun c => negb (Pos.eqb c C_Expression)).

Lemma whole_change : forall i G sigma x E enter open pick q v y,
  owed i -> led i G (sigma,x) ->
  NativeUnrMachine.step E enter open pick x = Some (ChangeCell false q v,y) ->
  NativeCxxValue.path q = [] -> outside_expression v = true.
Proof.
  intros i G sigma [cmd K h|e K h|o] E enter open pick q v y Ow Run Step Whole;
    cbn [NativeUnrMachine.step] in Step;
    [destruct cmd;cbn [NativeUnrMachine.perform] in Step|unfold NativeUnrMachine.unwind in Step|discriminate].
  all: repeat match type of Step with context [match ?r with _ => _ end] => destruct r eqn:? end;
    unfold NativeUnrMachine.wrong in Step;try discriminate Step.
  injection Step as -> -> -> <-.
  destruct (whole_store _ _ _ _ _ _ _ _ _ Ow Run Whole)
    as [[Bad _]|(old & Get & Op)];[discriminate|].
  destruct (nonstructural _ _ Op) as [[Leaf _]|[_ ->]].
  - destruct v;try reflexivity;discriminate Leaf.
  - destruct old;try reflexivity. cbn [moved_from].
    destruct (Pos.eqb_spec c s_pair);[subst|];reflexivity.
Qed.

Definition leaves_expression a e :=
  match e with
  | ChangeCell false q _ => misses_terms (terms a) q
  | _ => True
  end.

Lemma changed_expression : forall i G sigma x E enter open pick b q v y s t g u,
  owed i -> led i G (sigma,x) ->
  NativeUnrMachine.step E enter open pick x = Some (ChangeCell b q v,y) ->
  store_of x = Some s -> store_of y = Some t ->
  lookup (root q) (memory t) = Some (Cell g u) ->
  exists h w, lookup (root q) (memory s) = Some (Cell h w) /\ h <= g /\
    (h = g -> outside_expression u = false ->
      outside_expression w = false /\ leaves_expression (root q) (ChangeCell b q v)).
Proof.
  intros * Ow Run Step Before After Found.
  pose proof (NativeUnrTableBuilder.changed_image _ _ _ _ _ _ _ _ _ _ _ Step Before After) as Put.
  unfold assign in Put.
  destruct (lookup (root q) (memory s)) as [[h w]|] eqn:Read;[|discriminate].
  destruct (current _ _) eqn:Cur;[|discriminate].
  destruct (path_set _ _ _) as [old|] eqn:Write;[|discriminate].
  injection Put as Eq. rewrite <- Eq,(NativeCxxHeapLogic.lookup_update_same _ _ _ _ Read) in Found.
  injection Found as <- <-. exists h,w. split;[reflexivity|]. cbn [contents generation] in *.
  destruct b;[split;[lia|intros Same;lia]|]. split;[lia|]. intros _ Expr.
  destruct (NativeCxxValue.path q) as [|st tail] eqn:Path.
  - injection Write as <-.
    rewrite (whole_change _ _ _ _ _ _ _ _ _ _ _ Ow Run Step Path) in Expr. discriminate.
  - split.
    + unfold outside_expression. now rewrite (inner_object _ _ _ _ _ _ Write).
    + intros _ middle Bad. rewrite Path in Bad.
      change ([PField F_terms] = st :: tail ++ middle ++ [PField F_terms]) in Bad.
      injection Bad as _ Bad. symmetry in Bad. apply app_eq_nil in Bad as [_ Bad].
      apply app_eq_nil in Bad as [_ Bad]. discriminate.
Qed.

Lemma expression_step : forall i G sigma x E enter open pick e y s t a g u,
  owed i -> led i G (sigma,x) ->
  NativeUnrMachine.step E enter open pick x = Some (e,y) ->
  store_of x = Some s -> store_of y = Some t ->
  a < clock_of x -> e <> EndCell a -> lookup a (memory t) = Some (Cell g u) ->
  exists h w, lookup a (memory s) = Some (Cell h w) /\ h <= g /\
    (h = g -> outside_expression u = false ->
      outside_expression w = false /\ leaves_expression a e).
Proof.
  intros * Ow Run Step Before After Old Live Found.
  assert (Cases : (NativeUnrBufferEvidence.spares a e /\ leaves_expression a e) \/
                  exists b q v, e = ChangeCell b q v /\ a = root q).
  { destruct e;try (left;split;exact I).
    - left. split;[intro Same;subst;contradiction|exact I].
    - destruct (Nat.eq_dec a (root p)) as [Same|Apart].
      + right. do 3 eexists. exact (conj eq_refl Same).
      + left. split;[exact Apart|]. destruct b;[exact I|]. intros Eq. exact (False_rect _ (Apart Eq)). }
  destruct Cases as [[Safe Left]|(b & q & v & -> & ->)].
  - assert (At : NativeUnrBufferEvidence.cell_at a (memory s) x).
    { unfold NativeUnrBufferEvidence.cell_at. rewrite Before. reflexivity. }
    pose proof (NativeUnrBufferEvidence.cell_step _ _ _ _ _ _ _ _ _ At Old Step Safe) as Same.
    unfold NativeUnrBufferEvidence.cell_at in Same. rewrite After in Same. rewrite Same in Found.
    exists g,u. split;[exact Found|]. split;[lia|auto].
  - exact (changed_expression _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ow Run Step Before After Found).
Qed.

Lemma expression_course : forall i pi d es z, course drawing reply event count (stepping i) pi d es z ->
  forall G s t a g v, owed i -> led i G d ->
  store_of (snd d) = Some s -> store_of (snd z) = Some t ->
  a < count d -> ~ In (EndCell a) es -> lookup a (memory t) = Some (Cell g v) ->
  exists h w, lookup a (memory s) = Some (Cell h w) /\ h <= g /\
    (h = g -> outside_expression v = false ->
      outside_expression w = false /\ Forall (leaves_expression a) es).
Proof.
  intros * Steps. induction Steps as [d|[sigma x] ev y es z One Steps IH];
    intros G s t a g v Ow Run Before After Old Live Found.
  - rewrite Before in After. injection After as <-.
    exists g,v. split;[exact Found|]. split;[lia|intros;split;[assumption|constructor]].
  - pose proof (LedNext _ _ _ _ _ _ Run One) as Next.
    unfold on, stepping, pace in One. cbn [snd fst] in One.
    destruct (NativeUnrMachine.step _ _ _ _ _) as [[e u]|] eqn:Step; [|discriminate].
    injection One as <- <-.
    assert (Good : ~ spoiled u).
    { intros [Bad|Bad]; subst u; inversion Steps; subst; discriminate. }
    assert (Ready : exists w, store_of u = Some w).
    { destruct u as [| |[| | |]]; try (eexists; reflexivity); exfalso; apply Good;
        [left|right]; reflexivity. }
    destruct Ready as [w Kept].
    change (a < clock_of x) in Old.
    assert (Small : a < clock_of u).
    { destruct (NativeUnrPlatforms.step_clock _ _ _ _ _ _ _ Step) as [Lt|[_ [Bad|Eq]]];
        [lia|contradiction|rewrite Eq; exact Old]. }
    destruct (IH _ _ _ _ _ _ Ow Next Kept After Small (fun InTail => Live (or_intror InTail)) Found)
      as (k & value & Read & Le & Later).
    destruct (expression_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ow Run Step Before Kept Old
      (fun Eq => Live (or_introl Eq)) Read) as (h & old & Prior & Bound & Earlier).
    exists h,old. split;[exact Prior|]. split;[lia|]. intros Same Obj.
    destruct (Later ltac:(lia) Obj) as [Middle Rest].
    destruct (Earlier ltac:(lia) Middle) as [First Head].
    split;[exact First|now constructor].
Qed.

Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event non_table_step).
From CppL Require Import NativeUnrTableCopiedRows.

Lemma client_lifetime : forall p es q, host_walk p es q ->
  forall x site z a slot, snd x = (A.outside false site p,0) -> runs x es z ->
  passes_table (at_cell a) slot x es -> ~ In (EndCell a) es.
Proof.
  intros * Walk. induction Walk as [p|p e y fs q One More IH];
    intros x site z a slot At Path Frame;[exact (fun Bad => Bad)|].
  destruct x as [r v]. cbn [snd] in At. subst v.
  inversion Path as [|? j [t w] ? ? Step Rest];subst.
  pose proof (unarmed_step _ _ _ _ _ _ _ One Step) as Eq. subst w.
  intros [Same|Later].
  - subst e. destruct (proj1 (Frame [] _ _ _ _ eq_refl (Stay _ _ _ _) Step))
      as [Spare|(k & f & Bad & _)];[exact (Spare eq_refl)|discriminate Bad].
  - refine (IH (t,(A.outside false site y,0)) site _ a slot eq_refl Rest _ Later).
    intros prefix u j w suffix Cut Lead Tick.
    apply (Frame (e :: prefix) u j w suffix);[now rewrite Cut|econstructor;eassumption|assumption].
Qed.

Lemma expression_passes : forall a q x es,
  passes_table (at_cell a) q x es -> Forall (leaves_expression a) es ->
  passes_table (terms a) q x es.
Proof.
  intros a q x es Frame Writes pre y e w post Cut Lead Tick.
  destruct (Frame _ _ _ _ _ Cut Lead Tick) as [[Safe|(b & f & Bad & _)] Site];[|discriminate].
  split;[left|exact Site].
  assert (Kept : leaves_expression a e).
  { apply (proj1 (Forall_forall _ _) Writes). rewrite Cut. apply in_or_app. right. now left. }
  unfold leaves_entry in *. destruct (snd (A.active (fst (snd y))));try exact I.
  destruct e;try exact Safe. destruct b;[exact I|exact Kept].
Qed.

(* The client can write other fields, allocate and unwind nested scopes.
   The same live generation at both endpoints keeps its terms directory. *)
Lemma expression_frame : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre data site es z tau own h cmd K M c saved op F N d,
  let first := at_host i tau own h cmd K in let x := (data,(A.outside false site first,0)) in
  let last := at_host i tau own saved op F in
  runs (initial i init) pre x -> runs x es z -> List.length pre + List.length es <= n ->
  snd z = (A.outside false site last,0) ->
  client_at i first (tau,Running cmd K (State M c)) ->
  client_at i last (tau,Running op F (State N d)) ->
  @client_trace_in ClientOnly (actual i) (Running cmd K (State M c)) es (Running op F (State N d)) ->
  host_walk first es last ->
  forall a g old ps v slot tag t, lookup a M = Some (Cell g old) ->
  lookup a N = Some (Cell g (enc_expression ps v)) ->
  addresses (fst data) (terms a) = Some slot -> table_in (memory (space (fst data))) slot tag t ->
  addresses (fst (fst z)) (terms a) = Some slot /\ table_in (memory (space (fst (fst z)))) slot tag t.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Beg Tail Len End At Done Trace Walk.
  intros * Read Found Addr Held.
  pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At) as View.
  pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ Done) as Now.
  assert (Small : a < c) by (exact (running_below _ _ _ _ _ _ _ _ At _ _ Read)).
  assert (Old : a < clock x).
  { change (a < next (client h) + 0). rewrite <- (NativeUnrBufferHost.view_next own h).
    change (a < next (src own h) + 0). rewrite View. cbn [next]. lia. }
  assert (Fetch : fetch (memory (src own saved)) (at_cell a) = Some (enc_expression ps v)).
  { rewrite Now. exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Found). }
  pose proof (live_terms _ _ _ Ready Ow Fit Earlier pre x es z site first a false site
    (turn (actual i)) tau own saved op F _ slot Beg Tail Len eq_refl Walk End Old Fetch) as Frame.
  pose proof (client_lifetime _ _ _ Walk x site z a slot eq_refl Tail Frame) as Lifetime.
  assert (Same : actual i = NativeCxxOrderBridge.turning (actual i) (turn (actual i)))
    by (generalize (actual i);intros [];reflexivity).
  rewrite Same in Trace.
  pose proof (trace_course i _ _ _ _ Trace tau) as Course.
  destruct At as (_ & (G & Lead & _) & _).
  destruct (expression_course _ _ _ _ _ Course G (State M c) (State N d) a g _ Ow Lead eq_refl eq_refl
    Small Lifetime Found) as (k & value & Start & _ & Writes).
  cbn [memory] in Start. rewrite Read in Start. injection Start as <- <-.
  destruct (table_path_frame NativeUnrTableCacheTag.launched_cache
    _ _ _ Ready Ow Fit Earlier Prior x es z Tail pre (terms a) slot tag t Len Beg
    (expression_passes _ _ _ _ Frame (proj2 (Writes eq_refl eq_refl))) Addr Held) as (Address & Table & _).
  exact (conj Address Table).
Qed.

Definition stored_terms R a ps :=
  exists slot tag t, addresses R (terms a) = Some slot /\
    table_in (memory (space R)) slot tag t /\ rows t = enc_terms ps.
