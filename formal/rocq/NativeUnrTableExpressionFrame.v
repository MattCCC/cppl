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

From CppL Require NativeUnrBufferClosures NativeKernelPathReplacement NativeKernelSelectorReplacement.

(* Optional and expected payloads are reached through the same PSome
   projection. Their first dynamic step keeps the original generation. *)
Definition terms_at depth a :=
  Place a (match depth with 0 => None | S _ => Some 0 end)
    (List.repeat PSome depth ++ [PField F_terms]).

Fixpoint outside_at depth v :=
  match depth with
  | 0 => outside_expression v
  | S k => match step_get PSome v with Some w => outside_at k w | None => true end
  end.

Lemma moved_outside : forall depth v, outside_at depth (moved_from v) = true.
Proof.
  induction depth as [|depth IH];intros v;destruct v;try reflexivity.
  - cbn [moved_from]. destruct (Pos.eqb_spec c s_pair);[subst|];reflexivity.
  - cbn [moved_from]. destruct (Pos.eqb c s_pair);reflexivity.
  - destruct o;[apply IH|reflexivity].
  - destruct good;[apply IH|reflexivity].
Qed.

Lemma whole_change : forall i G sigma x E enter open pick q v y,
  owed i -> led i G (sigma,x) ->
  NativeUnrMachine.step E enter open pick x = Some (ChangeCell false q v,y) ->
  forall prefix depth, NativeCxxValue.path q = List.repeat PSome prefix -> outside_at depth v = true.
Proof.
  intros i G sigma [cmd K h|e K h|o] E enter open pick q v y Ow Run Step prefix depth Whole;
    cbn [NativeUnrMachine.step] in Step;
    [destruct cmd;cbn [NativeUnrMachine.perform] in Step|unfold NativeUnrMachine.unwind in Step|discriminate].
  all: repeat match type of Step with context [match ?r with _ => _ end] => destruct r eqn:? end;
    unfold NativeUnrMachine.wrong in Step;try discriminate Step.
  injection Step as -> -> -> <-.
  assert (No : forall last front, NativeCxxValue.path q = front ++ [last] -> last = PSome).
  { intros last front Ends. assert (Used : In last (List.repeat PSome prefix)).
    {
    rewrite <- Whole,Ends. apply in_or_app. right. now left. } now apply repeat_spec in Used. }
  destruct (reviewed_store _ _ _ _ _ _ _ (NativeUnrBufferClosures.frames_along _ _ _ Ow Run))
    as [[Bad _]|[[_ [(p & f & Eq) _]]|[(old & Get & Op)|[(front & last & Eq & Kind) _]]]].
  - discriminate.
  - subst q. discriminate (No (PField f) (NativeCxxValue.path p) eq_refl).
  - destruct (nonstructural _ _ Op) as [[Leaf _]|[_ ->]].
    + destruct depth,v;try reflexivity;discriminate Leaf.
    + apply moved_outside.
  - specialize (No _ _ Eq). destruct Kind as [(j & ->)| ->];discriminate.
Qed.

Lemma expression_below_write : forall depth tail v w u,
  path_set tail v w = Some u ->
  (forall n k, tail = List.repeat PSome n -> outside_at k v = true) ->
  outside_at depth u = false ->
  outside_at depth w = false /\
  forall middle, List.repeat PSome depth ++ [PField F_terms] <> tail ++ middle ++ [PField F_terms].
Proof.
  induction depth as [|depth IH];intros [|st tail] v w u Write Root Here.
  1,3: injection Write as <-;rewrite (Root 0 _ eq_refl) in Here;discriminate.
  - split.
    + change (outside_expression w = false). unfold outside_expression.
      now rewrite (inner_object _ _ _ _ _ _ Write).
    + intros middle Bad. injection Bad as _ Bad. symmetry in Bad. apply app_eq_nil in Bad as [_ Bad].
      apply app_eq_nil in Bad as [_ Bad]. discriminate.
  - apply NativeKernelPathReplacement.path_write_parts in Write as (child & new & Read & Sub & Write).
    assert (SomeStep : st = PSome /\ outside_at (S depth) w = outside_at depth child /\
                       outside_at depth new = false).
    { destruct st,w;try discriminate Read;try discriminate Write.
      1: { cbn [step_set] in Write. destruct (field_set _ _ _);[injection Write as <-|];discriminate. }
      1: { cbn [step_set] in Write. destruct (Nat.eqb _ _);[injection Write as <-|];discriminate. }
      1: { cbn [step_set] in Write. destruct (list_set _ _ _);[injection Write as <-|];discriminate. }
      1-4: first [destruct o | destruct good];try discriminate Read;injection Write as <-;
        try discriminate Here;injection Read as <-;exact (conj eq_refl (conj eq_refl Here)).
      apply NativeKernelSelectorReplacement.row_replacement in Write as (? & ? & ? & ? & ? & ? & _ & -> & _).
      discriminate. }
    destruct SomeStep as [-> [Same Last]].
    destruct (IH _ _ _ _ Sub (fun n k Eq => Root (S n) k (f_equal (cons PSome) Eq)) Last) as [Old Away].
    split;[now rewrite Same|]. intros middle Eq. injection Eq as Eq. exact (Away middle Eq).
Qed.

Definition leaves_at depth a e :=
  match e with
  | ChangeCell false q _ => misses_terms (terms_at depth a) q
  | _ => True
  end.
Definition leaves_expression := leaves_at 0.

Lemma changed_expression : forall depth i G sigma x E enter open pick b q v y s t g u,
  owed i -> led i G (sigma,x) ->
  NativeUnrMachine.step E enter open pick x = Some (ChangeCell b q v,y) ->
  store_of x = Some s -> store_of y = Some t ->
  lookup (root q) (memory t) = Some (Cell g u) ->
  exists h w, lookup (root q) (memory s) = Some (Cell h w) /\ h <= g /\
    (h = g -> outside_at depth u = false ->
      outside_at depth w = false /\ leaves_at depth (root q) (ChangeCell b q v)).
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
  destruct (expression_below_write depth _ _ _ _ Write
    (whole_change _ _ _ _ _ _ _ _ _ _ _ Ow Run Step) Expr) as [Old Apart].
  exact (conj Old (fun _ => Apart)).
Qed.

Lemma expression_step : forall depth i G sigma x E enter open pick e y s t a g u,
  owed i -> led i G (sigma,x) ->
  NativeUnrMachine.step E enter open pick x = Some (e,y) ->
  store_of x = Some s -> store_of y = Some t ->
  a < clock_of x -> e <> EndCell a -> lookup a (memory t) = Some (Cell g u) ->
  exists h w, lookup a (memory s) = Some (Cell h w) /\ h <= g /\
    (h = g -> outside_at depth u = false ->
      outside_at depth w = false /\ leaves_at depth a e).
Proof.
  intros * Ow Run Step Before After Old Live Found.
  assert (Cases : (NativeUnrBufferEvidence.spares a e /\ leaves_at depth a e) \/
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
  - exact (changed_expression depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ow Run Step Before After Found).
Qed.

Lemma expression_course : forall depth i pi d es z, course drawing reply event count (stepping i) pi d es z ->
  forall G s t a g v, owed i -> led i G d ->
  store_of (snd d) = Some s -> store_of (snd z) = Some t ->
  a < count d -> ~ In (EndCell a) es -> lookup a (memory t) = Some (Cell g v) ->
  exists h w, lookup a (memory s) = Some (Cell h w) /\ h <= g /\
    (h = g -> outside_at depth v = false ->
      outside_at depth w = false /\ Forall (leaves_at depth a) es).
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
    destruct (expression_step depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ow Run Step Before Kept Old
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
Lemma expression_preserved : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n ->
  forall pre data site es z tau own h cmd K M c rho saved op F N d,
  let first := at_host i tau own h cmd K in let x := (data,(A.outside false site first,0)) in
  let last := at_host i rho own saved op F in
  runs (initial i init) pre x -> runs x es z -> List.length pre + List.length es <= n ->
  snd z = (A.outside false site last,0) ->
  client_at i first (tau,Running cmd K (State M c)) ->
  client_at i last (rho,Running op F (State N d)) ->
  course drawing reply event count (stepping i) (table_reply i (turn (actual i)))
    (tau,Running cmd K (State M c)) es (rho,Running op F (State N d)) ->
  host_walk first es last ->
  forall a g old ps v slot, lookup a M = Some (Cell g old) ->
  lookup a N = Some (Cell g (enc_expression ps v)) ->
  passes_table (terms a) slot x es.
Proof.
  intros * Ready Ow Fit Earlier. intros * Beg Tail Len End At Done Course Walk.
  intros * Read Found.
  pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At) as View.
  pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ Done) as Now.
  assert (Small : a < c) by (exact (running_below _ _ _ _ _ _ _ _ At _ _ Read)).
  assert (Old : a < clock x).
  { change (a < next (client h) + 0). rewrite <- (NativeUnrBufferHost.view_next own h).
    change (a < next (src own h) + 0). rewrite View. cbn [next]. lia. }
  assert (Fetch : fetch (memory (src own saved)) (at_cell a) = Some (enc_expression ps v)).
  { rewrite Now. exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Found). }
  pose proof (live_terms _ _ _ Ready Ow Fit Earlier pre x es z site first a false site
    (turn (actual i)) rho own saved op F _ slot Beg Tail Len eq_refl Walk End Old Fetch) as Frame.
  pose proof (client_lifetime _ _ _ Walk x site z a slot eq_refl Tail Frame) as Lifetime.
  destruct At as (_ & (G & Lead & _) & _).
  destruct (expression_course 0 _ _ _ _ _ Course G (State M c) (State N d) a g _ Ow Lead eq_refl eq_refl
    Small Lifetime Found) as (k & value & Start & _ & Writes).
  cbn [memory] in Start. rewrite Read in Start. injection Start as <- <-.
  exact (expression_passes _ _ _ _ Frame (proj2 (Writes eq_refl eq_refl))).
Qed.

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
  assert (Same : actual i = NativeCxxOrderBridge.turning (actual i) (turn (actual i)))
    by (generalize (actual i);intros [];reflexivity).
  rewrite Same in Trace.
  pose proof (trace_course i _ _ _ _ Trace tau) as Course.
  pose proof (expression_preserved _ _ _ Ready Ow Fit Earlier pre data site es z tau own h cmd K M c
    tau saved op F N d Beg Tail Len End At Done Course Walk a g old ps v slot Read Found) as Preserved.
  destruct (table_path_frame NativeUnrTableCacheTag.launched_cache
    _ _ _ Ready Ow Fit Earlier Prior x es z Tail pre (terms a) slot tag t Len Beg
    Preserved Addr Held) as (Address & Table & _).
  exact (conj Address Table).
Qed.

Definition stored_terms R a ps :=
  exists slot tag t, addresses R (terms a) = Some slot /\
    table_in (memory (space R)) slot tag t /\ rows t = enc_terms ps.

From CppL Require Import NativeUnrTableSearch NativeUnrTableLogic.

Lemma unarmed_gap : forall p es q, host_walk p es q ->
  forall x site z, snd x = (A.outside false site p,0) -> runs x es z ->
  snd z = (A.outside false site q,0).
Proof.
  intros * Walk. induction Walk as [p|p e y fs q One More IH];intros x site z At Path.
  - inversion Path;subst. exact At.
  - destruct x as [r v]. cbn [snd] in At. subst v.
    inversion Path as [|? j [t w] ? ? Step Rest];subst.
    exact (IH (t,w) site z (unarmed_step _ _ _ _ _ _ _ One Step) Rest).
Qed.

Lemma client_passage : forall i tau own h cmd K M c op F N d cost,
  client_at i (at_host i tau own h cmd K) (tau,Running cmd K (State M c)) ->
  passage (actual i) cost (Running cmd K (State M c)) (Running op F (State N d)) ->
  exists events final, host_walk (at_host i tau own h cmd K) events (at_host i tau own final op F) /\
    course drawing reply event count (stepping i) (table_reply i (turn (actual i)))
      (tau,Running cmd K (State M c)) events (tau,Running op F (State N d)) /\
    client_at i (at_host i tau own final op F) (tau,Running op F (State N d)).
Proof.
  intros * At Path. destruct (Path (turn (actual i))) as (events & Steps & _).
  pose proof (trace_course _ _ _ _ _ Steps tau) as Trace.
  replace (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) with (actual i) in Steps
    by (generalize (actual i);intros [];reflexivity).
  destruct (client_from_trace _ _ _ _ _ _ _ _ _ _ _ _ _ At Steps) as (final & Walk & Seen).
  exists events,final. exact (conj Walk (conj Trace Seen)).
Qed.

(* At a literal insertion, the client trace starts just after the default
   constructor. Its scalar helper may change the constant, keeping the rows. *)
Definition literal_birth i init prefix entry rho own saved op F d :=
  let last := at_host i rho own saved op F in
  exists pre data site start events mid tau h cmd M trail N t v,
    let first := at_host i tau own h cmd F in
    let x := (data,(A.outside false site start,0)) in
    prefix = pre ++ events ++ trail /\ runs (initial i init) pre x /\ runs x events mid /\
    expression_launch i start events first d /\ runs mid trail entry /\ host_walk first trail last /\
    client_at i first (tau,Running cmd F (State M (S (S d)))) /\
    client_at i last (rho,Running op F (State N t)) /\
    course drawing reply event count (stepping i) (table_reply i (turn (actual i)))
      (tau,Running cmd F (State M (S (S d)))) trail (rho,Running op F (State N t)) /\
    lookup (S d) M = Some (Cell 0 (enc_expression [] 0)) /\
    lookup (S d) N = Some (Cell 0 (enc_expression [] v)).

Definition prior_tree i init prefix d :=
  exists pre post data site tau own h K k,
    let start := at_host i tau own h (Begin (enc_expression [] 0) k) K in
    prefix = pre ++ BeginCell (enc_expression [] 0) :: post /\
    runs (initial i init) pre (data,(A.outside false site start,0)) /\
    next (client h) = S d /\ detached (fst data) <> Leaf.

Lemma literal_history : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n ->
  forall prefix entry rho own saved op F d,
  let last := at_host i rho own saved op F in
  List.length prefix <= n -> calling (snd entry) = Some last ->
  literal_birth i init prefix entry rho own saved op F d ->
  prior_tree i init prefix d \/
  known_read i init n (fst (fst entry)) (src own saved) (terms (S d)).
Proof.
  intros * Ready Ow Fit Earlier. intros * Len End
    (pre & data & site & start & events & mid & tau & h & cmd & M & trail & N & t & v & Cut & Beg & Run &
     (front & picks & held & before & K & k & Split & Walk & Step & Clock) &
     More & Go & At & Done & Course & Look & Found).
  subst events.
  set (body := at_host i tau own h cmd F).
  set (init_expr := at_host i picks held before (Begin (enc_expression [] 0) k) K).
  set (e := BeginCell (enc_expression [] 0)).
  pose proof (routed_join _ _ _ _ _ Run More) as Full.
  destruct (client_prefix _ _ _ Walk data site _ _ _ Full End)
    as (r & after & _ & Skip & _).
  set (x := (r,(A.outside false site init_expr,0))).
  pose proof (drop_walk _ _ _ _ _ Skip [e] mid Run) as Birth.
  destruct mid as [t0 v0].
  inversion Birth as [|? j y ? ? Tick Tail];subst. inversion Tail;subst.
  pose proof (unarmed_step _ _ _ _ _ _ _ Step Tick) as Point. subst v0.
  pose proof (routed_join _ _ _ _ _ Beg Skip) as Start.
  assert (Size : List.length (pre ++ (front ++ [e])) + List.length trail <= n).
  { unfold e. rewrite !length_app in *. lia. }
  destruct (detached (fst r)) eqn:Detached.
  2: { left. exists (pre ++ front),trail,r,site,picks,held,before,K,k.
       split;[now rewrite <- app_assoc, <- app_assoc|]. split;[exact Start|].
       split;[exact Clock|congruence]. }
  right. exists (pre ++ (front ++ [e])),(t0,(A.outside false site body,0)),trail,entry.
  split;[exact Size|]. split;[exact (routed_join _ _ _ _ _ Beg Run)|]. split;[exact More|].
  split;[reflexivity|]. split.
  - right. intros slot _.
    pose proof (unarmed_gap _ _ _ Go (t0,(A.outside false site body,0)) site entry eq_refl More) as Place.
    exact (expression_preserved _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (routed_join _ _ _ _ _ Beg Run) More Size Place At Done Course Go
      (S d) 0 _ [] v slot Look Found).
  - right.
    exists (pre ++ front),r,false,site,(actual i),picks,(enc_expression [] 0),k,K,held,before,init_expr,[],
      (turn (actual i)),0,e,None,(RInt (KU 32)),(RInt (KI 128)),[].
    split;[rewrite !length_app in *;cbn [List.length] in Size;lia|]. split;[exact Start|].
    split;[exact Tick|]. split.
    + rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ Done).
      eapply NativeCxxLogic.fetch_member;[exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Found)|reflexivity].
    + rewrite Clock. unfold installed_count. cbn [expression enc_expression].
      split;[reflexivity|]. unfold detached in Detached.
      destruct (outgoing (fst r));[subst;reflexivity|now split].
Qed.

From CppL Require Import NativeUnrTableBuildPrefix NativeUnrTableBuildPrefixKey NativeUnrTableBuildPrefixFlow
  NativeUnrTableBuildPoly NativeUnrTableRegistrationConstrain NativeUnrTableBuildCached NativeUnrTablePathStep
  NativeUnrTableSubtractResult NativeUnrTableSearch NativeUnrTableLogic.
From CppL Require NativeCxxOrderBridge NativeKernelLinear.
From CppL Require Import NativeUnrTableSave NativeUnrTablePathBorrow NativeUnrTablePathState NativeUnrTableBuildMonomials
  NativeUnrTableBuildRead NativeUnrTableBuildReturn NativeUnrTablePathValue NativeUnrTablePathConvertText.
From CppL Require Semantics NativeKernelLinearSteps.

Definition next_operand a term ty n f key d w (poly : Normalize.poly) :=
  let env := prepared_env a term ty n f key in let ret := prepared_exit n in
  match fst poly with
  | [] => save_call a key (S d) (save_resume (expression_names env d) (fun u => Leave (ret u)))
  | _::_ => borrow_call a ty (factor_slot (NativeUnrTablePathValue.item_at d 0 0))
      (factor_callback env ret d w 0 (first_route poly d))
  end.

Definition operand_cells M d w sign poly :=
  let x := match fst poly with [] => Semantics.twrap w sign (snd poly) | _::_ => 0%Z end in
  expression_cells M d w sign poly 0 [] x.

(* Only the literal helper can leave before the next operand. For a
   product, every ordering reaches the same first factor slot. *)
Lemma expression_operand : forall i tau own h F M a term ty n f key d w sign poly ds limits G r St,
  let c := S (S d) in let J := expression_stack d F in
  let L := expression_cells M d w sign poly 0 [] 0 in let env := prepared_env a term ty n f key in
  let ret := prepared_exit n in let cmd := expression_body env ret d in let first := at_host i tau own h cmd J in
  let origin := (tau,Running cmd J (State L c)) in
  owed i -> fit (environment i) -> NativeKernelLinear.builder_at L a ds limits G r St ->
  fetch L ty = Some (type_value w sign) -> Syntax.int_ty_ok w sign = true ->
  NativeKernelLinear.polynomial_fits w sign poly -> client_at i first origin ->
  (exists picks t e events out,
    let last := step_client i picks own out ret F (Thrown e) in
    c <= t /\ NativeCxxLogic.only_allocation e /\ host_walk first events last /\
    client_at i last (picks,Unwound e F (State M t))) \/
  (exists picks t events out,
    let next := next_operand a term ty n f key d w poly in let last := at_host i picks own out next J in
    c <= t /\ host_walk first events last /\
    course drawing reply event count (stepping i) (table_reply i (turn (actual i)))
      origin events (picks,Running next J (State (operand_cells M d w sign poly) t)) /\
    client_at i last (picks,Running next J (State (operand_cells M d w sign poly) t))).
Proof.
  intros * Ow Fit Model Ty Width Items At.
  destruct poly as [[|[fs cf] ms] z].
  2: { right.
       destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as (fields & Obj).
       pose proof (first_factor_call (actual i) M n a term ty f key d J w sign fs cf ms z c ret fields
          Obj Ty Width Items) as Get.
       set (j := NativeUnrTablePathValue.entry_clock (first_route ((fs,cf)::ms,z) d) c).
       set (next := next_operand a term ty n f key d w ((fs,cf)::ms,z)).
       destruct (client_passage i tau own h cmd J L c next J L j [] At Get) as (events & out & Walk).
       exists tau,j,events,out. split;[|exact Walk].
       unfold j,NativeUnrTablePathValue.entry_clock. destruct (first_route _ _);lia. }
  set (k := literal_store env ret d).
  pose proof (NativeKernelLinearSteps.residue_wide w sign z Width (proj1 (proj2 Items))) as Wide.
  pose proof (begin_literal (actual i) M n a term ty f key d J w sign z c ret Wide) as Get.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Small.
  destruct (scalar_report (replying (environment i) (table_reply i (turn (actual i)))) false L (S c) ty w sign z
    (NativeCxxLogic.below_later _ (S c) _ Small (Nat.le_succ_diag_r _)) Ty Width Wide)
    as (t & result & Later & Good & Report).
  destruct (helper_synchronized i tau own h cmd J L c k t result a ds limits G r St
    308 _ Ow Fit Model At Later Get ltac:(vm_compute;reflexivity) Report)
    as (picks & held & events & Walk & Run & Seen & _).
  destruct result as [v|e].
  2: { left. destruct (response_progress i origin events (turn (actual i)) picks own held k J L t
         (Thrown e) (fun v => ret (CReturn v)) F (State M t) (Thrown e) [] Run Seen
         ltac:(apply pass_drop;apply pass_drop;apply resting))
         as (_ & trail & out & _ & _ & Go & _ & Here).
       exists picks,t,e,(events ++ trail),out.
       split;[lia|]. split;[exact Good|]. split;[exact (walks_together _ _ _ Walk _ _ Go)|exact Here]. }
  right. change (v = RVal (V_wide (Semantics.twrap w sign z))) in Good. subst v.
  pose proof (NativeKernelLinearSteps.twrap_wide w sign z Width Wide) as Fits.
  set (N := operand_cells M d w sign ([],z)).
  destruct (client_passage i picks own held (k (RVal (V_wide (Semantics.twrap w sign z)))) J L t
    (NativeUnrTableBuildRead.after_read env ret d) J N t [] Seen
    (literal_stored (actual i) M n a term ty f key d J w sign z _ t ret Fits))
    as (fs & out & Go & Course & Here).
  exists picks,t,(events ++ fs),out. split;[lia|].
  assert (Save : NativeUnrTableBuildRead.after_read env ret d = next_operand a term ty n f key d w ([],z)).
  { exact (save_begin a ty term (at_cell (S n)) (at_cell f) key (at_cell d) (S d) (RClass 9%positive)
      (normalized_type (frame_env a term ty n)) (polynomial_type env) (fun u => Leave (ret u))). }
  rewrite <- Save. split;[exact (walks_together _ _ _ Walk _ _ Go)|].
  split;[exact (course_app _ _ _ _ _ _ _ _ _ _ _ (proj1 Run) Course)|exact Here].
Qed.
