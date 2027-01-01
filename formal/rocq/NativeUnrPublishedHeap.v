(* Follow the actual member allocator up to the caller's return.
   The same block names serve the construction and recovery of the
   published proof object, even after nested member calls or throws. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelSourceDispatch NativeKernelEncoding NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrScope NativeUnrMachine NativeUnrHost NativeUnrClosed NativeUnrAdaptive
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrAnswering NativeUnrSortedAnswering
  NativeUnrBufferMachine NativeUnrBufferAgreement NativeUnrBufferClient NativeUnrBufferHost
  NativeUnrBufferSource NativeUnrBufferJoin NativeUnrKernelMembers NativeUnrBufferEndpoint
  NativeUnrBufferExecution NativeUnrBufferSorted NativeUnrTableNames
  NativeUnrFreshHost NativeUnrIntegrated.
From CppL Require NativeUnrIntegratedOrder NativeUnrRun NativeUnrMarks NativeUnrBufferActive NativeUnrBufferStack
  NativeUnrPublicationReturn NativeUnrSpecialReturn NativeUnrSpecialRecovery NativeUnrSpecialGoals.
From CppL Require NativeUnrBoxProjection NativeUnrInputBoxes NativeUnrDefinitionParameter
  NativeUnrCallCoverage NativeUnrBufferContracts.
From CppL Require NativeUnrSpecialCopy NativeUnrSpecialSource NativeUnrSpecialAcceptanceStorage
  NativeUnrTableLogic NativeUnrTableTree NativeUnrTableMachine NativeKernelCapabilityMembers.
From CppL Require NativeCxxLogic NativeCxxHeapLogic NativeKernelObjects NativeKernelLent NativeKernelLentPlaces
  NativeKernelReachedTokens NativeUnrImportedHistory NativeUnrPublicationHistory
  NativeUnrTableLibrary NativeUnrSpecialLibrary NativeUnrSpecialStores NativeUnrSpecialEffects
  NativeUnrSpecialCapability NativeUnrSpecialContext NativeUnrCapabilityMove NativeUnrReturnMoves
  NativeKernelCallerHistory NativeUnrMemberStorage.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).

Module ScopeHistory := NativeKernelCallerHistory.
Module Storage := NativeUnrMemberStorage.

Local Lemma assignment_effect : forall own b h p v z,
  assigned own b h p v = Some z -> numbered h -> numbered z /\ forall base, Storage.since base h -> Storage.since base z.
Proof.
  intros * Step Names. unfold assigned in Step.
  destruct (resolve kernel_anatomy own h p) as [[q|q|q|q]|]; try discriminate Step.
  - destruct (spot_assign false h (Slot q) v) as [y|] eqn:Write; [|discriminate Step].
    pose proof (numbered_assign _ _ _ _ _ Write Names) as Next.
    pose proof (fun s => Storage.write_history s _ _ _ _ _ Write) as Same.
    destruct b; [|injection Step as <-; exact (conj Next Same)].
    unfold renewed in Step. destruct (lookup _ _); [|discriminate Step].
    split; [exact (numbered_assign _ _ _ _ _ Step Next)|].
    intros s Old. exact (Storage.write_history _ _ _ _ _ _ Step (Same _ Old)).
  - destruct (own (root p)); [discriminate Step|].
    split; [exact (numbered_assign _ _ _ _ _ Step Names)|].
    intros s Old. exact (Storage.write_history _ _ _ _ _ _ Step Old).
Qed.

Lemma assignment : forall own b h p v z,
  assigned own b h p v = Some z -> numbered h -> numbered z.
Proof. intros * Step Names. exact (proj1 (assignment_effect _ _ _ _ _ _ Step Names)). Qed.

Local Lemma retirement_effect : forall a h z, retired a h = Some z -> numbered h ->
  numbered z /\ forall base, Storage.since base h -> Storage.since base z.
Proof.
  intros * Step Names. unfold retired in Step. destruct (release _ _); [|discriminate Step].
  injection Step as <-. exact (conj Names (fun _ Old => Old)).
Qed.

Lemma retirement : forall a h z, retired a h = Some z -> numbered h -> numbered z.
Proof. intros * Step Names. exact (proj1 (retirement_effect _ _ _ Step Names)). Qed.

(* A join can replace a client cell or retire ownership of a buffer.
   Its backing blocks are precisely those returned by the member. *)
Local Lemma back_storage : forall E m h r v own z,
  j_back (joint_of (member E) m) h r = Some (v,own,z) -> (blocks z,autos z) = (blocks h,autos h).
Proof.
  intros E [i args k K held old] h r v own z Step.
  unfold joint_of, member in Step. cbn [p_index p_args p_store p_held] in Step.
  destruct (NativeUnrMarks.mark_at NativeUnrRun.kernel_marks i) as [mk|]; [|discriminate Step].
  destruct args as [|[a|p|a] rest]; try discriminate Step.
  destruct (lookup _ _) as [[g x]|]; [|discriminate Step].
  destruct (NativeUnrMarks.mark_role mk).
  { destruct x; try discriminate Step. destruct r; try discriminate Step.
    injection Step as _ _ <-. reflexivity. }
  all: destruct (deed_of mk rest) as [d|]; [|discriminate Step];
    destruct (header_parts _ _) as [[[t data] n]|]; [|discriminate Step];
    destruct d; cbn [j_back] in Step;
      try (destruct (handed _ _ _ _ _) eqn:At; [|discriminate Step]);
      injection Step as _ _ <-; reflexivity.
Qed.

Lemma member_back : forall E m h r v own z,
  j_back (joint_of (member E) m) h r = Some (v,own,z) -> blocks z = blocks h.
Proof. intros * Step. exact (f_equal fst (back_storage _ _ _ _ _ _ _ Step)). Qed.

Definition present (p : pconfig) :=
  match p with
  | PRunning _ _ _ h | PUnwound _ _ _ h => numbered h
  | PInside _ x => numbered_at x
  | PStopped _ => True
  end.

Definition returned_from p (e : event) q :=
  match q with
  | PStopped (Returned t r) => exists own h,
      p = PRunning (Return r) [] own h /\ numbered h /\ t = view kernel_anatomy own h /\
      e = NativeUnrTarget.Action Control
  | PStopped (Raised t ex) => exists own h,
      p = PUnwound ex [] own h /\ numbered h /\ t = view kernel_anatomy own h /\
      e = NativeUnrTarget.Action Unwind
  | _ => present q end.

Lemma member_step : forall E m x e y,
  bstep E (kernel_buffer E) x = Some (e,y) ->
  numbered_at x -> returned_from (PInside m x) e (NativeUnrBufferHost.inside m y).
Proof.
  intros * Step Names.
  pose proof (numbered_bstep _ _ _ _ _ Step Names) as Next.
  destruct y as [| |[| | |]]; first [exact Next|exact I].
Qed.

Local Abbreviation one E := (pstep E enter open (kernel_buffer E) join (member E)).

Definition storage_trace s p :=
  match p with
  | PRunning _ _ _ h | PUnwound _ _ _ h => Storage.since s h
  | PInside _ x => Storage.history s x
  | PStopped _ => True end.

Definition continues p q := forall s, storage_trace s p -> storage_trace s q.

Local Lemma carried_step : forall E pick p e q, one E pick p = Some (e,q) ->
  present p -> returned_from p e q /\ continues p q.
Proof.
  intros E pick [c K own h|ex K own h|m x|o] e q Step Names;
    cbn [pstep] in Step; [| | |discriminate Step]; cbn [present] in Names.
  - destruct c; cbn [pperform] in Step;
      repeat match type of Step with context [match ?t with _ => _ end] => destruct t eqn:? end;
      unfold pwrong in Step; injection Step as <- <-;
      first [exact (conj I (fun _ _ => I)) | exact (conj Names (fun _ H => H))
            | eapply assignment_effect; eassumption
            | eapply retirement_effect; eassumption
            | split; [exists own,h; exact (conj eq_refl (conj Names (conj eq_refl eq_refl)))|intros s _; exact I]].
  - unfold punwind in Step.
    repeat match type of Step with context [match ?t with _ => _ end] => destruct t eqn:? end;
      unfold pwrong in Step; injection Step as <- <-;
      first [exact (conj I (fun _ _ => I)) | exact (conj Names (fun _ H => H))
            | eapply retirement_effect; eassumption
            | split; [exists own,h; exact (conj eq_refl (conj Names (conj eq_refl eq_refl)))|intros s _; exact I]].
  - destruct x as [b K h|ex K h|[h r|h ex| |]]; cbn [pleave] in Step.
    1,2: destruct (bstep _ _ _) as [[op y]|] eqn:Move; [|discriminate Step];
      injection Step as <- <-; split; [exact (member_step _ _ _ _ _ Move Names)|];
      intros s Past; pose proof (Storage.history_step _ _ _ _ _ _ Move Past) as Next;
      destruct y as [| |[| | |]]; first [exact Next|exact I].
    + destruct (j_back _ _ _) as [[[v own] z]|] eqn:Back; unfold pwrong in Step;
        injection Step as <- <-; [|exact (conj I (fun _ _ => I))].
      injection (back_storage _ _ _ _ _ _ _ Back) as Blocks Autos.
      split; [change (numbered z); unfold numbered; rewrite Blocks; exact Names|].
      intros base Old. change (Storage.since base z).
      unfold Storage.since. rewrite Autos,Blocks. exact Old.
    + injection Step as <- <-. exact (conj Names (fun _ H => H)).
    + injection Step as <- <-. exact (conj I (fun _ _ => I)).
    + injection Step as <- <-. exact (conj I (fun _ _ => I)).
Qed.

Theorem carried : forall E pick p e q, one E pick p = Some (e,q) ->
  present p -> returned_from p e q.
Proof. intros * Step Names. exact (proj1 (carried_step _ _ _ _ _ Step Names)). Qed.

Local Abbreviation walks := (walk point event stepP).

Local Lemma numbered_step : forall y e z, stepP y = Some (e,z) -> present (snd (snd y)) ->
  returned_from (snd (snd y)) e (snd (snd z)) /\ continues (snd (snd y)) (snd (snd z)).
Proof.
  intros [E [rho p]] e z Step Names.
  unfold stepP, advance, ppace in Step. cbn [fst snd] in Step.
  destruct (one E (rho 0) p) as [[op q]|] eqn:One; [|discriminate Step].
  injection Step as <- <-. exact (carried_step _ _ _ _ _ One Names).
Qed.

Local Lemma numbered_walk : forall y es z, walks y es z ->
  present (snd (snd y)) -> present (snd (snd z)) /\ continues (snd (snd y)) (snd (snd z)).
Proof.
  intros y es z Reach. induction Reach as [y|y e y' es z Step Tail IH]; intros Names;
    [exact (conj Names (fun _ H => H))|].
  destruct (numbered_step _ _ _ Step Names) as [Next More].
  assert (At : present (snd (snd y'))) by (destruct (snd (snd y')); first [exact Next|exact I]).
  destruct (IH At) as [Seen End]. exact (conj Seen (fun s H => End s (More s H))).
Qed.

Definition resident (u : stage point) :=
  match u with
  | Calling _ _ _ _ => True
  | Within _ (E,(rho,p)) =>
    present p /\ match p with
    | PRunning _ _ own h | PUnwound _ _ own h => tidy E own h
    | PInside _ x => Storage.history (bare (State [] 0)) x /\
        forall rest z, walks (E,(rho,p)) rest z -> continues p (snd (snd z))
    | _ => True
    end
  end.

Theorem resident_prefix : forall prior f s es u, let H := integrated prior in
  start H source_octets f s -> NativeUnrTarget.path H s es u -> resident u.
Proof.
  intros prior f [i tau pi|z] es [|[E [rho p]]] H Start Path; try exact I;
    [|exact (False_rect _ (proj2 Start))].
  destruct (NativeUnrIntegrated.inside prior _ _ _ _ _ _ Start Path)
    as (gs & _ & _ & _ & _ & _ & [_ All] & W).
  destruct (numbered_walk _ _ _ W (numbered_none _ _ _ _ _)) as [Here Past].
  split; [exact Here|].
  assert (Later : forall rest z, walks (E,(rho,p)) rest z -> continues p (snd (snd z))).
  { intros rest z Run. exact (proj2 (numbered_walk _ _ _ Run Here)). }
  destruct (All _ _ W) as (_ & [sigma d] & [Eq [_ [_ [[_ Seen] _]]]] & _).
  cbn [fst] in Eq. subst E. cbn [snd] in Seen.
  destruct p; [| | |exact I]; try solve [inversion Seen; assumption].
  split; [apply Past; exact (conj (ScopeHistory.Idle _) (fun _ H => H))|exact Later].
Qed.

(* A source place has a live generation at its root. If the access is
   to an element, its physical block was issued on this prefix. *)
Definition current_cell (h : hstore) (p : place) :=
  exists cl, lookup (root p) (memory (client h)) = Some cl /\
    current p cl = true /\ root p < next (client h).

Definition write_back own h p c :=
  let s := view kernel_anatomy own h in
  match c with
  | Write b _ v _ =>
      exists y M, assigned own b h p v = Some y /\ numbered y /\
        assign b (memory s) p v = Some M /\ view kernel_anatomy own y = State M (next s)
  | _ => True
  end.

Definition physical_access own h p c :=
  let s := view kernel_anatomy own h in
  current_cell h p /\ whole own p = false /\
  (exists loc v, resolve kernel_anatomy own h p = Some loc /\
    NativeUnrBufferContracts.old_spot (next (autos h)) (next (blocks h)) loc /\
    spot_fetch h loc = Some v /\ fetch (memory s) p = Some v) /\
  NativeUnrBufferActive.succeeds (memory s) c p /\
  write_back own h p c.

Local Lemma live_root : forall E own h p cl, tidy E own h ->
  lookup (root p) (memory (client h)) = Some cl -> current p cl = true -> current_cell h p.
Proof.
  intros * [[_ [Lower _]] _] At Ok.
  exists cl. exact (conj At (conj Ok (Lower _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ At)))).
Qed.

Local Lemma accessed : forall E own h p c, tidy E own h -> whole own p = false ->
  let s := view kernel_anatomy own h in
  NativeUnrBufferActive.succeeds (memory s) c p ->
  write_back own h p c -> physical_access own h p c.
Proof.
  intros E own h p c Good Separate s Ready Output.
  destruct (NativeUnrBufferActive.successful_fetch _ _ _ Ready) as [v Read].
  destruct (resolve kernel_anatomy own h p) as [l|] eqn:Loc.
  2: { unfold s in Read. rewrite (resolve_none _ _ _ Loc) in Read. discriminate Read. }
  split.
  { unfold resolve in Loc. destruct (lookup _ _) as [cl|] eqn:At; [|discriminate].
    destruct (current p cl) eqn:Ok; [exact (live_root _ _ _ _ _ Good At Ok)|discriminate]. }
  split; [exact Separate|]. split; [|exact (conj Ready Output)].
  exists l,v. split; [exact Loc|].
  split; [exact (resolve_old _ _ _ _ _ _ (proj1 Good) Loc)|].
  split; [rewrite <- (resolve_reads _ _ _ _ Loc (whole_false _ _ Separate))|]; exact Read.
Qed.

(* Declaring then leaving a local name retains the incremented
   allocation clock. The incoming list of client cells may repeat a
   name, so freshness is stated for the new automatic only. *)
Definition new_automatic own h v :=
  let a := next (client h) in let y := NativeUnrBufferClient.declared v h in
  let s := view kernel_anatomy own h in
  own a = false /\ lookup a (memory (client h)) = None /\
  view kernel_anatomy own y = State ((a,Cell 0 v)::memory s) (S a) /\
  retired a y = Some (ticked h).

Definition end_automatic own h a :=
  exists y cl, retired a h = Some y /\ numbered y /\
    memory (client h) = (a,cl)::memory (client y) /\
    release a (view kernel_anatomy own h) = Some (view kernel_anatomy own y) /\
    next (client y) = next (client h) /\ blocks y = blocks h /\ autos y = autos h.

Local Lemma automatic_end : forall own h a y, numbered h -> retired a h = Some y -> end_automatic own h a.
Proof.
  intros own h a y Names Release.
  pose proof (retired_view own a h) as View. rewrite Release in View.
  exists y. pose proof (retirement _ _ _ Release Names) as Later.
  pose proof Release as Head. rewrite retired_head in Head.
  destruct (memory (client h)) as [|[b cl] cells]; [discriminate|].
  destruct (Nat.eqb_spec a b) as [<-|]; [|discriminate].
  exists cl. split; [exact Release|].
  split; [exact Later|]. split; [now injection Head as <-|].
  split; [symmetry; exact View|]. injection Head as <-. repeat split.
Qed.

Definition permitted (state : pconfig) :=
  match state with
  | PRunning c K own h =>
    match c with
    | Load p _ | Peek p _ | Write _ p _ _ => physical_access own h p c
    | Part p _ _ | Anchor p _ => current_cell h p
    | Begin v _ => new_automatic own h v
    | Leave _ => match K with Automatic a :: _ => end_automatic own h a | _ => True end
    | _ => True
    end
  | PUnwound _ (Automatic a :: _) own h => end_automatic own h a
  | PInside _ x => Storage.permitted x
  | _ => True
  end.

Local Lemma auto_fresh : forall E own h v, tidy E own h -> new_automatic own h v.
Proof.
  intros * [[_ [Lower _]] Before].
  assert (Fresh : own (next (client h)) = false).
  { destruct (own (next (client h))) eqn:Claim; [|reflexivity].
    exact (False_rect _ (Nat.lt_irrefl _ (Before _ Claim))). }
  split; [exact Fresh|]. split.
  - apply NativeCxxHeapLogic.below_lookup. intros x cl At.
    exact (Lower _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ At)).
  - split; [exact (declared_view own _ _ Fresh)|].
    rewrite retired_head. cbn [NativeUnrBufferClient.declared client memory next]. now rewrite Nat.eqb_refl.
Qed.

(* On a reachable client step, a refused or stale place would give
   Fault Access, including during member unwinding. Use the same
   generation for the projection and the backing store. *)
Local Lemma can_step : forall E rho state,
  resident (Within point (E,(rho,state))) ->
  (forall op, stepP (E,(rho,state)) <> Some (Fault op,(E,(rho,PStopped Undefined)))) ->
  permitted state.
Proof.
  intros E rho [c K own h|e K own h|m x|] [Names Good] Safe; try exact I.
  - destruct c; try exact I; try solve [exact (auto_fresh _ _ _ _ Good)].
    all: unfold stepP, advance, ppace in Safe; cbn [fst snd pstep pperform parranges] in Safe.
    4,5: destruct (lookup (root p) (memory (client h))) as [cl|] eqn:At;
      [|exact (False_rect _ (Safe Access eq_refl))];
      destruct (current p cl) eqn:Ok;
      [exact (live_root _ _ _ _ _ Good At Ok)|exact (False_rect _ (Safe Access eq_refl))].
    1,2: destruct (whole own p) eqn:Separate; [exact (False_rect _ (Safe Access eq_refl))|];
      destruct (resolve kernel_anatomy own h p) as [l|] eqn:Loc;
      [|exact (False_rect _ (Safe Access eq_refl))];
      destruct (spot_fetch h l) as [v|] eqn:Read; [|exact (False_rect _ (Safe Access eq_refl))];
      eapply accessed; [exact Good|exact Separate| |exact I];
      exists v; pose proof (proj1 (resolve_argument _ _ _ _ _ _ (proj1 Good) Loc
        (whole_false _ _ Separate) Read)) as Fetch; first [exact Fetch|split; [exact Fetch|]].
    + destruct v; first [reflexivity|exact (False_rect _ (Safe Access eq_refl))].
    + destruct (assigned own structural h p v) as [z|] eqn:Put;
        [|exact (False_rect _ (Safe Access eq_refl))].
      assert (Separate : whole own p = false).
      { unfold whole. destruct (own (root p)) eqn:Claim; [|reflexivity].
        destruct (NativeCxxValue.path p) eqn:Route; [|reflexivity].
        now rewrite (assigned_whole _ _ _ _ _ Claim Route) in Put. }
      pose proof (assigned_shows _ _ structural h p v (proj1 Good) (whole_false _ _ Separate)) as View.
      rewrite Put in View.
      destruct (assign structural (memory (view kernel_anatomy own h)) p v) as [M|] eqn:At; [|discriminate].
      eapply accessed; [exact Good|exact Separate|exists M; exact At|].
      exists z,M. split; [exact Put|]. split; [exact (assignment _ _ _ _ _ _ Put Names)|].
      split; [exact At|]. exact (f_equal (fun o => match o with Some t => t | None => client h end) View).
    + destruct K as [|[a| | | | | |] K]; try exact I.
      destruct (retired a h) eqn:Release; [exact (automatic_end _ _ _ _ Names Release)|].
      exact (False_rect _ (Safe Destroy eq_refl)).
  - destruct K as [|[a| | | | | |] K]; try exact I.
    unfold stepP, advance, ppace in Safe. cbn [fst snd pstep punwind parranges] in Safe.
    destruct (retired a h) eqn:Release; [exact (automatic_end _ _ _ _ Names Release)|].
    exact (False_rect _ (Safe Destroy eq_refl)).
  - apply (Storage.member_permissions E (kernel_buffer E) x Names (proj1 Good)).
    intros op Bad. apply (Safe op). unfold stepP, advance, ppace.
    destruct x; [| |discriminate Bad];
      cbn [fst snd pstep pleave parranges]; rewrite Bad; reflexivity.
Qed.

Definition memory_at u :=
  resident u /\ match u with Calling _ _ _ _ => True | Within _ (_,(_,p)) => permitted p end.

Theorem memory_prefix : forall prior f s es u, let H := integrated prior in
  start H source_octets f s -> NativeUnrTarget.path H s es u -> memory_at u.
Proof.
  intros prior f s es u H Start Path.
  pose proof (resident_prefix prior _ _ _ _ Start Path) as Live. split; [exact Live|].
  destruct u as [|[E [rho p]]]; [exact I|].
  apply (can_step E rho p Live). intros op Bad.
  destruct s as [i sigma pi|]; [|exact (proj2 Start)].
  destruct (NativeUnrIntegrated.original prior _ _ Start) as (j & Read & Symbol & _).
  change (Some (NativeUnrEveryPlatform.answered i pi) = Some j) in Read.
  injection Read as <-. rewrite symbol_answered in Symbol. subst f.
  exact (proj1 (NativeUnrCallCoverage.client_step prior _ _ _ _ _ _ _ Start Path Bad)).
Qed.

Local Abbreviation running E sigma own h r := (E,(sigma,PRunning (Return r) [] own h)).

Import NativeUnrTableLogic.
Definition observed (t : state) (r : ending rv) := match r with
  | Normal v => Returned t v | Thrown ex => Raised t ex end.
Definition last_action (r : ending rv) := NativeUnrTarget.Action
  (match r with Normal _ => Control | Thrown _ => Unwind end).
Definition leaving E sigma own h (r : ending rv) : point :=
  (E,(sigma,match r with
   | Normal v => PRunning (Return v) [] own h | Thrown ex => PUnwound ex [] own h end)).

(* A stopped configuration only exposes the client's final state. Read
   the member store from its real predecessor before projecting that state. *)
Theorem last_store : forall y es z, walks y es z ->
  exitP y = None -> present (snd (snd y)) ->
  forall t r, exitP z = Some (observed t r) ->
  exists fs E sigma own h, es = fs ++ [last_action r] /\
    walks y fs (leaving E sigma own h r) /\ numbered h /\ t = view kernel_anatomy own h.
Proof.
  intros y es z Reach. induction Reach as [y|y e y' es z Step Tail IH];
    intros Live Names t r End; [congruence|].
  pose proof (proj1 (numbered_step _ _ _ Step Names)) as Next.
  destruct (exitP y') as [o|] eqn:Now.
  - pose proof (NativeUnrBufferEndpoint.final _ _ Now) as Stop.
    assert (Final : es = [] /\ z = y').
    { inversion Tail; subst; [now split|congruence]. }
    destruct Final as [-> ->]. destruct y' as [B [tau p]].
    cbn [exitP] in End. destruct p; try discriminate End. injection End as ->.
    destruct y as [E [sigma x]]. destruct r.
    all: destruct Next as (own & h & Before & Num & Eq & Event);
      cbn [fst snd] in Before; subst x e; exists [],E,sigma,own,h.
    all: split; [reflexivity|].
    all: split; [exact (Stay point event stepP _)|exact (conj Num Eq)].
  - assert (Num : present (snd (snd y'))).
    { unfold exitP in Now. destruct (snd (snd y')); first [exact Next|discriminate Now]. }
    destruct (IH eq_refl Num t r End) as (fs & E & sigma & own & h & -> & Earlier & N & Eq).
    exists (e :: fs),E,sigma,own,h. split; [reflexivity|]. split; [econstructor; eassumption|now split].
Qed.

(* The caller can see no surviving buffer. All of its client names are
   the original ones, while buffer names start at the incoming clock. *)
Lemma visible_client : forall i E sigma own h r d,
  observes i (leaving E sigma own h r) d ->
  view kernel_anatomy own h = client h /\
  NativeCxxLogic.below (next (client h)) (memory (client h)) /\
  forall a cl, In (a,cl) (memory (client h)) -> own a = false.
Proof.
  intros i E sigma own h r [tau x] (_ & Owed & _ & [_ Seen] & Tracked).
  set (s := view kernel_anatomy own h).
  assert (Kept : forall a cl, In (a,cl) (memory (client h)) -> a < next (client h)).
  { destruct r; cbn [leaving snd] in Seen; inversion Seen; subst;
      match goal with H : tidy _ _ _ |- _ => exact (proj1 (proj2 (proj1 H))) end. }
  assert (Active : exists G, accounts own G /\ led i G (tau,
    match r with Normal v => Running (Return v) [] s | Thrown e => Unwound e [] s end)).
  { destruct r; cbn [leaving snd] in Seen,Tracked; inversion Seen; subst x;
      destruct Tracked as (G & Prefix & Accounts & _); exists G; exact (conj Accounts Prefix). }
  destruct Active as (G & Accounts & Prefix).
  pose proof (NativeUnrBufferActive.prefix_names _ _ _ Owed Prefix) as Layout.
  assert (Base : map fst (memory s) = map fst (memory (store_at i)))
    by (destruct r; exact Layout).
  assert (Clear : forall a cl, In (a,cl) (memory (client h)) -> own a = false).
  { intros a cl Inc. destruct (own a) eqn:Held; [|reflexivity].
    pose proof (proj1 (Accounts _ Held)) as Object.
    destruct (NativeUnrBufferDefinitions.split_call i) as [Def|Check].
    { rewrite (NativeUnrBufferDefinitions.definition_objects _ _ _ Owed Def Prefix) in Object.
      contradiction. }
    assert (Name : In a (map fst (memory s))).
    { unfold s,view. cbn [memory]. rewrite map_map. exact (in_map fst _ (a,cl) Inc). }
    rewrite Base in Name.
    destruct (NativeUnrBufferActive.checking_history _ _ _ Check Owed Prefix) as [_ [_ [Bad|[_ Names]]]].
    { destruct r; destruct Bad; discriminate. }
    exact (False_rect _ (Nat.lt_irrefl _ (Nat.le_lt_trans _ _ _ (proj1 (Names _ Object))
      (NativeUnrBufferActive.checking_below i Check Owed a Name)))). }
  split.
  - unfold s. rewrite (view_owned (fun _ => false) own h Clear).
    change (view kernel_anatomy (fun _ => false) (bare (client h)) = client h).
    apply bare_view.
  - split; [|exact Clear]. intros a cl Read.
    exact (Kept _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Read)).
Qed.

(* The prefix ends immediately before return or unwind. Both allocator
   counters come from the physical store on that execution. *)
Theorem exit_blocks : forall prior f s es u t r,
  let G := integrated prior in
  start G source_octets f s ->
  NativeUnrTarget.path G s es u ->
  observe_exit G u = Some (observed t r) ->
  exists fs E sigma own h, es = fs ++ [last_action r] /\
    NativeUnrTarget.path G s fs (Within point (leaving E sigma own h r)) /\
    numbered h /\ t = client h /\ NativeCxxLogic.below (next t) (memory t) /\
    forall a cl, In (a,cl) (memory t) -> own a = false.
Proof.
  intros prior f [i sigma pi|y] es [a tau rho|z] t r G Start Run Exit;
    try discriminate Exit; [|exact (False_rect _ (proj2 Start))].
  destruct (NativeUnrIntegrated.inside prior _ _ _ _ _ _ Start Run)
    as (gs & -> & Symbol & _ & _ & _ & Match & W).
  replace f with (symbol i) in Start by (destruct i; exact Symbol).
  destruct (last_store _ _ _ W eq_refl (numbered_none _ _ _ _ _) t r Exit)
    as (fs & E & picks & own & h & -> & Prefix & Names & Final).
  exists (NativeUnrTarget.Action Control :: fs),E,picks,own,h. split; [reflexivity|]. split.
  - apply NativeUnrIntegratedOrder.launch_walk; [exact Start|exact Prefix].
  - destruct Match as [_ All]. destruct (All _ _ Prefix) as (gs & d & View & _).
    destruct (visible_client _ _ _ _ _ _ _ View) as (Client & Low & Clear).
    rewrite Client in Final. subst t. exact (conj Names (conj eq_refl (conj Low Clear))).
Qed.

(* The same prefix supplies the actual storage refusal. The terminal
   unwind event itself cannot account for an allocator request. *)
Theorem caller_exit : forall prior f s es u o,
  let G := integrated prior in
  start G source_octets f s -> NativeUnrTarget.path G s es u ->
  observe_exit G u = Some o ->
  exists i, observe_arguments G s = Some i /\ post i es o /\
    exists t r, o = observed t r /\
    exists fs E sigma own h, es = fs ++ [last_action r] /\
      NativeUnrTarget.path G s fs (Within point (leaving E sigma own h r)) /\
      numbered h /\ t = client h /\ NativeCxxLogic.below (next t) (memory t) /\
      (forall a cl, In (a,cl) (memory t) -> own a = false) /\
      NativeUnrInputBoxes.inputs i h /\
      match r with Normal _ => True | Thrown ex => caused (environment i) fs ex end.
Proof.
  intros prior f s es u o G Start Run Exit.
  destruct (original prior _ _ Start) as (j & Begin & Sym & Rep & _).
  assert (Pub : f = entry_point \/ f = define_point)
    by (rewrite <- Sym; destruct j; first [left; reflexivity|right; reflexivity]).
  destruct (proj2 (proj1 (integrated_refined prior) f Pub) _ Start)
    as (i & Read & _ & _ & _ & All).
  destruct (All _ _ Run) as [_ Tail].
  change (observe_exit (integrated prior) u = Some o) in Exit. rewrite Exit in Tail.
  destruct Tail as [_ Post]. rewrite Read in Begin. injection Begin as <-.
  exists i. split; [exact Read|]. split; [exact Post|].
  assert (Ends : exists t r, o = observed t r).
  { destruct o as [t v|t ex| |].
    - exists t,(Normal v). reflexivity.
    - exists t,(Thrown ex). reflexivity.
    - destruct i; first [exact (False_rect _ (proj2 Post))|exact (False_rect _ (proj1 (proj2 Post)))].
    - destruct i; first [exact (False_rect _ (proj2 Post))|exact (False_rect _ (proj1 (proj2 Post)))]. }
  destruct Ends as (t & r & ->).
  destruct (exit_blocks prior f s es u t r Start Run Exit)
    as (fs & E & sigma & own & h & Eq & Before & Names & State & Low & Clear).
  exists t,r. split; [reflexivity|]. exists fs,E,sigma,own,h.
  split; [exact Eq|]. split; [exact Before|]. split; [exact Names|].
  split; [exact State|]. split; [exact Low|]. split; [exact Clear|]. split.
  { apply NativeUnrInputBoxes.from_image; [exact Names|exact Rep|].
    destruct i,r; try exact I; rewrite <- State; exact (proj1 (proj2 (proj2 Post))). }
  destruct r as [v|ex]; [exact I|].
  destruct (proj1 Post) as (op & part & ds & Request & Refused).
  exists op,part,ds. split; [|exact Refused].
  rewrite Eq in Request. apply in_app_or in Request as [First|[Bad|Bad]];
    [exact First|discriminate Bad|contradiction].
Qed.

Theorem returned_blocks : forall prior f s es u t r,
  let G := integrated prior in
  start G source_octets f s ->
  NativeUnrTarget.path G s es u ->
  observe_exit G u = Some (Returned t r) ->
  exists fs E sigma own h, es = fs ++ [NativeUnrTarget.Action Control] /\
    NativeUnrTarget.path G s fs (Within point (running E sigma own h r)) /\
    numbered h /\ t = client h.
Proof.
  intros prior f s es u t r G Start Run Exit.
  destruct (caller_exit prior f s es u _ Start Run Exit)
    as (i & _ & _ & y & [v|ex] & Last & fs & E & sigma & own & h & Eq & Path & Names & State & _).
  2: discriminate Last.
  injection Last as <- <-.
  exists fs,E,sigma,own,h. exact (conj Eq (conj Path (conj Names State))).
Qed.

Theorem checked_blocks : forall prior c im s es u t r,
  let G := integrated prior in
  start G source_octets entry_point s ->
  observe_arguments G s = Some (Check c im) ->
  NativeUnrTarget.path G s es u ->
  observe_exit G u = Some (Returned t r) ->
  exists fs E sigma own h, es = fs ++ [NativeUnrTarget.Action Control] /\
    NativeUnrTarget.path G s fs (Within point (running E sigma own h r)) /\
    numbered h /\ t = client h.
Proof.
  intros prior c im s es u t r G Start _ Run Exit.
  exact (returned_blocks prior entry_point _ _ _ _ _ Start Run Exit).
Qed.

(* Recover and unwind against the physical allocator at the last
   return step. Every earlier block continues to denote the same cell. *)
Module C := NativeKernelCapabilityMembers.
Module S := NativeUnrSpecialAcceptanceStorage.
Module R := NativeUnrSpecialReturn.
Module T := NativeUnrTableMachine.
Definition published_on c t result v h :=
  exists P n z p, let r := revision c in
    result = RVal (S.wrapped true (S.payload P r true)) /\
    C.claim (S.payload P r true) = Some (v,r) /\
    NativeUnrSpecialGoals.enlarged n h z /\ numbered z /\
    R.conversion (machine c) h n z P p r true /\
    let w := C.acceptance_object p r true in
    let init := HStore t (autos h) (blocks z) (operation h) (asked h) in
    forall k K, NativeUnrTableLogic.reach (machine c) NativeUnrSpecialSource.kernel_special
      (T.TRunning (R.into_expected w k) K init)
      (fun ns y => ns = [] /\ exists d, y = T.TRunning (k (S.wrapped true w)) K d /\
        NativeUnrTableTree.aged init d /\ numbered d /\
        (forall a, a < next (blocks h) ->
          lookup a (memory (blocks d)) = lookup a (memory (blocks h))) /\
        NativeUnrBoxProjection.returned_boxes (machine c) h n P p r d /\
        NativeUnrInputBoxes.comparison c h n p d /\
        NativeUnrPublicationReturn.forwarded (machine c) h n P p r d).

(* The frame and the table return through different arenas. Only the
   actual numbered blocks at this exit and the same public caller matter. *)
Lemma publication_at : forall c im es t result v h,
  represented (Check c im) -> post (Check c im) es (Returned t result) ->
  verdict_of result = Publishes v -> NativeUnrPublicationReturn.returned_publication c result v t ->
  numbered h -> t = client h -> published_on c t result v h.
Proof.
  intros c im es t result v h Represented Post Verdict Publish Names State.
  destruct (proj2 (proj2 Post)) as (Image & _ & _ & _ & Accepted).
  destruct h as [t0 a D op j]. cbn [client] in State. subst t.
  destruct (Publish a D op j Names) as (P & n & z & p & Same & Claim & More & Nz & Built & After).
  exists P,n,z,p. split; [exact Same|]. split; [exact Claim|]. split; [exact More|].
  split; [exact Nz|]. split; [exact Built|].
  intros w init k K. eapply NativeUnrTableLogic.reach_mono; [exact (After k K)|].
  intros ns y (-> & d & -> & Age & Nd & Received).
  split; [reflexivity|]. exists d. split; [reflexivity|]. split; [exact Age|].
  split; [exact Nd|]. split.
  - intros x Lt. rewrite (proj1 (proj2 Age)). exact (NativeUnrSpecialCopy.enlarged_keeps _ _ _ _ More Lt).
  - split; [exact (NativeUnrBoxProjection.after_conversion _ _ _ _ _ _ _ _ Built (proj1 (proj2 Age)))|].
    split; [|exact Received].
    eapply NativeUnrInputBoxes.checked_goal;
      [exact Represented|rewrite (proj1 Age); exact Image|exact (Accepted v Verdict)|
       exact Claim|exact Built|exact (proj1 (proj2 Age))].
Qed.

Theorem publication_heap : forall prior c im s es u t result v,
  let G := integrated prior in
  start G source_octets entry_point s ->
  observe_arguments G s = Some (Check c im) ->
  NativeUnrTarget.path G s es u ->
  observe_exit G u = Some (Returned t result) -> verdict_of result = Publishes v ->
  post (Check c im) es (Returned t result) /\
  exists fs E sigma own h, es = fs ++ [NativeUnrTarget.Action Control] /\
    NativeUnrTarget.path G s fs (Within point (running E sigma own h result)) /\
    numbered h /\ t = client h /\
    published_on c t result v h.
Proof.
  intros prior c im s es u t result v G Start Args Run Exit Verdict.
  destruct (check_storage prior c im s es u _ Start Args Run Exit) as [Post Returned].
  destruct (Returned v Verdict) as [_ Publish].
  destruct (original prior _ _ Start) as (i & Read & _ & Represented & _).
  change (observe_arguments (integrated prior) s = Some (Check c im)) in Args.
  rewrite Args in Read. injection Read as <-.
  destruct (checked_blocks prior c im s es u t result Start Args Run Exit)
    as (fs & E & sigma & own & h & Eq & Before & Names & State).
  split; [exact Post|]. exists fs,E,sigma,own,h. split; [exact Eq|]. split; [exact Before|].
  split; [exact Names|]. split; [exact State|].
  exact (publication_at c im es t result v h Represented Post Verdict Publish Names State).
Qed.

Import NativeCxxLogic NativeCxxHeapLogic NativeKernelObjects NativeKernelLent NativeKernelLentPlaces
  NativeKernelReachedTokens NativeUnrImportedHistory NativeUnrPublicationHistory NativeUnrTableMachine
  NativeUnrTableLibrary NativeUnrTableLogic NativeUnrTableTree NativeUnrSpecialLibrary NativeUnrSpecialSource
  NativeUnrSpecialGoals NativeUnrSpecialStores NativeUnrSpecialEffects NativeUnrSpecialContext NativeUnrSpecialCapability
  NativeUnrCapabilityMove.

(* Both the source and the destination of the move are caller places.
   Their roots differ, irrespective of how deep the Context is nested. *)
Lemma different_roots : forall p q, version p = None -> version q = None ->
  root p <> root q -> untouched (Raw p) (Raw q).
Proof.
  intros p q P Q Ne b h v z Put. rewrite assign_is in Put.
  eapply putting_other; [exact Put|exact P|exact Q|right; left; exact Ne].
Qed.

(* Normalize the physical address only after the actual source read has
   validated the generation. The original source address is used by
   return and the two physical roots stay distinct. *)
Definition context_operations t h p ds rev :=
  let v := enc_context ds rev in let m := NativeUnrDefinitionParameter.local_view p in
  let q := at_cell (next t) in let l := Raw q in
  let z := lent_store h (enc_context [] None) in
  fetch (memory t) p = Some v /\ settled_at h m v /\
  (forall points, NativeUnrReturnMoves.returned_by_name t p v h m v
    (enc_context [] None) points [] (RClass C_Context)) /\
  (forall a, (twp a kernel_special (call false of_any 45%positive [HMove m]) z
    (fun ns y r => ns = [] /\ r = Normal (HVal v) /\ leaves m (enc_context [] None) z y) /\
    twp a kernel_special (call false of_any 46%positive [HLoc l; HMove m]) z
    (fun ns y r => ns = [] /\ r = Normal (HLoc l) /\
      exchanged l v m (enc_context [] None) [] z y)) /\
    forall k K, assigned_at a z (next t) 0 ds rev m k K) /\
  (forall a, let kept := fun ns y r => ns = [] /\ aged h y /\ r = Normal (HLoc m) in
    twp a kernel_special (call false of_any 44%positive [HLoc m; HLoc m]) h kept /\
    twp a kernel_special (call false of_any 46%positive [HLoc m; HMove m]) h kept) /\
  forall a k K depth, exists events y r,
    truns a kernel_special (TRunning (prepare_context m k) K h) events
      (spelled a (next t) v) (lands k K y r) /\ Forall defined events /\
    rested h y /\ memory (blocks y) = memory (blocks h) /\
    NativeCxxMachine.copy a v depth t = Some
      match r with Normal w => Returned (client y) w | Thrown e => Raised (client y) e end /\
    match r with Normal w => w = v /\ blocks y = blocks h | Thrown e => caused a events e end.

Local Lemma use_context : forall t h p ds rev, numbered h -> t = client h ->
  below (next t) (memory t) -> fetch (memory t) p = Some (enc_context ds rev) ->
  context_operations t h p ds rev.
Proof.
  intros t h p ds rev Names State Low Read. cbv beta delta [context_operations]. intros v m q l z.
  assert (Source : settled_at h m v).
  { apply NativeUnrDefinitionParameter.live. now rewrite <- State. }
  split; [exact Read|]. split; [exact Source|].
  split; [intro points; exact (NativeUnrReturnMoves.context_return t p h m points ds _ Read Source)|].
  split.
  - intro a. subst t. pose proof (Nat.lt_neq _ _ (fetch_root _ _ _ _ Read Low)) as Apart.
    assert (Old : settled_at z m v).
    { split; [|repeat split]. unfold m,z. cbn [spot_fetch NativeUnrDefinitionParameter.local_view lent_store with_loan client memory].
      rewrite fetch_there by exact Apart. exact (proj1 Source). }
    assert (New : settled_at z l (enc_context [] None))
      by exact (raw_cell z (next (client h)) 0 (enc_context [] None)
        (loan_there (client h) (enc_context [] None))).
    assert (Separated : apart l m).
    { split; apply different_roots; try reflexivity; [exact (not_eq_sym Apart)|exact Apart]. }
    split; [exact (context_moves a z l m [] None ds rev New Old Separated Names)|].
    intros k K. exact (context_assigned_at a z (next (client h)) 0 [] None ds rev m k K
      (loan_there (client h) (enc_context [] None)) Old Separated Names).
  - split; [intro a; exact (context_self a h m ds _ Source)|].
    rewrite State. intros a k K depth. exact (context_copied a h m ds _ k K depth Source Names).
Qed.

Definition installed_on n prior x t h :=
  exists d token, denoted x d /\ n <= token < next t /\ earlier_than (store_before x) prior token /\
    context_operations t h (context_place x) (context_definitions x ++ [d]) (Some token).

Local Lemma install : forall n prior x t h,
  numbered h -> t = client h -> below (next t) (memory t) ->
  (exists d token, denoted x d /\
    fetch (memory t) (context_place x) = Some (enc_context (context_definitions x ++ [d]) (Some token)) /\
    n <= token < next t /\ earlier_than (store_before x) prior token) ->
  installed_on n prior x t h.
Proof.
  intros n prior x t h Names State Low (d & token & D & Read & Fresh & Earlier).
  exists d,token. exact (conj D (conj Fresh (conj Earlier (use_context _ _ _ _ _ Names State Low Read)))).
Qed.

Theorem defined_context : forall n past extra x s es u t,
  let prior := watermark n :: extra in let G := integrated prior in
  NativeUnrFreshHost.history n past ->
  start G source_octets define_point s -> observe_arguments G s = Some (Define x) ->
  NativeUnrTarget.path G s es u -> observe_exit G u = Some (Returned t success) ->
  NativeUnrDefinitionParameter.delivered (NativeObligations.host x) (bare (store_before (imported x prior)))
    (context_place x) (context_before x) (definition_argument x) (given_definition x) /\
  extends_well (imported x prior) (Some (Returned t success)) /\
  NativeUnrFreshHost.history (next t) (exit_context x t ++ incoming (store_before x) extra ++ past) /\
  exists fs E sigma own h, es = fs ++ [NativeUnrTarget.Action Control] /\
    NativeUnrTarget.path G s fs (Within point (running E sigma own h success)) /\
    numbered h /\ t = client h /\ below (next t) (memory t) /\
    installed_on n (extra ++ past) x t h.
Proof.
  intros n past extra x s es u t prior G History Start Args Run Exit.
  destruct (define_storage n past extra x s es u _ t History Start Args Run Exit eq_refl)
    as (_ & Result & Advanced & Success).
  destruct (caller_exit prior define_point _ _ _ _ Start Run Exit)
    as (i & Entry & _ & y & [r|e] & End & fs & E & sigma & own & h & Eq & Before &
        Names & State & Low & _ & Delivery & _); [|discriminate End].
  injection End as <- <-. change (observe_arguments G s = Some i) in Entry.
  rewrite Args in Entry. injection Entry as <-.
  split; [exact (Delivery (bare (store_before (imported x prior))) eq_refl (numbered_none _ _ _ _ _))|].
  split; [exact Result|]. split; [exact Advanced|]. exists fs,E,sigma,own,h.
  split; [exact Eq|]. split; [exact Before|]. split; [exact Names|].
  split; [exact State|]. split; [exact Low|].
  exact (install _ _ x t h Names State Low (Success eq_refl)).
Qed.

(* The member allocator is part of the last running configuration.
   Identification of the returned value alone would not identify it. *)
Local Lemma same_return : forall prior f s fs E sigma own h gs F rho held b r,
  let G := integrated prior in
  start G source_octets f s ->
  NativeUnrTarget.path G s fs (Within point (running E sigma own h r)) ->
  NativeUnrTarget.path G s gs (Within point (running F rho held b r)) ->
  fs ++ [NativeUnrTarget.Action Control] = gs ++ [NativeUnrTarget.Action Control] ->
  h = b.
Proof.
  intros prior f [i tau pi|y] fs E sigma own h gs F rho held b r G Begin One Two Eq;
    [|exact (False_rect _ (proj2 Begin))].
  apply app_inv_tail in Eq. subst gs.
  destruct (NativeUnrIntegrated.inside prior _ _ _ _ _ _ Begin One)
    as (es & -> & _ & _ & _ & _ & _ & Left).
  destruct (NativeUnrIntegrated.inside prior _ _ _ _ _ _ Begin Two)
    as (tail & Eq & _ & _ & _ & _ & _ & Right).
  injection Eq as <-.
  assert (Unique : forall x ops z, walks x ops z -> forall z', walks x ops z' -> z = z').
  { intros * Run. induction Run as [x|x op u ops z Step _ IH]; intros z' Other;
      inversion Other as [|? ? w ? ? Next Rest]; subst; [reflexivity|].
    rewrite Step in Next. injection Next as <-. exact (IH _ Rest). }
  pose proof (Unique _ _ _ Left _ Right) as Same. now injection Same.
Qed.

(* Check publishes from precisely this store. Every successful define
   yields a live Context with a fresh revision, even without a session.
   A session additionally keeps the entire caller history. *)
Definition transfers prior i t r h :=
  (forall c im result v, i = Check c im -> r = Normal result -> verdict_of result = Publishes v ->
    published_on c t result v h) /\
  (forall x, i = Define x -> r = Normal success ->
    extends_well (imported x prior) (Some (Returned t success)) /\
    installed_on (next (bring_in (store_before x) prior)) prior x t h /\
    forall n past extra, prior = watermark n :: extra -> NativeUnrFreshHost.history n past ->
      NativeUnrFreshHost.history (next t) (exit_context x t ++ incoming (store_before x) extra ++ past) /\
      installed_on n (extra ++ past) x t h).

Theorem transfer_exit : forall prior f s i es u t r fs E sigma own h,
  let G := integrated prior in
  start G source_octets f s -> observe_arguments G s = Some i ->
  NativeUnrTarget.path G s es u -> observe_exit G u = Some (observed t r) ->
  es = fs ++ [last_action r] ->
  NativeUnrTarget.path G s fs (Within point (leaving E sigma own h r)) ->
  numbered h -> t = client h -> below (next t) (memory t) ->
  transfers prior i t r h.
Proof.
  intros prior f s i es u t r fs E sigma own h G Start Args Run Exit Len Last Names State Low.
  destruct (original prior _ _ Start) as (j & Read & Symbol & _).
  change (observe_arguments G s = Some j) in Read. rewrite Args in Read. injection Read as <-.
  split.
  - intros c im result v -> -> Verdict. cbn [symbol] in Symbol. subst f.
    destruct (publication_heap prior c im s es u t result v Start Args Run Exit Verdict)
      as (_ & gs & F & rho & take & b & Size & Path & _ & _ & Published).
    pose proof (same_return prior _ _ _ _ _ _ h _ _ _ _ b result Start Last Path
      (eq_trans (eq_sym Len) Size)) as ->. exact Published.
  - intros x -> ->. cbn [symbol] in Symbol. subst f.
    destruct (project_exit prior _ _ _ _ _ _ Start Args Run Exit) as (a & gs & z & Begin & A & Path & End).
    split; [exact (proj2 (live_exit prior x a gs z _ t Begin A Path End eq_refl))|].
    split.
    { destruct (issued_fresh prior x a gs z t Begin A Path End) as (_ & _ & Installed).
      exact (install _ _ x t h Names State Low Installed). }
    intros n past extra -> History.
    destruct (defined_context n past extra x s es u t History Start Args Run Exit)
      as (_ & _ & Later & qs & F & rho & take & b & Size & Back & _ & _ & _ & Installed).
    pose proof (same_return (watermark n :: extra) _ _ _ _ _ _ h _ _ _ _ b success Start Last Back
      (eq_trans (eq_sym Len) Size)) as ->. exact (conj Later Installed).
Qed.

From CppL Require NativeUnrIntegratedContinuation NativeKernelObjectMatch NativeKernelPublicStack
  NativeKernelOpenCaller.

Definition receiver i :=
  match i with
  | Check c _ => context_argument c
  | Define x => RLoc (context_place x)
  | CheckGap c _ => open_context_argument c
  | DefineGap x => RLoc (open_context_place x)
  end.

(* The very Context which can seed the next invocation is available
   for all the member operations, including after a refusal or unwind. *)
Definition retained_on i t h :=
  let loc := NativeUnrInputBoxes.located t (receiver i) in
  exists ds rev, NativeUnrIntegratedContinuation.retained i t = Some (enc_context ds rev) /\
    context_operations (fst loc) (with_client (fst loc) h) (snd loc) ds rev.

Local Lemma receiver_value : forall i es t r, post i es (observed t r) ->
  exists ds rev, NativeUnrIntegratedContinuation.retained i t = Some (enc_context ds rev) /\
    NativeKernelObjectMatch.argument_value (memory t) (receiver i) = Some (enc_context ds rev).
Proof.
  intros [c im|x|c im|x] es t r [_ R].
  - exists (definitions c),(revision c). split; [reflexivity|].
    assert (Image : NativeKernelPublicStack.check_caller c im t = true)
      by (destruct r; exact (proj1 (proj2 R))).
    unfold NativeKernelPublicStack.check_caller, NativeKernelPublicStack.check_slots in Image.
    rewrite !andb_true_iff in Image. destruct Image as [[_ [[[Read _] _] _]] _].
    exact (proj1 (NativeKernelObjectMatch.exact_argument _ _ _) Read).
  - destruct r as [v|e].
    + destruct R as [_ (M & _ & [(d & token & g & a & j & b & _ & _ & _ & _ & _ & _ & F & _)|
        (e & _ & _ & F)])].
      * exists (context_definitions x ++ [d]),(Some token). exact (conj F F).
      * exists (context_definitions x),(context_revision x). exact (conj F F).
    + destruct R as (_ & _ & _ & _ & F). exists (context_definitions x),(context_revision x). exact (conj F F).
  - exists (open_definitions c),(open_revision c). split; [reflexivity|].
    assert (Image : NativeKernelOpenCaller.open_caller c im t = true)
      by (destruct r; exact (proj1 (proj2 R))).
    unfold NativeKernelOpenCaller.open_caller, NativeKernelOpenCaller.open_slots in Image.
    rewrite !andb_true_iff in Image. destruct Image as [[_ [[[Read _] _] _]] _].
    exact (proj1 (NativeKernelObjectMatch.exact_argument _ _ _) Read).
  - exists (open_held x),(open_held_revision x).
    destruct r; [destruct R as [[_ [_ F]] _]|destruct R as [[_ [_ [_ F]]] _]]; exact (conj F F).
Qed.

Theorem retained_context : forall i es t r h, post i es (observed t r) ->
  numbered h -> below (next t) (memory t) -> retained_on i t h.
Proof.
  intros i es t r h Result Names Low.
  destruct (receiver_value _ _ _ _ Result) as (ds & rev & Get & Match).
  destruct (NativeUnrInputBoxes.live_location t (receiver i) _ Low Match) as [Fresh Read].
  set (loc := NativeUnrInputBoxes.located t (receiver i)).
  exists ds,rev. split; [exact Get|].
  exact (use_context (fst loc) (with_client (fst loc) h) (snd loc) ds rev Names eq_refl Fresh Read).
Qed.
