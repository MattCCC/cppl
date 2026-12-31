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
From CppL Require NativeUnrSpecialCopy NativeUnrSpecialSource NativeUnrSpecialAcceptanceStorage
  NativeUnrTableLogic NativeUnrTableTree NativeUnrTableMachine NativeKernelCapabilityMembers.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).

Lemma assignment : forall own b h p v z,
  assigned own b h p v = Some z -> numbered h -> numbered z.
Proof.
  intros * Step Names. unfold assigned in Step.
  destruct (resolve kernel_anatomy own h p) as [[q|q|q|q]|]; try discriminate Step.
  - destruct (spot_assign false h (Slot q) v) as [y|] eqn:Write; [|discriminate Step].
    pose proof (numbered_assign _ _ _ _ _ Write Names) as Next.
    destruct b; [|now injection Step as <-].
    unfold renewed in Step. destruct (lookup _ _); [|discriminate Step].
    exact (numbered_assign _ _ _ _ _ Step Next).
  - destruct (own (root p)); [discriminate Step|].
    exact (numbered_assign _ _ _ _ _ Step Names).
Qed.

Lemma retirement : forall a h z, retired a h = Some z -> numbered h -> numbered z.
Proof.
  intros * Step Names. unfold retired in Step. destruct (release _ _); [|discriminate Step].
  injection Step as <-. exact Names.
Qed.

(* A join can replace a client cell or retire ownership of a buffer.
   Its backing blocks are precisely those returned by the member. *)
Lemma member_back : forall E m h r v own z,
  j_back (joint_of (member E) m) h r = Some (v,own,z) -> blocks z = blocks h.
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
  | _ => present q end.

Lemma member_step : forall E m x e y,
  bstep E (kernel_buffer E) x = Some (e,y) ->
  numbered_at x -> returned_from (PInside m x) e (inside m y).
Proof.
  intros * Step Names.
  pose proof (numbered_bstep _ _ _ _ _ Step Names) as Next.
  destruct y as [| |[| | |]]; first [exact Next|exact I].
Qed.

Local Abbreviation one E := (pstep E enter open (kernel_buffer E) join (member E)).

Theorem carried : forall E pick p e q, one E pick p = Some (e,q) ->
  present p -> returned_from p e q.
Proof.
  intros E pick [c K own h|ex K own h|m x|o] e q Step Names;
    cbn [pstep] in Step; [| | |discriminate Step]; cbn [present] in Names.
  - destruct c; cbn [pperform] in Step;
      repeat match type of Step with context [match ?t with _ => _ end] => destruct t eqn:? end;
      unfold pwrong in Step; injection Step as <- <-;
      first [exact I | exact Names | eapply assignment; eassumption | eapply retirement; eassumption |
             exists own,h; exact (conj eq_refl (conj Names (conj eq_refl eq_refl)))].
  - unfold punwind in Step.
    repeat match type of Step with context [match ?t with _ => _ end] => destruct t eqn:? end;
      unfold pwrong in Step; injection Step as <- <-;
      first [exact I | exact Names | eapply retirement; eassumption].
  - destruct x as [b K h|ex K h|[h r|h ex| |]]; cbn [pleave] in Step.
    1,2: destruct (bstep _ _ _) as [[op y]|] eqn:Move; [|discriminate Step];
      injection Step as <- <-; exact (member_step _ _ _ _ _ Move Names).
    + destruct (j_back _ _ _) as [[[v own] z]|] eqn:Back; unfold pwrong in Step;
        injection Step as <- <-; [|exact I].
      change (numbered z). unfold numbered. rewrite (member_back _ _ _ _ _ _ _ Back). exact Names.
    + injection Step as <- <-. exact Names.
    + injection Step as <- <-. exact I.
    + injection Step as <- <-. exact I.
Qed.

Local Abbreviation walks := (walk point event stepP).
Local Abbreviation running E sigma own h r := (E,(sigma,PRunning (Return r) [] own h)).

(* A stopped configuration only exposes the returned client state. Read
   the member store from its real predecessor before projecting that state. *)
Theorem last_store : forall y es z, walks y es z ->
  exitP y = None -> present (snd (snd y)) ->
  forall t r, exitP z = Some (Returned t r) ->
  exists fs E sigma own h, es = fs ++ [NativeUnrTarget.Action Control] /\
    walks y fs (running E sigma own h r) /\ numbered h /\ t = view kernel_anatomy own h.
Proof.
  intros y es z Reach. induction Reach as [y|y e y' es z Step Tail IH];
    intros Live Names t r End; [congruence|].
  assert (Next : returned_from (snd (snd y)) e (snd (snd y'))).
  { destruct y as [B [tau p]]. unfold stepP, advance, ppace in Step. cbn [fst snd] in Step.
    destruct (one B (tau 0) p) as [[op q]|] eqn:One; [|discriminate Step].
    injection Step as <- <-. exact (carried _ _ _ _ _ One Names). }
  destruct (exitP y') as [o|] eqn:Now.
  - assert (Stop : stepP y' = None).
    { destruct y' as [B [tau p]]. cbn [exitP] in Now.
      destruct p; try discriminate Now. reflexivity. }
    assert (Final : es = [] /\ z = y').
    { inversion Tail; subst; [now split|congruence]. }
    destruct Final as [-> ->]. destruct y' as [B [tau p]].
    cbn [exitP] in End. destruct p; try discriminate End. injection End as ->.
    destruct y as [E [sigma x]]. destruct Next as (own & h & Before & Num & Eq & Event).
    cbn [fst snd] in Before. subst x e.
    exists [],E,sigma,own,h. split; [reflexivity|]. split; [constructor|now split].
  - assert (Num : present (snd (snd y'))).
    { unfold exitP in Now. destruct (snd (snd y')); first [exact Next|discriminate Now]. }
    destruct (IH eq_refl Num t r End) as (fs & E & sigma & own & h & -> & Earlier & N & Eq).
    exists (e :: fs),E,sigma,own,h. split; [reflexivity|]. split; [econstructor; eassumption|now split].
Qed.

(* If a cell visible to the caller still held a buffer, the active
   object invariant would put its automatic frame on the empty stack. *)
Lemma visible_client : forall i E sigma own h r d,
  NativeUnrBufferDefinitions.checking i -> observes i (running E sigma own h r) d ->
  view kernel_anatomy own h = client h.
Proof.
  intros i E sigma own h r [tau x] Check (_ & Owed & _ & [_ Seen] & Tracked).
  cbn [snd] in Seen, Tracked.
  inversion Seen; subst x. destruct Tracked as (G & Prefix & Accounts & _).
  assert (Clear : forall a cl, In (a,cl) (memory (client h)) -> own a = false).
  { intros a cl Inc. destruct (own a) eqn:Held; [|reflexivity].
    assert (Name : In a (map fst (memory (view kernel_anatomy own h)))).
    { unfold view. cbn [memory]. rewrite map_map. exact (in_map fst _ (a,cl) Inc). }
    destruct (NativeKernelReachedTokens.root_lookup _ _ Name) as [[g v] Read].
    exact (False_rect _ (proj1 (NativeUnrBufferActive.held_automatic _ _ _ _ _ _
      (at_cell a) v Check Owed Prefix (proj1 (Accounts _ Held)) (NativeCxxHeapLogic.fetch_cell _ _ _ _ Read)))). }
  rewrite (view_owned (fun _ => false) own h Clear).
  change (view kernel_anatomy (fun _ => false) (bare (client h)) = client h).
  apply bare_view.
Qed.

(* No side heap is chosen by this theorem. The prefix ends immediately
   before Return, so the client cells and both allocator counters are
   those of the original execution. *)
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
  intros prior c im [i sigma pi|y] es u t r G Start Args Run Exit; [|exact (False_rect _ (proj2 Start))].
  change (Some (NativeUnrEveryPlatform.answered i pi) = Some (Check c im)) in Args.
  assert (Check : NativeUnrBufferDefinitions.checking (prepare prior i))
    by (destruct i; first [exact I|discriminate Args]).
  assert (Symbol : symbol i = entry_point)
    by (destruct i; first [reflexivity|discriminate Args]).
  pose proof (proj1 Start) as Begin.
  pose proof (launch_paths sorted_buffer (enters prior) (reserve prior) (fixed prior) _ _ _ Run) as Path.
  apply (proj1 (same_buffer_paths entry_point _ Begin _ _)) in Path.
  assert (End : observe_exit NativeUnrBufferEndpoint.host (reserve prior u) = Some (Returned t r)).
  { change (observe_exit sorted_buffer (reserve prior u) = Some (Returned t r)). now rewrite exits. }
  destruct Begin as (checker & j & tau & rho & _ & _ & _ & _ & _ & Match & Eq).
  cbn [reserve] in Eq. injection Eq as <- <- <-.
  remember (reserve prior (Calling point i sigma pi)) as a eqn:A in Path.
  remember (reserve prior u) as b in Path, End.
  destruct Path as [a|a m b e tail Move Steps]; subst a; [discriminate End|].
  destruct Move as [-> ->].
  destruct (walking point stepP exitP initial observes clock policy smaller reflects fit _ _ _ Steps)
    as (z & -> & W).
  destruct (last_store _ _ _ W eq_refl (numbered_none _ _ _ _ _) t r End)
    as (fs & E & picks & own & h & -> & Prefix & Names & Final).
  exists (NativeUnrTarget.Action Control :: fs),E,picks,own,h. split; [reflexivity|]. split.
  - apply NativeUnrIntegratedOrder.launch_walk; [now rewrite Symbol|exact Prefix].
  - destruct Match as [_ All]. destruct (All _ _ Prefix) as (gs & d & View & _).
    exact (conj Names (eq_trans Final (visible_client _ _ _ _ _ _ _ Check View))).
Qed.

(* Recover and unwind against the physical allocator at the last
   return step. Every earlier block continues to denote the same cell. *)
Module C := NativeKernelCapabilityMembers.
Module S := NativeUnrSpecialAcceptanceStorage.
Module R := NativeUnrSpecialReturn.
Module T := NativeUnrTableMachine.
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
          NativeUnrPublicationReturn.forwarded (machine c) h n P p r d).
Proof.
  intros prior c im s es u t result v G Start Args Run Exit Verdict.
  destruct (check_storage prior c im s es u _ Start Args Run Exit) as [Post Returned].
  destruct (Returned v Verdict) as [_ Publish].
  destruct (checked_blocks prior c im s es u t result Start Args Run Exit)
    as (fs & E & sigma & own & h & Eq & Before & Names & State).
  split; [exact Post|]. exists fs,E,sigma,own,h. split; [exact Eq|]. split; [exact Before|].
  split; [exact Names|]. split; [exact State|].
  destruct h as [t0 a D op j]. cbn [client] in State. subst t.
  destruct (Publish a D op j Names) as (P & n & z & p & Same & Claim & More & Nz & Built & After).
  exists P,n,z,p. split; [exact Same|]. split; [exact Claim|]. split; [exact More|].
  split; [exact Nz|]. split; [exact Built|].
  intros w init k K. eapply NativeUnrTableLogic.reach_mono; [exact (After k K)|].
  intros ns y (-> & d & -> & Age & Nd & Received).
  split; [reflexivity|]. exists d. split; [reflexivity|]. split; [exact Age|].
  split; [exact Nd|]. split; [|exact Received].
  intros x Lt. rewrite (proj1 (proj2 Age)). exact (NativeUnrSpecialCopy.enlarged_keeps _ _ _ _ More Lt).
Qed.
