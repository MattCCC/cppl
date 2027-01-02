(* The allocation counter of FrameBuffer starts at zero. Track its
   actual claims and releases through both machines, including a
   relocation that destroys an incompletely constructed array. *)
From Stdlib Require Import List ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram NativeKernelSourceDispatch
  NativeSourceOctets KernelEntry NativeObligations NativeUnrTarget NativeUnrAdaptive
  NativeUnrMachine NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrAnswering
  NativeUnrBufferMachine NativeUnrBufferClient NativeUnrBufferHost NativeUnrBufferSource
  NativeUnrBufferJoin NativeUnrKernelMembers NativeUnrBufferEndpoint NativeUnrTableNames
  NativeUnrFreshHost NativeUnrIntegrated.
From CppL Require NativeUnrPublishedHeap NativeUnrSpecialStores.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Module P := NativeUnrPublishedHeap.
Module S := NativeUnrSpecialStores.
Local Abbreviation one E := (pstep E (NativeUnrHost.entered captured)
  (NativeUnrHost.opened captured) (kernel_buffer E) join (member E)).

Definition store p :=
  match p with
  | PRunning _ _ _ h | PUnwound _ _ _ h | PInside _ (BRunning _ _ h)
  | PInside _ (BUnwound _ _ h) | PInside _ (BStopped (Returned h _))
  | PInside _ (BStopped (Raised h _)) => Some h
  | _ => None end.

Definition keys h := map fst (memory (blocks h)).
Definition unchanged h g := next (blocks g) = next (blocks h) /\ keys g = keys h.

Local Lemma write : forall b l v h g, spot_assign b h l v = Some g -> unchanged h g.
Proof.
  intros * W. rewrite S.assign_is in W.
  destruct (S.putting_some _ _ _ _ _ W) as (M & SetAt & ->).
  unfold unchanged,keys. destruct (S.kind l); split; try reflexivity.
  exact (S.rewritten_names _ _ _ _ _ SetAt).
Qed.

Local Lemma client_write : forall own b h p v g, assigned own b h p v = Some g -> unchanged h g.
Proof.
  intros * W. unfold assigned in W.
  destruct (resolve kernel_anatomy own h p) as [[q|q|q|q]|]; try discriminate W.
  - destruct (spot_assign false h (Slot q) v) as [z|] eqn:First; [|discriminate].
    pose proof (write _ _ _ _ _ First) as [Time Live].
    destruct b; [|injection W as <-; exact (conj Time Live)].
    unfold renewed in W. destruct (lookup _ _); [|discriminate].
    destruct (write _ _ _ _ _ W) as [Time' Live']. split; congruence.
  - destruct (own (root p)); [discriminate|]. exact (write _ _ _ _ _ W).
Qed.

Local Lemma client_pop : forall a h g, retired a h = Some g -> unchanged h g.
Proof.
  intros * End. unfold retired in End. destruct (release _ _); [|discriminate].
  injection End as <-. split; reflexivity.
Qed.

Local Lemma member_pop : forall a h g, popped a h = Some g -> unchanged h g.
Proof.
  intros * End. unfold popped in End. destruct (release _ _); [|discriminate].
  injection End as <-. split; reflexivity.
Qed.

Definition grant E p e h g :=
  exists m t n k K, let ds := [Slots t (object_size E t) n] in
    p = PInside m (BRunning (BClaim t n k) K h) /\
    e = RequestAt (operation h) (asked h) ds /\
    serve E (operation h) (asked h) ds = None /\ g = claimed t n h.

Definition give_back p e h g b :=
  exists m n k K, let ptr := VPtr (Some (NativeCxxHeap.slot b 0)) in
    p = PInside m (BRunning (BFree ptr n k) K h) /\
    e = Action Release /\ freed ptr n h = Some g.

Definition effect E p e q :=
  match store q with
  | None => True
  | Some g => match store p with
    | None => False
    | Some h => (unchanged h g /\ e <> Action Release) \/
        grant E p e h g \/ exists b, give_back p e h g b
    end
  end.

Local Lemma written_access : forall b l v, written b l v <> Action Release.
Proof. intros b l v. induction l; cbn [written]; try discriminate. exact IHl. Qed.

Local Lemma released_at : forall ptr n h g, freed ptr n h = Some g ->
  exists b, ptr = VPtr (Some (NativeCxxHeap.slot b 0)) /\
    next (blocks g) = next (blocks h) /\
    remove_cell b (memory (blocks h)) = Some (memory (blocks g)).
Proof.
  intros * Step. unfold freed in Step.
  repeat match type of Step with context [match ?r with _ => _ end] =>
    destruct r eqn:?; try discriminate Step end.
  injection Step as <-. eexists. split; [reflexivity|]. split; [reflexivity|assumption].
Qed.

Local Ltac cases_step Step :=
  repeat match type of Step with context [match ?t with _ => _ end] => destruct t eqn:? end;
  unfold pwrong,wrong in Step; injection Step as <- <-;
  first [exact I | solve [left; split; [split; reflexivity|discriminate]]
    | solve [left; split; [eapply client_pop; eassumption|discriminate]]
    | solve [left; split; [eapply client_write; eassumption|discriminate]]
    | solve [left; split; [eapply member_pop; eassumption|discriminate]]
    | solve [left; split; [eapply write; eassumption|apply written_access]] | idtac].

Local Lemma member_effect : forall E m x e y,
  bstep E (kernel_buffer E) x = Some (e,y) ->
  effect E (PInside m x) e (NativeUnrBufferHost.inside m y).
Proof.
  intros E m [c K h|ex K h|] e y Step; [| |discriminate].
  - destruct c; cbn [bstep NativeUnrBufferMachine.perform] in Step; cases_step Step.
    + right; left. do 5 eexists. split; [reflexivity|]. split; [reflexivity|].
      split; [eassumption|reflexivity].
    + match goal with F : freed _ _ _ = Some _ |- _ =>
        destruct (released_at _ _ _ _ F) as (b & -> & _)
      end.
      right; right. exists b. do 4 eexists. split; [reflexivity|]. split; [reflexivity|assumption].
  - cbn [bstep] in Step. unfold NativeUnrBufferMachine.unwind in Step. cases_step Step.
Qed.

Local Lemma client_effect : forall E pick p e q,
  one E pick p = Some (e,q) -> effect E p e q.
Proof.
  intros E pick [c K own h|ex K own h|m x|o] e q Step;
    cbn [pstep] in Step; [| | |discriminate].
  - destruct c; cbn [pperform] in Step; cases_step Step.
  - unfold punwind in Step. cases_step Step.
  - destruct x as [b K h|ex K h|[h r|h ex| |]]; cbn [pleave] in Step.
    1,2: destruct (bstep _ _ _) as [[op y]|] eqn:Move; [|discriminate Step];
      injection Step as <- <-; exact (member_effect _ _ _ _ _ Move).
    + destruct (j_back _ _ _) as [[[v own] z]|] eqn:Back; unfold pwrong in Step;
        injection Step as <- <-; [|exact I].
      injection (P.back_storage _ _ _ _ _ _ _ Back) as Blocks Autos.
      left. split; [unfold unchanged,keys; now rewrite Blocks|discriminate].
    + injection Step as <- <-. left. split; [split;reflexivity|discriminate].
    + injection Step as <- <-. exact I.
    + injection Step as <- <-. exact I.
Qed.

Local Lemma transition : forall y e z, stepP y = Some (e,z) ->
  effect (fst y) (snd (snd y)) e (snd (snd z)).
Proof.
  intros [E [rho p]] e z Step.
  unfold stepP, advance, ppace in Step. cbn [fst snd] in Step.
  destruct (one E (rho 0) p) as [[op q]|] eqn:One; [|discriminate Step].
  injection Step as <- <-. exact (client_effect _ _ _ _ _ One).
Qed.

Definition releases es :=
  length (filter (fun e => match e with Action Release => true | _ => false end) es).

Local Lemma removed : forall b M N, remove_cell b M = Some N ->
  length (map fst M) = S (length (map fst N)) /\
  forall a, In a (map fst M) -> ~ In a (map fst N) -> a = b.
Proof.
  intros b M. induction M as [|[a c] M IH]; intros N Out; [discriminate|].
  cbn [remove_cell] in Out. destruct (Nat.eqb_spec b a) as [->|Ne].
  - injection Out as <-. split; [reflexivity|]. cbn [map fst In]. intuition congruence.
  - destruct (remove_cell b M) as [M'|]; [|discriminate].
    injection Out as <-. destruct (IH _ eq_refl) as [Len Only].
    cbn [map fst length In]. split; [now rewrite Len|].
    intros x [Head|Rest] Gone; [exfalso; apply Gone; now left|].
    apply Only; [exact Rest|]. intro Still. apply Gone. now right.
Qed.

Definition here (y : point) := store (snd (snd y)).
Definition given (y : point) e h g b :=
  b = next (blocks h) /\ grant (fst y) (snd (snd y)) e h g.
Definition returned (y : point) e h g b := give_back (snd (snd y)) e h g b.

(* Count only releases of these blocks. The enclosing host can use
   the same event for storage owned by another container. *)
Definition footprint y e z cost :=
  match here z with
  | None => True
  | Some g => match here y with
    | None => False
    | Some h => (unchanged h g /\ cost = 0) \/
        (grant (fst y) (snd (snd y)) e h g /\ cost = 0) \/
        ((exists b, returned y e h g b) /\ cost = 1)
    end
  end.

Lemma client_step : forall y e z, stepP y = Some (e,z) -> footprint y e z (releases [e]).
Proof.
  intros * Step. pose proof (transition _ _ _ Step) as Eff.
  unfold footprint,here,effect in *.
  destruct (store (snd (snd z))) as [g|]; [|exact I].
  destruct (store (snd (snd y))) as [h|]; [|contradiction].
  destruct Eff as [[Kept Other]|[Granted|[a Back]]].
  - left. split; [exact Kept|].
    destruct e; try reflexivity. match goal with op : NativeUnrTarget.operation |- _ => destruct op end;
      try reflexivity; contradiction.
  - right. left. split; [exact Granted|].
    destruct Granted as (m & t & n & k & K & _ & -> & _). reflexivity.
  - right. right. split; [now exists a|].
    destruct Back as (m & n & k & K & _ & -> & _). reflexivity.
Qed.

Local Lemma change_at : forall y e z h g cost, footprint y e z cost ->
  here y = Some h -> here z = Some g ->
  length (keys g) + cost + next (blocks h) = length (keys h) + next (blocks g) /\
  (forall b, next (blocks h) <= b < next (blocks g) -> given y e h g b /\ In b (keys g)) /\
  (forall b, In b (keys h) -> ~ In b (keys g) -> returned y e h g b).
Proof.
  intros * Effect Old New. unfold footprint in Effect. rewrite New,Old in Effect.
  destruct Effect as [[[Time Same] ->]|[[Granted ->]|[[a Returned] ->]]].
  - rewrite Time,Same. split; [lia|]. split; [intros;lia|intros;contradiction].
  - pose proof Granted as (m & t & n & k & K & _ & -> & _ & ->).
    change (keys (claimed t n h)) with (next (blocks h) :: keys h).
    change (next (blocks (claimed t n h))) with (S (next (blocks h))).
    split.
    { cbn [length]. lia. }
    split.
    + intros b Interval. assert (Eq : b = next (blocks h)) by lia.
      split; [exact (conj Eq Granted)|now left].
    + intros b Was Gone. exfalso. apply Gone. now right.
  - pose proof Returned as (m & n & k & K & _ & -> & Given).
    destruct (released_at _ _ _ _ Given) as (b & Eq & Time & Drop).
    injection Eq as <-. destruct (removed _ _ _ Drop) as [Len Only].
    rewrite Time. unfold keys.
    split; [lia|]. split; [intros;lia|].
    intros b Before After. rewrite (Only _ Before After). exact Returned.
Qed.

Section Trace.
Variable Y : Type.
Variable move : Y -> option (event * Y).
Local Abbreviation walks := (walk Y event move).

Lemma extend_walk : forall y es z e w, walks y es z -> move z = Some (e,w) ->
  walks y (es ++ [e]) w.
Proof.
  intros * Run Step. induction Run; cbn [app].
  - econstructor; [exact Step|constructor].
  - econstructor; [eassumption|now apply IHRun].
Qed.

Variable read : Y -> point.

Definition occurred_on (R : point -> event -> hstore -> hstore -> nat -> Prop) x es z b :=
  exists fs y e w gs h g,
    es = fs ++ e :: gs /\ walks x fs y /\ move y = Some (e,w) /\
    here (read y) = Some h /\ here (read w) = Some g /\ R (read y) e h g b /\ walks w gs z.

(* A missing name has a real deallocation on the suffix of this
   very grant. Only an explicit release can account for its absence. *)
Definition lifecycle_on x es z b (gone : Prop) :=
  exists fs y e w gs h g,
    es = fs ++ e :: gs /\ walks x fs y /\ move y = Some (e,w) /\
    here (read y) = Some h /\ here (read w) = Some g /\ given (read y) e h g b /\
    walks w gs z /\ (gone -> occurred_on returned w gs z b).

Variable spent : Y -> list event -> nat.
Definition balanced_on x es z :=
  forall h, here (read z) = Some h ->
    length (keys h) + spent x es = next (blocks h) /\
    forall b, b < next (blocks h) ->
      lifecycle_on x es z b (lookup b (memory (blocks h)) = None).

Local Lemma later : forall x es z e w b, occurred_on returned x es z b ->
  move z = Some (e,w) -> occurred_on returned x (es ++ [e]) w b.
Proof.
  intros * (fs & y & a & u & gs & h & g & -> & Run & Step & Old & New & Back & Tail) Next.
  exists fs,y,a,u,(gs ++ [e]),h,g. rewrite <- app_assoc.
  exact (conj eq_refl (conj Run (conj Step (conj Old (conj New
    (conj Back (extend_walk _ _ _ _ _ Tail Next))))))).
Qed.

Variable valid : Y -> Prop.
Variable charge : Y -> event -> nat.
Hypothesis follow : forall x e y, move x = Some (e,y) -> valid x ->
  valid y /\ footprint (read x) e (read y) (charge x e).
Hypothesis snoc : forall x es y e z, walks x es y -> move y = Some (e,z) ->
  spent x (es ++ [e]) = spent x es + charge y e.

Local Lemma advance_one : forall x es y e z, walks x es y -> balanced_on x es y ->
  move y = Some (e,z) -> valid y -> valid z /\ balanced_on x (es ++ [e]) z.
Proof.
  intros x es y e z Run Before Step Live.
  destruct (follow _ _ _ Step Live) as [Next Act]. split; [exact Next|]. intros g New.
  assert (SomeStore : exists h, here (read y) = Some h).
  { unfold footprint in Act. rewrite New in Act.
    destruct (here (read y)); [now eexists|contradiction]. }
  destruct SomeStore as [h Old]. destruct (Before h Old) as [Count Prior].
  destruct (change_at _ _ _ _ _ _ Act Old New) as [Size [Born Lost]].
  rewrite (snoc _ _ _ _ _ Run Step). split; [lia|]. intros b Issued.
  assert (Absent : lookup b (memory (blocks g)) = None -> ~ In b (keys g)).
  { intros Empty Member. destruct (named_in _ _ Member). congruence. }
  destruct (Nat.lt_ge_cases b (next (blocks h))) as [Previous|Just].
  - destruct (Prior b Previous) as (fs & u & a & w & gs & i & j & -> & Head & One & L & R & Paid & Tail & End).
    exists fs,u,a,w,(gs ++ [e]),i,j. rewrite <- app_assoc.
    split; [reflexivity|]. split; [exact Head|]. split; [exact One|].
    split; [exact L|]. split; [exact R|]. split; [exact Paid|].
    split; [exact (extend_walk _ _ _ _ _ Tail Step)|]. intro Missing.
    destruct (lookup b (memory (blocks h))) as [c|] eqn:Was.
    + exists gs,y,e,z,[],h,g. split; [reflexivity|]. split; [exact Tail|]. split; [exact Step|].
      split; [exact Old|]. split; [exact New|]. split; [|constructor].
      apply Lost; [|exact (Absent Missing)].
      exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Was)).
    + exact (later _ _ _ _ _ _ (End eq_refl) Step).
  - destruct (Born b (conj Just Issued)) as [Claim Present].
    exists es,y,e,z,[],h,g. split; [reflexivity|]. split; [exact Run|]. split; [exact Step|].
    split; [exact Old|]. split; [exact New|]. split; [exact Claim|].
    split; [constructor|]. intro LostNow. exact (False_rect _ (Absent LostNow Present)).
Qed.

Lemma along : forall y es z, walks y es z -> valid y -> forall x fs,
  walks x fs y -> balanced_on x fs y -> balanced_on x (fs ++ es) z.
Proof.
  intros y es z Run. induction Run as [y|y e w es z Step Tail IH]; intros Live x fs Head Before.
  - now rewrite app_nil_r.
  - replace (fs ++ e :: es) with ((fs ++ [e]) ++ es) by now rewrite <- app_assoc.
    destruct (advance_one _ _ _ _ _ Head Before Step Live) as [Next More].
    exact (IH Next x _ (extend_walk _ _ _ _ _ Head Step) More).
Qed.

End Trace.

Local Abbreviation walks := (walk point event stepP).
Definition append_step := extend_walk point stepP.
Definition occurred := occurred_on point stepP (fun p => p).
Definition lifecycle := lifecycle_on point stepP (fun p => p).
Definition balanced := balanced_on point stepP (fun p => p) (fun _ => releases).

(* A call can start with an arbitrary number of older allocations. *)
Lemma interval_balance : forall y es z, walks y es z -> forall g, here z = Some g ->
  exists h, here y = Some h /\
    length (keys g) + releases es + next (blocks h) = length (keys h) + next (blocks g).
Proof.
  intros y es z Run. induction Run as [y|y e w gs z Step Tail IH]; intros g New.
  - exists g. split; [exact New|]. change (releases []) with 0. lia.
  - destruct (IH g New) as (u & Mid & Later).
    pose proof (client_step _ _ _ Step) as One.
    destruct (here y) as [h|] eqn:Old.
    2: { unfold footprint in One. now rewrite Mid,Old in One. }
    pose proof (proj1 (change_at _ _ _ _ _ _ One Old Mid)) as First.
    exists h. split; [reflexivity|].
    change (releases (e :: gs)) with (releases ([e] ++ gs)).
    unfold releases in *. rewrite filter_app,length_app. lia.
Qed.

Local Lemma client_snoc : forall x es y e z, walks x es y -> stepP y = Some (e,z) ->
  releases (es ++ [e]) = releases es + releases [e].
Proof. intros. unfold releases. now rewrite filter_app,length_app. Qed.

Definition accounted prior i sigma es (u : stage point) :=
  match u with
  | Calling _ _ _ _ => True
  | Within _ z => exists fs, es = Action Control :: fs /\
      walks (initial (prepare prior i) sigma) fs z /\
      balanced (initial (prepare prior i) sigma) fs z
  end.

Theorem prefix : forall prior f i sigma pi es u,
  let H := integrated prior in let x := Calling point i sigma pi in
  start H source_octets f x -> NativeUnrTarget.path H x es u ->
  accounted prior i sigma es u.
Proof.
  intros prior f i sigma pi es [|z] H x Begin Run; [exact I|].
  destruct (NativeUnrIntegrated.inside prior _ _ _ _ _ _ Begin Run)
    as (fs & -> & _ & _ & _ & _ & _ & Actual).
  exists fs. split; [reflexivity|]. split; [exact Actual|].
  eapply (along point stepP (fun p => p) (fun _ => releases) (fun _ => True) (fun _ e => releases [e])
    (fun p e q Step _ => conj I (client_step p e q Step)) client_snoc _ _ _ Actual I _ []); [constructor|].
  intros h Eq. injection Eq as <-. split; [reflexivity|]. intros b Impossible. exact (False_rect _ (Nat.nlt_0_r b Impossible)).
Qed.
