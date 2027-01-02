(* A fixed physical extent follows each surviving allocation. Partial
   runs retain the same entry image and their actual remaining work. *)
From Stdlib Require Import List ZArith Arith Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxRepresentation NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrPlatforms NativeUnrScope NativeUnrAnswering NativeUnrKernelMembers
  NativeUnrBufferMachine NativeUnrBufferSource NativeUnrBufferJoin NativeUnrBufferClient
  NativeUnrTableNames NativeUnrTableRouting.
From CppL Require NativeUnrFrameLeases NativeUnrFrameAddresses NativeUnrFramePlacement
  NativeUnrFrameMapped NativeUnrFrameBlocks NativeUnrFrameHistory NativeUnrFrameHost NativeUnrFrameRoute
  NativeUnrIntegratedExecution NativeUnrTableSorted NativeUnrFrameRanges NativeUnrFrameAccess NativeUnrPublishedHeap.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Module T := NativeUnrTableSorted.
Module Q := NativeUnrTableRouting.
Module F := NativeUnrFrameHost.
Module D := NativeUnrFrameRoute.
Module L := NativeUnrFrameLeases.
Module R := NativeUnrFrameHistory.
Module M := NativeUnrFramePlacement.
Module V := NativeUnrFrameBlocks.
Module Addr := NativeUnrFrameAddresses.
Module Picture := NativeUnrFrameMapped.
Module X := NativeUnrIntegratedExecution.

Local Abbreviation raw p := (snd (snd (p : B.point))).
Local Abbreviation text E tau m x := ((E,(tau,H.inside m x)) : B.point).
Local Abbreviation paid bs f x e y := (M.reserved bs f x e y).
Local Abbreviation launch i init pi := (Calling Q.point i init pi).
Local Abbreviation walks := (walk Q.point event Q.stepP).
Local Abbreviation initial i init := (Q.initial i init).
Local Abbreviation platform_of i := (NativeUnrKernelMembers.allocator (environment i)).

Definition protected bs f E (p : B.point) :=
  match raw p with
  | H.PInside m x =>
      fst p = E /\ V.backed E f (H.p_store m) /\ NativeUnrFrameRanges.current_store E f x /\
        L.completes bs f E (fst (snd p)) m x
  | q => L.settled E f q
  end.

Local Lemma resumed : forall bs f E p, L.settled E f (raw p) -> protected bs f E p.
Proof. intros * Old. unfold protected. destruct (raw p); try exact Old. contradiction. Qed.

Local Lemma through_text : forall bs f E tau m x e y,
  bstep E (kernel_buffer E) x = Some (e,y) ->
  paid bs f (text E tau m x) e (text E tau m y) ->
  NativeUnrPublishedHeap.present (H.PInside m x) -> NativeUnrFrameRanges.current_store E f x ->
  V.backed E f (H.p_store m) -> L.completes bs f E tau m x ->
  protected bs f E (text E tau m y).
Proof.
  intros * One Paid Names Now Fits Finish.
  pose proof (NativeUnrFrameRanges.step _ _ _ _ _ _ _ _ One Paid Names Now) as New.
  assert (Next : L.completes bs f E tau m y).
  { intros gs ns o Run Tail.
    refine (Finish (e :: gs) _ o (BNext _ _ _ _ _ _ _ _ One Run) _).
    intros v Step. rewrite One in Step. injection Step as <-. exact (conj Paid Tail). }
  destruct y as [| |[| | |]]; first [exact (conj eq_refl (conj Fits (conj New Next)))|exact I].
Qed.

Local Lemma retired : forall E f a h g, NativeUnrBufferClient.retired a h = Some g ->
  V.backed E f h -> V.backed E f g.
Proof.
  intros * Pop Fits. unfold NativeUnrBufferClient.retired in Pop.
  destruct (release _ _); [|discriminate]. injection Pop as <-. exact Fits.
Qed.

Local Abbreviation one E := (H.pstep E (NativeUnrHost.entered captured)
  (NativeUnrHost.opened captured) (kernel_buffer E) join (NativeUnrBufferJoin.member E)).

Local Ltac unpack Step :=
  unfold B.stepP,B.advance,H.ppace in Step; cbn [fst snd] in Step;
  match type of Step with context [one ?E ?pick ?p] =>
    let One := fresh in
    destruct (one E pick p) as [[op z]|] eqn:One; [|discriminate Step];
    injection Step as <- <-; rename One into Step; cbn [H.pstep] in Step
  end.

Local Ltac client_step Step Fits :=
  repeat match type of Step with context [match ?t with _ => _ end] => destruct t eqn:? end;
  unfold H.pwrong in Step; injection Step as <- <-;
  cbn [protected L.settled fst snd H.p_store];
  first [assumption | exact I
    | match goal with W : NativeUnrBufferClient.assigned _ _ _ _ _ = Some _ |- _ =>
        exact (V.assign_at _ _ _ _ _ _ _ _ W Fits) end
    | match goal with W : NativeUnrBufferClient.retired _ _ = Some _ |- _ =>
        exact (retired _ _ _ _ _ W Fits) end | exact Fits | idtac].

Local Lemma client : forall sym i init pi es bs f p e q,
  start T.sorted_table source_octets sym (launch i init pi) ->
  D.reached (launch i init pi) es p ->
  B.stepP p = Some (e,q) -> paid bs f p e q ->
  protected bs f (platform_of i) p -> protected bs f (platform_of i) q.
Proof.
  intros sym i init pi es bs f [E [tau p]] e q Start Earlier Step Paid Fits.
  destruct p as [c K own h|ex K own h|m x|o]; [| | |discriminate Step].
  - clear Paid. change (V.backed (platform_of i) f h) in Fits.
    unpack Step.
    destruct c; cbn [H.pperform] in Step; client_step Step Fits.
    lazymatch goal with J : join own ?j ?args = H.JMember |- _ =>
      destruct (D.observed _ _ _ _ Start Earlier I) as (i' & init' & pi' & d & First & _ & View & _);
      injection First as <- <- <-;
      pose proof (proj1 View) as Env; cbn [fst] in Env; subst E;
      assert (Names : numbered h) by
        (destruct Earlier as (r & v & Seen & Same);
         destruct (F.prefix _ _ _ _ _ Start Seen) as [[_ [Live _]] _];
         rewrite Same in Live; exact Live);
      lazymatch type of Earlier with context [Invoke j args ?cont] =>
        exact (conj eq_refl (conj Fits (conj
          (NativeUnrFrameRanges.entering (platform_of i) f (H.Pending j args cont K own h) Fits)
          (L.entering sym _ es bs f _ _ _ _ _ _ _ _ Start Earlier J Names Fits))))
      end
    | |- ?G => fail 1 "client effect" G
    end.
  - clear Paid. change (V.backed (platform_of i) f h) in Fits.
    unpack Step.
    unfold H.punwind in Step. client_step Step Fits.
  - destruct Fits as [Env [Old [Now Finish]]]. cbn [fst] in Env. subst E.
    destruct Earlier as (r & v & Seen & Same).
    destruct (F.prefix _ _ _ _ _ Start Seen) as [[_ [Live _]] _]. rewrite Same in Live.
    destruct x as [b K h|ex K h|o].
    3: { apply resumed. exact (Finish [] [] o (BRest _ _ _) I _ _ Step). }
    all: unfold B.stepP,B.advance,H.ppace in Step;
      cbn [fst snd H.parranges H.pstep H.pleave] in Step;
      destruct (bstep _ _ _) as [[a y]|] eqn:One; [|discriminate Step];
      injection Step as <- <-; exact (through_text _ _ _ _ _ _ _ _ One Paid Live Now Old Finish).
Qed.

Local Lemma transfer : forall bs f E p q, F.handoff p q ->
  protected bs f E p -> protected bs f E q.
Proof.
  intros * [->|(cmd & K & own & h & Before & g & Here & [_ [_ Keep]] & _ & _ & After)] Fits;
    [exact Fits|].
  unfold protected in *. rewrite Before in Fits. change (R.store (raw q) = Some g) in Here.
  destruct (raw q); try contradiction; injection Here as <-; exact (Keep E f Fits).
Qed.

Local Lemma advance : forall sym i init pi es bs f x e y,
  start T.sorted_table source_octets sym (launch i init pi) ->
  NativeUnrTarget.path T.sorted_table (launch i init pi) es (Within Q.point x) ->
  Q.stepP x = Some (e,y) ->
  paid bs f (Addr.project x) e (Addr.project y) ->
  protected bs f (platform_of i) (Addr.project x) ->
  protected bs f (platform_of i) (Addr.project y).
Proof.
  intros sym i init pi es bs f [r v] e [t w] Start Path Step Paid Fits.
  pose proof (proj1 (proj1 (F.prefix _ _ _ _ _ Start Path))) as Link.
  destruct (proj2 (F.routed _ _ _ _ _ Step Link)) as [[_ One]|[_ Loan]].
  - refine (client sym i init pi es bs f _ _ _ Start _ One Paid Fits).
    exists r,v. exact (conj Path eq_refl).
  - exact (transfer _ _ _ _ _ Loan Fits).
Qed.

Local Abbreviation layout bs f :=
  (M.layout_on Q.point Q.stepP Addr.project bs f).
Local Abbreviation path s es x := (NativeUnrTarget.path T.sorted_table s es (Within Q.point x)).

Local Lemma installed : forall sym i init pi bs f x fs y,
  start T.sorted_table source_octets sym (launch i init pi) ->
  walks x fs y -> layout bs f x fs ->
  forall es, path (launch i init pi) es x -> protected bs f (platform_of i) (Addr.project x) ->
    path (launch i init pi) (es ++ fs) y /\ protected bs f (platform_of i) (Addr.project y).
Proof.
  intros sym i init pi bs f x fs y Start Run. induction Run as [x|x e y fs z Step Tail IH];
    intros All es Path Fits.
  - rewrite app_nil_r. exact (conj Path Fits).
  - replace (es ++ e :: fs) with ((es ++ [e]) ++ fs) by now rewrite <- app_assoc.
    apply IH.
    + intros before after v Split Left.
      refine (All (e :: before) after v _ _); [now rewrite Split|econstructor; eassumption].
    + apply (proj2 (T.same_table_paths _ _ Start _ _)).
      refine (X.through Q.host _ _ _ _ _ (proj1 (T.same_table_paths _ _ Start _ _) Path) _).
      econstructor; [exists y; exact (conj Step eq_refl)|constructor].
    + refine (advance _ _ _ _ _ _ _ _ _ _ Start Path Step _ Fits).
      exact (proj2 (All [] (e :: fs) x eq_refl (Stay _ _ _ _)) e y ltac:(discriminate) Step).
Qed.

Local Lemma hardware : forall sym i init pi es x,
  start T.sorted_table source_octets sym (launch i init pi) -> path (launch i init pi) es x ->
  fst (Addr.project x) = platform_of i.
Proof.
  intros sym i init pi es [r [y n]] Start Path.
  destruct (T.table_prefix _ _ _ _ Start (proj1 (T.same_table_paths _ _ Start _ _) Path))
    as (j & rho & policy & _ & d & First & _ & _ & _ & _ & _ & _ & View & _).
  injection First as <- <- <-. destruct n as [|n].
  - exact (proj1 (T.observed_client _ _ _ _ View)).
  - destruct View as [View _]. cbn [snd P.observes] in View.
    destruct (snd (A.active y)) as [| |site p]; try contradiction.
    destruct View as [Eq (E & tau & own & h & cmd & K & bits & -> & Pending)].
    change (fst (A.client_point y) = platform_of i). rewrite Eq. exact (proj1 Pending).
Qed.

Definition display bs f (p : B.point) :=
  match raw p with
  | H.PRunning _ _ own h | H.PUnwound _ _ own h => Picture.mapped bs f (fst p) own h
  | H.PInside _ x => NativeUnrFrameAccess.access bs f (fst p) x
  | _ => True
  end.

Definition realised bs f x es :=
  layout bs f x es /\
  forall fs gs y, es = fs ++ gs -> walks x fs y ->
    F.physical (snd y) /\ protected bs f (fst (Addr.project y)) (Addr.project y) /\
    display bs f (Addr.project y).

Local Lemma realise : forall sym i init pi bs f es,
  start T.sorted_table source_octets sym (launch i init pi) ->
  layout bs f (initial i init) es -> realised bs f (initial i init) es.
Proof.
  intros * Start All. split; [exact All|]. intros fs gs [r v] Eq Run.
  assert (Part : layout bs f (initial i init) fs).
  { intros us vs z Join Prefix. subst fs.
    destruct (All us (vs ++ gs) z (eq_trans Eq (eq_sym (app_assoc _ _ _))) Prefix) as [Clear At].
    split; [exact Clear|]. intros e y More Step. refine (At e y _ Step).
    destruct vs; [contradiction|discriminate]. }
  assert (Entry : path (launch i init pi) [Action Control] (initial i init)).
  { apply (proj2 (T.same_table_paths _ _ Start _ _)).
    econstructor; [exact (conj eq_refl eq_refl)|constructor]. }
  assert (Empty : protected bs f (platform_of i) (Addr.project (initial i init))).
  { intros b cl Read. discriminate Read. }
  destruct (installed _ _ _ _ _ _ _ _ _ Start Run Part _ Entry Empty) as [Path Fits].
  rewrite <- (hardware _ _ _ _ _ _ Start Path) in Fits.
  pose proof (F.prefix _ _ _ _ _ Start Path) as Phys.
  split; [exact Phys|]. split; [exact Fits|].
  pose proof (proj1 (All _ _ _ Eq Run)) as Clear.
  pose proof (proj1 (proj2 Phys)) as Images.
  change (F.layout (Addr.project (r,v))) in Images.
  pose proof (proj1 (proj2 (proj2 Phys))) as Permit.
  change (NativeUnrPublishedHeap.permitted (raw (Addr.project (r,v)))) in Permit.
  destruct (Addr.project (r,v)) as [E [tau [cmd K own h|ex K own h|m x|o]]];
    try exact I; try exact (Picture.resident _ _ _ _ _ Fits Images (Clear h eq_refl)).
  apply NativeUnrFrameAccess.checked; [exact (proj1 (proj2 (proj2 Fits)))|exact Permit|].
  intros c K h Current. subst x. exact (Clear h eq_refl).
Qed.

Definition placement bs f x es z :=
  realised bs f x es \/
  exists fs y e w gs,
    es = fs ++ e :: gs /\ walks x fs y /\ Q.stepP y = Some (e,w) /\
    realised bs f x fs /\ M.exhausted bs f (Addr.project y) e (Addr.project w) /\ walks w gs z.

Theorem prefix : forall sym s es y,
  start T.sorted_table source_octets sym s ->
  path s es y ->
  exists i init pi rest, s = launch i init pi /\ es = Action Control :: rest /\
    walks (initial i init) rest y /\ Addr.balanced (initial i init) rest y /\
    forall bs, disjoint bs -> exists addresses, placement bs addresses (initial i init) rest y.
Proof.
  intros * Start Path.
  destruct (Addr.prefix _ _ _ _ Start Path) as (i & init & pi & rest & -> & -> & Run & Paid & Places).
  exists i,init,pi,rest. split; [reflexivity|]. split; [reflexivity|].
  split; [exact Run|]. split; [exact Paid|].
  intros bs Clear. destruct (Places bs Clear) as (f & Cases). exists f.
  destruct Cases as [All|(fs & v & e & w & gs & Eq & Before & Step & All & No & Tail)].
  - left. exact (realise _ _ _ _ _ _ _ Start All).
  - right. exists fs,v,e,w,gs. split; [exact Eq|]. split; [exact Before|]. split; [exact Step|].
    exact (conj (realise _ _ _ _ _ _ _ Start All) (conj No Tail)).
Qed.
