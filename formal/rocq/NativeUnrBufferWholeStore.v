(* A client cannot first access a held object by overwriting its
   entire container. Library mutations read their receiver first.
   During a granted call we retain the caller's suspended continuations,
   but do not transfer the member's receiver reads to its caller. *)
From Stdlib Require Import List Bool Arith ZArith Relations.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelEncoding NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrHost
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope NativeUnrBufferJoin
  NativeUnrBufferReview NativeUnrBufferInput NativeUnrBufferStack NativeUnrBufferEndpoint
  NativeUnrBufferClosures NativeUnrBufferDefinitions NativeUnrBufferActive
  NativeUnrBufferGuarded NativeUnrBufferUnwind NativeUnrBufferVisible
  NativeUnrBufferSteps NativeUnrBufferOrigins NativeUnrBufferTags NativeUnrBufferHost
  NativeUnrBufferCalls NativeUnrBufferAgreement NativeUnrBufferMemberAccess
  NativeUnrBufferGrants NativeUnrBufferStoreSites NativeUnrBufferPrecedingWrite
  NativeUnrBufferDirect NativeUnrBufferStructural.
From CppL Require NativeCxxLogic.
Import ListNotations.
Local Open Scope nat_scope.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).
Local Abbreviation any_class := (fun (_ : nat) (_ : positive) => True).

Section Clients.
Context {watch : monitor}.

Definition suspended x := match x with
  | Running _ K _ | Unwound _ K _ => @stacked with_closures watch K
  | Stopped _ => True end.

Definition client_frames G x :=
  suspended x /\ (accounts (listed G) G -> @in_frames watch with_closures x).

Lemma active_frames : forall G x, @in_frames watch with_closures x -> client_frames G x.
Proof.
  intros G x F. split; [|exact (fun _ => F)].
  destruct F as [H Order]. destruct x; [exact (proj1 (proj1 Order))|exact (proj1 Order)|exact I].
Qed.

Lemma resume_client : forall G x, framed x ->
  match x with
  | Running c K _ => @stacked with_closures watch K /\ @scoped with_closures watch K closed c
  | _ => suspended x
  end -> client_frames G x.
Proof.
  intros G [c K s|ex K s|o] [H Order] Code; apply active_frames; exists H.
  - destruct Code as [Stack Code]. apply running_closed; [|exact Code].
    exact (conj Stack (proj2 (proj1 Order))).
  - exact (conj Code (proj2 Order)).
  - exact I.
Qed.

Lemma grant_frames : forall G E pick x e y a,
  listed G a = true -> O.grant G = Some a -> on_top any_class a x -> suspended x ->
  NativeUnrMachine.step E enter open pick x = Some (e,y) ->
  framed y -> client_frames (ghosted G x) y.
Proof.
  intros G E pick [c K s|ex K s|o] ev y a L Grant Top Stack Tick F; [| |discriminate].
  2: { destruct K as [|[] K]; try contradiction. injection Tick as _ <-.
       apply resume_client; [exact F|exact (proj2 Stack)]. }
  destruct K as [|[] K]; try contradiction. cbn [on_top] in Top.
  assert (Keep : forall z, suspended z -> client_frames G z).
  { intros z St. split; [exact St|]. intros A. contradiction (no_grant _ _ _ A L Grant). }
  cbn [NativeUnrMachine.step] in Tick. destruct c; try contradiction Top.
  all: cbn [perform] in Tick;
    repeat match type of Tick with context [match ?r with _ => _ end] => destruct r end;
    injection Tick as _ <-; try solve [apply Keep; first [exact Stack|exact I]].
  apply resume_client; [exact F|]. exact (conj (proj2 Stack) (proj1 Stack _)).
Qed.

Lemma client_step : forall G E pick x e y,
  guarded any_class G x -> client_frames G x ->
  (accounts (listed G) G -> @reviewed_at with_closures watch x) ->
  NativeUnrMachine.step E enter open pick x = Some (e,y) ->
  framed y -> client_frames (ghosted G x) y.
Proof.
  intros * [_ [A|(a & L & Grant & _ & Top)]] [Stack F] Review Tick Next.
  - apply active_frames. exact (@in_frames_if watch with_closures _ _ _ _ _
      (Review A) (F A) (@entry_reviewed watch x (F A)) Tick).
  - exact (grant_frames _ _ _ _ _ _ _ L Grant Top Stack Tick Next).
Qed.

End Clients.

(* Retain the successful read and the actual positive-length suffix
   from the read to the point where its receiver is written. *)
Definition prior_read i point p :=
  exists H sigma c h K s v u,
    let start := (H,(sigma,Running c K s)) in
    led i H (snd start) /\ accounts (listed H) H /\ client_clear H (Running c K s) /\
    (c = Load p h \/ c = Peek p h) /\ fetch (memory s) p = Some v /\
    advances i start u /\ follows i u point.

Lemma read_not_held : forall i point p, checking i -> owed i -> prior_read i point p ->
  O.whole p -> ~ In (root p) (O.held (world_at point)).
Proof.
  intros * Check Ow (H & sigma & c & h & K & s & v & u & Run & A & Clear & Seen & Get & Edge & Tail) Whole Held.
  pose proof (proj2 (suffix_later _ _ _ Check Ow
    (rt_trans _ _ _ _ _ (rt_step _ _ _ _ Edge) Tail) Run)) as Later.
  destruct (frames_along _ _ _ Ow Run) as (G & [_ [_ [Bound _]]] & _).
  assert (Below : NativeCxxLogic.below (next s) (memory s)).
  { intros a cl Look. exact (Bound _ (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Look))). }
  pose proof (proj1 (O.later_old _ _ (root p) Later (NativeCxxLogic.fetch_root _ _ _ _ Get Below)) Held) as Before.
  destruct Seen as [->| ->];
    exact (silent_outside _ _ _ _ _ Clear A (conj eq_refl Whole) (proj2 (listed_in _ _) Before)).
Qed.

Lemma receiver_before_store : forall (P : place -> Prop) fresh p w k K,
  @scoped with_closures (ReceiverReads P) K fresh (Write true p w k) ->
  O.whole p -> P p.
Proof.
  intros * Cmd Whole.
  assert (NoIndex : forall q, O.whole q -> ~ @swap_target with_closures q).
  { intros q Entire T. exact (subscript_not_whole _ (proj1 (T eq_refl)) Entire). }
  destruct Cmd as [[Site _]|(q & x & r & Seen & Flag & Index & _)]; [|contradiction (NoIndex p Whole Index)].
  inversion Site; subst.
  - match goal with H : at_store _ _ _ |- _ => destruct (proj1 H eq_refl);assumption end.
  - match goal with H : at_store _ _ _ |- _ => destruct (proj1 H eq_refl);assumption end.
  - apply False_rect. apply (NoIndex p Whole). assumption.
Qed.

Definition checked_client i H d :=
  collected_rows i H d /\ forall point, follows i (H,d) point ->
    @client_frames (ReceiverReads (prior_read i point)) H (snd d).

Lemma checked_step : forall i G sigma x a e d,
  checking i -> owed i -> led i G (sigma,x) ->
  stepping i a (sigma,x) = Some (e,d) ->
  checked_client i G (sigma,x) -> client_clear G x ->
  checked_client i (ghosted G x) d.
Proof.
  intros * Check Ow Run Step [Ready Stack] Clear.
  split; [exact (collect_step _ _ _ _ _ _ _ Check Ow Run Step Ready Clear)|].
  intros point Tail.
  assert (Edge : advances i (G,(sigma,x)) (ghosted G x,d)).
  { split; [reflexivity|now exists a,e]. }
  specialize (Stack point (rt_trans _ _ _ _ _ (rt_step _ _ _ _ Edge) Tail)).
  pose proof (frames_along _ _ _ Ow (LedNext _ _ _ _ _ _ Run Step)) as EndFrame.
  unfold stepping,pace in Step. cbn [snd] in Step.
  destruct (NativeUnrMachine.step _ _ _ _ _) as [[ev y]|] eqn:Tick; [|discriminate].
  injection Step as <- <-.
  refine (@client_step (ReceiverReads (prior_read i point)) _ _ _ _ _ _ (proj1 Ready) Stack _ Tick EndFrame).
  intros A p h K s v Seen Get. cbn [snd] in Seen. destruct Seen as [->| ->].
  - exists G,sigma,(Load p h),h,K,s,v,(G,(rest_of (Running (Load p h) K s) sigma,y)).
    exact (conj Run (conj A (conj Clear (conj (or_introl eq_refl) (conj Get (conj Edge Tail)))))).
  - exists G,sigma,(Peek p h),h,K,s,v,(G,(rest_of (Running (Peek p h) K s) sigma,y)).
    exact (conj Run (conj A (conj Clear (conj (or_intror eq_refl) (conj Get (conj Edge Tail)))))).
Qed.

Lemma checked_write : forall i G sigma K s b p w k, checking i -> owed i ->
  let d := (sigma,Running (Write b p w k) K s) in
  client_target i G sigma (Write b p w k) K s p ->
  ~ repeated_access (Write b p w k) -> checked_client i G d ->
  written_element i (G,d) (memory s) p b w.
Proof.
  intros * Check Ow d Hit N [Rows Frame].
  destruct (recorded_write _ _ _ _ _ _ _ _ _ Check Ow Hit N
    (proj1 (proj2 (proj2 Rows) _ (rt_refl _ _ _)))) as [[Whole [-> Kind]]|Element]; [|exact Element].
  destruct Hit as (_ & A & _ & _ & [Held _] & _).
  destruct (proj2 (Frame _ (rt_refl _ _ _)) A) as (H & _ & fresh & Cmd & _).
  pose proof (receiver_before_store _ _ _ _ _ _ Cmd Whole) as Earlier.
  exact (False_rect _ (read_not_held _ _ _ Check Ow Earlier Whole Held)).
Qed.

Definition first_contact i point :=
  exists H sigma c K s p,
    let start := (H,(sigma,Running c K s)) in
    client_target i H sigma c K s p /\ follows i start point /\
    match c with
    | Write b q w _ => written_element i start (memory s) q b w
    | _ => True
    end.

(* Accumulate a property of the actual prefix only up to the first
   conflicting step. There is no preservation requirement beyond it. *)
Theorem receiver_before : forall i (P : O.ghost -> drawing -> Prop),
  (forall sigma, P (O.Ghost (next (store_at i)) [] [(None,O.Shared)])
    (begun i sigma)) ->
  (forall G d H u, P G d -> checked_client i G d -> client_clear G (snd d) ->
    advances i (G,d) (H,u) -> P H u) ->
  forall G d, checking i -> owed i -> led i G d ->
  (exists H sigma c K s p,
    let start := (H,(sigma,Running c K s)) in
    P H (snd start) /\ checked_client i H (snd start) /\
    client_target i H sigma c K s p /\ follows i start (G,d) /\
    match c with
    | Write b q w _ => written_element i start (memory s) q b w
    | _ => True
    end) \/ checked_client i G d /\ client_clear G (snd d) /\ P G d.
Proof.
  intros i P Begin Move G d Check Ow Run. induction Run as [sigma|G [tau x] b e [sigma y] Run IH Step].
  - right. split.
    + split.
      * split.
        -- split; [intros addr cl Member Bad; discriminate Bad|left; intros addr Bad; discriminate Bad].
        -- split; [intros addr cl Member Bad; discriminate Bad|].
           intros z _. apply recorded_outside; [intros addr Bad; discriminate Bad|].
           intros addr cl Member Bad. discriminate Bad.
      * intros point _. apply active_frames. eexists.
        exact (@begun_in with_closures (ReceiverReads (prior_read i point)) startable i Ow (include_all _ _)).
    + split; [|apply Begin]. intros _ Non. exact (False_rect _ (Non _ _ _ _ _ eq_refl)).
  - destruct IH as [(H & mu & cmd & J & s & p & Hold & At & Hit & Past & Detail)|(Ready & Clear & Hold)].
    + left. exists H,mu,cmd,J,s,p. split; [exact Hold|]. split; [exact At|]. split; [exact Hit|]. split; [|exact Detail].
      refine (rt_trans _ _ _ _ _ Past (rt_step _ _ _ _ _)). split; [reflexivity|now exists b,e].
    + pose proof (checked_step _ _ _ _ _ _ _ Check Ow Run Step Ready Clear) as Next.
      assert (Keep : P (ghosted G x) (sigma,y)).
      { apply (Move G (tau,x) _ _ Hold Ready Clear). split; [reflexivity|now exists b,e]. }
      destruct (at_publication _ _ _ _ Check Ow (LedNext _ _ _ _ _ _ Run Step) (proj1 Next))
        as [Clean|(c & K & s & p & -> & Hit)]; [right; exact (conj Next (conj Clean Keep))|].
      left. exists (ghosted G x),sigma,c,K,s,p.
      split; [exact Keep|]. split; [exact Next|]. split; [exact Hit|]. split; [apply rt_refl|].
      pose proof (first_occurrence _ _ _ _ _ _ _ _ _ _ _ Ow Run Clear Step Hit) as N.
      destruct c; try exact I. pose proof Hit as (_ & _ & _ & _ & _ & Eq & _).
      cbn [reads_writes] in Eq. subst p.
      exact (checked_write _ _ _ _ _ _ _ _ _ Check Ow Hit N Next).
Qed.

Theorem receiver_prefix : forall i G d, checking i -> owed i -> led i G d ->
  first_contact i (G,d) \/ checked_client i G d /\ client_clear G (snd d).
Proof.
  intros i G d Check Ow Run.
  destruct (receiver_before i (fun _ _ => True) (fun _ => I)
    (fun _ _ _ _ _ _ _ _ => I) G d Check Ow Run)
    as [(H & tau & c & K & s & p & _ & _ & Hit & Past & Detail)|(Ready & Clear & _)].
  - left. exists H,tau,c,K,s,p. exact (conj Hit (conj Past Detail)).
  - right. exact (conj Ready Clear).
Qed.

(* Even with no tag hypothesis, a successful client prefix ending
   at a whole structural write supplies a prior client read. Otherwise
   the first conflicting access already occurred on the strict prefix. *)
Theorem whole_preceded : forall i G sigma p w k K s,
  checking i -> owed i -> led i G (sigma,Running (Write true p w k) K s) ->
  accounts (listed G) G -> O.whole p ->
  let point := (G,(sigma,Running (Write true p w k) K s)) in
  (exists previous, first_contact i previous /\ advances i previous point) \/
  prior_read i point p.
Proof.
  intros * Check Ow Run A Whole.
  remember (sigma,Running (Write true p w k) K s) as d eqn:Here.
  destruct Run as [tau|H [tau x] a e d Start Step]; [discriminate Here|].
  subst d. destruct (receiver_prefix _ _ _ Check Ow Start) as [Prior|[Ready Before]].
  - left. exists (H,(tau,x)). split; [exact Prior|]. split; [reflexivity|now exists a,e].
  - right. pose proof (checked_step _ _ _ _ _ _ _ Check Ow Start Step Ready Before) as [_ Frames].
    destruct (proj2 (Frames _ (rt_refl _ _ _)) A) as (Q & _ & fresh & Cmd & _).
    exact (receiver_before_store _ _ _ _ _ _ Cmd Whole).
Qed.

Theorem element_targets : client_access <-> forall i G sigma c K s p,
  checking i -> owed i -> NativeUnrKernelMembers.fit (environment i) ->
  client_target i G sigma c K s p ->
  match c with
  | Write b q w _ => written_element i (G,(sigma,Running c K s)) (memory s) q b w
  | _ => True
  end -> False.
Proof.
  split.
  - intros Access * Check Ow Fit Hit _. exact (proj1 client_targets Access _ _ _ _ _ _ _ Check Ow Fit Hit).
  - intros Exclude. apply (proj2 client_targets). intros * Check Ow Fit Hit.
    destruct (receiver_prefix _ _ _ Check Ow (proj1 Hit))
      as [(H & tau & cmd & J & t & q & Target & _ & Detail)|[_ Clear]].
    + exact (Exclude _ _ _ _ _ _ _ Check Ow Fit Target Detail).
    + destruct Hit as (_ & A & _ & _ & [Held _] & RW & _).
      exact (silent_outside _ _ _ _ _ Clear A RW (proj2 (listed_in _ _) Held)).
Qed.
