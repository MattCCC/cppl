(* The steps of the joined machine. Each member owes just one local
   obligation, at its Invoke. The same proof takes all internal steps and
   the last step, including an exceptional return, for every member. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrAdaptive NativeUnrPlatforms
  NativeUnrHost NativeUnrEveryPlatform NativeUnrScope NativeUnrAnswering NativeUnrBufferMachine
  NativeUnrBufferSource NativeUnrBufferHost NativeUnrBufferJoin NativeUnrKernelMembers
  NativeUnrBufferCalls NativeUnrBufferEndpoint.
From CppL Require NativeUnrRun NativeUnrOpaque NativeUnrMarks NativeUnrBufferBound.
From CppL Require Import NativeUnrBufferTags.
Import ListNotations.
Local Open Scope nat_scope.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).
Local Abbreviation marks := NativeUnrRun.kernel_marks.

(* A call the host leaves to the client grants no held cell. *)
Lemma outside_grant : forall own j args a, join own j args = JOutside -> own a = true ->
  Marks.mark_begins marks j = false /\
  (if Marks.mark_member marks j then O.receiver args else None) <> Some a.
Proof.
  intros own j args a J Ow. unfold join in J. unfold Marks.mark_begins, Marks.mark_member.
  destruct (Marks.mark_at marks j) as [mk|]; [|split; [reflexivity | discriminate]].
  destruct (Marks.mark_role mk); cbn [Marks.role_eqb negb];
    try (destruct args as [|[v|p|p] [|x xs]]; try discriminate J;
         destruct (O.wholeb p && negb (own (root p))); discriminate J).
  all: split; [reflexivity|]; destruct args as [|[v|p|p] rest]; try discriminate.
  all: cbn [O.receiver O.cell_of]; destruct (O.wholeb p) eqn:Wh; [|discriminate];
    intros Eq; injection Eq as <-; apply O.wholeb_whole in Wh; unfold O.whole in Wh;
    unfold whole in J; rewrite Ow, Wh in J; cbn [andb] in J;
    destruct (deed_of mk rest) as [d|]; [destruct (fair own d)|]; discriminate J.
Qed.

Definition outside_calls (own : nat -> bool) (x : config) :=
  match x with Running (Invoke j args _) _ _ => join own j args = JOutside | _ => True end.
Lemma accounts_step : forall own G x, accounts own G -> outside_calls own x -> accounts own (ghosted G x).
Proof.
  intros own G x A Out a Ow. destruct (A a Ow) as [I N].
  assert (Pop : ~ In (Some a) (map fst (tl (O.grants G)))).
  { destruct (O.grants G); [exact N|]. intros T. apply N. right. exact T. }
  destruct x as [c K s|ex K s|o]; unfold ghosted, O.after; [destruct c| |];
    try exact (conj I N); try (destruct K as [|[] K]; first [exact (conj I N) | exact (conj I Pop)]).
  - destruct (outside_grant own i args a Out Ow) as [B No]. rewrite B. split; [exact I|].
    intros [Eq|T]; [exact (No Eq) | exact (N T)].
  - split; [exact I|]. intros [Eq|T]; [discriminate Eq | exact (N T)].
Qed.
Lemma no_grant : forall own G a, accounts own G -> own a = true -> O.grant G <> Some a.
Proof.
  intros own G a A Ow. destruct (A a Ow) as [_ N]. unfold O.grant, O.grant_of.
  destruct (O.grants G) as [|g gs]; [discriminate|]. intros Eq. apply N. left. exact Eq.
Qed.

(* On a stray step the abstract machine either goes wrong itself, or
   reaches a wayward configuration. Even a lacking Invoke can take several
   abstract steps before this happens. *)
Lemma stray_amiss : forall i pi own G d, accounts own G -> led i G d ->
  strays_at join own (snd d) -> amissed i pi d.
Proof.
  intros i pi own G [sigma x] A Le S. unfold strays_at in S. cbn [snd] in S.
  assert (Here : O.astray (Marks.mark_begins marks) G x -> amissed i pi (sigma,x)).
  { intros T. exists [], (sigma,x). split; [constructor|]. right. exists G. split; [exact Le | constructor; exact T]. }
  destruct x as [c K s| |]; try discriminate S. destruct c; cbn [strayb] in S; try discriminate S.
  - apply Here, O.AstrayLoad. destruct (object_held own G p (fun a H => proj1 (A a H)) S) as [W I].
    exact (conj W (conj I (no_grant own G _ A (proj1 (andb_prop _ _ S))))).
  - apply Here, O.AstrayPeek. destruct (object_held own G p (fun a H => proj1 (A a H)) S) as [W I].
    exact (conj W (conj I (no_grant own G _ A (proj1 (andb_prop _ _ S))))).
  - apply Here, O.AstrayWrite; [exact (proj1 (A _ S)) | exact (no_grant own G _ A S)].
  - eapply lacking_amiss; [|exact (fun a H => proj1 (A a H)) | exact Le].
    destruct (join own i0 args); [discriminate S | reflexivity | discriminate S].
Qed.
Lemma doomed_here : forall i y d e z, owed i -> fit (environment i) -> amissed i (policy y) d -> follows i y d e z.
Proof.
  intros i y d e z Owed Fit (fs & d' & C & Bad). left. exists fs, d'. split; [exact C|].
  destruct Bad as [L|(G & Le & W)]; [left; exact L|]. right. exists i, G. exact (conj Owed (conj Fit (conj Le W))).
Qed.

(* No change of owner during client code, including at a step that faults.
   The buffer has already relinquished its cell before the client retires it. *)
Lemma client_cells : forall E enter' open' text how call pick p e q,
  outside how p = true -> pstep E enter' open' text how call pick p = Some (e,q) ->
  (forall a, held q a = true -> held p a = true) /\
  match q with PInside _ _ => False | _ => True end.
Proof.
  intros E enter' open' text how call pick [c K own h|ex K own h| |] e q Out St;
    try discriminate Out; cbn [pstep] in St; injection St as St.
  - destruct c; cbn [pperform] in St; cbn [outside] in Out;
      repeat match type of St with context [match ?t with _ => _ end] => destruct t eqn:? end;
      try discriminate Out; unfold pwrong in St; injection St as _ <-;
      (split; [intros name Own; exact Own || discriminate Own | exact I]).
  - unfold punwind in St.
    repeat match type of St with context [match ?t with _ => _ end] => destruct t eqn:? end;
      unfold pwrong in St; injection St as _ <-;
      (split; [intros name Own; exact Own || discriminate Own | exact I]).
Qed.

Lemma client_step : forall i sigma p d e z, outside join p = true ->
  observes i (allocator (environment i),(sigma,p)) d ->
  stepP (allocator (environment i),(sigma,p)) = Some (e,z) ->
  follows i (allocator (environment i),(sigma,p)) d e z.
Proof.
  intros i sigma p d e z Out (_ & Owed & Fit & Sn & Tr) St.
  set (E := allocator (environment i)) in *.
  assert (T : tracked i p d) by (destruct p; try discriminate Out; exact Tr).
  destruct T as (G & Le & A & Tags).
  destruct (strayb join (held p) (snd d)) eqn:S.
  { apply doomed_here; [exact Owed | exact Fit | exact (stray_amiss i _ _ _ _ A Le S)]. }
  assert (Calls : outside_calls (held p) (snd d)).
  { destruct d as [tau x]. destruct Sn as [_ Sn]. cbn [snd] in Sn, S |- *. inversion Sn; subst; try discriminate Out; try exact I.
    destruct c; try exact I. cbn [strayb] in S. cbn [outside] in Out. cbn [held] in S.
    destruct (join own i0 args) eqn:J; [exact J | discriminate S | discriminate Out]. }
  assert (Pol : policy (E,(sigma,p)) = reply_at E).
  { destruct p as [c K own h| | |]; try discriminate Out; try reflexivity.
    destruct c; try reflexivity. cbn [outside] in Out. cbn [policy fst snd].
    destruct (join own i0 args); [reflexivity | reflexivity | discriminate Out]. }
  unfold stepP in St. cbn [fst snd] in St.
  destruct (advance E (sigma,p)) as [[a [tau q]]|] eqn:Step; [|discriminate St]. injection St as <- <-.
  destruct (client_shown E enter open (kernel_buffer E) join (member E) _ _ _ _ Sn Out S Step) as (d' & Pace & Sn').
  assert (Cells : (forall b, held q b = true -> held p b = true) /\ match q with PInside _ _ => False | _ => True end).
  { unfold advance, ppace in Step. cbn [fst snd] in Step.
    destruct (pstep _ _ _ _ _ _ _ p) as [[a' q']|] eqn:P; [|discriminate Step].
    injection Step as _ _ <-. exact (client_cells _ _ _ _ _ _ _ _ _ _ Out P). }
  right. right. exists [a], d'. split; [discriminate|]. split.
  - rewrite Pol. econstructor; [exact Pace | constructor].
  - split; [|left; reflexivity]. split; [reflexivity|]. split; [exact Owed|]. split; [exact Fit|]. split; [exact Sn'|].
    assert (T : tracked i q d').
    { exists (ghosted G (snd d)). split.
      - exact (LedNext i G d _ a d' Le Pace).
      - split; [intros b Hb; exact (accounts_step _ _ _ A Calls b (proj1 Cells b Hb))|].
        refine (tags_sub _ _ _ _ (proj1 Cells)). unfold stepping, pace in Pace.
        destruct (NativeUnrMachine.step _ _ _ _ _) as [[ev y]|] eqn:St; [|discriminate Pace].
        injection Pace as <- <-. exact (tags_client _ _ _ _ _ _ _ (proj2 Sn) Out S Tags St). }
    destruct q; [exact T | exact T | exact (False_rect _ (proj2 Cells)) | exact T].
Qed.

(* The call boundary. An ill-defined library operation is useful only
   with a course to a lost or wayward configuration. *)
Definition invoked (m : pending) :=
  PRunning (Invoke (p_index m) (p_args m) (p_next m)) (p_frames m) (p_held m) (p_store m).
Definition waiting (m : pending) :=
  Running (enter (p_index m) (p_args m)) (Caller (p_next m) :: p_frames m)
    (view kernel_anatomy (p_held m) (p_store m)).
Definition certified (i : invocation) (sigma : nat -> nat) (m : pending) :=
  let E := allocator (environment i) in
  amissed i (policy (E,(sigma,invoked m))) (sigma,call_site m) \/
  (ends_well E (kernel_buffer E) (started_at E m) /\ returns i sigma m (sigma,waiting m)).
Definition members := forall i sigma m G,
  owed i -> fit (environment i) -> tidy (allocator (environment i)) (p_held m) (p_store m) ->
  led i G (sigma,call_site m) -> accounts (p_held m) G ->
  tags (p_held m) (call_site m) -> join (p_held m) (p_index m) (p_args m) = JMember -> certified i sigma m.

Lemma entry_step : members -> forall i sigma m d e z,
  join (p_held m) (p_index m) (p_args m) = JMember ->
  observes i (allocator (environment i),(sigma,invoked m)) d ->
  stepP (allocator (environment i),(sigma,invoked m)) = Some (e,z) ->
  follows i (allocator (environment i),(sigma,invoked m)) d e z.
Proof.
  intros All i sigma m [tau x] e z J (_ & Owed & Fit & [Es Sn] & G & Le & A & Tags) St.
  cbn [fst snd] in Es, Sn. subst tau. unfold invoked in Sn. inversion Sn as [c K own h T| | |]; subst.
  destruct (All i sigma m G Owed Fit T Le A Tags J) as [Bad|[Ends Back]].
  { exact (doomed_here i _ _ e z Owed Fit Bad). }
  unfold stepP, advance, ppace in St. cbn [fst snd invoked pstep pperform parranges] in St.
  rewrite J in St. injection St as <- <-.
  right. right. exists [Action Control], (sigma,waiting m). split; [discriminate|]. split.
  - exact (course_one i _ sigma (call_site m) _ (waiting m) eq_refl eq_refl).
  - destruct m. split; [|left; reflexivity]. split; [reflexivity|]. split; [exact Owed|]. split; [exact Fit|]. split; [|exact Back].
    split; [reflexivity|]. cbn [snd]. unfold waiting. apply SeesInside; [exact T | exact J | |exact Ends].
    exists [], []. constructor.
Qed.

Lemma member_step : forall i sigma m b d e z,
  observes i (allocator (environment i),(sigma,PInside m b)) d ->
  stepP (allocator (environment i),(sigma,PInside m b)) = Some (e,z) ->
  follows i (allocator (environment i),(sigma,PInside m b)) d e z.
Proof.
  intros i sigma m b d e z (_ & Owed & Fit & Sn & Back) St.
  set (E := allocator (environment i)) in *.
  assert (History : exists gs ns, bruns E (kernel_buffer E) (started_at E m) gs ns b).
  { destruct Sn as [_ Sn]. cbn [snd] in Sn. inversion Sn; subst. assumption. }
  assert (Cases : (exists o, b = BStopped o) \/ forall o, b <> BStopped o)
    by (destruct b; [right | right | left; eexists; reflexivity]; discriminate).
  destruct Cases as [[o ->]|Run].
  - destruct History as (gs & ns & R).
    destruct (Back gs ns o R e z St) as (fs & d' & Ne & C & (Seen & Tr & Outside) & Refl).
    right. right. exists fs, d'. split; [exact Ne|]. split; [exact C|]. split; [|exact Refl].
    split.
    + unfold stepP in St. destruct (advance _ _) as [[a p]|]; [|discriminate St]. injection St as _ <-. reflexivity.
    + split; [exact Owed|]. split; [exact Fit|]. split; [exact Seen|].
      destruct (snd (snd z)); try exact Tr. contradiction.
  - unfold stepP in St. cbn [fst snd] in St.
    destruct (advance E (sigma,PInside m b)) as [[a [tau q]]|] eqn:Step; [|discriminate St]. injection St as <- <-.
    destruct (inside_silent E enter open (kernel_buffer E) join (member E) _ _ _ _ m b Sn eq_refl Run Step)
      as (Sn' & (F & x & x' & I1 & I2 & Less) & _).
    cbn [inner snd] in I1. injection I1 as <- <-.
    right. left. split.
    + split; [reflexivity|]. split; [exact Owed|]. split; [exact Fit|]. split; [exact Sn'|].
      unfold advance, ppace in Step. cbn [fst snd pstep parranges] in Step.
      destruct (pleave _ _ _ _ _) as [[a' p]|] eqn:Pl; [|discriminate Step]. injection Step as _ <- <-.
      assert (Ends : ends_well E (kernel_buffer E) b).
      { destruct Sn as [_ Sn]. cbn [snd] in Sn. inversion Sn; subst. assumption. }
      destruct (inner_step _ _ _ _ _ _ _ Ends Run Pl) as (b' & _ & -> & _). exact Back.
    + exists E,b,x'. split; [reflexivity|]. split; [exact I2 | exact Less].
Qed.

Theorem all_steps : members -> simulates.
Proof.
  intros All i [E [sigma p]] d e z Sn St.
  pose proof (proj1 Sn) as Eq. cbn [fst] in Eq. subst E.
  destruct (outside join p) eqn:Out; [exact (client_step i sigma p d e z Out Sn St)|].
  destruct p as [c K own h| |m b|]; [|discriminate Out |exact (member_step i sigma m b d e z Sn St) |discriminate St].
  destruct c; try discriminate Out. cbn [outside] in Out.
  destruct (join own i0 args) eqn:J; try discriminate Out.
  exact (entry_step All i sigma (Pending i0 args k K own h) d e z J Sn St).
Qed.
Theorem from_members : members -> stays -> m7 host.
Proof. intros All. exact (from_steps (all_steps All)). Qed.
