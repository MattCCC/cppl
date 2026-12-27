(* The operand sampled by a nonstructural whole-object store came
   from the immediately preceding machine step. No entry, return,
   unwind or earlier store can supply that sample. *)
From Stdlib Require Import List Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxPlatform
  NativeKernelEncoding NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrHost
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope NativeUnrBufferJoin
  NativeUnrBufferReview NativeUnrBufferInput NativeUnrBufferStack NativeUnrBufferEndpoint
  NativeUnrBufferClosures NativeUnrBufferDefinitions NativeUnrBufferActive NativeUnrBufferGuarded
  NativeUnrBufferUnwind NativeUnrBufferVisible NativeUnrBufferSteps NativeUnrBufferOrigins
  NativeUnrBufferTags NativeUnrBufferHost NativeUnrBufferCalls NativeUnrBufferAgreement.
From CppL Require NativeUnrRun NativeUnrBufferStoreSites NativeUnrBufferRepairShape.
Import ListNotations.
Local Open Scope nat_scope.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).
Local Abbreviation examined := (@scoped with_closures unobserved).

Lemma whole_sample : forall K fresh b p w k,
  examined K fresh (Write b p w k) -> O.whole p -> ~ (b = true /\ container_value w) ->
  exists old, sampled fresh p old /\ changed old b w.
Proof.
  intros * Code Whole Other.
  assert (NoIndex : ~ @swap_target with_closures p).
  { intro H. exact (NativeUnrBufferStoreSites.subscript_not_whole _ (proj1 (H eq_refl)) Whole). }
  destruct Code as [[Site _]|(q & x & r & Seen & Flag & Index & _)]; [|contradiction].
  destruct Site as [p w TypeOf|p f w Fresh _|b p old w Seen Op _|q x Seen Index].
  - contradiction (Other (conj eq_refl TypeOf)).
  - exact (False_rect _ (O.inner_place _ _ _ _ Whole)).
  - now exists old.
  - contradiction.
Qed.

Definition before_write x K s c :=
  forall b p w k, c = Write b p w k -> O.whole p -> ~ (b = true /\ container_value w) ->
    exists old h, (x = Running (Load p h) K s \/ x = Running (Peek p h) K s) /\
      fetch (memory s) p = Some old /\ changed old b w /\ h old = c.

Definition last_sample x y :=
  match y with Running c K s => before_write x K s c | _ => True end.

Lemma no_sample : forall x K s c, examined K closed c -> before_write x K s c.
Proof.
  intros x K s c Code b p w k -> Whole Other.
  destruct (whole_sample _ _ _ _ _ _ Code Whole Other) as (old & [] & _).
Qed.

Lemma sampled_here : forall x K s p h v fresh,
  (x = Running (Load p h) K s \/ x = Running (Peek p h) K s) ->
  fetch (memory s) p = Some v -> sampled fresh = same_sample p v ->
  examined K fresh (h v) -> before_write x K s (h v).
Proof.
  intros * Prior Read Kind Code b q w k Eq Whole Other.
  rewrite Eq in Code. destruct (whole_sample _ _ _ _ _ _ Code Whole Other) as (old & Held & Op).
  rewrite Kind in Held. destruct Held as [<- <-].
  exists v,h. exact (conj Prior (conj Read (conj Op eq_refl))).
Qed.

Lemma write_predecessor : forall E pick x e y, framed x ->
  NativeUnrMachine.step E enter open pick x = Some (e,y) -> last_sample x y.
Proof.
  intros E pick x e y Frames Step.
  pose proof (entered_scoped x Frames) as Body.
  destruct Frames as [G H]. destruct x as [c K s|ex K s|o]; cbn [NativeUnrMachine.step] in Step; [| |discriminate].
  2: { destruct H as [S _]. destruct K as [|[] K]; cbn [unwind] in Step;
         repeat match type of Step with context [match ?v with _ => _ end] => destruct v eqn:? end;
         injection Step as _ <-; try exact I; apply no_sample.
       all: pose proof (proj1 S ex) as HS; try match goal with Eq : _ = Some _ |- _ => rewrite Eq in HS end; exact HS. }
  destruct H as [[S _] [fresh [C _]]].
  destruct c; cbn [perform] in Step; cbn [scoped] in C.
  { destruct (fetch (memory s) p) as [v|] eqn:Read; [|injection Step as _ <-; exact I].
    specialize (C v). destruct v; injection Step as _ <-; try exact I.
    all: eapply sampled_here; [now left|exact Read| |exact C]; reflexivity. }
  { destruct (fetch (memory s) p) as [v|] eqn:Read; injection Step as _ <-; try exact I.
    exact (sampled_here _ _ _ _ _ _ (peeked p v) (or_intror eq_refl) Read eq_refl (C v)). }
  { destruct (assign structural (memory s) p v); injection Step as _ <-; try exact I.
    destruct C as [[_ Code]|(q & z & r & _ & _ & _ & -> & Code)].
    - exact (no_sample _ _ _ _ Code).
    - intros b p' w k' Eq Whole Other. rewrite Eq in Code.
      destruct (whole_sample _ _ _ _ _ _ Code Whole Other) as (old & [] & _). }
  all: repeat match type of Step with context [match ?v with _ => _ end] => destruct v eqn:? end;
    injection Step as _ <-; try exact I.
  all: try match goal with
    | Body : @scoped_body _ _ (Running (Invoke _ _ _) _ _) |- _ => apply no_sample; exact Body
    | Body : @scoped_body _ _ (Running (Apply _ _ _) _ _) |- _ => apply no_sample; exact Body
    end.
  all: try solve [apply no_sample; first [exact C|apply C|exact (proj2 (proj2 C))
      |exact (proj1 C)|exact (proj1 (proj1 S))|apply (proj2 (proj1 S))|apply (proj1 S)]].
  intros b p' w k' Eq Whole Other. specialize (C (next s) I). rewrite Eq in C.
  destruct (whole_sample _ _ _ _ _ _ C Whole Other) as (old & [] & _).
Qed.

Theorem read_before_write : forall i G sigma p w k K s,
  owed i -> led i G (sigma,Running (Write false p w k) K s) -> O.whole p ->
  exists c old h,
    led i G (sigma,Running c K s) /\ (c = Load p h \/ c = Peek p h) /\
    fetch (memory s) p = Some old /\ changed old false w /\ h old = Write false p w k /\
    advances i (G,(sigma,Running c K s)) (G,(sigma,Running (Write false p w k) K s)).
Proof.
  intros * Ow Run Whole. remember (sigma,Running (Write false p w k) K s) as d eqn:Here.
  destruct Run as [tau|G [tau x] a e d Run Step].
  - destruct i; discriminate Here.
  - subst d. pose proof Step as Tick. unfold stepping, pace in Step. cbn [snd] in Step.
    destruct (NativeUnrMachine.step _ _ _ _ _) as [[ev y]|] eqn:One; [|discriminate].
    injection Step as _ <- ->.
    destruct (write_predecessor _ _ _ _ _ (frames_along _ _ _ Ow Run) One
      false p w k eq_refl Whole (fun H => diff_false_true (proj1 H))) as
      (old & h & Before & Read & Op & Next).
    cbn [snd] in Before. destruct Before as [->| ->].
    + exists (Load p h),old,h. refine (conj Run (conj (or_introl eq_refl)
        (conj Read (conj Op (conj Next _))))). split; [reflexivity|now exists a,e].
    + exists (Peek p h),old,h. refine (conj Run (conj (or_intror eq_refl)
        (conj Read (conj Op (conj Next _))))). split; [reflexivity|now exists a,e].
Qed.

Theorem prior_client_read : forall i G sigma p w k K s,
  checking i -> owed i -> client_target i G sigma (Write false p w k) K s p -> O.whole p ->
  exists c old h, led i G (sigma,Running c K s) /\
    (c = Load p h \/ c = Peek p h) /\ fetch (memory s) p = Some old /\
    h old = Write false p w k /\
    advances i (G,(sigma,Running c K s)) (G,(sigma,Running (Write false p w k) K s)) /\
    reads_writes c p /\ succeeds (memory s) c p /\
    O.astray (NativeUnrMarks.mark_begins NativeUnrRun.kernel_marks) G (Running c K s).
Proof.
  intros * Check Ow (Run & Accounts & _ & _ & [Held _] & _) Whole.
  destruct (read_before_write _ _ _ _ _ _ _ _ Ow Run Whole)
    as (c & old & h & Before & Read & Seen & _ & Next & Edge).
  assert (RW : reads_writes c p) by (destruct Read as [->| ->]; exact (conj eq_refl Whole)).
  pose proof (actual_access _ _ _ _ _ _ _ Check Ow Before RW) as Done.
  exists c,old,h. refine (conj Before (conj Read (conj Seen (conj Next
    (conj Edge (conj RW (conj Done _))))))).
  assert (Stray : O.stray G p).
  { exact (conj Whole (conj Held (no_grant _ _ _ Accounts (proj2 (listed_in _ _) Held)))). }
  destruct Read as [->| ->]; [apply O.AstrayLoad|apply O.AstrayPeek]; exact Stray.
Qed.

(* A pointer store can only convert that very pointer. In particular
   a compound operator cannot turn an integer or a comparison result
   into a pointer, even with no type hypothesis on the old cell. *)
Lemma pointer_operand : forall layout old v q,
  adapt layout old v = Some (VPtr q) -> (exists r, old = VPtr r) /\ v = VPtr q.
Proof.
  intros * Co. unfold adapt in Co. generalize dependent conversion_depth. intros depth Co.
  destruct old; cbv beta iota zeta in Co.
  all: try match type of Co with
    | coerce _ _ (if ?c then _ else _) _ = _ => destruct c
    end.
  all: try match type of Co with
    | coerce _ _ _ _ = _ =>
      exact (False_rect _ (NativeUnrBufferRepairShape.non_scalar _ _ _ _ _ Co eq_refl))
    end.
  all: destruct v; try discriminate Co.
  all: try match type of Co with (if ?c then _ else _) = _ => destruct c; discriminate end.
  injection Co as ->. split; [eexists|]; reflexivity.
Qed.

Lemma prior_pointer : forall old q, changed old false (VPtr q) -> exists r, old = VPtr r.
Proof.
  intros * Op. inversion Op; subst; try discriminate.
  - match goal with Eq : adapt _ _ _ = _ |- _ => exact (proj1 (pointer_operand _ _ _ _ Eq)) end.
  - destruct old; try discriminate.
    match goal with Eq : moved_from (VObj ?c _) = _ |- _ =>
      cbn [moved_from] in Eq; destruct (Pos.eqb c s_pair); discriminate Eq end.
Qed.

Theorem read_before_pointer : forall i G sigma p q k K s,
  owed i -> led i G (sigma,Running (Write false p (VPtr q) k) K s) -> O.whole p ->
  exists c r h, led i G (sigma,Running c K s) /\ (c = Load p h \/ c = Peek p h) /\
    fetch (memory s) p = Some (VPtr r) /\ h (VPtr r) = Write false p (VPtr q) k /\
    advances i (G,(sigma,Running c K s)) (G,(sigma,Running (Write false p (VPtr q) k) K s)).
Proof.
  intros * Ow Run Whole.
  destruct (read_before_write _ _ _ _ _ _ _ _ Ow Run Whole)
    as (c & old & h & Before & Read & Seen & Op & Next & Edge).
  destruct (prior_pointer _ _ Op) as (r & ->).
  exists c,r,h. exact (conj Before (conj Read (conj Seen (conj Next Edge)))).
Qed.

(* A posted tag is indexed by the end of its path. Moving it backwards
   across the read would change that endpoint. Instead keep the tags
   through the first access, and exclude a whole nonstructural store
   there using the actual incoming edge. *)
Local Abbreviation any_class := (fun (_ : nat) (_ : positive) => True).
Definition repeated_access c :=
  match c with Write false p _ _ => O.whole p | _ => False end.

Theorem first_client_targets : client_access <-> forall i G sigma c K s p,
  checking i -> owed i -> NativeUnrKernelMembers.fit (environment i) ->
  client_target i G sigma c K s p -> repeated_access c.
Proof.
  split.
  { intros Access * Check Ow Fit Hit.
    exact (False_rect _ (proj1 client_targets Access _ _ _ _ _ _ _ Check Ow Fit Hit)). }
  intros Only i G sigma c K s p Check Ow Fit Run Accounts Tags RW Active Done.
  assert (Go : forall H d, led i H d ->
    guarded any_class H (snd d) /\ tags_with (origin i (H,d)) (listed H) (snd d) /\
    forall cmd J t q, snd d = Running cmd J t -> accounts (listed H) H ->
      reads_writes cmd q -> listed H (root q) = true -> False).
  { clear Run Accounts Tags RW Active Done G sigma c K s p.
    intros H d Reach. induction Reach as [tau|H [tau x] b e d Start IH Step].
    - split.
      + split; [intros addr cl Member Bad; discriminate|left; intros addr Bad; discriminate].
      + split; [intros addr cl Member Bad; discriminate|intros * Eq A Read Held; discriminate].
    - destruct IH as [[T Mode] [Origins No]]. cbn [snd] in No.
      assert (Edge : advances i (H,(tau,x)) (ghosted H x,d)).
      { split; [reflexivity|now exists b,e]. }
      pose proof (advance_origin _ _ _ _ _ Edge Origins) as Future.
      pose proof Step as One. unfold stepping,pace in One. cbn [snd] in One.
      destruct (NativeUnrMachine.step _ _ _ _ _) as [[ev y]|] eqn:Tick; [|discriminate].
      injection One as <- <-.
      assert (Next : guarded any_class (ghosted H x) y /\
        tags_with (origin i (ghosted H x,(rest_of x tau,y))) (listed (ghosted H x)) y).
      { destruct Mode as [A|(a & Listed & Grant & Lower & Top)].
        - destruct (call_or_other x) as [(j & args & k & J & t & ->)|Non].
          + injection Tick as _ <-. split.
            * refine (invoke_guarded any_class _ _ _ _ _ _ _ _ Ow Start T A _). intros. exact I.
            * exact (called_origin _ _ _ _ _ _ _ _ _ Ow Start Future).
          + assert (Clear : strayb join (listed H) x = false).
            { destruct x as [cmd J t| |]; try reflexivity. destruct cmd; try reflexivity.
              1-2: cbn [strayb]; destruct (whole _ _) eqn:B; [|reflexivity];
                destruct (object_held _ _ _ (fun a H => proj1 (A a H)) B) as [W I];
                exact (False_rect _ (No _ _ _ _ eq_refl A (conj eq_refl W) (proj2 (listed_in _ _) I))).
              - cbn [strayb]. destruct (listed H (root p)) eqn:B; [|reflexivity].
                exact (False_rect _ (No _ _ _ _ eq_refl A eq_refl B)).
              - exact (False_rect _ (Non _ _ _ _ _ eq_refl)). }
            destruct (outside_tags _ _ _ _ _ _ _ _ Check Ow Start A Non Clear Tick) as [Next Keep].
            split; [split; [exact (Keep _ T)|now left]|exact (Keep _ Future)].
        - split; [exact (granted_step any_class _ _ _ _ _ _ _ T Listed Grant Lower Top Tick)|].
          exact (posted_step _ _ _ _ _ _ _ _ Start Grant Top Future Step). }
      destruct Next as [Guard P]. split; [exact Guard|]. split; [exact P|].
      intros cmd J t q Eq A Read Held. cbn [snd] in Eq. subst y.
      pose proof (LedNext _ _ _ _ _ _ Start Step) as Run.
      pose proof (actual_access _ _ _ _ _ _ _ Check Ow Run Read) as Done.
      destruct (successful_fetch _ _ _ Done) as [v Fetch].
      pose proof (proj1 (listed_in _ _) Held) as InH.
      pose proof (held_automatic _ _ _ _ _ _ _ _ Check Ow Run InH Fetch) as Auto.
      pose proof (forget_labels any_class _ _ (proj1 Guard)) as Tag.
      pose proof (recorded_access _ _ _ _ _ _ Tag P Held Fetch) as Route.
      pose proof (Only _ _ _ _ _ _ _ Check Ow Fit (conj Run (conj A (conj Tag (conj P
        (conj (conj InH Auto) (conj Read (conj Done Route)))))))) as Repeat.
      destruct cmd; cbn [repeated_access] in Repeat; try contradiction. destruct structural; [contradiction|].
      cbn [reads_writes] in Read. subst q.
      destruct (write_predecessor _ _ _ _ _ (frames_along _ _ _ Ow Start) Tick
        _ _ _ _ eq_refl Repeat (fun H => diff_false_true (proj1 H))) as
        (old & h & Before & _).
      cbn [snd] in Before. destruct Before as [->| ->];
        exact (No _ _ _ _ eq_refl A (conj eq_refl Repeat) Held). }
  exact (proj2 (proj2 (Go G _ Run)) c K s p eq_refl Accounts RW
    (proj2 (listed_in _ _) (proj1 Active))).
Qed.
