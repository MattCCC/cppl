(* The address in a reserve is the one introduced by the adjacent
   declaration in that activation. Before that declaration the stack
   inspection bars this address. From construction onwards the member
   invariant keeps its class, including on exceptional paths. *)
From Stdlib Require Import List String Bool ZArith Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelEncoding NativeKernelProgram NativeKernelSourceDispatch NativeUnrTarget
  NativeUnrMachine NativeUnrMarks NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform
  NativeUnrBufferJoin NativeUnrBufferCalls NativeUnrBufferHost NativeUnrBufferEndpoint
  NativeUnrBufferAgreement NativeUnrBufferTags NativeUnrBufferSteps
  NativeUnrBufferStack NativeUnrBufferClosures NativeUnrBufferProtection NativeUnrBufferGrants
  NativeUnrBufferDefinitions NativeUnrBufferActive NativeUnrBufferMemberAccess NativeUnrBufferGuarded
  NativeUnrBufferInput NativeUnrScope.
From CppL Require NativeUnrRun.
Import ListNotations.
Local Open Scope nat_scope.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).

Definition expected (addr a : nat) (cl : positive) := addr = a -> cl = C_Proposition.
Definition created (addr : nat) x :=
  exists k K s,
    x = Running (Invoke 83 [RLoc (at_cell addr)] k) K s /\
    lookup addr (memory s) = Some (Cell 0 (VVec (RClass C_Proposition) [])).

Definition followed addr G x :=
  In addr (O.objects G) /\ guarded (expected addr) G x.

Lemma created_step : forall i G sigma x E pick ev y addr, client_access ->
  checking i -> owed i -> NativeUnrKernelMembers.fit (environment i) ->
  led i G (sigma,x) -> created addr x ->
  NativeUnrMachine.step E enter open pick x = Some (ev,y) ->
  followed addr (ghosted G x) y.
Proof.
  intros i G sigma x E pick ev y addr Access Check Ow Fit Run (k & K & s & -> & Cell) One.
  assert (B : mark_begins marks 83 = true) by reflexivity.
  destruct (constructor_granted _ _ _ _ _ _ _ _ Ow Run B) as (p & Eq & _ & _ & _ & Free).
  injection Eq as <-.
  destruct (guarded_prefix Access _ _ _ Check Ow Fit Run) as [T [A|(b & _ & _ & _ & Top)]].
  2: { destruct K as [|[] K]; contradiction. }
  split; [left; reflexivity|].
  refine (guarded_transition (expected addr) Access _ _ _ _ _ _ _ _ Check Ow Fit Run _ _ One).
  - split; [|left; exact A]. intros a u H L.
    destruct (T a u H L) as (cl & xs & V & _). exists cl,xs. split; [exact V|].
    intros ->. exact (False_rect _ (Free (proj1 (listed_in _ _) L))).
  - intros _ q g cl Eq Look _. injection Eq as <-. cbn [root at_cell] in Look.
    rewrite Cell in Look. now injection Look.
Qed.

Lemma followed_step : forall i G sigma x E pick ev y addr, client_access ->
  checking i -> owed i -> NativeUnrKernelMembers.fit (environment i) ->
  led i G (sigma,x) -> followed addr G x ->
  NativeUnrMachine.step E enter open pick x = Some (ev,y) ->
  followed addr (ghosted G x) y.
Proof.
  intros i G sigma x E pick ev y addr Access Check Ow Fit Run [Held T] One.
  split.
  - unfold ghosted. destruct (O.after_held (mark_begins marks) (mark_member marks)
        (fun _ => O.Shared) (fun _ => O.Shared) G x) as [Eq|(j & p & k & K & s & _ & _ & Eq)].
    + now rewrite Eq.
    + rewrite Eq. now right.
  - refine (guarded_transition (expected addr) Access _ _ _ _ _ _ _ _ Check Ow Fit Run T _ One).
    destruct x as [c K s| |]; try exact I. destruct c; try exact I.
    intros Beg p g cl Eq Look Same.
    destruct (constructor_granted _ _ _ _ _ _ _ _ Ow Run Beg) as (q & Args & _ & _ & _ & Fresh).
    rewrite Eq in Args. injection Args as <-. subst addr. contradiction.
Qed.

Definition inspecting addr := @in_frames (UntilFacts addr) with_closures.
Definition phase addr G x := inspecting addr x \/ created addr x \/ followed addr G x.

(* Eliminate a putative counterexample directly. No decidable equality
   on command continuations, choice of histories or classical axiom. *)
Theorem phases : client_access -> forall i G d addr, checking i -> owed i ->
  NativeUnrKernelMembers.fit (environment i) -> led i G d -> ~ ~ phase addr G (snd d).
Proof.
  intros Access i G d addr Check Ow Fit Run.
  induction Run as [sigma|G [sigma x] a e d Run IH Step]; intro Bad.
  - apply Bad. left. eexists. exact (@begun_in with_closures (UntilFacts addr) startable i Ow (include_all _ _)).
  - unfold stepping, pace in Step. cbn [snd] in Step.
    destruct (NativeUnrMachine.step _ _ _ _ _) as [[ev y]|] eqn:One; [|discriminate].
    injection Step as <- <-.
    apply IH. intros [Frames|[Ctor|After]].
    + apply Bad. left.
      refine (@in_frames_if (UntilFacts addr) with_closures _ _ x _ _ _ Frames
        (@entry_reviewed (UntilFacts addr) _ Frames) One).
      intros v k K s Eq V ret Start Name. subst x v addr.
      apply Bad. right. left. injection One as _ <-.
      exists ret,(Automatic (next s)::K),(born (VVec (RClass C_Proposition) []) s).
      split; [now rewrite Start|]. cbn [memory born lookup]. now rewrite Nat.eqb_refl.
    + apply Bad. right. right. exact (created_step _ _ _ _ _ _ _ _ _ Access Check Ow Fit Run Ctor One).
    + apply Bad. right. right. exact (followed_step _ _ _ _ _ _ _ _ _ Access Check Ow Fit Run After One).
Qed.

Theorem reserve_class : client_access -> forall i G sigma p n k K s cl xs,
  checking i -> owed i -> NativeUnrKernelMembers.fit (environment i) ->
  led i G (sigma,Running (Invoke 95 [RLoc p;n] k) K s) ->
  O.whole p -> In (root p) (O.objects G) ->
  fetch (memory s) p = Some (VVec (RClass cl) xs) -> cl = C_Proposition.
Proof.
  intros Access i G sigma p n k K s cl xs Check Ow Fit Run W H Vec.
  destruct (Pos.eq_dec cl C_Proposition) as [Yes|No]; [exact Yes|].
  exfalso. apply (phases Access _ _ _ (root p) Check Ow Fit Run).
  intros [(B & _ & src & (_ & _ & Call) & _)|[(ret & tail & st & Eq & _)|[_ [T _]]]].
  - pose proof (@calling_rest with_closures _ _ _ Call) as [Size _].
    exact (proj2 (Size eq_refl eq_refl) _ _ eq_refl _ eq_refl eq_refl).
  - discriminate Eq.
  - destruct (whole_vector (expected (root p)) G _ _ _ T W
      (proj2 (listed_in _ _) H) Vec) as (c & ys & Eq & Class).
    injection Eq as <- _. exact (No (Class eq_refl)).
Qed.

Definition facts_space := forall i G sigma p k K s q v m xs, checking i -> owed i ->
  NativeUnrKernelMembers.fit (environment i) ->
  led i G (sigma,Running (Invoke 95 [RLoc p;RVal (VSize m)] k) K s) ->
  accounts (listed G) G -> tagged (listed G) (memory s) ->
  O.whole p -> active i G K s p ->
  fetch (memory s) p = Some (VVec (RClass C_Proposition) xs) ->
  fetch (memory s) (NativeCxxValue.member q F_facts) = Some v ->
  size_of v = Some m ->
  NativeUnrKernelMembers.roomy (environment i) (RClass C_Proposition)
    (NativeCxxInteger.convert (KU 64) (Z.of_nat m)) = true.

Theorem stays_facts : stays <-> client_access /\ facts_space.
Proof.
  rewrite stays_clients. split.
  - intros [A S]. split; [exact A|].
    intros i G sigma p k K s q v m xs. exact (S i G sigma p k K s q v m C_Proposition xs).
  - intros [A S]. split; [exact A|].
    intros i G sigma p k K s q v m cl xs Check Ow Fit Run Out T W Live Vec.
    pose proof (reserve_class A _ _ _ _ _ _ _ _ _ _ Check Ow Fit Run W (proj1 Live) Vec) as ->.
    exact (S _ _ _ _ _ _ _ _ _ _ _ Check Ow Fit Run Out T W Live Vec).
Qed.

Theorem after_element : client_access -> facts_space -> m7 host.
Proof.
  intros A S. destruct (proj1 stays_clients (proj2 stays_facts (conj A S))) as [_ Cap].
  exact (after_guarded A Cap).
Qed.
