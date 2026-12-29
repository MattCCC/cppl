(* A selector starts with its condition load. Exclude its particular
   address from writable objects, first along the prefix ending at its
   birth, then along the suffix whose clock has passed that address.
   This distinguishes repeated calls and objects with identical names. *)
From Stdlib Require Import List Arith Bool ZArith Lia Relations.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxLogic NativeCxxHeapLogic
  NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeKernelEncoding
  NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrPlatforms
  NativeUnrHost NativeUnrEveryPlatform NativeUnrScope NativeUnrMarks NativeUnrBufferReview
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferInput NativeUnrBufferEndpoint
  NativeUnrBufferClosures NativeUnrBufferDefinitions NativeUnrBufferActive
  NativeUnrBufferWorld NativeUnrBufferOrigins NativeUnrBufferDirect NativeUnrBufferLexical
  NativeUnrBufferCountOrigin NativeUnrBufferGeneration NativeUnrBufferPlacement
  NativeUnrBufferStoreSites NativeUnrBufferConstruction NativeUnrBufferSelectorPointer
  NativeUnrBufferGuarded NativeUnrBufferUnwind NativeUnrBufferFields NativeUnrBufferPrecedingWrite.
From CppL Require NativeUnrBufferUpdateScan NativeUnrBufferUpdateEntry.
Import ListNotations.
Local Open Scope nat_scope.

Section SingleCell.
Variable i : invocation.
Variable a : nat.
Local Abbreviation base := (next (placed i)).
Local Abbreviation other := (Updates (fun n => n <> a) (fun _ => True)).
Local Instance focus : traversal :=
  TraceUpdates other (NativeUnrBufferUpdateScan.alternative other (inl base)).
Local Instance post : monitor := AfterPlacement base.
Local Abbreviation phase := (@AfterArguments.phase i focus).

Lemma advance : forall G sigma x r e d, checking i -> owed i ->
  led i G (sigma,x) -> stepping i r (sigma,x) = Some (e,d) ->
  (forall v k K s, x = Running (Begin v k) K s ->
     ordinary_birth v (k (at_cell (next s))) -> next s <> a) ->
  phase x -> phase (snd d).
Proof.
  intros * Check Ow Run Step Born.
  refine (@AfterArguments.phase_step i focus _ _ _ _ _ _ Check Ow Run Step
    (NativeUnrBufferUpdateEntry.updated_entry other (inl base) x) _).
  intro Clock. split; [intros v k K s ->; exact Clock|].
  intros * Is. split;[exact (Born _ _ _ _ Is)|intros;exact I].
Qed.

Lemma until_birth : forall G d, checking i -> owed i -> led i G d ->
  clock_of (snd d) <= a -> phase (snd d).
Proof.
  intros * Check Ow Run. induction Run as [sigma|G [sigma x] r e d Run IH Step]; intro Bound.
  - left. exact (checking_installation i _ Check Ow (@AfterArguments.opening_body i focus eq_refl)).
  - assert (Edge : advances i (G,(sigma,x)) (ghosted G x,d)).
    { split; [reflexivity|now exists r,e]. }
    refine (advance _ _ _ _ _ _ Check Ow Run Step _ (IH _)).
    + intros v k K s -> _.
      pose proof (begin_before i G sigma K s v k _ _ Check Ow Run Edge (rt_refl _ _ _)) as Before.
      change (next s < clock_of (snd d)) in Before. lia.
    + pose proof (proj2 (suffix_later _ _ _ Check Ow (rt_step _ _ _ _ Edge) Run)) as Later.
      exact (Nat.le_trans _ _ _ (O.later_bound _ _ Later) Bound).
Qed.

Lemma after_birth : forall u z, checking i -> owed i -> follows i u z ->
  prefix_at i u -> a < O.bound (world_at u) -> phase (snd (snd u)) -> phase (snd (snd z)).
Proof.
  intros * Check Ow Walk. induction Walk as [u v Edge|u|u w v First F Second S]; intros Run High Prev.
  - destruct u as [G [sigma x]], v as [H d].
    destruct Edge as [_ (r & e & Step)].
    refine (advance _ _ _ _ _ _ Check Ow Run Step _ Prev).
    intros v k K s -> _ Eq. change (a < next s) in High. lia.
  - exact Prev.
  - destruct (suffix_later _ _ _ Check Ow First Run) as [Run' Later].
    exact (S Run' (Nat.lt_le_trans _ _ _ High (O.later_bound _ _ Later)) (F Run High Prev)).
Qed.

Theorem guarded_phase : forall z q h, checking i -> owed i ->
  allocation i z a (VPtr q) h -> guarded_pointer h -> phase (snd (snd z)).
Proof.
  intros * Check Ow (G & sigma & K & s & Run & Eq & Tail) Guard.
  set (x := Running (Begin (VPtr q) h) K s) in *.
  set (y := Running (h (at_cell a)) (Automatic a :: K) (born (VPtr q) s)) in *.
  assert (Edge : stepping i (reply_at (environment i) 0) (sigma,x) =
       Some (BeginCell (VPtr q),(sigma,y))).
  { unfold y. rewrite <- Eq. reflexivity. }
  refine (after_birth _ _ Check Ow Tail (LedNext i _ _ _ _ _ Run Edge) _ _).
  - change (a < S (next s)). lia.
  - refine (advance _ _ _ _ _ _ Check Ow Run Edge _ (until_birth _ _ Check Ow Run (Nat.eq_le_incl _ _ Eq))).
    intros v k J t E Ordinary. unfold x in E. injection E as <- <- <- <-.
    specialize (Guard (next s)). specialize (Ordinary q eq_refl).
    destruct (h (at_cell (next s))); first [discriminate Guard|contradiction].
Qed.

Lemma permitted_cell : forall K s b p w k, in_frames focus (Running (Write b p w k) K s) ->
  O.whole p -> b = false ->
  exists old, fetch (memory s) p = Some old /\ permitted_update p old w.
Proof.
  intros * (H & _ & fresh & Code & _ & _ & Read & _) Whole Flag.
  destruct Code as [[Site _]|(q & x & r & Seen & Eq & Index & Ret)].
  - destruct Site as [p w TypeOf _|p f w Born _ _|b p old w Seen Op [Permit _]|q x Seen Index].
    + discriminate.
    + exact (False_rect _ (O.inner_place _ _ _ _ Whole)).
    + exists old. exact (conj (Read _ _ Seen) Permit).
    + exact (False_rect _ (subscript_not_whole _ (proj1 (Index eq_refl)) Whole)).
  - exact (False_rect _ (subscript_not_whole _ (proj1 (Index eq_refl)) Whole)).
Qed.

Theorem protected_selector : forall z q h, checking i -> owed i -> guarded_pointer h -> ~ redirected i z a q h.
Proof.
  intros * Check Ow Guard
    (G & sigma & p & k & K & s & M & old & r &
     Run & Alloc & Root & Whole & Read & Prior & Different & Put & _).
  assert (Changed : ~ extends (memory s) M).
  { intro Ext. unfold assign in Put. unfold fetch in Read.
    destruct (lookup _ _) as [c|] eqn:Here; [|discriminate].
    destruct (current _ _) eqn:Curr; [|discriminate].
    unfold O.whole in Whole. rewrite Whole in Put,Read. injection Put as <-.
    specialize (Ext _ _ Here). rewrite (lookup_update_same _ _ _ _ Here) in Ext.
    apply (f_equal (option_map contents)) in Ext.
    change (Some (VPtr (Some r)) = Some (contents c)) in Ext.
    change (Some (contents c) = Some (VPtr old)) in Read.
    rewrite Read in Ext. injection Ext as Eq.
    destruct Prior; congruence. }
  pose proof (guarded_phase _ _ _ Check Ow Alloc Guard) as Phase.
  pose proof (@AfterArguments.changed_store i focus _ _ _ _ _ _ _ _ Ow Run Put Changed Phase) as Frame.
  destruct (permitted_cell _ _ _ _ _ _ Frame Whole eq_refl) as (v & Was & Permit).
  rewrite Read in Was. injection Was as <-. exact (Permit old r eq_refl eq_refl Whole Root).
Qed.
End SingleCell.

Theorem unlocated_counts_hold : unlocated_counts.
Proof.
  apply (proj2 reserve_targets). intros i G sigma p k K s m Check Ow _ Target.
  destruct (reserve_redirect _ _ _ _ _ _ _ _ Check Ow Target)
    as (y & path & parent & _ & _ & x & after & a & q & h & _ & _ & _ & Guard & Change).
  exact (protected_selector _ _ _ _ _ Check Ow Guard Change).
Qed.

Theorem stays_access : stays <-> client_access.
Proof.
  rewrite stays_unwind. split; [apply proj1|intro A; exact (conj A unlocated_counts_hold)].
Qed.

Theorem stays_first : stays <-> forall i G sigma c K s p,
  checking i -> owed i -> NativeUnrKernelMembers.fit (environment i) ->
  client_target i G sigma c K s p -> repeated_access c.
Proof. rewrite stays_access. exact first_client_targets. Qed.
