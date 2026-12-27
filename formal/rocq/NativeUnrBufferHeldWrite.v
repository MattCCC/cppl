(* The vector parameters are born under ordinary code. A held cell
   instead invokes a marked constructor on the very next step.
   Distinguish the two on the same execution, including both stores of
   an exchange and any number of intervening calls. *)
From Stdlib Require Import List Bool Arith ZArith Relations Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeKernelEncoding NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrHost
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope NativeUnrEntry NativeUnrBufferJoin
  NativeUnrBufferStack NativeUnrBufferClosures NativeUnrBufferDefinitions NativeUnrBufferActive
  NativeUnrBufferGuarded NativeUnrBufferOrigins NativeUnrBufferDirect NativeUnrBufferCountOrigin
  NativeUnrBufferOperandOrigin NativeUnrBufferPlacement NativeUnrBufferConstruction
  NativeUnrBufferStoreSites NativeUnrBufferExchangeRoots.
From CppL Require NativeUnrMarks NativeUnrRun NativeUnrBufferExchangeView NativeUnrBufferAgreement.
Import ListNotations.
Local Open Scope nat_scope.

Lemma installed_below : forall args s,
  below (next s) (memory s) ->
  below (next (installation s args)) (memory (installation s args)).
Proof.
  induction args as [|r args IH]; intros s Bound; [exact Bound|].
  apply (IH (fst (install s r))). destruct r; [|exact Bound|exact Bound].
  apply below_cons; [eapply below_later; [exact Bound|apply Nat.le_succ_diag_r]|apply Nat.lt_succ_diag_r].
Qed.

Lemma placed_below : forall i, checking i -> owed i -> below (next (placed i)) (memory (placed i)).
Proof.
  intros * Check Ow. apply installed_below. intros a c Read.
  exact (checking_below _ Check Ow a (in_map (@fst nat cell) _ _ (O.lookup_in _ _ _ Read))).
Qed.

Lemma placement_extends : forall t P x, installation_path t P x -> forall s,
  O.store_of x = Some s -> extends (memory s) (memory t).
Proof.
  intros t P x Steps. apply placing_extends.
  induction Steps; [apply InPlace; exact I|eapply Ahead; eassumption].
Qed.

Lemma held_after_parameters : forall i G sigma b p w k K s,
  checking i -> owed i -> led i G (sigma,Running (Write b p w k) K s) ->
  In (root p) (O.objects G) -> next (placed i) <= root p.
Proof.
  intros * Check Ow Run Held.
  destruct (written_address _ _ _ _ _ _ _ _ _ Check Ow Run) as [_ [Old|(v & h & Born)]].
  - destruct (checking_history _ _ _ Check Ow Run) as [_ [_ [Bad|[_ Bound]]]].
    + destruct Bad; discriminate.
    + exact (False_rect _ (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ Old (proj1 (Bound _ Held))))).
  - destruct (held_allocation _ _ _ _ _ Check Ow Born Held) as (t & j & r & -> & _).
    exact (NativeUnrBufferExchangeView.vector_allocation _ _ _ _ _ _ Check Ow Born).
Qed.

Theorem ordinary_not_held : forall i target path a,
  checking i -> owed i -> linear i target path -> owned_on i path a ->
  ~ In a (O.held (world_at target)).
Proof.
  intros * Check Ow [Along _] [_ (v & k & K & s & _ & (G & sigma & y & There) & Time & Plain)] Held.
  destruct (Along _ _ There) as [Run [Edge Tail]].
  assert (Born : allocation i target a v k).
  { exists G,sigma,K,s. split; [exact Run|]. split; [exact Time|].
    destruct y as [H d]. destruct Edge as [Eq (resp & e & Step)].
    cbn [fst snd] in Eq,Step. injection Step as _ <-. subst H a. exact Tail. }
  destruct (held_allocation _ _ _ _ _ Check Ow Born Held) as (t & j & r & _ & Start & Beg).
  rewrite Start in Plain. change (NativeUnrMarks.mark_begins NativeUnrRun.kernel_marks j = false) in Plain.
  congruence.
Qed.

Lemma not_field : forall i point M q p f,
  O.whole q -> p = NativeCxxValue.member q f ->
  O.whole p \/ installed_element i point M p -> False.
Proof.
  intros * Plain -> [Whole|(g & t & xs & j & tail & w & _ & _ & Route & _)].
  - exact (O.inner_place _ _ _ _ Whole).
  - unfold O.whole in Plain. cbn [NativeCxxValue.member NativeCxxValue.path] in Route.
    rewrite Plain in Route. discriminate.
Qed.

(* For an arbitrary path the actual source is a structural container
   store, or a store preceded by a read at that exact place. *)
Theorem held_write : forall i G sigma K s b p w k, checking i -> owed i ->
  client_target i G sigma (Write b p w k) K s p ->
  (b = true /\ container_value w) \/
  (exists old, fetch (memory s) p = Some old /\ changed old b w).
Proof.
  intros i G sigma K s b p w k Check Ow (Run & _ & _ & _ & [Held _] & _ & Success & Route).
  destruct (inspected_prefix _ _ _ Check Ow Run) as (path & Whole & Prev).
  destruct (Prev _ (checked_uses _ _ _ Check Ow Whole)) as [Early|[_ Frame]].
  { destruct (successful_fetch _ _ _ Success) as [v Read].
    pose proof (fetch_extends _ _ _ _ Read
      (placement_extends _ _ _ Early s eq_refl)) as Here.
    pose proof (fetch_root _ _ _ _ Here (placed_below _ Check Ow)) as Low.
    pose proof (held_after_parameters _ _ _ _ _ _ _ _ _ Check Ow Run Held). lia. }
  destruct Frame as (H & _ & fresh & Code & _ & _ & Read & _).
  assert (Foreign : ~ @swap_target (TraceExchange (owned_on i path)) p).
  { intro Hit. exact (ordinary_not_held _ _ _ _ Check Ow Whole (proj2 (Hit eq_refl)) Held). }
  cbn [snd scoped] in Code.
  destruct Code as [[Site _]|(q & x & r & Seen & Flag & Index & Ret)].
  - destruct Site as [p w TypeOf|p f w Fresh _|b p old w Seen Op _|q x Seen Index].
    + now left.
    + exfalso. exact (not_field _ _ _ _ _ _ (proj2 Fresh) eq_refl Route).
    + right. exists old. exact (conj (Read _ _ Seen) Op).
    + contradiction.
  - contradiction.
Qed.
