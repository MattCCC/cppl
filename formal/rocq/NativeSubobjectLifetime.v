(* Independent lifetime epochs for the already modeled non-overlapping scalar
   subobjects. Complete-object storage remains NativeMemoryAccess; the epoch
   table only records which independently managed member lifetimes are active.
   Starting a lifetime here exposes an already initialized member, not the
   placement-new semantics of arbitrary C++ types or overlapping union arms. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeOwnedStorage NativeMemoryAccess
  NativeRecursiveValue NativeSubobjectAccess.
Import ListNotations.

Module SubobjectLifetime.
Import SubobjectAccess.
Definition key := (nat * path)%type.
Definition key_of (p : member_pointer) : key := (root_token p, selected_path p).
Definition key_eq_dec : forall x y : key, {x=y}+{x<>y}.
Proof. decide equality; [apply path_eq_dec|apply Nat.eq_dec]. Defined.
Definition epoch_table := key -> option nat.
Definition set_epoch (table : epoch_table) (k : key) (epoch : option nat) : epoch_table :=
  fun j => if key_eq_dec j k then epoch else table j.
Lemma epoch_same : forall table k e, set_epoch table k e k = e.
Proof. intros. unfold set_epoch. destruct (key_eq_dec k k); congruence. Qed.
Lemma epoch_other : forall table k j e,
  j <> k -> set_epoch table k e j = table j.
Proof. intros. unfold set_epoch. destruct (key_eq_dec j k); congruence. Qed.

Record state := LifetimeState {
  object_memory : laid_memory value_tree;
  active_epochs : epoch_table;
  next_epoch : nat
}.
Definition initial (m : laid_memory value_tree) : state :=
  LifetimeState m (fun _ => None) 0.
Definition epochs_bounded (s : state) : Prop :=
  forall k e, active_epochs s k = Some e -> e < next_epoch s.
Definition well_formed (s : state) := laid_wf (object_memory s) /\ epochs_bounded s.
Theorem initial_wf : forall m, laid_wf m -> well_formed (initial m).
Proof. intros. split; [exact H|intros k e E; discriminate]. Qed.
Record reference := Reference {
  member_ref : member_pointer;
  lifetime_epoch : nat
}.
Definition active (s : state) (r : reference) : bool :=
  match active_epochs s (key_of (member_ref r)) with
  | Some e => Nat.eqb e (lifetime_epoch r)
  | None => false end.
Lemma active_exact : forall s r,
  active s r = true <-> active_epochs s (key_of (member_ref r)) = Some (lifetime_epoch r).
Proof.
  intros s r. unfold active. destruct (active_epochs s (key_of (member_ref r))) as [e|];
    [rewrite Nat.eqb_eq; split; congruence|split; discriminate].
Qed.
Definition begin_lifetime (layouts : layout_table) (p : member_pointer) : computation state reference := fun s =>
  match active_epochs s (key_of p) with
  | Some _ => Undefined
  | None => match SubobjectAccess.read layouts p (object_memory s) with
    | Returned _ _ => Returned
        (LifetimeState (object_memory s) (set_epoch (active_epochs s) (key_of p) (Some (next_epoch s)))
                       (S (next_epoch s)))
        (Reference p (next_epoch s))
    | Raised _ ex => Raised s ex
    | Undefined => Undefined | Terminated => Terminated end end.
Definition end_lifetime (r : reference) : computation state unit := fun s =>
  if active s r then Returned
    (LifetimeState (object_memory s) (set_epoch (active_epochs s) (key_of (member_ref r)) None) (next_epoch s)) tt
  else Undefined.
Definition read (layouts : layout_table) (r : reference) : computation state atom := fun s =>
  if active s r then match SubobjectAccess.read layouts (member_ref r) (object_memory s) with
    | Returned _ a => Returned s a | Raised m ex => Raised (LifetimeState m (active_epochs s) (next_epoch s)) ex
    | Undefined => Undefined | Terminated => Terminated end else Undefined.
Definition store (layouts : layout_table) (r : reference) (a : atom) : computation state unit := fun s =>
  if active s r then match SubobjectAccess.store layouts (member_ref r) a (object_memory s) with
    | Returned m _ => Returned (LifetimeState m (active_epochs s) (next_epoch s)) tt
    | Raised m ex => Raised (LifetimeState m (active_epochs s) (next_epoch s)) ex
    | Undefined => Undefined | Terminated => Terminated end else Undefined.

Theorem begin_exact : forall layouts p s t r,
  begin_lifetime layouts p s = Returned t r ->
  active_epochs s (key_of p) = None /\
  (exists a, SubobjectAccess.read layouts p (object_memory s) = Returned (object_memory s) a) /\
  member_ref r = p /\ lifetime_epoch r = next_epoch s /\
  t = LifetimeState (object_memory s) (set_epoch (active_epochs s) (key_of p) (Some (next_epoch s)))
                    (S (next_epoch s)).
Proof.
  intros layouts p s t r E. unfold begin_lifetime in E.
  destruct (active_epochs s (key_of p)) eqn:Old; [discriminate|].
  destruct (SubobjectAccess.read layouts p (object_memory s)) as [m a|m ex| |] eqn:R; try discriminate.
  pose proof R as Same. apply SubobjectAccess.read_exact in Same as [M _]. subst m.
  inversion E; subst t r. split; [reflexivity|]. split; [eexists; reflexivity|].
  repeat split; reflexivity.
Qed.
Theorem begin_active : forall layouts p s t r,
  begin_lifetime layouts p s = Returned t r -> active t r = true.
Proof.
  intros layouts p s t r E. apply begin_exact in E as [_ [_ [P [R T]]]].
  apply active_exact. rewrite T. cbn [active_epochs]. rewrite P,R,epoch_same. reflexivity.
Qed.
Theorem begin_other : forall layouts p s t r k,
  begin_lifetime layouts p s = Returned t r -> k <> key_of p ->
  active_epochs t k = active_epochs s k.
Proof.
  intros layouts p s t r k E N. apply begin_exact in E as [_ [_ [_ [_ ->]]]].
  cbn [active_epochs]. now apply epoch_other.
Qed.
Theorem begin_wf : forall layouts p s t r,
  well_formed s -> begin_lifetime layouts p s = Returned t r -> well_formed t.
Proof.
  intros layouts p s t r [W B] E. apply begin_exact in E as [_ [_ [_ [_ ->]]]].
  split; [exact W|]. intros k e V. cbn [active_epochs next_epoch] in *.
  destruct (key_eq_dec k (key_of p)) as [Same|N].
  - subst k. rewrite epoch_same in V. inversion V; lia.
  - rewrite epoch_other in V by exact N. specialize (B k e V). lia.
Qed.
Theorem end_exact : forall s t r,
  end_lifetime r s = Returned t tt -> active s r = true /\
  t = LifetimeState (object_memory s) (set_epoch (active_epochs s) (key_of (member_ref r)) None) (next_epoch s).
Proof.
  intros s t r E. unfold end_lifetime in E. destruct (active s r) eqn:B; [|discriminate].
  inversion E; subst. auto.
Qed.
Theorem end_inactive : forall s t r,
  end_lifetime r s = Returned t tt -> active t r = false.
Proof.
  intros s t r E. apply end_exact in E as [_ ->]. unfold active. cbn [active_epochs].
  now rewrite epoch_same.
Qed.
Theorem end_other : forall s t r k,
  end_lifetime r s = Returned t tt -> k <> key_of (member_ref r) ->
  active_epochs t k = active_epochs s k.
Proof.
  intros s t r k E N. apply end_exact in E as [_ ->]. cbn [active_epochs]. now apply epoch_other.
Qed.
Theorem end_wf : forall s t r,
  well_formed s -> end_lifetime r s = Returned t tt -> well_formed t.
Proof.
  intros s t r [W B] E. apply end_exact in E as [_ ->]. split; [exact W|].
  intros k e V. cbn [active_epochs next_epoch] in *.
  destruct (key_eq_dec k (key_of (member_ref r))) as [Same|N].
  - subst k. rewrite epoch_same in V. discriminate.
  - rewrite epoch_other in V by exact N. now apply B with (k:=k).
Qed.
Theorem inactive_read_refused : forall layouts s r,
  active s r = false -> read layouts r s = Undefined.
Proof. intros. unfold read. now rewrite H. Qed.
Theorem inactive_store_refused : forall layouts s r a,
  active s r = false -> store layouts r a s = Undefined.
Proof. intros. unfold store. now rewrite H. Qed.
Theorem read_requires_active_member : forall layouts s t r a,
  read layouts r s = Returned t a -> t = s /\ active s r = true /\
  SubobjectAccess.read layouts (member_ref r) (object_memory s) = Returned (object_memory s) a.
Proof.
  intros layouts s t r a E. unfold read in E. destruct (active s r) eqn:B; [|discriminate].
  destruct (SubobjectAccess.read layouts (member_ref r) (object_memory s)) as [m x|m ex| |] eqn:R;
    try discriminate.
  pose proof R as Same. apply SubobjectAccess.read_exact in Same as [M _]. subst m.
  inversion E; subst. repeat split; reflexivity.
Qed.
Theorem store_preserves_epochs : forall layouts s t r a,
  store layouts r a s = Returned t tt -> active s r = true /\
  active_epochs t = active_epochs s /\ next_epoch t = next_epoch s /\
  SubobjectAccess.store layouts (member_ref r) a (object_memory s) = Returned (object_memory t) tt.
Proof.
  intros layouts s t r a E. unfold store in E. destruct (active s r) eqn:B; [|discriminate].
  destruct (SubobjectAccess.store layouts (member_ref r) a (object_memory s)) as [m []|m ex| |] eqn:R;
    try discriminate.
  inversion E; subst. repeat split; reflexivity.
Qed.

Theorem store_wf : forall layouts s t r a,
  well_formed s -> store layouts r a s = Returned t tt -> well_formed t.
Proof.
  intros layouts s t r a [W B] E. apply store_preserves_epochs in E as [_ [T [N R]]].
  split; [eapply SubobjectAccess.store_wf; eauto|].
  unfold epochs_bounded in *. rewrite T,N. exact B.
Qed.
Theorem store_read_same : forall layouts s t r a,
  store layouts r a s = Returned t tt -> read layouts r t = Returned t a.
Proof.
  intros layouts s t r a E. apply store_preserves_epochs in E as [Active [T [N R]]].
  apply active_exact in Active.
  assert (On : active t r = true) by (apply active_exact; now rewrite T).
  unfold read. rewrite On, (SubobjectAccess.store_read_same _ _ _ _ _ R). reflexivity.
Qed.

(* Finite sequences may create, destroy, and write arbitrary managed members.
   The epoch allocator never runs backwards, including when a member is
   reconstructed at precisely the same address. *)
Inductive transition : state -> state -> Prop :=
| BeginMember : forall s t layouts p r,
    begin_lifetime layouts p s = Returned t r -> transition s t
| EndMember : forall s t r,
    end_lifetime r s = Returned t tt -> transition s t
| WriteMember : forall s t layouts r a,
    store layouts r a s = Returned t tt -> transition s t.
Inductive transitions : state -> state -> Prop :=
| NoStep : forall s, transitions s s
| NextStep : forall s t u, transition s t -> transitions t u -> transitions s u.
Theorem step_preserves_wf : forall s t, transition s t -> well_formed s -> well_formed t.
Proof.
  intros s t E W. destruct E; eauto using begin_wf, end_wf, store_wf.
Qed.
Theorem transitions_preserve_wf : forall s t, transitions s t -> well_formed s -> well_formed t.
Proof.
  intros s t R. induction R; intro W; [exact W|]. apply IHR. eapply step_preserves_wf; eauto.
Qed.
Lemma step_epoch_monotone : forall s t, transition s t -> next_epoch s <= next_epoch t.
Proof.
  intros s t E. destruct E as [s t layouts p r E|s t r E|s t layouts r a E].
  - apply begin_exact in E as [_ [_ [_ [_ ->]]]]. simpl. lia.
  - apply end_exact in E as [_ ->]. simpl. lia.
  - apply store_preserves_epochs in E as [_ [_ [E _]]]. rewrite E. lia.
Qed.
Theorem epochs_monotone : forall s t, transitions s t -> next_epoch s <= next_epoch t.
Proof.
  intros s t R. induction R as [s|s t u Step Rest IH]; [lia|].
  pose proof (step_epoch_monotone _ _ Step). lia.
Qed.
(* No transition can reintroduce an epoch strictly below the current counter
   that was absent at its beginning. This covers unrelated member lifetimes,
   repeated reconstruction and writes. *)
Lemma step_no_old_epoch : forall s t k e,
  transition s t -> e < next_epoch s -> active_epochs s k <> Some e -> active_epochs t k <> Some e.
Proof.
  intros s t k e Step Bound Absent E. destruct Step as [s t layouts p r Run|s t r Run|s t layouts r a Run].
  - apply begin_exact in Run as [_ [_ [_ [_ ->]]]]. cbn [active_epochs] in E.
    destruct (key_eq_dec k (key_of p)) as [Same|N].
    + subst k. rewrite epoch_same in E. inversion E. lia.
    + rewrite epoch_other in E by exact N. contradiction.
  - apply end_exact in Run as [_ ->]. cbn [active_epochs] in E.
    destruct (key_eq_dec k (key_of (member_ref r))) as [Same|N].
    + subst k. rewrite epoch_same in E. discriminate.
    + rewrite epoch_other in E by exact N. contradiction.
  - apply store_preserves_epochs in Run as [_ [Same _]]. rewrite Same in E. contradiction.
Qed.
Theorem old_epoch_never_reappears : forall s t k e,
  transitions s t -> e < next_epoch s -> active_epochs s k <> Some e -> active_epochs t k <> Some e.
Proof.
  intros s t k e R. induction R as [s|s t u Step Rest IH]; intros Bound Absent; [exact Absent|].
  apply IH.
  - pose proof (step_epoch_monotone _ _ Step). lia.
  - eapply step_no_old_epoch; eauto.
Qed.
Theorem ended_reference_never_revives : forall s t u r,
  epochs_bounded s -> end_lifetime r s = Returned t tt -> transitions t u -> active u r = false.
Proof.
  intros s t u r B E R. apply end_exact in E as [Active Shape].
  apply active_exact in Active.
  pose proof (B _ _ Active) as Bound.
  assert (Absent : active_epochs t (key_of (member_ref r)) <> Some (lifetime_epoch r)).
  { rewrite Shape. cbn [active_epochs]. rewrite epoch_same. discriminate. }
  assert (BoundT : lifetime_epoch r < next_epoch t) by (rewrite Shape; exact Bound).
  pose proof (old_epoch_never_reappears _ _ _ _ R BoundT Absent) as Never.
  destruct (active u r) eqn:On; [|reflexivity]. apply active_exact in On. contradiction.
Qed.
Theorem ended_reference_unreadable : forall layouts s t u r,
  epochs_bounded s -> end_lifetime r s = Returned t tt -> transitions t u -> read layouts r u = Undefined.
Proof. intros. apply inactive_read_refused. eapply ended_reference_never_revives; eauto. Qed.
Theorem ended_reference_unwritable : forall layouts s t u r a,
  epochs_bounded s -> end_lifetime r s = Returned t tt -> transitions t u -> store layouts r a u = Undefined.
Proof. intros. apply inactive_store_refused. eapply ended_reference_never_revives; eauto. Qed.
End SubobjectLifetime.
