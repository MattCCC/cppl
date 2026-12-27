(* Follow one forbidden root on a single execution. A span may name the
   whole root and a pointer, reference or iterator may name a subobject.
   The stronger condition for a destination is checked at the write.
   Nothing is assumed about cells outside the argument trees. *)
From Stdlib Require Import List Bool Arith ZArith Relations.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelProgram NativeKernelSourceDispatch NativeUnrTarget
  NativeUnrMachine NativeUnrMarks NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferEndpoint
  NativeUnrBufferDefinitions NativeUnrBufferActive NativeUnrBufferGuarded
  NativeUnrBufferUnwind NativeUnrBufferVisible NativeUnrBufferOrigins NativeUnrBufferWorld
  NativeUnrBufferLinks NativeUnrBufferStored NativeUnrBufferTransfers NativeUnrBufferElementLink
  NativeUnrBufferRangeShape.
From CppL Require NativeUnrRun.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).

(* Lift a policy on links to exactly the observable part of the store.
   This form works even if the policy is not decidable. *)
Section Store.
Variable i : invocation.
Variable P : value -> Prop.
Hypothesis plain : (forall v, ~ is_link v -> range_node v -> P v) /\
  (forall v, P v -> range_node v).

(* Keep the original abstract link policy. Its extra field invariant is
   propagated exactly when that policy validates the supplied fields.
   Both actual reference policies discharge this through permit_plain. *)
Definition permits x :=
  (forall l, is_link l -> P l \/ holds_memory (absent l i) x) /\
  ((forall v, P v -> range_node v) -> holds_memory (range_heap i) x).
Definition provides := supplied_at (fun _ => O.every P) (fun _ _ => O.every P).

Lemma initial_permissions : forall x, checking i -> owed i ->
  O.store_of x = Some (store_at i) -> permits x.
Proof.
  intros x Check Ow Start. split.
  - intros l Alias. right. destruct x; try exact I;
      injection Start as ->; exact (absent_entry l Alias i Check Ow).
  - intros _. destruct x; try exact I; injection Start as ->; exact (range_entry i Check Ow).
Qed.

Lemma permitted_fetch : forall c K s p v, permits (Running c K s) ->
  visible i p -> fetch (memory s) p = Some v -> O.every P v.
Proof.
  intros * [Heap Ranges] Visible Read x Here.
  destruct (plain_node x) eqn:Test.
  { exact (proj1 plain x (proj1 (plain_node_spec _) Test)
      (range_fetch _ _ _ _ (Ranges (proj2 plain)) Visible Read x Here)). }
  assert (Alias : is_link x).
  { destruct x; try discriminate; try exact I.
    match goal with p : option place |- _ => destruct p; [exact I|discriminate] end. }
  destruct (Heap _ Alias) as [Right|No]; [exact Right|].
  exact (False_rect _ (absent_fetch _ Alias i _ No _ _ Visible Read Here)).
Qed.

Theorem preserve_permissions : forall G sigma x E pick ev y, checking i -> owed i ->
  led i G (sigma,x) -> permits x -> provides x ->
  NativeUnrMachine.step E enter open pick x = Some (ev,y) -> permits y.
Proof.
  intros * Check Ow Run [Heap Ranges] Add Step. split.
  2: { intro Guard. refine (preserve_ranges _ _ _ _ _ _ _ _ Check Ow Run (Ranges Guard) _ Step).
       destruct x as [c K s| |]; try exact I. destruct c; try exact I.
       - intros M Put. exact (O.every_impl _ _ _ Guard (Add M Put)).
       - exact (O.every_impl _ _ _ Guard Add). }
  intros l Alias.
  destruct (Heap _ Alias) as [Safe|Old]; [now left|].
  destruct (presents_or_absent l Alias x) as [(c & K & s & -> & Present)|NoneIn].
  - left. pose proof (install_success l _ _ _ _ _ _ Check Ow Run Present) as Done.
    destruct c; try contradiction.
    + destruct Done as [Here [M Put]]. exact (Add M Put l Here).
    + exact (Add l Present).
  - right. exact (absent_step _ Alias _ _ _ _ _ _ _ _ Check Ow Run Old NoneIn Step).
Qed.
End Store.

(* A reference member is distinct from a pointer or an iterator.
   Both policies allow arbitrary read-only interior aliases through
   ordinary glvalues. The second tracks separation at the creation
   of a stored reference, so it can also support mutation via that field. *)
Inductive reference_policy := ReadMembers | SeparateMembers.
Existing Class reference_policy.
#[global] Instance default_references : reference_policy | 100 := ReadMembers.

Section Root.
Context {refs : reference_policy}.
Variable i : invocation.
Variable a : nat.

Definition read_place p := visible i p /\ (O.whole p -> root p <> a).
Definition write_place p := visible i p /\ root p <> a.
Definition member_place p :=
  match refs with ReadMembers => read_place p | SeparateMembers => write_place p end.
Definition permitted_node v :=
  match v with
  | VPtr (Some p) | VIter p _ => read_place p
  | VRef p => member_place p
  | VSpan p _ _ => visible i p
  | VObj _ _ => range_node v
  | _ => True
  end.
Definition permitted_value := O.every permitted_node.
Definition permitted_result r :=
  match r with RVal v => permitted_value v | RLoc p => read_place p | RMove p => write_place p end.

Lemma permit_plain : (forall v, ~ is_link v -> range_node v -> permitted_node v) /\
  (forall v, permitted_node v -> range_node v).
Proof.
  split; [|intros [] H; first [exact H|exact I]].
  intros v No Shape. destruct v; try exact I; try exact Shape; try solve [exfalso; apply No; exact I].
  match goal with p : option place |- _ => destruct p; [exfalso; apply No; exact I|exact I] end.
Qed.
Lemma writable_read : forall p, write_place p -> read_place p.
Proof. intros p [Seen Other]. exact (conj Seen (fun _ => Other)). Qed.

Lemma member_read : forall p, member_place p -> read_place p.
Proof. unfold member_place. destruct refs; [intros; assumption|apply writable_read]. Qed.
Lemma projected_read : forall p q, read_place p -> projects p q -> read_place q.
Proof.
  intros p q [Seen Other] Projection. split; [exact (visible_part i p q Projection Seen)|].
  destruct Projection as [Eq [rest Route]]. rewrite Eq. intros Whole. apply Other.
  unfold O.whole in *. rewrite Route in Whole. exact (proj1 (app_eq_nil _ _ Whole)).
Qed.
Lemma write_projection : forall p q, write_place p -> projects p q -> write_place q.
Proof.
  intros p q [Seen Other] Projection. split; [exact (visible_part i p q Projection Seen)|].
  rewrite (proj1 Projection). exact Other.
Qed.
Lemma part_read : forall p g st, visible i p -> read_place (extend g p st).
Proof.
  intros p g st Seen. split.
  - apply (visible_part i p); [split; [reflexivity|now exists [st]]|exact Seen].
  - intro Whole. exact (False_rect _ (O.inner_place _ _ _ _ Whole)).
Qed.
Lemma permitted_projection : forall v p, permitted_node v -> reads_link v p -> read_place p.
Proof.
  intros v p Good Link. destruct v; try contradiction;
    try solve [eapply projected_read; [first [exact Good|apply member_read; exact Good]|exact Link]].
  - match goal with q : option place |- _ => destruct q; [|contradiction] end.
    eapply projected_read; [exact Good|exact Link].
  - destruct Link as [Part Inner]. split; [eapply visible_part; [exact Part|exact Good]|].
    intros Whole. exact (False_rect _ (Inner Whole)).
Qed.

Lemma linkfree_permitted : forall v, O.every (fun x => ~ is_link x) v -> permitted_value v.
Proof.
  intros v Free x Here. exact (proj1 permit_plain x (Free _ Here) (no_links_range v Free x Here)).
Qed.

Lemma permitted_defaults : forall c fs, kernel_layout c = Some fs ->
  Forall (fun f => allowed_default permitted_node (snd f)) fs.
Proof.
  intros c fs Found.
  pose proof (layout_links (fun x => ~ is_link x) (fun _ H => H) c fs Found) as No.
  apply Forall_forall. intros [g [v|]] Here; [|exact I].
  exact (linkfree_permitted v (proj1 (Forall_forall _ _) No _ Here)).
Qed.

Local Ltac initialized lemma :=
  exact (lemma permitted_node range_slot (proj1 permit_plain) (proj2 permit_plain)
    pair_slots kernel_layout permitted_defaults layout_ranges).

Lemma permitted_default : forall n t v, fresh kernel_layout n t = Some v -> permitted_value v.
Proof. initialized Fields.fresh_links. Qed.
Lemma permitted_blank : forall n t v, blank kernel_layout n t = Some v -> permitted_value v.
Proof. initialized Fields.blank_links. Qed.
Lemma permitted_conversion : forall n t v w, coerce kernel_layout n t v = Some w ->
  permitted_value v -> permitted_value w.
Proof. initialized Fields.coerced_links. Qed.
Lemma permitted_assignment : forall old v w, adapt kernel_layout old v = Some w ->
  permitted_value v -> permitted_value w.
Proof. initialized Fields.adapted_links. Qed.
Lemma permitted_move : forall v, permitted_value v -> permitted_value (moved_from v).
Proof.
  exact (Fields.moved_links permitted_node range_slot (proj1 permit_plain) (proj2 permit_plain) move_range).
Qed.
End Root.
