(* The address in a reference or iterator can be projected or anchored
   and carried across calls. A raw pointer only permits reading. A span
   also requires a projection, since the base itself may be held. *)
From Stdlib Require Import List Arith Bool ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxOperands
  NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrEveryPlatform
  NativeUnrScope NativeUnrBufferJoin NativeUnrBufferEndpoint NativeUnrBufferDefinitions
  NativeUnrBufferActive NativeUnrBufferGuarded NativeUnrBufferUnwind NativeUnrBufferVisible
  NativeUnrBufferSlots NativeUnrBufferWorld.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
#[local] Instance write_links : link_policy := WriteLinks.

Definition projects (base p : place) :=
  root p = root base /\ exists suffix,
    NativeCxxValue.path p = NativeCxxValue.path base ++ suffix.

Lemma visible_part : forall i base p, projects base p -> visible i base -> visible i p.
Proof.
  intros * [R [suffix Route]] [New|(q & prefix & Here & Name & Path)].
  - left. now rewrite R.
  - right. exists q,(prefix ++ suffix). split; [exact Here|]. split; [congruence|].
    now rewrite Route, Path, app_assoc.
Qed.

Definition reads_link v p :=
  match v with
  | VRef q | VIter q _ | VPtr (Some q) => projects q p
  | VSpan q _ _ => projects q p /\ ~ O.whole p
  | _ => False
  end.

Definition uses_link v c :=
  match c with
  | Load p _ | Peek p _ => reads_link v p
  | Write _ p _ _ =>
      match v with VRef q | VIter q _ => root p = root q | _ => False end
  | _ => False
  end.

Lemma linked_read : forall i W v p, valid_node i W v -> reads_link v p ->
  visible i p /\ O.readable W p.
Proof.
  intros * [Link [Seen _]] Via. destruct v; try contradiction.
  all: try match goal with o : option place |- _ => destruct o; [|contradiction] end.
  all: try match type of Via with reads_link (VSpan _ _ _) _ =>
    destruct Via as [Proj Part]; split; [exact (visible_part _ _ _ Proj Seen)|];
    split; [rewrite (proj1 Proj); exact (proj1 Link)|contradiction] end.
  all: split; [exact (visible_part _ _ _ Via Seen)|].
  all: destruct Via as [R [suffix Route]]; split;
    [rewrite R; exact (proj1 (proj1 Link))|].
  all: intros Wp; rewrite R.
  all: first [exact (proj2 Link) | apply (proj2 Link); unfold O.whole in *;
    rewrite Wp in Route; exact (proj1 (app_eq_nil _ _ (eq_sym Route)))].
Qed.

Lemma linked_operand : forall i W v c, valid_node i W v -> uses_link v c ->
  operand_rights i W c.
Proof.
  intros * Good Via. destruct c; try contradiction.
  - exact (linked_read _ _ _ _ Good Via).
  - exact (proj2 (linked_read _ _ _ _ Good Via)).
  - destruct v; try contradiction.
    all: unfold operand_rights, O.free, O.tight; rewrite Via; exact (proj1 Good).
Qed.

(* The earlier heap need not still contain the link. The write
   permission depends on its root and survives later worlds. *)
Definition through_link i W c :=
  exists H sigma prev K t src v link,
    led i H (sigma,Running prev K t) /\
    O.later (at_step H (Running prev K t)) W /\
    visible i src /\ fetch (memory t) src = Some v /\
    In link (O.nodes v) /\ uses_link link c.

Theorem carried_link : @value_sites WriteLinks -> forall i W c, checking i -> owed i ->
  NativeUnrKernelMembers.fit (environment i) ->
  through_link i W c -> operand_rights i W c.
Proof.
  intros Sites i W c Check Ow Fit (H & sigma & prev & K & t & src & v & link &
    Run & Later & Seen & Read & Here & Via).
  pose proof (heap_prefix Sites _ _ _ Check Ow Fit Run) as Heap.
  pose proof (visible_fetch i (at_step H (Running prev K t)) _ _ _ Heap Seen Read) as Good.
  exact (linked_operand i W link c (valid_later _ _ _ _ Later Good link Here) Via).
Qed.

(* Caller roots are always outside the allocations of this invocation.
   Reading a value also requires visibility of its path. *)
Definition from_caller i c :=
  match c with
  | Load p _ => under_argument i p
  | Peek p _ | Write _ p _ _ => root p < next (store_at i)
  | _ => True
  end.

Lemma caller_rights : forall i G sigma c K s, checking i -> owed i ->
  led i G (sigma,Running c K s) -> from_caller i c -> operand_rights i (now G s) c.
Proof.
  intros * Check Ow Run Before.
  destruct (checking_history _ _ _ Check Ow Run) as [_ [_ [Bad|[Clock Bound]]]].
  { destruct Bad; discriminate. }
  assert (Free : forall p, root p < next (store_at i) -> O.free (now G s) p).
  { intros p Old. split.
    - split; [exact (Nat.lt_le_trans _ _ _ Old Clock)|intros []].
    - intro Held. exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ Old (proj1 (Bound _ Held)))). }
  destruct c; try exact I.
  - split; [now right|].
    exact (O.ok_ref_readable _ _ (O.free_ref _ _ (Free _ (argument_low _ _ Check Ow Before)))).
  - exact (O.ok_ref_readable _ _ (O.free_ref _ _ (Free _ Before))).
  - exact (Free _ Before).
Qed.

Definition direct_operands := @clients_meet WriteLinks (fun i W c =>
  ~ from_caller i c -> ~ through_link i W c -> operand_rights i W c).

Theorem remaining_operands : @value_sites WriteLinks -> direct_operands -> @no_bad_operand WriteLinks.
Proof.
  intros Sites Direct i G sigma c K s Check Ow Fit Run Heap Slots A T Bad.
  apply Bad. apply (Direct _ _ _ _ _ _ Check Ow Fit Run Heap Slots A T).
  - intro Caller. exact (Bad (caller_rights _ _ _ _ _ _ Check Ow Run Caller)).
  - intro Link. exact (Bad (carried_link Sites i _ _ Check Ow Fit Link)).
Qed.

Theorem stays_links : @value_sites WriteLinks -> direct_operands -> stays.
Proof.
  intros V D. pose proof (remaining_operands V D) as Rest.
  exact (proj2 stays_unwind (conj (access_by_contradiction V Rest) (space_by_contradiction V Rest))).
Qed.

Theorem after_links : @value_sites WriteLinks -> direct_operands -> m7 host.
Proof. intros V D. exact (NativeUnrBufferClosures.after_closures (stays_links V D)). Qed.
