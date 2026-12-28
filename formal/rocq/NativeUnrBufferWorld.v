(* The world records an impending constructor at the instant its
   automatic is allocated. At every ordinary access the actual ghost
   already has that same list of names. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxPlatform
  NativeKernelEncoding NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrMarks NativeUnrHost
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferReview NativeUnrBufferInput NativeUnrBufferStack NativeUnrBufferEndpoint
  NativeUnrBufferClosures NativeUnrBufferDefinitions NativeUnrBufferActive NativeUnrBufferGuarded
  NativeUnrBufferGrants NativeUnrBufferUnwind NativeUnrBufferVisible NativeUnrBufferPreceding NativeUnrBufferSlots.
Import ListNotations.
Local Open Scope nat_scope.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).
Local Abbreviation marks := NativeUnrRun.kernel_marks.

Definition at_step G x := O.World (clock_of x) (O.objects (ghosted G x)) [].
Definition now G s := O.World (next s) (O.objects G) [].

Theorem sound_step : forall i G sigma x, checking i -> owed i -> led i G (sigma,x) ->
  O.sound (at_step G x).
Proof.
  intros * Check Ow Run. pose proof (checking_history _ _ _ Check Ow Run) as H.
  destruct (holds_after _ _ _ H (checking_safe _ _ _ Check Ow Run)) as [_ Bound].
  split; [intros a Held; exact (proj2 (Bound _ Held))|]. split; [intros a []|intros a _ []].
Qed.

Lemma scoped_entry : forall i G sigma x, owed i -> led i G (sigma,x) -> scoped_body x.
Proof.
  intros * Ow Run.
  exact (NativeUnrBufferPrograms.body_checked _ (NativeUnrBufferTableScope.libraries_checked _
    (NativeUnrBufferBindings.source_checked eq_refl NativeUnrBufferStatements.captured_functions _
      (applied_along i G _ Ow Run)))).
Qed.

Lemma later_step : forall i G sigma x tau y E pick e,
  checking i -> owed i -> led i G (sigma,x) -> led i (ghosted G x) (tau,y) ->
  NativeUnrMachine.step E enter open pick x = Some (e,y) ->
  O.later (at_step G x) (at_step (ghosted G x) y).
Proof.
  intros * Check Ow Run Next One.
  split; [exact (sound_step _ _ _ _ Check Ow Next)|]. split.
  { change (clock_of x <= clock_of y).
    destruct (step_clock enter open E pick x e y One) as [Less|[_ [Bad|Eq]]];
      [lia|exact (False_rect _ (checking_safe _ _ _ Check Ow Next Bad))|lia]. }
  cbn [at_step O.held O.lax].
  pose proof (checking_history _ _ _ Check Ow Run) as H.
  set (B := ghosted G x) in *.
  change (incl (O.objects B) (O.objects (ghosted B y)) /\ incl (@nil nat) [] /\
    forall a, a < clock_of x -> (In a (O.objects (ghosted B y)) -> In a (O.objects B)) /\ (In a [] -> In a [])).
  unfold ghosted.
  destruct (O.after_held (mark_begins marks) (mark_member marks) (fun _ => O.Shared) (fun _ => O.Shared) B y)
    as [Eq|(j & p & k & K & s & -> & Beg & Eq)]; rewrite Eq.
  - split; [apply incl_refl|]. split; [apply incl_refl|]. intros. split; trivial.
  - destruct (entry_or_failure _ _ _ _ _ _ _ H (scoped_entry _ _ _ _ Ow Run) One) as [En|Fail];
      [|contradiction].
    destruct (birth_step _ _ _ _ _ _ (history_ordered _ _ _ H) En One) as
      (_ & fresh & (Ctor & _) & New & _).
    destruct (Ctor Beg) as (q & Args & Fresh). injection Args as <-.
    destruct (New _ Fresh) as (_ & -> & _).
    split; [apply incl_tl, incl_refl|]. split; [apply incl_refl|].
    intros a Lt. split; [|trivial]. intros [<-|Old]; [exact (False_rect _ (Nat.lt_irrefl _ Lt))|exact Old].
Qed.

Section Links.
Context {policy : link_policy}.

Lemma valid_later : forall i W W' v, O.later W W' -> valid i W v -> valid i W' v.
Proof.
  intros * Step Before x InV. destruct (Before x InV) as [Refs Rest].
  exact (conj (link_later _ _ _ Step Refs) Rest).
Qed.

Lemma heap_later : forall i W W' M, O.later W W' -> visible_heap i W M -> visible_heap i W' M.
Proof.
  intros * Step [New Args]. split.
  - intros a c InM Fresh. exact (valid_later _ _ _ _ Step (New _ _ InM Fresh)).
  - intros p v Under Read. exact (valid_later _ _ _ _ Step (Args _ _ Under Read)).
Qed.

Definition holds_memory (P : list (nat * cell) -> Prop) x :=
  match x with Running _ _ s | Unwound _ _ s => P (memory s) | _ => True end.
Definition holds_heap i W := holds_memory (visible_heap i W).
(* A fresh cell and a replacement have different obligations. Keep
   the actual address in both, even when a client ignores it. *)
Definition supplied_at (V : nat -> value -> Prop) (F : nat -> list NativeCxxValue.step -> value -> Prop) x :=
  match x with
  | Running (Begin v _) _ s => V (next s) v
  | Running (Write b p v _) _ s => forall M, assign b (memory s) p v = Some M ->
      F (root p) (NativeCxxValue.path p) v
  | _ => True
  end.

Lemma preserve_supplied : forall i G sigma x E pick ev y
  (V : nat -> value -> Prop) (F : nat -> list NativeCxxValue.step -> value -> Prop) (P : list (nat * cell) -> Prop),
  (forall M b p w N, P M -> assign b M p w = Some N ->
    F (root p) (NativeCxxValue.path p) w -> P N) ->
  (forall s v, next (store_at i) <= next s -> P (memory s) -> V (next s) v -> P (memory (born v s))) ->
  (forall a s t, next (store_at i) <= a -> P (memory s) -> release a s = Some t -> P (memory t)) ->
  checking i -> owed i ->
  led i G (sigma,x) -> holds_memory P x -> supplied_at V F x ->
  NativeUnrMachine.step E enter open pick x = Some (ev,y) -> holds_memory P y.
Proof.
  intros * Written Started Dropped Check Ow Run Heap Add One.
  pose proof (checking_above _ _ _ Check Ow Run) as Above.
  destruct (checking_history _ _ _ Check Ow Run) as [_ [_ [Bad|[Clock _]]]].
  { exfalso. exact (checking_safe _ _ _ Check Ow Run Bad). }
  destruct x as [c K s|ex K s|o]; cbn [NativeUnrMachine.step] in One; [| |discriminate];
    cbn [snd above] in Above; cbn [holds_memory] in Heap.
  - destruct c; cbn [perform] in One;
      repeat match type of One with context [match ?v with _ => _ end] => destruct v eqn:? end;
      unfold wrong in One; injection One as _ <-; cbn [holds_memory tick memory];
      try exact I; try exact Heap.
    + match goal with Eq : assign _ _ _ _ = Some _ |- _ =>
        exact (Written _ _ _ _ _ Heap Eq (Add _ Eq)) end.
    + exact (Started _ _ Clock Heap Add).
    + eapply Dropped; [exact (Forall_inv Above)|exact Heap|eassumption].
  - unfold unwind in One.
    repeat match type of One with context [match ?v with _ => _ end] => destruct v eqn:? end;
      unfold wrong in One; injection One as _ <-; cbn [holds_memory]; try exact I; try exact Heap.
    eapply Dropped; [exact (Forall_inv Above)|exact Heap|eassumption].
Qed.

Definition introduces i W x :=
  supplied_at (fun _ => valid i W) (fun _ route w => valid i W w /\ leaf_count i route w) x.

Lemma preserve_memory : forall i G sigma x E pick ev y W (P : list (nat * cell) -> Prop),
  (forall M b p w N, P M -> assign b M p w = Some N ->
    valid i W w -> leaf_count i (NativeCxxValue.path p) w -> P N) ->
  (forall s v, next (store_at i) <= next s -> P (memory s) -> valid i W v -> P (memory (born v s))) ->
  (forall a s t, next (store_at i) <= a -> P (memory s) -> release a s = Some t -> P (memory t)) ->
  checking i -> owed i ->
  led i G (sigma,x) -> holds_memory P x -> introduces i W x ->
  NativeUnrMachine.step E enter open pick x = Some (ev,y) -> holds_memory P y.
Proof.
  intros i G sigma x E pick ev y W P Put.
  refine (preserve_supplied i G sigma x E pick ev y
    (fun _ => valid i W) (fun _ route w => valid i W w /\ leaf_count i route w) P _).
  intros * Old Write [Good Leaf]. exact (Put _ _ _ _ _ Old Write Good Leaf).
Qed.

Lemma local_step : forall i G sigma x E pick ev y W, checking i -> owed i ->
  led i G (sigma,x) -> holds_heap i W x -> introduces i W x ->
  NativeUnrMachine.step E enter open pick x = Some (ev,y) -> holds_heap i W y.
Proof.
  intros * Check Ow. exact (preserve_memory _ _ _ _ _ _ _ _ _ _ (heap_assignment i W)
    (fun s v => heap_begin i W s v Check Ow) (fun a s t => heap_release i W a s t Check Ow) Check Ow).
Qed.

Theorem advancing : forall i G sigma x tau y E pick ev, checking i -> owed i ->
  led i G (sigma,x) -> led i (ghosted G x) (tau,y) ->
  holds_heap i (at_step G x) x -> introduces i (at_step G x) x ->
  NativeUnrMachine.step E enter open pick x = Some (ev,y) ->
  holds_heap i (at_step (ghosted G x) y) y.
Proof.
  intros * Check Ow Run Next Heap Put One.
  pose proof (local_step _ _ _ _ _ _ _ _ _ Check Ow Run Heap Put One) as Old.
  pose proof (later_step _ _ _ _ _ _ _ _ _ Check Ow Run Next One) as L.
  destruct y; [exact (heap_later _ _ _ _ L Old)|exact (heap_later _ _ _ _ L Old)|exact I].
Qed.

(* The induction only needs a value check where the machine actually
   introduces a value. Entries, returns, handlers and releases do not
   require a separate preservation hypothesis. *)
Definition value_sites := forall i G sigma x, checking i -> owed i ->
  NativeUnrKernelMembers.fit (environment i) -> led i G (sigma,x) ->
  holds_heap i (at_step G x) x -> introduces i (at_step G x) x.

Theorem heap_with_boundary : value_sites -> forall i G d, checking i -> owed i ->
  NativeUnrKernelMembers.fit (environment i) -> led i G d ->
  holds_heap i (at_step G (snd d)) (snd d) /\ holds_memory (boundary i) (snd d).
Proof.
  intros Sites i G d Check Ow Fit Run. induction Run as [sigma|G [sigma x] a e d Run [IH Slots] Step].
  - split; [exact (heap_entry _ _ Check Ow)|exact (boundary_entry _ Check Ow)].
  - pose proof (LedNext i _ _ _ _ _ Run Step) as Next.
    unfold stepping, pace in Step. cbn [snd] in Step.
    destruct (NativeUnrMachine.step _ _ _ _ _) as [[ev y]|] eqn:One; [|discriminate].
    injection Step as <- <-.
    pose proof (Sites _ _ _ _ Check Ow Fit Run IH) as Add.
    split; [exact (advancing _ _ _ _ _ _ _ _ _ Check Ow Run Next IH Add One)|].
    exact (preserve_memory _ _ _ _ _ _ _ _ _ _ (fun M b => boundary_write i (at_step G x) b M)
      (fun s v Bound Old _ => inputs_begin i (leaf_count i) s v Check Ow Bound Old)
      (fun a s t => inputs_release i (leaf_count i) a s t Check Ow) Check Ow Run Slots Add One).
Qed.

Theorem heap_prefix : value_sites -> forall i G d, checking i -> owed i ->
  NativeUnrKernelMembers.fit (environment i) -> led i G d ->
  holds_heap i (at_step G (snd d)) (snd d).
Proof. intros V * Check Ow Fit Run. exact (proj1 (heap_with_boundary V _ _ _ Check Ow Fit Run)). Qed.

(* Check the source of a count only at the Load feeding the reserve.
   The continuation, receiver and caller stack here are the actual
   ones, even after a nested call or an overloaded operator. *)
Definition visible_sizes := forall i G sigma q k K s p v m ret, checking i -> owed i ->
  NativeUnrKernelMembers.fit (environment i) ->
  led i G (sigma,Running (Load (NativeCxxValue.member q F_facts) k) K s) ->
  visible_heap i (now G s) (memory s) ->
  fetch (memory s) (NativeCxxValue.member q F_facts) = Some v -> size_of v = Some m ->
  k v = Invoke 95 [RLoc p; RVal (VSize m)] ret ->
  accounts (listed G) G -> NativeUnrBufferTags.tagged (listed G) (memory s) ->
  O.whole p -> active i G K s p -> visible i q.

Theorem loads_suffice : value_sites -> visible_sizes -> unlocated_counts.
Proof.
  intros Sites Sizes i G sigma p k K s q v m xs Check Ow Fit Run A T W Live Vec _ _ _ _.
  destruct (reserve_last _ _ _ _ _ _ _ Ow Run) as (b & w & read & r & z & At & Read & Count & Eq & Call).
  injection Eq as R Z. apply Nat2Z.inj in Z. subst r z.
  pose proof (heap_prefix Sites _ _ _ Check Ow Fit At) as Heap.
  pose proof (Sizes _ _ _ _ _ _ _ _ _ _ _ Check Ow Fit At Heap Read Count Call A T W Live) as Seen.
  exact (visible_count i (now G s) _ _ _ Heap Seen Read m Count).
Qed.

Definition client_sites_on_heap := forall i G sigma c K s p, checking i -> owed i ->
  NativeUnrKernelMembers.fit (environment i) -> led i G (sigma,Running c K s) ->
  visible_heap i (now G s) (memory s) ->
  accounts (listed G) G -> NativeUnrBufferTags.tagged (listed G) (memory s) ->
  reads_writes c p -> active i G K s p -> succeeds (memory s) c p -> False.

Theorem clients_on_heap : value_sites -> client_sites_on_heap -> client_access.
Proof.
  intros Sites Clients i G sigma c K s p Check Ow Fit Run A T RW Live Done.
  pose proof (heap_prefix Sites _ _ _ Check Ow Fit Run) as Heap.
  refine (Clients _ _ _ _ _ _ _ Check Ow Fit Run _ A T RW Live Done).
  destruct c; try contradiction; exact Heap.
Qed.

Theorem stays_from_heap : value_sites -> client_sites_on_heap -> visible_sizes -> stays.
Proof.
  intros V A S. exact (proj2 stays_unwind (conj (clients_on_heap V A) (loads_suffice V S))).
Qed.

Theorem after_heap : value_sites -> client_sites_on_heap -> visible_sizes -> m7 host.
Proof. intros V A S. exact (after_closures (stays_from_heap V A S)). Qed.

(* The same operand rule handles a client's reads and the exact load
   that supplies reserve. No parent-visibility premise is needed. *)
Definition operand_rights i W c :=
  match c with
  | Load p _ => visible i p /\ O.readable W p
  | Peek p _ => O.readable W p
  | Write _ p _ _ => O.free W p
  | _ => True
  end.

Definition clients_meet (rule : invocation -> O.world -> command -> Prop) := forall i G sigma c K s, checking i -> owed i ->
  NativeUnrKernelMembers.fit (environment i) -> led i G (sigma,Running c K s) ->
  visible_heap i (now G s) (memory s) -> boundary i (memory s) ->
  accounts (listed G) G -> NativeUnrBufferTags.tagged (listed G) (memory s) ->
  rule i (now G s) c.

Definition client_operands := clients_meet operand_rights.

(* A contradiction at an actual access, or a failed boolean capacity
   test, suffices. No decidability of the source of a place is needed. *)
Definition no_bad_operand := clients_meet (fun i W c => ~ ~ operand_rights i W c).

Lemma checked_operands : client_operands -> no_bad_operand.
Proof. intros Check i G sigma c K s C Owed Fit Run Heap Slots A T Bad. exact (Bad (Check _ _ _ _ _ _ C Owed Fit Run Heap Slots A T)). Qed.

Lemma rights_exclude : forall i G s c p, operand_rights i (now G s) c ->
  reads_writes c p -> In (root p) (O.objects G) -> False.
Proof.
  intros * Rights RW Held. destruct c; try contradiction.
  - destruct RW as [-> Whole]. exact (proj2 (proj2 Rights) Whole Held).
  - destruct RW as [-> Whole]. exact (proj2 Rights Whole Held).
  - cbn [reads_writes] in RW. subst. exact (proj2 Rights Held).
Qed.

Lemma access_by_contradiction : value_sites -> no_bad_operand -> client_access.
Proof.
  intros Sites Rights i G sigma c K s p Check Ow Fit Run A T RW Live Done.
  destruct (heap_with_boundary Sites _ _ _ Check Ow Fit Run) as [Heap Slots].
  refine (Rights _ _ _ _ _ _ Check Ow Fit Run _ Slots A T (fun H => rights_exclude i G s c p H RW (proj1 Live))).
  destruct c; try contradiction; exact Heap.
Qed.

Theorem rights_access : value_sites -> client_operands -> client_access.
Proof. intros V A. exact (access_by_contradiction V (checked_operands A)). Qed.

Lemma count_at_load : forall i W M q w, visible_heap i W M -> boundary i M ->
  visible i (NativeCxxValue.member q F_facts) ->
  fetch M (NativeCxxValue.member q F_facts) = Some w -> fits_count i w.
Proof.
  intros * Heap Slots [New|Under] Get.
  - exact (visible_count i W M q w Heap (or_introl New) Get).
  - exact (Slots _ _ Under Get (NativeCxxValue.path q) eq_refl).
Qed.

Lemma space_by_contradiction : value_sites -> no_bad_operand -> unlocated_counts.
Proof.
  intros Sites Rights i G sigma p k K s q v m xs Check Ow Fit Run A T _ _ _ _ _ _ _.
  destruct (reserve_last _ _ _ _ _ _ _ Ow Run) as (b & w & read & r & z & At & Read & Count & Eq & _).
  injection Eq as R Z. apply Nat2Z.inj in Z. subst r z.
  destruct (heap_with_boundary Sites _ _ _ Check Ow Fit At) as [Heap Slots].
  destruct (NativeUnrKernelMembers.roomy _ _ _) eqn:Room; [reflexivity|].
  exfalso. apply (Rights _ _ _ _ _ _ Check Ow Fit At Heap Slots A T). intro Right.
  rewrite (count_at_load i (now G s) _ _ _ Heap Slots (proj1 Right) Read m Count) in Room. discriminate.
Qed.

Theorem rights_space : value_sites -> client_operands -> unlocated_counts.
Proof. intros V A. exact (space_by_contradiction V (checked_operands A)). Qed.

Theorem stays_operands : value_sites -> client_operands -> stays.
Proof.
  intros V A. exact (proj2 stays_unwind (conj (rights_access V A) (rights_space V A))).
Qed.

Theorem after_operands : value_sites -> client_operands -> m7 host.
Proof. intros V A. exact (after_closures (stays_operands V A)). Qed.
End Links.
