(* A check's public postcondition identifies the heap before the
   reference temporaries are released. Use both ends of a run to
   pin down each surviving argument's generation, including through
   exceptional cleanup and through writes to unversioned aliases. *)
From Stdlib Require Import List Arith Bool Lia ZArith Relations.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxLogic NativeKernelProgram NativeKernelSourceDispatch NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferEndpoint NativeUnrBufferDefinitions
  NativeUnrBufferActive NativeUnrBufferUnwind NativeUnrBufferCountOrigin NativeUnrBufferRoots
  NativeUnrBufferLinks NativeUnrBufferEmplace.
From CppL Require NativeKernelCallerLifetime NativeUnrBufferVisible.
Import ListNotations.
Local Open Scope nat_scope.
Module Life := NativeKernelCallerLifetime.

(* A later exit with a known memory bounds the generation from
   above. No hypothesis about the commands between the states. *)
Lemma before_retirement : forall E M x s a c initial,
  reaches_exit E M x \/ at_exit M x -> O.store_of x = Some s -> (forall o, x <> Stopped o) ->
  Life.live s -> lookup a (memory s) = Some c -> lookup a M = Some initial ->
  generation c <= generation initial.
Proof.
  intros * Path Here Open Live Present End.
  destruct Path as [(y & Course & Done)|At].
  - destruct (leads_run _ _ _ _ _ _ Course) as (es & Steps & _).
    assert (Finish : exists u, O.store_of y = Some u /\ memory u = M).
    { destruct y; [| |contradiction]; eexists; split;
        [reflexivity|exact (proj1 Done)|reflexivity|exact (proj1 Done)]. }
    destruct Finish as (t & There & <-).
    pose proof (steps_progress _ _ _ _ _ _ Steps _ _ Here There Live) as [_ [_ Back]].
    destruct (Back _ _ (Life.stacked_below _ _ Live _ _ Present) End) as (old & Read & Le).
    now rewrite Present in Read; injection Read as ->.
  - assert (Ext : extends (memory s) M).
    { destruct x as [| |o]; [| |contradiction (Open o eq_refl)];
        injection Here as ->; exact (proj1 At). }
    specialize (Ext _ _ Present). rewrite Ext in End. injection End as ->. apply Nat.le_refl.
Qed.

Lemma checking_progress : forall i G sigma x s,
  checking i -> owed i -> led i G (sigma,x) -> O.store_of x = Some s ->
  Life.advances_store (store_at i) s /\
  exists pi, reaches_exit (replying (environment i) pi) (memory (placed i)) x \/
             at_exit (memory (placed i)) x.
Proof.
  intros * Check Ow Run Here.
  destruct (led_reaches _ _ _ (checking_ready _ Check Ow) Run) as (base & pi & R).
  destruct (reaches_runs _ _ _ _ _ _ R) as (es & Prefix).
  pose proof (checking_live _ Check Ow) as Live. split.
  - exact (steps_progress _ _ _ _ _ _ Prefix _ _ eq_refl Here Live).
  - exists pi. exact (still_or_left _ _ _ _ Prefix _ _ eq_refl Live (or_introl (checking_exit i _ Check Ow))).
Qed.

Theorem checking_generation : forall i G sigma x s a c,
  checking i -> owed i -> led i G (sigma,x) -> O.store_of x = Some s ->
  (forall o, x <> Stopped o) -> a < next (placed i) -> lookup a (memory s) = Some c ->
  exists initial, lookup a (memory (placed i)) = Some initial /\
    generation c = generation initial.
Proof.
  intros * Check Ow Run Here Open Low Present.
  destruct (checking_progress _ _ _ _ _ Check Ow Run Here) as ([_ [Live Back]] & E & End).
  assert (Go : forall initial, lookup a (memory (placed i)) = Some initial ->
      generation initial <= generation c -> generation c = generation initial).
  { intros * Read Le. exact (Nat.le_antisymm _
      _ (before_retirement _ _ _ _ _ _ _ End Here Open Live Present Read) Le). }
  destruct (installed_cells _ _ (checking_trees i Check Ow) _ _ Low)
    as [[Early Same]|[_ (v & Read & Input)]].
  - destruct (Back _ _ Early Present) as (initial & Old & Le).
    exists initial. rewrite Old in Same. exact (conj Same (Go _ Same Le)).
  - exists (Cell 0 v). exact (conj Read (Go _ Read (Nat.le_0_l _))).
Qed.

Theorem structural_fresh : forall i G sigma K s p w k, checking i -> owed i ->
  led i G (sigma,Running (Write true p w k) K s) -> next (placed i) <= root p.
Proof.
  intros * Check Ow Run. apply Nat.nlt_ge. intro Low.
  destruct (write_next _ _ _ _ _ _ _ _ _ Check Ow Run) as (M & Put & After).
  pose proof (checking_progress _ _ _ _ _ Check Ow Run eq_refl) as ([_ [Live _]] & _).
  assert (Write : NativeCxxMachine.store true p w 0 s =
      Some (Returned (State M (next s)) tt)).
  { unfold NativeCxxMachine.store. now rewrite Put. }
  destruct (Life.write_progress _ _ _ _ _ _ Live Write) as (_ & old & new & L & R & Grew).
  destruct (checking_generation _ _ _ _ _ _ _ Check Ow Run eq_refl
    ltac:(discriminate) Low L) as (a & A & Gen).
  destruct (checking_generation _ _ _ _ _ _ _ Check Ow After eq_refl
    ltac:(discriminate) Low R) as (b & B & Gen').
  rewrite A in B. injection B as <-. lia.
Qed.

Lemma installation_clock : forall args s, next s <= next (installation s args).
Proof.
  induction args as [|[v|p|p] args IH]; intro s; try exact (IH s).
  - apply Nat.le_refl.
  - exact (Nat.le_trans _ _ _ (Nat.le_succ_diag_r _) (IH (born v s))).
Qed.

Lemma argument_clock : forall i q, checking i -> owed i -> argument_slot i q ->
  root q < next (placed i).
Proof.
  intros * Check Ow [Borrow|Temp]; [|exact (proj2 Temp)].
  exact (Nat.lt_le_trans _ _ _ (NativeUnrBufferVisible.argument_low _ _ Check Ow Borrow)
    (installation_clock _ _)).
Qed.

Theorem argument_write_nonstructural : forall i G sigma K s b p w k q,
  checking i -> owed i -> led i G (sigma,Running (Write b p w k) K s) ->
  argument_slot i q -> root p = root q -> b = false.
Proof.
  intros * Check Ow Run Slot Eq. destruct b; [|reflexivity].
  pose proof (argument_clock _ _ Check Ow Slot) as Low.
  pose proof (structural_fresh _ _ _ _ _ _ _ _ Check Ow Run) as Bound. lia.
Qed.
