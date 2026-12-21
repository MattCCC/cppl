From Stdlib Require Import Arith List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelAllocationTickets NativeKernelAllocationState NativeKernelAllocationLog
  NativeKernelAllocationReconcile NativeKernelAllocationFrame NativeKernelAllocationRetirement
  NativeKernelGrantOwnership NativeKernelGrantUnwind NativeKernelIssuedGrants NativeKernelScopedRecovery.
From CppL Require Import NativeKernelOutputScope NativeKernelPeakLimit NativeKernelTracePressure NativeKernelScopedPressure.
From CppL Require Import NativeKernelOutputLifetimes NativeKernelAllocationCoverage NativeKernelOwnerStorage NativeKernelImageStorage NativeKernelSubscriptAllocation NativeKernelNodePacking NativeKernelPhysicalNodes NativeKernelOutputResult NativeKernelOutputPool NativeKernelOrderedTableSteps.
From CppL Require Import NativeKernelOutputTransient.
From CppL Require Import NativeKernelOutputActions NativeKernelOutputWrites NativeKernelSubscriptReplay.
Import ListNotations.
Local Open Scope nat_scope.

(* The successful empty-left loop inserts once per visited key. Its
   observed erase branch releases the just-inserted node. Only the
   caller's arena is supplied, never tickets for the loop itself. *)
Definition write_block E w := node_at E (write_site w).

Fixpoint write_actions E id ws :=
  match ws with
  | [] => []
  | w :: tail =>
    let rest := write_actions E (S id) tail in
    GrantBlock id (write_block E w) ::
      if calls_erase w then DropBlock id (write_site w) :: rest else rest
  end.

Fixpoint live_writes E id ws : grants :=
  match ws with
  | [] => []
  | w :: tail =>
    let rest := live_writes E (S id) tail in
    if calls_erase w then rest else rest ++ [(id,write_block E w)]
  end.

Fixpoint write_room E occupied ws :=
  match ws with
  | [] => true
  | w :: tail =>
    let b := write_block E w in
    room_between b occupied &&
      write_room E (if calls_erase w then occupied else b :: occupied) tail
  end.

Definition after_writes E id saved ws :=
  Arena (id + length ws) (live_writes E id ws ++ saved).

Lemma issue_write : forall E id saved w ws,
  replay_events (Arena id saved) (write_actions E id (w::ws)) =
  if room_between (write_block E w) (map snd saved) then
    replay_events
      (Arena (S id) (if calls_erase w then saved else (id,write_block E w)::saved))
      (write_actions E (S id) ws)
  else None.
Proof.
  intros. cbn [write_actions replay_events arena_step serial active inventory].
  rewrite Nat.eqb_refl. cbn [andb].
  destruct (room_between _ _);[|reflexivity].
  destruct (calls_erase w);[|reflexivity].
  cbn [replay_events arena_step active take_grant serial].
  rewrite Nat.eqb_refl.
  change (base (write_block E w)) with (write_site w).
  now rewrite Z.eqb_refl.
Qed.

Theorem write_replay : forall E ws id saved,
  replay_events (Arena id saved) (write_actions E id ws) =
  if write_room E (map snd saved) ws then Some (after_writes E id saved ws) else None.
Proof.
  induction ws as [|w ws IH];intros id saved.
  - unfold after_writes. cbn [length live_writes app write_actions replay_events write_room].
    now rewrite Nat.add_0_r.
  - rewrite issue_write. cbn [write_room].
    destruct (room_between _ _);[|reflexivity]. cbn [andb]. rewrite IH.
    unfold after_writes. cbn [live_writes length]. rewrite Nat.add_succ_r.
    destruct (calls_erase w);[reflexivity|]. rewrite <- app_assoc. reflexivity.
Qed.

Theorem write_scope : forall E log id saved ws,
  audit_events log = Some (Arena id saved) ->
  output_scope log (write_actions E id ws) =
  if write_room E (map snd saved) ws
  then Some (Arena id saved,after_writes E id saved ws,live_writes E id ws)
  else None.
Proof.
  intros * Start. unfold output_scope. rewrite Start,write_replay.
  destruct (write_room _ _ _);[|reflexivity].
  cbn [active after_writes].
  rewrite (proj2 (split_inventory_exact saved _ (live_writes E id ws)) eq_refl).
  reflexivity.
Qed.

Theorem live_addresses : forall E id ws,
  node_bases (live_writes E id ws) =
    rev (map write_site (filter (fun w => negb (calls_erase w)) ws)).
Proof.
  intros E id ws. revert id. induction ws as [|w ws IH];intro id;[reflexivity|].
  cbn [live_writes filter]. destruct (calls_erase w);[exact (IH _)|].
  cbn [negb map rev]. unfold node_bases in *. rewrite !map_app,IH. reflexivity.
Qed.
