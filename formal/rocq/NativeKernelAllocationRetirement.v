From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelAllocationTickets NativeKernelAllocationState NativeKernelAllocationLog.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.

Definition retired h id := id < serial h /\ ~ In id (map fst (active h)).

Theorem dropping_retires : forall h id address t, arena_ok h ->
  arena_step h (DropBlock id address) = Some t -> retired t id.
Proof.
  intros * [Fresh [Unique _]] Drop. apply drop_block in Drop as [b [rest [Take [_ ->]]]].
  split; [|exact (proj1 (take_unique _ _ _ _ Unique Take))].
  unfold fresh_keys in Fresh. rewrite Forall_forall in Fresh.
  exact (Fresh id (in_map fst _ _ (take_origin _ _ _ _ Take))).
Qed.

Lemma retired_step : forall h id a t, retired h id -> arena_step h a = Some t ->
  retired t id.
Proof.
  intros * [Past Gone] Step. destruct a as [k b|k addr].
  - apply permit_block in Step as [-> [_ ->]]. unfold retired. cbn [active serial map In fst].
    split; [lia|intros [Eq|Old]; [lia|contradiction]].
  - apply drop_block in Step as [b [rest [Take [_ ->]]]].
    split; [exact Past|]. intro Hit. apply Gone.
    eapply Permutation_in; [exact (Permutation_sym (Permutation_map fst (take_perm _ _ _ _ Take)))|].
    now right.
Qed.

Theorem retired_forever : forall events h id t,
  retired h id -> replay_events h events = Some t -> retired t id.
Proof.
  induction events as [|a tail IH]; intros * Old Replay.
  - now injection Replay as <-.
  - cbn [replay_events] in Replay. destruct (arena_step h a) as [mid|] eqn:Step; [|discriminate].
    exact (IH _ _ _ (retired_step _ _ _ _ Old Step) Replay).
Qed.

Corollary no_second_release : forall events h id addr mid t addr',
  arena_ok h -> arena_step h (DropBlock id addr) = Some mid ->
  replay_events mid events = Some t -> arena_step t (DropBlock id addr') = None.
Proof.
  intros * Good Drop Replay.
  destruct (retired_forever events _ _ _ (dropping_retires _ _ _ _ Good Drop) Replay) as [_ Gone].
  cbn [arena_step]. now rewrite (proj2 (take_missing _ _) Gone).
Qed.

Theorem block_reusable : forall h id address t, arena_ok h ->
  arena_step h (DropBlock id address) = Some t ->
  exists b, base b = address /\ In (id,b) (active h) /\
    arena_step t (GrantBlock (serial t) b) =
      Some (Arena (S (serial t)) ((serial t,b)::active t)).
Proof.
  intros * [_ [_ Safe]] Step. apply drop_block in Step as [b [rest [Take [Base ->]]]].
  exists b. split; [exact Base|]. split; [eapply take_origin; eassumption|].
  apply permit_block. split; [reflexivity|]. split; [|reflexivity].
  exact (proj1 (take_separated _ _ _ _ Safe Take)).
Qed.

Theorem displaced_address : forall h id addr t b u, arena_ok h ->
  arena_step h (DropBlock id addr) = Some t ->
  arena_step t (GrantBlock (serial t) b) = Some u ->
  id <> serial t /\ In (serial t,b) (active u) /\
  arena_step u (DropBlock id (base b)) = None /\
  arena_step u (DropBlock (serial t) (base b)) = Some (Arena (S (serial t)) (active t)).
Proof.
  intros * Good Drop Add. pose proof (dropping_retires _ _ _ _ Good Drop) as Old.
  destruct (retired_step _ _ _ _ Old Add) as [_ Gone]. destruct Old as [Past _].
  split; [lia|]. apply permit_block in Add as [_ [_ ->]]. split; [now left|].
  split.
  - change (match take_grant id ((serial t,b)::active t) with
      | Some (c,rest) => if Z.eqb (base c) (base b) then Some (Arena (S (serial t)) rest) else None
      | None => None end = None).
    cbn [active] in Gone. rewrite (proj2 (take_missing _ _) Gone). reflexivity.
  - cbn [arena_step take_grant serial active]. now rewrite Nat.eqb_refl,Z.eqb_refl.
Qed.
