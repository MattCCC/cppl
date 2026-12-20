(* Compute owners from the stack and by-value arguments. Repeated
   borrows do not create an allocation. Distinct by-value arguments
   use separate image slices even when the objects compare equal. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelObjectMatch NativeKernelImageStorage
  NativeKernelStackOwners NativeKernelCallerLifetime NativeKernelArgumentOwners
  NativeKernelObservedInputs NativeObligations.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition temporaries (r : rv) :=
  match r with RVal v => [v] | _ => [] end.

Definition owners_of M args := cell_values M ++ flat_map temporaries args.

Lemma borrowed_cell : forall M args p v, fetch M p = Some v ->
  borrow M (owners_of M args) p v.
Proof.
  intros M args p v F. unfold fetch in F.
  destruct (lookup (root p) M) as [c|] eqn:C; [|discriminate].
  destruct (current p c) eqn:Now; [|discriminate].
  exists c,[],(path p),(contents c).
  split; [exact C|]. split; [exact Now|]. split; [reflexivity|]. split; [reflexivity|].
  split; [apply in_or_app; left; exact (present_owner _ _ _ C)|exact F].
Qed.

Theorem argument_slot : forall M args r w, In r args ->
  (matches_argument M r w = true <-> located_in M (owners_of M args) r w).
Proof.
  intros M args r w Member. rewrite exact_argument, inspect_exact. destruct r as [v|p|p].
  - cbn [argument_value exposes]. split.
    + intros Eq. injection Eq as <-. split; [reflexivity|].
      apply in_or_app. right. apply in_flat_map. exists (RVal v). split; [exact Member|now left].
    + intros [-> _]. reflexivity.
  - split; [apply borrowed_cell|apply borrow_fetch].
  - split; [apply borrowed_cell|apply borrow_fetch].
Qed.

(* Loading an lvalue has two more failure cases than observing its
   stored representation. An rvalue already holds its value. *)
Definition check_read M r w :=
  match r,w with
  | RVal _,_ => matches_argument M r w
  | _,VMoved | _,VUninit _ => false
  | _,_ => matches_argument M r w
  end.

Lemma read_place : forall s p v,
  (match v with VMoved | VUninit _ => false | _ => matches_argument (memory s) (RLoc p) v end) = true
  <-> forall d, load p d s = Some (Returned s v).
Proof.
  intros s p v. unfold load. destruct (fetch (memory s) p) as [w|] eqn:F.
  - destruct v; try rewrite exact_argument; cbn [argument_value]; rewrite ?F.
    all:
      split; [intros H d; try discriminate; injection H as ->; reflexivity |
      intros H; specialize (H 0); destruct w; congruence].
  - destruct v; try rewrite exact_argument; cbn [argument_value]; rewrite ?F.
    all:
      split; [discriminate|intros H; specialize (H 0); discriminate].
Qed.

Theorem check_read_exact : forall s r w,
  check_read (memory s) r w = true <-> argument_is s w r.
Proof.
  intros s [v|p|p] w.
  - cbn [check_read]. rewrite exact_argument. split.
    + intro Eq. injection Eq as ->. intros d. reflexivity.
    + intro Read. specialize (Read 0). now injection Read as ->.
  - exact (read_place s p w).
  - exact (read_place s p w).
Qed.

Lemma read_has_slot : forall M args r w, In r args -> check_read M r w = true ->
  located_in M (owners_of M args) r w.
Proof.
  intros M args r w InR Read. apply argument_slot; [exact InR|].
  destruct r, w; first [exact Read|discriminate].
Qed.

Lemma owners_layout : forall E low under M args im,
  read_image E low under (owners_of M args) im = true ->
  exists stack temps, allocations im = stack ++ temps /\
    Forall2 (houses E) (flat_map stored (cell_values M)) stack /\
    Forall2 (houses E) (flat_map stored (flat_map temporaries args)) temps /\
    disjoint (stack ++ temps).
Proof.
  intros E low under M args im Read.
  destruct (image_storage _ _ _ _ _ Read) as [_ [Whole Layout]].
  unfold owners_of in Layout. rewrite flat_map_app in Layout.
  apply Forall2_app_inv_l in Layout as (stack & temps & A & B & Eq).
  exists stack,temps. split; [exact Eq|]. split; [exact A|]. split; [exact B|now rewrite <- Eq].
Qed.

Example aliases_once : forall M p q,
  owners_of M [RLoc p;RMove q;RLoc p] = cell_values M.
Proof. intros. unfold owners_of. now rewrite app_nil_r. Qed.

Example equal_temporaries : forall M p v,
  owners_of M [RVal v; RLoc p; RVal v] = cell_values M ++ [v;v].
Proof. reflexivity. Qed.

Example moved_read_fails : forall M p, fetch M p = Some VMoved ->
  matches_argument M (RLoc p) VMoved = true /\ check_read M (RLoc p) VMoved = false.
Proof. intros. split; [now apply exact_argument|reflexivity]. Qed.

Example uninitialized_read_fails : forall M p k, check_read M (RMove p) (VUninit k) = false.
Proof. reflexivity. Qed.
