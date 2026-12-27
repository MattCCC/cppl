(* The load responsible for the reserve designates a particular proof.node.
   The address can be passed or materialized. Independently, even a new
   copy has enough space if it still encodes an input evidence subtree. *)
From Stdlib Require Import List Arith Bool ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelEncoding NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrPlatforms
  NativeUnrEveryPlatform NativeUnrScope NativeUnrBufferJoin NativeUnrBufferStack
  NativeUnrBufferEndpoint NativeUnrBufferDefinitions NativeUnrBufferActive
  NativeUnrBufferInput NativeUnrBufferUnwind NativeUnrBufferLinks NativeUnrBufferCountOrigin
  NativeUnrBufferFields NativeUnrBufferSelector NativeCxxInteger.
From CppL Require NativeUnrBufferEvidence NativeUnrBufferFactSource NativeUnrBufferPremise.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module Ev := NativeUnrBufferEvidence.

Lemma projected_slot : forall i p q, argument_slot i p -> projects p q -> argument_slot i q.
Proof.
  intros * [(x & prefix & Here & R & Path)|Temp] [Eq (tail & Route)].
  - left. exists x,(prefix ++ tail). split; [exact Here|]. split; [congruence|].
    now rewrite Route,Path,app_assoc.
  - right. unfold materialized in *. now rewrite Eq.
Qed.

Lemma selected_slot : forall i M proof q, Ev.selected M proof q ->
  argument_slot i proof -> argument_slot i (NativeCxxValue.member q F_facts).
Proof.
  intros * (c & n & w & Look & Node & T & ->) Slot.
  eapply projected_slot; [exact Slot|]. split; [reflexivity|].
  exists [PField F_node; PAlt n; PField F_facts].
  cbn [extend NativeCxxValue.member NativeCxxValue.path]. now rewrite <- !app_assoc.
Qed.

Lemma evidence_room : forall i M proof q v m, owed i -> Ev.proof_at i M proof ->
  Ev.selected M proof q -> fetch M (NativeCxxValue.member q F_facts) = Some v -> size_of v = Some m ->
  NativeUnrKernelMembers.roomy (environment i) (RClass C_Proposition)
    (convert (KU 64) (Z.of_nat m)) = true.
Proof.
  intros * Ow Tree Pick Get Count.
  destruct (Ev.selected_rows _ _ _ _ Tree Pick) as (xs & Read & w & path & Orig & Node).
  rewrite Read in Get. injection Get as <-. injection Count as <-.
  exact (reserve_room _ _ _ Ow (NativeUnrBufferFactSource.count_path _ _ _ _ Orig Node)).
Qed.

(* This applies at the actual reserve, with no premise on the roots
   held by the ghost and no assumption that the receiver is whole. *)
Theorem selected_capacity : forall i G sigma p k K s m proof q v, checking i -> owed i ->
  led i G (sigma,Running (Invoke 95 [RLoc p;RVal (VSize m)] k) K s) ->
  Ev.selected (memory s) proof q ->
  fetch (memory s) (NativeCxxValue.member q F_facts) = Some v -> size_of v = Some m ->
  (argument_slot i proof \/ Ev.proof_at i (memory s) proof) ->
  NativeUnrKernelMembers.roomy (environment i) (RClass C_Proposition)
    (convert (KU 64) (Z.of_nat m)) = true.
Proof.
  intros * Check Ow Run Pick Read Count [Slot|Tree].
  2: exact (evidence_room _ _ _ _ _ _ Ow Tree Pick Read Count).
  destruct (NativeUnrKernelMembers.roomy _ _ _) eqn:No; [reflexivity|].
  destruct (reserve_outside_parameters _ _ _ _ _ _ _ _ Check Ow Run No) as [Big _].
  destruct (checking_reserve _ _ _ _ _ _ _ _ Check Ow Run) as (t & xs & l & z & Vec & _).
  destruct (Paired.reserve_empty _ _ _ _ _ _ _ _ _ _ Ow Run Vec) as [-> ->].
  pose proof (Z.lt_trans 0 2 _ eq_refl Big) as More.
  rewrite <- No. destruct (selected_slot _ _ _ _ Pick Slot) as [Borrow|Temp].
  - exact (growing_borrow _ _ _ _ _ _ _ _ _ _ _ Check Ow Run Vec Read Count More Borrow).
  - exact (growing_materialized _ _ _ _ _ _ _ _ _ _ _ Check Ow Run Vec Read Count More Temp).
Qed.

Definition lost i M proof := ~ argument_slot i proof /\ ~ Ev.proof_at i M proof.

Theorem reserve_lost : forall i G sigma p k K s m, checking i -> owed i ->
  reserve_target i G sigma p k K s m ->
  exists proof q v h, let load := Running (Load (NativeCxxValue.member q F_facts) h) K s in
    led i G (sigma,load) /\ fetch (memory s) (NativeCxxValue.member q F_facts) = Some v /\
    size_of v = Some m /\ h v = Invoke 95 [RLoc p;RVal (VSize m)] k /\
    Ev.selected (memory s) proof q /\ lost i (memory s) proof /\
    (old_field i q m \/ later_field i (G,(sigma,load)) q m).
Proof.
  intros * Check Ow (Run & _ & _ & _ & _ & _ & [_ (q & v & h & Ld & Read & Count & Call & Source)] & No).
  destruct (AtSelection.selected_at_load _ _ _ _ _ _ _ _ _ _ _ Ow Ld Read Call) as [proof Pick].
  exists proof,q,v,h. refine (conj Ld (conj Read (conj Count (conj Call (conj Pick (conj _ Source)))))).
  pose proof (selected_capacity _ _ _ _ _ _ _ _ _ _ _ Check Ow Run Pick Read Count) as Room.
  rewrite No in Room. split; intro H; [specialize (Room (or_introl H))|specialize (Room (or_intror H))];
    discriminate.
Qed.

(* An operand taken from any argument subobject cannot produce a lost
   selector. In particular a Box dereference preserves the path even
   when a caller owns other fields at the very same root. *)
Theorem projected_evidence : forall E j sc i M n env e p v, argument_slot i p ->
  NativeUnrBufferPremise.fifth_form j sc e = true ->
  NativeUnrBufferPremise.supplied_by M env e p v ->
  exists q, fetch M q = Some v /\ NativeUnrBufferPremise.carries E sc env M n e q /\
    argument_slot i q /\ forall N, ~ lost i N q.
Proof.
  intros * Slot Form Has.
  destruct (NativeUnrBufferPremise.fifth_projects E _ _ _ n _ _ _ _ Form Has)
    as (q & Sub & At & Read).
  pose proof (projected_slot _ _ _ Slot Sub) as InSlot.
  exists q. exact (conj At (conj Read (conj InSlot (fun _ X => proj1 X InSlot)))).
Qed.
