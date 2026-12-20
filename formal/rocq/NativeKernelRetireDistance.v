(* The released prefix is exactly the set of old roots absent from
   the final state. A pop removes one such root. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeCxxFrames NativeCxxOperands NativeKernelCallerLifetime NativeKernelCallerHistory.
From CppL Require Import NativeKernelCallerInstruction NativeKernelCallerReplay.
From CppL Require Import NativeKernelCallerStackEffect NativeKernelCallerGenerations.
From CppL Require Import NativeKernelStackOwners NativeKernelSubtractionInputs.
From CppL Require Import NativeKernelBoundaryKeys.
From CppL Require Import NativeKernelRootRewrite NativeKernelLinkedCells NativeKernelCellRestore.
Import ListNotations.
Local Open Scope nat_scope.

Definition root_missing (target : heap) a := negb (existsb (Nat.eqb a) (map fst target)).
Definition retire_cost (M target : heap) := length (filter (root_missing target) (map fst M)).

Lemma root_missing_exact : forall target a, root_missing target a = true <-> ~ In a (map fst target).
Proof.
  intros. unfold root_missing. rewrite negb_true_iff,<- not_true_iff_false,existsb_exists.
  split.
  - intros No Hit. apply No. exists a. now rewrite Nat.eqb_refl.
  - intros No (b & Hit & Same). apply Nat.eqb_eq in Same. subst b. contradiction.
Qed.

Theorem retire_cost_app : forall left right target,
  retire_cost (left ++ right) target = retire_cost left target + retire_cost right target.
Proof. intros. unfold retire_cost. now rewrite map_app,filter_app,length_app. Qed.

Theorem retire_cost_all : forall M target,
  (forall a, In a (map fst M) -> ~ In a (map fst target)) ->
  retire_cost M target = length M.
Proof.
  induction M as [|[a c] rest IH];intros target Miss;[reflexivity|].
  assert (Drop : root_missing target a = true) by (apply root_missing_exact;apply Miss;now left).
  assert (Tail : retire_cost rest target = length rest).
  { apply IH. intros b Hit. apply Miss. now right. }
  unfold retire_cost in *. cbn [map fst filter]. rewrite Drop. cbn [length]. now rewrite Tail.
Qed.

Theorem retire_cost_none : forall M target, incl (map fst M) (map fst target) ->
  retire_cost M target = 0.
Proof.
  induction M as [|[a c] rest IH];intros target All;[reflexivity|].
  assert (Keep : root_missing target a = false).
  { rewrite <- not_true_iff_false,root_missing_exact. intro Miss. apply Miss. apply All. now left. }
  assert (Tail : retire_cost rest target = 0).
  { apply IH. intros b Hit. apply All. now right. }
  unfold retire_cost. cbn [map fst filter]. now rewrite Keep.
Qed.

Theorem prefix_suffix_separate : forall (front rest : heap), NoDup (map fst (front ++ rest)) ->
  forall a, In a (map fst front) -> ~ In a (map fst rest).
Proof.
  induction front as [|[key c] front IH]; intros rest Clean a Hit;[contradiction|].
  cbn [app map fst] in Clean. inversion Clean as [|? ? Fresh Distinct];subst.
  destruct Hit as [<-|InTail]; [|exact (IH _ Distinct _ InTail)].
  intro Member. apply Fresh. rewrite map_app. apply in_or_app. now right.
Qed.

Theorem removed_missing : forall s t, live s -> linked_cells (kept_part s t) (inherited s t) ->
  forall a, In a (map fst (removed_part s t)) -> ~ In a (map fst (memory t)).
Proof.
  intros * Live Links a Member Hit.
  pose proof (live_addresses _ _ Live) as Distinct. rewrite (kept_part_split s t) in Distinct.
  pose proof (prefix_suffix_separate _ _ Distinct a Member) as Ne.
  apply in_map_iff in Member as ([key x] & Eq & Before). cbn [fst] in Eq. subst key.
  assert (Old : In (a,x) (memory s)).
  { rewrite (kept_part_split s t). apply in_or_app. now left. }
  apply in_map_iff in Hit as ([key y] & Eq & End). cbn [fst] in Eq. subst key.
  apply Ne. rewrite (linked_cells_keys _ _ Links). apply in_map_iff.
  exists (a,y). split; [reflexivity|]. apply filter_In. split;[exact End|].
  apply Nat.ltb_lt. exact (stacked_member _ _ _ _ Live Old).
Qed.

Theorem kept_present : forall s t, linked_cells (kept_part s t) (inherited s t) ->
  incl (map fst (kept_part s t)) (map fst (memory t)).
Proof.
  intros * Links. rewrite (linked_cells_keys _ _ Links).
  intros a Member. apply in_map_iff in Member as (e & <- & Inside).
  apply filter_In in Inside as [Hit _]. now apply in_map.
Qed.

Theorem retire_cost_exact : forall s t, live s -> linked_cells (kept_part s t) (inherited s t) ->
  retire_cost (memory s) (memory t) = length (retire_cells (removed_part s t)).
Proof.
  intros * Live Links. rewrite (kept_part_split s t) at 1.
  rewrite retire_cost_app,(retire_cost_all _ _ (removed_missing _ _ Live Links)),
    (retire_cost_none _ _ (kept_present _ _ Links)).
  unfold retire_cells. now rewrite length_map,Nat.add_0_r.
Qed.
