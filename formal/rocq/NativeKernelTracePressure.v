From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelAllocationTickets NativeKernelAllocationState.
From CppL Require Import NativeKernelAllocationLog.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


(* Track local blocks, including the initial and final cuts. Dropping
   from zero saturates here. funded rules this case out on a scoped run. *)
Definition adjust_load n action :=
  match action with GrantBlock _ _ => S n | DropBlock _ _ => Nat.pred n end.

Fixpoint final_load n events :=
  match events with
  | [] => n
  | e::rest => final_load (adjust_load n e) rest
  end.

Fixpoint high_water n events :=
  match events with
  | [] => n
  | e::rest => Nat.max n (high_water (adjust_load n e) rest)
  end.

Definition funded n events := forall prefix suffix, events = prefix ++ suffix ->
  length prefix <= n + 2 * grant_count prefix.

Lemma load_append : forall xs ys n,
  final_load n (xs ++ ys) = final_load (final_load n xs) ys.
Proof. induction xs; intros; simpl; auto. Qed.

Theorem water_initial : forall xs n, n <= high_water n xs.
Proof. destruct xs; intros; simpl; lia. Qed.

Theorem water_cut : forall xs ys n, final_load n xs <= high_water n (xs ++ ys).
Proof.
  induction xs; intros; simpl.
  - apply water_initial.
  - eapply Nat.le_trans; [apply IHxs|apply Nat.le_max_r].
Qed.

Theorem water_last : forall xs n, final_load n xs <= high_water n xs.
Proof. intros. pose proof (water_cut xs [] n) as H. now rewrite app_nil_r in H. Qed.

Theorem water_reached : forall xs n, exists prefix suffix,
  xs = prefix ++ suffix /\ final_load n prefix = high_water n xs.
Proof.
  induction xs as [|e xs IH]; intros n.
  - now exists [],[].
  - destruct (IH (adjust_load n e)) as (p & q & Split & Hit).
    destruct (le_dec n (high_water (adjust_load n e) xs)).
    + exists (e::p),q. split;[now rewrite Split|]. simpl. lia.
    + exists [],(e::xs). split;[reflexivity|]. simpl. lia.
Qed.

Theorem water_append : forall xs ys n,
  high_water n (xs ++ ys) = Nat.max (high_water n xs) (high_water (final_load n xs) ys).
Proof.
  induction xs; intros; simpl.
  - pose proof (water_initial ys n). lia.
  - rewrite IHxs. lia.
Qed.

Theorem water_bound : forall xs n, high_water n xs <= n + grant_count xs.
Proof.
  induction xs as [|e xs IH]; intros n; [simpl;lia|].
  specialize (IH (adjust_load n e)). destruct e; simpl in *; lia.
Qed.

Theorem funded_prefix : forall n xs ys, funded n (xs ++ ys) -> funded n xs.
Proof.
  unfold funded. intros * H p q Eq. apply (H p (q ++ ys)). now rewrite Eq,app_assoc.
Qed.

Lemma funded_next : forall n e xs, funded n (e::xs) -> funded (adjust_load n e) xs.
Proof.
  unfold funded. intros * H p q Eq. specialize (H (e::p) q).
  assert (Cut : e :: xs = (e::p) ++ q) by now rewrite Eq.
  specialize (H Cut). destruct e; simpl in *; lia.
Qed.

Theorem funded_balance : forall xs n, funded n xs ->
  final_load n xs + length xs = n + 2 * grant_count xs.
Proof.
  induction xs as [|e xs IH]; intros n H;[simpl;lia|].
  specialize (IH _ (funded_next _ _ _ H)).
  specialize (H [e] xs eq_refl). destruct e; simpl in *; lia.
Qed.
