From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelAllocationTickets NativeKernelAllocationState NativeKernelAllocationLog
  NativeKernelAllocationReconcile NativeKernelAllocationFrame NativeKernelAllocationRetirement
  NativeKernelGrantOwnership NativeKernelGrantUnwind NativeKernelIssuedGrants NativeKernelScopedRecovery.
Import ListNotations.
Local Open Scope nat_scope.

(* Recover the table's outstanding grants from two event sequences.
   An address reused after a drop has a different ticket and cannot
   impersonate any member of the caller's saved inventory. *)
Definition block_same (x y : block) : {x = y} + {x <> y}.
Proof. decide equality;apply Z.eq_dec. Defined.
Definition grant_same (x y : nat * block) : {x = y} + {x <> y}.
Proof. decide equality;[apply block_same|apply Nat.eq_dec]. Defined.

Definition split_inventory (saved current : grants) :=
  let n := length current - length saved in
  if list_eq_dec grant_same (skipn n current) saved
  then Some (firstn n current) else None.

Theorem split_inventory_exact : forall saved current own,
  split_inventory saved current = Some own <-> current = own ++ saved.
Proof.
  intros *;unfold split_inventory. split.
  - destruct (list_eq_dec _ _ _) as [Same|Ne];[|discriminate].
    intros H. injection H as <-. pose proof (firstn_skipn (length current - length saved) current) as Parts.
    rewrite Same in Parts. exact (eq_sym Parts).
  - intros ->. rewrite length_app,Nat.add_sub,skipn_app,skipn_all,Nat.sub_diag,
      firstn_app,firstn_all,Nat.sub_diag. cbn [skipn firstn app]. rewrite app_nil_r.
    destruct (list_eq_dec _ _ _);congruence.
Qed.

Definition output_scope log actions :=
  match audit_events log with
  | None => None
  | Some initial =>
      match replay_events initial actions with
      | None => None
      | Some final => option_map (fun own => (initial,final,own))
          (split_inventory (active initial) (active final))
      end
  end.

Theorem output_scope_exact : forall log actions initial final own,
  output_scope log actions = Some (initial,final,own) <->
  audit_events log = Some initial /\ replay_events initial actions = Some final /\
  active final = own ++ active initial.
Proof.
  intros *. unfold output_scope. split.
  - destruct (audit_events log) as [s|];[|discriminate].
    destruct (replay_events s actions) as [t|] eqn:Steps;[|discriminate].
    destruct (split_inventory _ _) as [xs|] eqn:Parts;[|discriminate].
    intros E. injection E as <- <- <-. exact (conj eq_refl (conj Steps
      (proj1 (split_inventory_exact _ _ _) Parts))).
  - intros (Start & Run & End). rewrite Start,Run,(proj2 (split_inventory_exact _ _ _ ) End).
    reflexivity.
Qed.

Theorem output_scope_sound : forall log actions initial final own,
  output_scope log actions = Some (initial,final,own) ->
  audit_events (log ++ actions) = Some final /\ scoped_run initial actions final own.
Proof.
  intros * Check. apply output_scope_exact in Check as (Start & Run & Active).
  assert (End : audit_events (log ++ actions) = Some final).
  { apply replay_split. now exists initial. }
  split;[exact End|]. split;[exact (audited_arena _ _ Start)|].
  split;[exact Run|]. split;[exact (audited_arena _ _ End)|].
  exists own. exact (conj Active (Permutation_refl _)).
Qed.

Theorem output_scope_complete : forall log actions initial final own,
  audit_events log = Some initial -> scoped_run initial actions final own ->
  exists ordered, output_scope log actions = Some (initial,final,ordered) /\ Permutation own ordered.
Proof.
  intros * Log (_ & Run & _ & ordered & Eq & P).
  exists ordered. split;[apply output_scope_exact;auto|exact P].
Qed.
