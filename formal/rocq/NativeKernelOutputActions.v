From Stdlib Require Import Arith List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelAllocationTickets NativeKernelAllocationState NativeKernelAllocationLog
  NativeKernelAllocationReconcile NativeKernelAllocationFrame NativeKernelAllocationRetirement
  NativeKernelGrantOwnership NativeKernelGrantUnwind NativeKernelIssuedGrants NativeKernelScopedRecovery.
From CppL Require Import NativeKernelOutputScope NativeKernelPeakLimit NativeKernelTracePressure NativeKernelScopedPressure.
From CppL Require Import NativeKernelOutputLifetimes NativeKernelAllocationCoverage NativeKernelOwnerStorage NativeKernelImageStorage NativeKernelSubscriptAllocation NativeKernelNodePacking NativeKernelPhysicalNodes NativeKernelOutputResult NativeKernelOutputPool NativeKernelOrderedTableSteps.
From CppL Require Import NativeKernelOutputTransient.
Import ListNotations.
Local Open Scope nat_scope.

(* In an empty accumulator, increasing donor keys make every lookup
   an insertion. Even a zero coefficient first occupies a node. *)
Definition after_grant (v : Z) id b rest :=
  if Z.eqb v 0 then
    match rest with
    | DropBlock k a :: tail =>
      if Nat.eqb k id && Z.eqb a (base b) then Some tail else None
    | _ => None
    end
  else Some rest.

Fixpoint follows_rows E bs (D : list (nat*Z)) actions :=
  match D,actions with
  | [],[] => true
  | (_,v) :: rows,GrantBlock id b :: rest =>
    if block_same b (node_at E (base b)) then
      match after_grant v id b rest with
      | Some tail => room_for E bs (base b) && follows_rows E bs rows tail
      | None => false
      end
    else false
  | _,_ => false
  end.

Fixpoint row_peak n (D : list (nat*Z)) :=
  match D with
  | [] => n
  | (_,v) :: tail => Nat.max (S n) (row_peak (if Z.eqb v 0 then n else S n) tail)
  end.

Lemma after_grant_exact : forall v id b rest tail,
  after_grant v id b rest = Some tail <->
  rest = if Z.eqb v 0 then DropBlock id (base b) :: tail else tail.
Proof.
  intros. unfold after_grant. destruct (Z.eqb v 0);[|split;congruence].
  destruct rest as [|[key c|key a] rest];try (split;discriminate).
  destruct (Nat.eqb_spec key id), (Z.eqb_spec a (base b));cbn [andb];split;congruence.
Qed.

Theorem row_accounting : forall E bs D actions,
  follows_rows E bs D actions = true ->
  Forall (event_fits E bs) actions /\ grant_count actions = length D /\
  forall n, high_water n actions = row_peak n D.
Proof.
  intros E bs D. induction D as [|[k v] D IH];intros actions Check.
  - destruct actions;[|discriminate]. split;[constructor|]. split;reflexivity.
  - destruct actions as [|[id b|id a] rest];try discriminate Check.
    cbn [follows_rows] in Check.
    destruct (block_same b (node_at E (base b))) as [Eq|];[|discriminate].
    destruct (after_grant v id b rest) as [tail|] eqn:After;[|discriminate].
    apply andb_true_iff in Check as [Room Next].
    destruct (IH _ Next) as [Fits [Count Peak]].
    apply after_grant_exact in After. subst rest.
    split.
    + constructor;[exact (conj Eq Room)|]. destruct (Z.eqb v 0);[constructor;[exact I|]|];exact Fits.
    + split.
      * destruct (Z.eqb v 0);cbn [grant_count length];now rewrite Count.
      * intro n. cbn [row_peak]. destruct (Z.eqb v 0);cbn [high_water adjust_load Nat.pred].
        -- rewrite Peak. lia.
        -- pose proof (water_initial tail (S n)). rewrite Peak in *. lia.
Qed.

Definition accounted_steps E bs D log actions :=
  exists initial final own,
    output_scope log actions = Some (initial,final,own) /\
    serial final = serial initial + length D /\
    (forall limit, peak_limit initial actions limit <-> row_peak 0 D <= limit) /\
    forall prefix suffix, actions = prefix ++ suffix ->
      exists mid held, scoped_run initial prefix mid held /\
        map snd held = map (node_at E) (node_bases held) /\ physical E bs (node_bases held).

Theorem checked_steps : forall E bs D log actions initial final own,
  output_scope log actions = Some (initial,final,own) -> disjoint bs ->
  follows_rows E bs D actions = true -> accounted_steps E bs D log actions.
Proof.
  intros * Scope B Matched. destruct (row_accounting _ _ _ _ Matched) as [Valid [Count Peak]].
  destruct (output_lifetimes _ _ _ _ _ Scope) as [Run [_ [Limit [Prefixes _]]]].
  exists initial,final,own. split;[exact Scope|]. split.
  - rewrite <- Count. exact (serial_exact _ _ _ (proj1 (proj2 Run))).
  - split;[intro bound;now rewrite Limit,Peak|].
    intros pre post Eq. destruct (Prefixes _ _ Eq) as [mid [held [Trace _]]].
    exists mid,held. split;[exact Trace|].
    rewrite Eq in Valid. apply Forall_app in Valid as [First _].
    exact (prefix_physical _ _ _ _ _ _ B First Trace).
Qed.
