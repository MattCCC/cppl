(* A lower bound on outstanding writes, measured separately at each
   target address. A structural write can also supply the final value. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeCxxFrames NativeCxxOperands NativeKernelCallerLifetime NativeKernelCallerHistory.
From CppL Require Import NativeKernelCallerInstruction NativeKernelCallerReplay.
From CppL Require Import NativeKernelCallerStackEffect NativeKernelCallerGenerations.
From CppL Require Import NativeKernelStackOwners NativeKernelSubtractionInputs.
From CppL Require Import NativeKernelBoundaryKeys.
From CppL Require Import NativeKernelRootRewrite NativeKernelLinkedCells.
From CppL Require Import NativeKernelFreshExtension NativeKernelCellRestore.
From CppL Require Import NativeKernelHistoryBoundary.
From CppL Require Import NativeKernelHistoryInitial.
From CppL Require Import NativeKernelStoreBoundary NativeKernelCallerExpiry NativeKernelBorrowWindow.
From CppL Require Import NativeKernelAssignProjection NativeKernelCallerExchange.
Import ListNotations.
Local Open Scope nat_scope.

Definition cell_distance (current : option cell) target :=
  match current with
  | None => generation target
  | Some c => Nat.max (generation target - generation c)
      (if value_same (contents c) (contents target) then 0 else 1)
  end.

Fixpoint restore_cost (M target : heap) :=
  match target with
  | [] => 0
  | (a,d)::rest => cell_distance (lookup a M) d + restore_cost M rest
  end.

Theorem root_cost_exact : forall a c d,
  length (rewrite_root a c d) = cell_distance (Some c) d.
Proof.
  intros a c d. unfold rewrite_root,cell_distance.
  destruct (generation d - generation c) as [|k];destruct (value_same (contents c) (contents d));
    try reflexivity;rewrite List.repeat_length;lia.
Qed.

Theorem root_cost_change : forall c d b v,
  cell_distance (Some c) d <= S (cell_distance (Some (modified_cell c b v)) d).
Proof.
  intros. unfold cell_distance,modified_cell. cbn [contents generation].
  destruct b,(value_same (contents c) (contents d)),(value_same v (contents d)); lia.
Qed.

Theorem birth_cost : forall v d,
  cell_distance None d <= cell_distance (Some (Cell 0 v)) d.
Proof.
  intros. unfold cell_distance. cbn [generation contents]. lia.
Qed.

Theorem restore_cost_app : forall M left right,
  restore_cost M (left ++ right) = restore_cost M left + restore_cost M right.
Proof.
  intros M left. induction left as [|[a c] rest IH];intro right;[reflexivity|].
  cbn [app restore_cost]. rewrite IH. lia.
Qed.

Theorem restore_cost_equal : forall target M N,
  (forall a, In a (map fst target) -> lookup a M = lookup a N) ->
  restore_cost M target = restore_cost N target.
Proof.
  induction target as [|[a d] rest IH]; intros M N Same;[reflexivity|].
  cbn [map fst In] in Same. cbn [restore_cost].
  rewrite (Same a (or_introl eq_refl)).
  rewrite (IH M N);[reflexivity|]. intros k Member. apply Same. now right.
Qed.

Theorem restore_cost_monotone : forall target M N,
  (forall a d, In (a,d) target ->
    cell_distance (lookup a M) d <= cell_distance (lookup a N) d) ->
  restore_cost M target <= restore_cost N target.
Proof.
  induction target as [|[a d] rest IH]; intros M N Monotone;[reflexivity|].
  cbn [restore_cost]. apply Nat.add_le_mono.
  - apply Monotone. now left.
  - apply IH. intros k x At. apply Monotone. now right.
Qed.

Theorem restore_cost_one : forall target M N root,
  NoDup (map fst target) ->
  (forall a, a <> root -> lookup a M = lookup a N) ->
  (forall d, cell_distance (lookup root M) d <= S (cell_distance (lookup root N) d)) ->
  restore_cost M target <= S (restore_cost N target).
Proof.
  induction target as [|[a d] rest IH];intros M N root Distinct Same One;[cbn;lia|].
  cbn [map fst] in Distinct. inversion Distinct as [|? ? Fresh Clean];subst.
  cbn [restore_cost]. destruct (Nat.eq_dec a root) as [->|Ne].
  - assert (Eq : restore_cost M rest = restore_cost N rest).
    { apply restore_cost_equal. intros k Member. apply Same. intros Eq. subst k. contradiction. }
    specialize (One d). lia.
  - rewrite (Same _ Ne). specialize (IH M N root Clean Same One). lia.
Qed.

Theorem restore_cost_zero : forall t, live t -> restore_cost (memory t) (memory t) = 0.
Proof.
  intros * Live.
  assert (Zero : forall target : heap, incl target (memory t) -> restore_cost (memory t) target = 0).
  { induction target as [|[a d] rest IH]; intros Inside; [reflexivity|].
    assert (At : lookup a (memory t) = Some d).
    { apply (stack_member_lookup _ _ _ _ Live). apply Inside. now left. }
    assert (Tail : incl rest (memory t)) by (intros x H;apply Inside;now right).
    cbn [restore_cost]. rewrite At,(IH Tail). unfold cell_distance.
    rewrite (proj2 (value_same_iff _ _) eq_refl),Nat.sub_diag. reflexivity. }
  apply Zero. apply incl_refl.
Qed.
