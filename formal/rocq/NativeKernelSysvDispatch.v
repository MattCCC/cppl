From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelObjects NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideEmpty
  NativeWideMemory NativeWideFields NativeWideInputs NativeX86Copy NativeX86Empty
  NativeX86Result NativeX86Image NativeX86Epilogue NativeX86Stack NativeWideCaller NativeWideImage NativeWideFinish
  NativeX86Entry NativeX86Clone NativeWideFrame NativeWideInvocation.
Import ListNotations.
Local Open Scope Z_scope.

(* Entry into the coefficient traversal is an observable edge. The
   trace below makes no assumption that the loop body terminates. *)
Definition table_target (root : Z) := if root =? 0 then 222 else 89.

Theorem table_target_empty : forall root, table_target root = 222 <-> root = 0.
Proof.
  intros root. unfold table_target. destruct (root =? 0) eqn:T.
  - apply Z.eqb_eq in T. now split.
  - apply Z.eqb_neq in T. split;congruence.
Qed.

Theorem table_target_loop : forall root, table_target root = 89 <-> root <> 0.
Proof.
  intros root. unfold table_target. destruct (root =? 0) eqn:T.
  - apply Z.eqb_eq in T. split;congruence.
  - apply Z.eqb_neq in T. now split.
Qed.

Theorem bytes_dispatch : forall (t m : bank) c o,
  field_fits (t 4) -> field_fits (t 14) -> separated (t 4) (t 14) ->
  exists u, branch_at 44 (Cpu t m c o) = Some (u,table_target (m (t 14))) /\
    mem u = copied m (t 4) (t 15) /\
    regs u 4 = t 4 /\ regs u 14 = t 14 /\
    regs u 0 = low m (t 15) /\ regs u 1 = high m (t 15) /\
    read_wide (mem u) (t 14) = read_wide m (t 14).
Proof.
  intros * Stack Right Apart.
  destruct (copy_execution 44 (Cpu t m c o) Stack Right Apart)
    as (u & Run & M & B & Y & Low & High).
  cbn [regs mem] in *. unfold branch_at. rewrite (proj1 code_targets).
  exists u. split.
  - unfold table_target. destruct (m (t 14) =? 0);exact Run.
  - rewrite M,B in Low,High. rewrite (proj1 (copied_fields _ _ _)) in Low.
    rewrite (proj2 (copied_fields _ _ _)) in High.
    split;[exact M|]. repeat split;try assumption.
    rewrite M. exact (proj2 (untouched_rhs _ _ _ _ Stack Right Apart)).
Qed.

Theorem bytes_target_unique : forall (t m : bank) c o u pc, field_fits (t 4) ->
  field_fits (t 14) -> separated (t 4) (t 14) ->
  branch_at 44 (Cpu t m c o) = Some (u,pc) ->
  pc = table_target (m (t 14)).
Proof.
  intros * S Q A Run. destruct (bytes_dispatch t m c o S Q A) as [v [Other _]].
  rewrite Run in Other. now injection Other.
Qed.

Theorem bytes_nonempty_cut : forall (t m : bank) c o,
  field_fits (t 4) -> field_fits (t 14) -> separated (t 4) (t 14) -> m (t 14) <> 0 ->
  after_copy (Cpu t m c o) = None.
Proof.
  intros * Stack Right Apart Non. destruct (bytes_dispatch t m c o Stack Right Apart) as [u [Run _]].
  unfold after_copy. rewrite Run,(proj2 (table_target_loop _) Non). reflexivity.
Qed.
