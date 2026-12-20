From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelObjects NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideEmpty
  NativeWideMemory NativeWideFields NativeWideInputs NativeX86Copy NativeX86Empty
  NativeX86Result NativeX86Image NativeX86Epilogue NativeX86Stack NativeWideCaller NativeWideImage NativeWideFinish
  NativeX86Entry NativeX86Clone NativeWideFrame NativeWideInvocation.
From CppL Require Import NativeKernelSysvDispatch.
Import ListNotations.
Local Open Scope Z_scope.

(* Recover the live registers for either successor of the root test. *)
Theorem copy_registers : forall (t m : bank) c o u pc,
  field_fits (t 4) -> field_fits (t 14) -> separated (t 4) (t 14) ->
  branch_at 44 (Cpu t m c o) = Some (u,pc) ->
  regs u 2 = m (t 14) /\
  forall i, i <> 0 -> i <> 1 -> i <> 2 -> regs u i = t i.
Proof.
  intros * Stack Right Apart Hit. unfold branch_at in Hit. rewrite (proj1 code_targets) in Hit.
  pose proof (proj1 (untouched_rhs m _ (t 15) _ Stack Right Apart)) as Root.
  unfold execute in Hit. rewrite copy_decode in Hit.
  cbn [body fold_left step reg base displacement operation_of regs mem cf ofl
       put Z.eqb Pos.eqb relative branch] in Hit.
  injection Hit as <- _. split;[exact Root|].
  intros i A B C. cbn [regs]. unfold put.
  rewrite (proj2 (Z.eqb_neq _ _) C),(proj2 (Z.eqb_neq _ _) B),(proj2 (Z.eqb_neq _ _) A).
  reflexivity.
Qed.

Theorem dispatch_root : forall (t m : bank) c o u pc,
  field_fits (t 4) -> field_fits (t 14) -> separated (t 4) (t 14) ->
  branch_at 44 (Cpu t m c o) = Some (u,pc) ->
  (pc = 89 <-> regs u 2 <> 0) /\ (pc = 222 <-> regs u 2 = 0).
Proof.
  intros * Stack Right Apart Run.
  rewrite (bytes_target_unique _ _ _ _ _ _ Stack Right Apart Run),
    (proj1 (copy_registers _ _ _ _ _ _ Stack Right Apart Run)).
  exact (conj (table_target_loop _) (table_target_empty _)).
Qed.

Theorem dispatch_copy : forall (t m : bank) c o u pc,
  field_fits (t 4) -> field_fits (t 14) -> separated (t 4) (t 14) ->
  branch_at 44 (Cpu t m c o) = Some (u,pc) ->
  read_wide (mem u) (regs u 4) = read_wide m (t 15) /\
  read_wide (mem u) (regs u 14) = read_wide m (t 14) /\
  regs u 0 = low m (t 15) /\ regs u 1 = high m (t 15).
Proof.
  intros * Stack Right Apart Run. destruct (bytes_dispatch t m c o Stack Right Apart)
    as (v & Hit & Store & SP & Rhs & L & H & R).
  rewrite Run in Hit. injection Hit as <- _. rewrite SP,Rhs.
  split;[rewrite Store;apply read_written|auto].
Qed.

Theorem dispatch_frame : forall (t m : bank) c o u pc,
  field_fits (t 4) -> field_fits (t 14) -> separated (t 4) (t 14) ->
  branch_at 44 (Cpu t m c o) = Some (u,pc) ->
  forall a, a <> offset (t 4) 16 -> a <> offset (t 4) 24 -> mem u a = m a.
Proof.
  intros * Stack Right Apart Run. destruct (bytes_dispatch t m c o Stack Right Apart)
    as (v & Hit & Store & _).
  rewrite Run in Hit. injection Hit as <- _. rewrite Store. apply write_frame.
Qed.

Theorem dispatch_frame_bytes : forall (t b : bank) c o u pc, byte_memory b ->
  field_fits (t 4) -> field_fits (t 14) -> separated (t 4) (t 14) ->
  branch_at 44 (Cpu t (pack b) c o) = Some (u,pc) ->
  forall a, a < t 4 + 16 \/ t 4 + 32 <= a -> view (mem u) a = b a.
Proof.
  intros * B S Q A Run. apply (field_frame _ _ _ B S).
  exact (dispatch_frame _ _ _ _ _ _ S Q A Run).
Qed.
