From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelObjects NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideEmpty
  NativeWideMemory NativeWideFields NativeWideInputs NativeX86Copy NativeX86Empty
  NativeX86Result NativeX86Image NativeX86Epilogue NativeX86Stack NativeWideCaller NativeWideImage NativeWideFinish
  NativeX86Entry NativeX86Clone NativeWideFrame NativeWideInvocation.
From CppL Require Import NativeKernelSysvFrames NativeKernelSysvSave NativeKernelSysvCall NativeKernelSysvBack.
From CppL Require Import NativeKernelSysvInputs.
From CppL Require Import NativeKernelSysvDispatch NativeKernelSysvTransfer.
From CppL Require Import NativeKernelSysvArrival NativeKernelSysvTargets.
Import ListNotations.
Local Open Scope Z_scope.

Inductive direct_exit :=
| TakenOverflow (pc : Z) (v : cpu)
| StoredExit (pc : Z) (out : bank) (tr : transfer).

Definition store_exit tls target v :=
  match store_at target v, registers_after_store target v with
  | Some (out,pc),Some saved =>
      match run_epilogue pc tls out saved with
      | Some tr => Some (StoredExit pc out tr)
      | None => None
      end
  | _,_ => None
  end.

Definition replay_direct tls ip u :=
  match branch_at ip u with
  | Some (v,target) =>
      if ofl v then Some (TakenOverflow target v)
      else store_exit tls target v
  | None => None
  end.

Theorem exit_store_exact : forall tls target v pc out tr,
  store_exit tls target v = Some (StoredExit pc out tr) <->
  store_at target v = Some (out,pc) /\
  exists saved, registers_after_store target v = Some saved /\ run_epilogue pc tls out saved = Some tr.
Proof.
  intros. unfold store_exit. split.
  - destruct (store_at target v) as [[m ip]|];[|discriminate].
    destruct (registers_after_store target v) as [r|];[|discriminate].
    destruct (run_epilogue ip tls m r) as [ret|] eqn:E;[|discriminate].
    injection 1 as -> -> ->. split;[reflexivity|now exists r].
  - intros (A & r & B & C). now rewrite A,B,C.
Qed.

Theorem store_never_overflows : forall tls target v pc t,
  store_exit tls target v <> Some (TakenOverflow pc t).
Proof.
  intros. unfold store_exit.
  destruct (store_at target v) as [[m ip]|], (registers_after_store target v) as [r|];
    try discriminate. destruct (run_epilogue ip tls m r);discriminate.
Qed.

Theorem direct_overflow_exact : forall tls ip u pc v,
  replay_direct tls ip u = Some (TakenOverflow pc v) <->
  branch_at ip u = Some (v,pc) /\ ofl v = true.
Proof.
  intros. unfold replay_direct. split.
  - destruct (branch_at ip u) as [[t target]|];[|discriminate].
    destruct (ofl t) eqn:E.
    + injection 1 as -> ->. auto.
    + intro H. exfalso. exact (store_never_overflows _ _ _ _ _ H).
  - intros [A B]. now rewrite A,B.
Qed.

Theorem direct_store_exact : forall tls ip u pc out tr,
  replay_direct tls ip u = Some (StoredExit pc out tr) <->
  exists v target, branch_at ip u = Some (v,target) /\ ofl v = false /\
    store_exit tls target v = Some (StoredExit pc out tr).
Proof.
  intros. unfold replay_direct. split.
  - destruct (branch_at ip u) as [[t target]|];[|discriminate].
    destruct (ofl t) eqn:E;[discriminate|]. intro H. exists t,target. auto.
  - intros (v & target & A & B & C). now rewrite A,B.
Qed.
