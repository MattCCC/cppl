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
From CppL Require Import NativeKernelSysvReplayEntry.
Import ListNotations.
Local Open Scope Z_scope.

Inductive dispatch_stage :=
| CloneCut (at_pc : Z) (c : frame)
| CloneExit (tr : transfer) (w : bank)
| TableBranch (at_pc : Z) (u : cpu).

Definition resume_branch tr w :=
  match tr with
  | GuardFailure _ => Some (CloneExit tr w)
  | Back pc t =>
      if pc =? 44 then
        match branch_at pc (Cpu t (pack (view w)) false false) with
        | Some (u,target) => Some (TableBranch target u)
        | None => None
        end
      else Some (CloneExit tr w)
  end.

Definition resume_clone tls pc c :=
  if pc =? 352 then
    match clone_return pc tls c with
    | Some (tr,w) => resume_branch tr w
    | None => None
    end
  else Some (CloneCut pc c).

Definition replay_dispatch tls entry :=
  match start_clone tls entry with
  | Some (c,pc) => resume_clone tls pc c
  | None => None
  end.

Local Opaque start_clone branch_at clone_return call_trace_at.

Theorem resume_branch_back : forall tr w pc u,
  resume_branch tr w = Some (TableBranch pc u) <->
  exists t, tr = Back 44 t /\ branch_at 44 (Cpu t (pack (view w)) false false) = Some (u,pc).
Proof.
  intros [guard|ip r] w pc u.
  - split;[discriminate|intros (t & E & _);discriminate].
  - unfold resume_branch. destruct (Z.eqb_spec ip 44) as [->|Other].
    + destruct (branch_at 44 _) as [[v target]|] eqn:Step.
      * split.
        -- injection 1 as A B. subst. exists r;auto.
        -- intros (t & E & H). injection E as <-. rewrite Step in H. injection H as -> ->. reflexivity.
      * split;[discriminate|]. intros (t & E & H). injection E as <-. rewrite Step in H. discriminate.
    + split;[discriminate|]. intros (t & E & _). congruence.
Qed.

Theorem resume_clone_table : forall tls ip c pc u,
  resume_clone tls ip c = Some (TableBranch pc u) <->
  ip = 352 /\ exists t w, clone_return 352 tls c = Some (Back 44 t,w) /\
    branch_at 44 (Cpu t (pack (view w)) false false) = Some (u,pc).
Proof.
  intros. unfold resume_clone. destruct (Z.eqb_spec ip 352) as [->|Other];[|split;[discriminate|tauto]].
  destruct (clone_return 352 tls c) as [[tr w]|].
  - rewrite resume_branch_back. split.
    + intros (t & -> & Step). split;[reflexivity|]. exists t,w. exact (conj eq_refl Step).
    + intros (_ & t & bytes & E & Step). injection E as -> ->. exists t. exact (conj eq_refl Step).
  - split;[discriminate|]. intros (_ & t & w & E & _). discriminate.
Qed.

Theorem replay_dispatch_exact : forall s x y dst tls m r pc u,
  replay_dispatch tls (caller_frame s x y dst m r) = Some (TableBranch pc u) <->
  dispatch_from s x y dst tls m r u pc.
Proof.
  intros. split.
  - unfold replay_dispatch. destruct (start_clone tls _) as [[c ip]|] eqn:S;[|discriminate].
    intros H. apply resume_clone_table in H as (-> & t & w & K & B).
    exists t,w. split;[|exact B].
    apply (proj2 (replay_call_trace s x y dst tls m r t w)).
    exists c. exact (conj S K).
  - intros (t & w & H & B). apply (proj1 (replay_call_trace s x y dst tls m r t w)) in H as (c & S & K).
    unfold replay_dispatch. rewrite S. apply resume_clone_table.
    split;[reflexivity|]. exists t,w. exact (conj K B).
Qed.
