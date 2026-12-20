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

(* The entry and dispatch stages use only the decoded instruction
   functions. Preserve the actual target and state at a coverage cut. *)
Definition start_clone tls entry :=
  match enter_builder tls entry with
  | Some b => enter_clone tls b
  | None => None
  end.

Definition caller_frame s x y dst m r := Frame (incoming_at s x y dst r) m.

Theorem start_clone_exact : forall tls entry c pc,
  start_clone tls entry = Some (c,pc) <->
  exists b, enter_builder tls entry = Some b /\ enter_clone tls b = Some (c,pc).
Proof.
  intros. unfold start_clone. destruct (enter_builder tls entry) as [b|].
  - split;[intro Hit;now exists b|]. intros (u & E & Hit). now injection E as <-.
  - split;[discriminate|]. intros (u & E & _). discriminate.
Qed.

Theorem replay_clone_entry : forall s x y dst tls m r, placed_arguments s x y dst ->
  start_clone tls (caller_frame s x y dst m r) =
    Some (helper_frame s x y dst m r (tls 40),if m x =? 0 then 352 else 46).
Proof. intros * P. apply start_clone_exact. destruct P. now apply helper_branch. Qed.

Theorem replay_clone_nonempty : forall s x y dst tls m r, placed_arguments s x y dst ->
  ((exists c, start_clone tls (caller_frame s x y dst m r) = Some (c,46)) <-> m x <> 0).
Proof.
  intros * P. split.
  - intros [c E] Zero. rewrite (replay_clone_entry _ _ _ _ _ _ _ P),Zero in E. discriminate.
  - intros NZ. rewrite (replay_clone_entry _ _ _ _ _ _ _ P),(proj2 (Z.eqb_neq _ _) NZ).
    eexists;reflexivity.
Qed.

Theorem replay_clone_empty : forall s x y dst tls m r, placed_arguments s x y dst ->
  ((exists c, start_clone tls (caller_frame s x y dst m r) = Some (c,352)) <-> m x = 0).
Proof.
  intros * P. split.
  - intros [c E]. rewrite (replay_clone_entry _ _ _ _ _ _ _ P) in E.
    destruct (Z.eqb_spec (m x) 0);[assumption|discriminate].
  - intros Zero. rewrite (replay_clone_entry _ _ _ _ _ _ _ P),Zero. eexists; reflexivity.
Qed.

Theorem replay_call_trace : forall s x y dst tls m r t w,
  call_trace_at s x y dst tls m r t w <->
  exists c, start_clone tls (caller_frame s x y dst m r) = Some (c,352) /\
    clone_return 352 tls c = Some (Back 44 t,w).
Proof.
  intros. split.
  - intros (b & c & B & C & T). exists c. split;[apply start_clone_exact;now exists b|exact T].
  - intros (c & H & T). apply start_clone_exact in H as (b & B & C). now exists b,c.
Qed.
