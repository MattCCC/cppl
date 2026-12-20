From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxRepresentation
  NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideMemory NativeWideInputs
  NativeX86Copy NativeX86Empty NativeX86Result NativeX86Image NativeX86Traversal.
From CppL Require Import NativeKernelWalkDecode.
From CppL Require Import NativeKernelWalkTargets NativeKernelWalkStep.
From CppL Require Import NativeKernelWalkFirst.
From CppL Require Import NativeKernelWalkErase NativeKernelWalkSibling NativeKernelWalkParent.
Import ListNotations.
Local Open Scope Z_scope.

(* When the first descent loops, the short jump targets an existing
   two-instruction root test inside the copy block. One tick here
   therefore counts a decoded transition, not necessarily one opcode. *)
Definition walk_tick m st :=
  match walk_step m st with
  | Some u => Some u
  | None =>
      match st with
      | AtInstruction pc r _ =>
          if pc =? 80 then
            match branch_at pc (Cpu r m false false) with
            | Some (u,target) => Some (AtInstruction target (regs u) (regs u 2 =? 0))
            | None => None
            end
          else None
      | BeforeCall _ _ _ => None
      end
  end.

Fixpoint ticks m (n : nat) st :=
  match n with
  | O => Some st
  | S k => match walk_tick m st with
           | Some next => ticks m k next
           | None => None
           end
  end.

Theorem tick_reentry : forall m r zf,
  walk_tick m (AtInstruction 80 r zf) =
    Some (AtInstruction (if r 2 =? 0 then 222 else 89) r (r 2 =? 0)).
Proof.
  intros. unfold walk_tick.
  assert (Miss : walk_step m (AtInstruction 80 r zf) = None) by reflexivity.
  rewrite Miss,Z.eqb_refl,decode_reentry. reflexivity.
Qed.

Theorem ticks_extend : forall m n st last,
  walk_steps m n st = Some last -> ticks m n st = Some last.
Proof.
  intros m n. induction n;[intros;exact H|].
  intros st last E. cbn [walk_steps] in E. cbn [ticks]. unfold walk_tick.
  destruct (walk_step m st) as [next|];[exact (IHn _ _ E)|discriminate E].
Qed.

Theorem ticks_add : forall m n k st, ticks m (n+k) st =
  match ticks m n st with Some u => ticks m k u | None => None end.
Proof.
  intros m n. induction n;[reflexivity|]. intros. cbn [Nat.add ticks].
  destruct (walk_tick m st);[apply IHn|reflexivity].
Qed.

Theorem ticks_join : forall m n k st mid last,
  ticks m n st = Some mid -> ticks m k mid = Some last ->
  ticks m (n+k) st = Some last.
Proof. intros. rewrite ticks_add,H. exact H0. Qed.

Theorem ticks_chain : forall m n k st mid last,
  walk_steps m n st = Some mid -> ticks m k mid = Some last ->
  ticks m (n+k) st = Some last.
Proof.
  intros * E F. exact (ticks_join _ _ _ _ _ _ (ticks_extend _ _ _ _ E) F).
Qed.

Theorem first_loop : forall m r zf, node_left m (r 2) <> 0 ->
  ticks m 5 (AtInstruction 89 r zf) = Some (AtInstruction 89 (first_regs m r) false).
Proof.
  intros * NZ. refine (ticks_chain _ 4 1 _ _ _ (first_link m r zf NZ) _).
  cbn [ticks]. rewrite tick_reentry,(proj1 (proj2 (first_regs_exact m r))),
    (proj2 (Z.eqb_neq _ _) NZ). reflexivity.
Qed.

Theorem tick_stops : forall m n st sym ret r k,
  ticks m n st = Some (BeforeCall sym ret r) ->
  ticks m (n+S k) st = None.
Proof. intros. rewrite ticks_add,H. reflexivity. Qed.
