From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxRepresentation
  NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideMemory NativeWideInputs
  NativeX86Copy NativeX86Empty NativeX86Result NativeX86Image NativeX86Traversal.
From CppL Require Import NativeKernelWalkDecode.
Import ListNotations.
Local Open Scope Z_scope.

(* The traversal reads the table and writes registers. Only ZF is
   consumed between branches. At each PLT32 call expose the target,
   register file and return offset before any callee effects. *)
Inductive table_symbol := InsertSymbol | RemoveSymbol.
Inductive walk_state :=
| AtInstruction (pc : Z) (r : bank) (zf : bool)
| BeforeCall (symbol : table_symbol) (ret : Z) (r : bank).

Definition table_relocation pc :=
  if pc =? 112 then Some InsertSymbol
  else if pc =? 158 then Some RemoveSymbol else None.

Definition walk_effect (m : bank) pc (r : bank) zf i width :=
  let next := offset pc width in
  match i with
  | CopyReg src dst => Some (AtInstruction next (put r dst (r src)) zf)
  | LoadLink reg disp dst =>
      Some (AtInstruction next (put r dst (m (offset (r reg) disp))) zf)
  | ZeroReg dst => Some (AtInstruction next (put r dst 0) true)
  | TestReg src => Some (AtInstruction next r (r src =? 0))
  | MergeWords src dst => let v := Z.lor (r dst) (r src) in
      Some (AtInstruction next (put r dst v) (v =? 0))
  | CompareLink reg disp src =>
      Some (AtInstruction next r (r src =? m (offset (r reg) disp)))
  | ShortIf test disp =>
      Some (AtInstruction (if Bool.eqb zf test then offset next disp else next) r zf)
  | ShortJump disp => Some (AtInstruction (offset next disp) r zf)
  | Padding => Some (AtInstruction next r zf)
  | RelocatedCall =>
      match table_relocation pc with
      | Some sym => Some (BeforeCall sym next r)
      | None => None
      end
  end.

Definition walk_step m st :=
  match st with
  | BeforeCall _ _ _ => None
  | AtInstruction pc r zf =>
      match walk_decode pc with
      | Some (i,width) => walk_effect m pc r zf i width
      | None => None
      end
  end.

Fixpoint walk_steps m (n : nat) st :=
  match n with
  | O => Some st
  | S k => match walk_step m st with
           | Some next => walk_steps m k next
           | None => None
           end
  end.

Theorem table_relocation_exact : forall pc sym,
  table_relocation pc = Some sym <->
  (pc = 112 /\ sym = InsertSymbol) \/ (pc = 158 /\ sym = RemoveSymbol).
Proof.
  intros. unfold table_relocation. destruct (Z.eqb_spec pc 112);[|destruct (Z.eqb_spec pc 158)];
    intuition congruence.
Qed.

Theorem walk_add : forall m n k st,
  walk_steps m (n+k) st =
  match walk_steps m n st with Some u => walk_steps m k u | None => None end.
Proof.
  intros m n. induction n;[reflexivity|]. intros. cbn [Nat.add walk_steps].
  destruct (walk_step m st);[apply IHn|reflexivity].
Qed.

Theorem walk_join : forall m n k st mid last,
  walk_steps m n st = Some mid -> walk_steps m k mid = Some last ->
  walk_steps m (n+k) st = Some last.
Proof. intros. rewrite walk_add,H. exact H0. Qed.

Theorem walk_split : forall m n k st last, walk_steps m (n+k) st = Some last ->
  exists mid, walk_steps m n st = Some mid /\ walk_steps m k mid = Some last.
Proof.
  intros * E. rewrite walk_add in E. destruct (walk_steps m n st) as [mid|];[|discriminate E].
  exists mid. exact (conj eq_refl E).
Qed.

Theorem call_stops_walk : forall m n st sym ret r k,
  walk_steps m n st = Some (BeforeCall sym ret r) ->
  walk_steps m (n+S k) st = None.
Proof. intros. rewrite walk_add,H. reflexivity. Qed.

Theorem walk_cannot_skip_failure : forall m n k st,
  walk_steps m n st = None -> walk_steps m (n+k) st = None.
Proof. intros. rewrite walk_add,H. reflexivity. Qed.
