(* The part of the final stack below the original clock is a suffix
   of the initial stack of roots. New cells form a separate prefix. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeCxxFrames NativeCxxOperands NativeKernelCallerLifetime NativeKernelCallerHistory.
From CppL Require Import NativeKernelCallerInstruction NativeKernelCallerReplay.
From CppL Require Import NativeKernelCallerStackEffect NativeKernelCallerGenerations.
From CppL Require Import NativeKernelStackOwners NativeKernelSubtractionInputs.
Import ListNotations.
Local Open Scope nat_scope.

Definition old_part clock (M : heap) := filter (fun e => fst e <? clock) M.
Definition new_part clock (M : heap) := filter (fun e => clock <=? fst e) M.
Definition old_keys clock (keys : list nat) := filter (fun a => a <? clock) keys.
Definition key_suffix (xs ys : list nat) := exists removed, xs = removed ++ ys.

Lemma key_suffix_trans : forall xs ys zs,
  key_suffix xs ys -> key_suffix ys zs -> key_suffix xs zs.
Proof. intros * [left ->] [right ->]. exists (left ++ right). now rewrite app_assoc. Qed.

Theorem old_part_keys : forall clock M, map fst (old_part clock M) = old_keys clock (map fst M).
Proof.
  intros clock M. unfold old_part,old_keys. induction M as [|[a c] M IH];[reflexivity|].
  cbn [map filter fst]. destruct (a <? clock); cbn [map];now rewrite IH.
Qed.

Lemma stacked_member : forall M n a c, stacked n M -> In (a,c) M -> a < n.
Proof.
  induction M as [|[b d] M IH];intros n a c Live Hit;[contradiction|].
  destruct Live as [Bound Tail]. destruct Hit as [Eq|Later].
  - injection Eq as -> ->. exact Bound.
  - specialize (IH _ _ _ Tail Later). lia.
Qed.

Theorem old_part_complete : forall clock M, stacked clock M ->
  old_part clock M = M /\ new_part clock M = [].
Proof.
  intros clock M. induction M as [|[a c] M IH];intros Live; [now split|].
  destruct Live as [Lt Tail]. specialize (IH (stacked_later _ _ _ Tail (Nat.lt_le_incl _ _ Lt))).
  unfold old_part,new_part in *. cbn [filter fst].
  rewrite (proj2 (Nat.ltb_lt _ _) Lt),(proj2 (Nat.leb_gt _ _) Lt). now rewrite (proj1 IH),(proj2 IH).
Qed.

Theorem boundary_partition : forall M n, stacked n M ->
  forall clock, M = new_part clock M ++ old_part clock M.
Proof.
  induction M as [|[a c] M IH];intros n Live clock;[reflexivity|].
  destruct Live as [Lt Tail]. destruct (lt_dec a clock) as [Below|High].
  - assert (All : stacked clock ((a,c)::M)) by now split.
    destruct (old_part_complete _ _ All) as [A B]. now rewrite A,B.
  - specialize (IH _ Tail clock). unfold old_part,new_part in *. cbn [filter fst].
    rewrite (proj2 (Nat.ltb_ge a clock) ltac:(lia)),(proj2 (Nat.leb_le clock a) ltac:(lia)).
    cbn [app]. now f_equal.
Qed.

Theorem new_part_lower : forall clock M,
  Forall (fun e => clock <= fst e) (new_part clock M).
Proof.
  intros. apply Forall_forall. intros x Hit. apply filter_In in Hit as [_ Bound].
  now apply Nat.leb_le.
Qed.

Theorem old_part_upper : forall clock M,
  Forall (fun e => fst e < clock) (old_part clock M).
Proof.
  intros. apply Forall_forall. intros x Hit. apply filter_In in Hit as [_ Bound].
  now apply Nat.ltb_lt.
Qed.

Theorem shape_step_suffix : forall n keys op m result clock,
  clock <= n -> shape_step (keys,n) op = Some (result,m) ->
  n <= m /\ key_suffix (old_keys clock keys) (old_keys clock result).
Proof.
  intros n keys [v|a|b p v|E ds reply] m result clock Le Step.
  - injection Step as <- <-. split;[lia|]. unfold old_keys. cbn [filter].
    rewrite (proj2 (Nat.ltb_ge _ _) Le). now exists [].
  - destruct keys as [|key tail];[discriminate|]. cbn [shape_step] in Step.
    destruct (Nat.eqb a key); [|discriminate]. injection Step as <- <-.
    split;[lia|]. unfold old_keys. cbn [filter].
    destruct (key <? clock); [now exists [key]|now exists []].
  - injection Step as <- <-. split;[lia|now exists []].
  - injection Step as <- <-. split;[lia|now exists []].
Qed.

Theorem shape_suffix : forall ops keys n result m clock, clock <= n ->
  replay_shape (keys,n) ops = Some (result,m) ->
  key_suffix (old_keys clock keys) (old_keys clock result).
Proof.
  induction ops as [|op rest IH];intros * Le Run.
  - injection Run as <- <-. now exists [].
  - cbn [replay_shape] in Run. destruct (shape_step (keys,n) op) as [[middle j]|] eqn:Step;
      [|discriminate].
    destruct (shape_step_suffix _ _ _ _ _ _ Le Step) as [Tick Suffix].
    exact (key_suffix_trans _ _ _ Suffix (IH middle j result m clock ltac:(lia) Run)).
Qed.

Theorem history_suffix : forall s t, live s -> history s t ->
  key_suffix (map fst (memory s)) (map fst (old_part (next s) (memory t))).
Proof.
  intros * Live Past. apply replay_caller_exact in Past as [ops Run].
  pose proof (replay_shape_sound _ _ _ Run) as Shape. unfold caller_shape in Shape.
  pose proof (shape_suffix _ _ _ _ _ _ (le_n _) Shape) as Suffix.
  rewrite <- !old_part_keys in Suffix.
  now rewrite (proj1 (old_part_complete _ _ Live)) in Suffix.
Qed.
