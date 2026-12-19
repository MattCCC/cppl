(* A failed search constructs its end iterator after the comparison
   calls. Preserve their effect on the operation counter. *)
From Stdlib Require Import ZArith List String Bool Arith Lia Sorting.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeCxxLogic NativeCxxDepth NativeCxxHeap NativeCxxHeapLogic NativeCxxHeapDepth
  NativeKernelFrameBuffer NativeKernelOrderedTable NativeKernelOrderedTableEqual NativeKernelOrderedTableEmplace.
Import ListNotations.
Local Open Scope exec_scope.

#[local] Arguments wp : simpl never.
#[local] Arguments chain : simpl never.
#[local] Arguments ret : simpl never.
#[local] Arguments raise : simpl never.
#[local] Arguments undefined : simpl never.
#[local] Arguments load : simpl never.
#[local] Arguments peek : simpl never.
#[local] Arguments store : simpl never.
#[local] Arguments quiet : simpl never.
#[local] Arguments then_ : simpl never.
#[local] Arguments catching : simpl never.
#[local] Arguments with_cell : simpl never.
#[local] Arguments NativeCxxMachine.repeat : simpl never.
#[local] Arguments acquire : simpl never.
#[local] Arguments new_cell : simpl never.
#[local] Arguments free_cell : simpl never.
#[local] Arguments heap_run : simpl never.
#[local] Arguments binary : simpl never.
#[local] Arguments copy : simpl never.
#[local] Arguments into : simpl never.
#[local] Arguments truthy : simpl never.
#[local] Arguments local : simpl never.
#[local] Arguments htruth : simpl never.
#[local] Arguments hinto : simpl never.
#[local] Arguments put : simpl never.
#[local] Arguments drop : simpl never.
#[local] Arguments pointed : simpl never.
#[local] Arguments call_member : simpl never.
#[local] Arguments hmethod : simpl never.

(* const_iterator(n): the iterator at n. *)
Theorem iterator_clock : forall refuse tk tv less, steady less -> forall M n o,
  wp (table_run refuse tk tv less tb_iterator [RVal (VPtr o)])
     (fun s r => memory s = M /\ n <= next s /\ r = RVal (VObj s_iterator [(s_position, VPtr o)])) (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less St M n o.
  table_enter tb_iterator. cbn. go.
  apply wp_cell. cbn. go.
  eapply wp_hinto_pointer; [fetch_tac|]. cbn. go.
  eapply wp_store; [eapply assign_field; [look; reflexivity | reflexivity]|].
  rewrite update_cons_ne by lia. rewrite update_cons_eq. cbn. go. apply wp_unwinding. go. cbn. go.
  eapply wp_peek; [fetch_tac|]. go. cbn. repeat split; lia.
Qed.

(* end(): the iterator past the last row. *)
Theorem end_clock : forall refuse tk tv less, steady less -> forall M n a,
  wp (table_run refuse tk tv less tb_end [RLoc (at_cell a)])
     (fun s r => memory s = M /\ n <= next s /\ r = RVal (VObj s_iterator [(s_position, VPtr None)])) (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less St M n a.
  table_enter tb_end. cbn. go.
  eapply wp_mono; [exact (iterator_clock refuse tk tv less St M n None) | | intros ? ? []].
  intros [M1 n1] r [E [Later ->]]. cbn in E, Later. subst M1. go. try apply wp_hinto_value. cbn. go. repeat split; lia.
Qed.

Theorem begin_clock : forall refuse tk tv less, steady less -> forall M n a t dom ltb,
  table_holds dom ltb M a t -> below n M ->
  wp (table_run refuse tk tv less tb_begin [RLoc (at_cell a)])
     (fun s r => memory s = M /\ n <= next s /\ r = RVal (VObj s_iterator [(s_position, VPtr (option_map at_cell (nth_error (cells t) 0)))]))
     (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less St M n a t dom ltb H B.
  destruct (table_object _ _ _ _ _ H) as [g L].
  table_enter tb_begin. cbn. go.
  eapply wp_get; [rewrite (fetch_field _ _ _ _ _ _ L); reflexivity |]. cbn. go.
  eapply wp_mono; [exact (table_first_clock refuse tk tv less St M n t None (table_nodes _ _ _ _ _ H) B) | | intros ? ? []].
  intros [M1 n1] r [E [A ->]]. cbn in E,A. subst M1. go.
  eapply wp_mono; [exact (iterator_clock refuse tk tv less St M n1 _) | | intros ? ? []].
  intros [M2 n2] r [E [B' ->]]. cbn in E,B'. subst M2. go. apply wp_hinto_value. cbn. go.
  split; [reflexivity|]. split; [cbn [next]; lia|]. rewrite leftmost_first. reflexivity.
Qed.
