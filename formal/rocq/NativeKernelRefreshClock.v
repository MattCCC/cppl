From Stdlib Require Import ZArith List String Bool Arith Lia Sorting Permutation.
From CppL Require Import NativeOrderedTable NativeOrderedBalance.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeCxxLogic NativeCxxDepth NativeCxxHeap NativeCxxHeapLogic NativeCxxHeapDepth
  NativeKernelFrameBuffer NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableRotateRight NativeKernelOrderedTableBalance NativeKernelOrderedTableRebalance
  NativeKernelOrderedTableHeights NativeKernelOrderedTableInsert.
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
#[local] Arguments dereference_heap : simpl never.

#[local] Arguments depth : simpl never.
#[local] Arguments owner_of : simpl never.
#[local] Arguments refreshed : simpl never.
#[local] Arguments forwarding : simpl never.
#[local] Arguments class_templates : simpl never.
#[local] Arguments blank : simpl never.

#[local] Arguments deleting : simpl never.

Theorem refresh_clock : forall refuse tk tv less, steady less -> forall M n c g k v l r p h,
  lookup c M = Some (Cell g (node k v l r p h)) -> heighted M l -> heighted M r ->
  (0 <= depth l < 2 ^ 31 - 1)%Z -> (0 <= depth r < 2 ^ 31 - 1)%Z -> below n M ->
  wp (table_run refuse tk tv less tb_refresh [RLoc (at_cell c)])
     (fun s _ => memory s = put c (node k v l r p (refreshed l r)) M /\ next s = S (S n)) (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less St M n c g k v l r p h L Nl Nr Dl Dr B.
  assert (Cn : c < n) by exact (lookup_below _ _ _ _ B L).
  table_enter_as tb_refresh refresh_fn. cbn. tstep.
  eapply wp_mono; [exact (height_root_spec refuse tk tv less St M n (member (at_cell c) s_left) l
    ltac:(rewrite (fetch_field _ _ _ _ _ _ L); reflexivity) Nl ltac:(lia)) | | intros ? ? []].
  intros s0 r0 [-> ->]. tstep.
  assert (F1 : fetch ((n, Cell 0 (VInt (KI 32) (depth l))) :: M) (member (at_cell c) s_right) = Some (owner_of r))
    by (rewrite fetch_cons_other by (cbn; lia); rewrite (fetch_field _ _ _ _ _ _ L); reflexivity).
  eapply wp_mono; [exact (height_root_spec refuse tk tv less St _ (S n) (member (at_cell c) s_right) r F1
    (heighted_cons _ _ _ _ Nr B) ltac:(lia)) | | intros ? ? []].
  intros s0 r0 [-> ->]. tstep.
  tstep.
  destruct (Z.ltb_spec (depth r) (depth l)) as [Gt|Le]; cbn; tstep.
  all: eapply wp_arith_ints; [eapply arith_exact; [exact (eq_refl (Some (KI 32))) | apply in_range; cbn; lia | apply in_range; cbn; lia
    | reflexivity | apply in_range; cbn -[Z.add]; lia | discriminate] | exact I |].
  all: match goal with |- context [VInt (KI 32) (1 + ?d)%Z] => remember (1 + d)%Z as z eqn:Hz end.
  all: tstep.
  all: eapply wp_hassign_int; [rewrite !fetch_cons_other by (cbn; lia); rewrite (fetch_field _ _ _ _ _ _ L); reflexivity
    | apply in_range; cbn -[Z.add]; lia
    | apply assign_cons_other; [apply assign_cons_other; [eapply assign_field; [exact L | apply node_height_set] | cbn; lia] | cbn; lia] |].
  all: tstep; try (cbn [popping memory next]; split; [reflexivity|]; split; [reflexivity|]; tstep).
  all: split; [|reflexivity]. all: rewrite (update_put _ _ _ _ _ L); unfold node; repeat f_equal; subst z; unfold refreshed; lia.
Qed.
