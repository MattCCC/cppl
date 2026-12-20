From Stdlib Require Import ZArith String List Bool Arith Lia Sorting Permutation.
From CppL Require Import NativeOrderedTable NativeOrderedBalance.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeCxxLogic NativeCxxDepth NativeCxxHeap NativeCxxHeapLogic NativeCxxHeapDepth
  NativeKernelFrameBuffer NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableRotateRight NativeKernelOrderedTableBalance NativeKernelOrderedTableRebalance
  NativeKernelOrderedTableHeights NativeKernelOrderedTableInsert.
From CppL Require Import NativeKernelOrderedTableCopy NativeKernelLinearState
  NativeKernelSubscriptAllocation NativeKernelSubtractSchedule.
From CppL Require Import NativeKernelScalarCloneNode NativeKernelCloneCalls.
From CppL Require Import NativeKernelMeasuredClone NativeKernelSubtractCopy
  NativeKernelSubscriptOperands NativeKernelOrderedTableHistory NativeKernelPlacedSubtract.
From CppL Require Import NativeKernelCloneSchedule.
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

#[local] Arguments cloned : simpl never.
#[local] Arguments copy_denied : simpl never.


#[local] Arguments stopped_clone : simpl never.
#[local] Arguments completed_clone : simpl never.
#[local] Arguments node_count : simpl never.
#[local] Arguments copy_constructed : simpl never.

Theorem measured_table_copy : forall refuse tk tv less, steady less -> forall M n b u dom ltb,
  table_holds dom ltb M b u -> below n M -> copyable tk tv u -> shallow_tree u ->
  wp (table_run refuse tk tv less tb_copy_construct [RLoc (at_cell b)])
     (fun s r => copy_constructed M u n s r /\ clone_calls refuse (S n) (next s) (node_count u) /\
       completed_clone refuse u (S n) (next s))
     (fun s e => memory s = M /\ copy_denied refuse (S n) (next s) (node_count u) e /\
       stopped_clone refuse u (S n) (next s) e)
     (State M n).
Proof.
  intros refuse tk tv less St M n b u dom ltb Hb B0 Cp Small.
  destruct Hb as [[gb Lb] Nu NDu _ _ Bu]. destruct (balanced_parts _ Bu) as [HSu _].
  assert (Du : (depth u < 2 ^ 31)%Z) by (pose proof (depth_word _ Bu); lia).
  assert (Bn : b < n) by exact (lookup_below _ _ _ _ B0 Lb).
  pose proof (fun c (I : In c (cells u)) => nodes_cells_below _ _ _ _ _ Nu B0 I) as Cb.
  table_enter_as tb_copy_construct copy_construct_fn. cbn. cstep.
  eapply wp_mono; [eapply (measured_clone_spec _ _ _ _ St u _ (S n) (member (at_cell b) s_root) None None);
    [ rewrite fetch_cons_other by (cbn; lia); rewrite (fetch_field _ _ _ _ _ _ Lb); reflexivity
    | apply nodes_in_cons_out; [exact Nu | intro I; specialize (Cb _ I); lia]
    | apply below_cons; [eapply below_le; [exact B0 | lia] | lia] | exact HSu | exact Du | exact Cp | exact Small ]
    | intros [M3 n3] r3 Post | intros [M3 n3] e3 Exc ].
  2: { destruct Exc as [EM3 [_ Fu]]. cbn [memory next] in EM3 |- *. subst M3. cbn [popping memory next].
       split; [reflexivity|]. exact (conj eq_refl Fu). }
  destruct Post as [Paid [Done Post]]. cbn [next] in Paid,Done.
  destruct Post as [Hn3 [Bs3 [u' [L [-> [Cu' [EM3 [SpL [NDu' [Fu' Nu']]]]]]]]]]. cbn [memory next] in *. subst M3.
  cbn [app] in *. rewrite owner_owned. cstep. apply wp_hinto_owner. cbn. cstep.
  rewrite <- (owner_owned u').
  assert (Iu' : forall c, In c (cells u') -> S n <= c).
  { intros c I. apply (Permutation_in _ (Permutation_sym (preorder_cells u'))) in I. rewrite Forall_forall in Fu'. exact (Fu' c I). }
  apply nodes_in_uncons in Nu'; [| intro I; specialize (Iu' _ I); lia].
  split;[|exact (conj Paid Done)].
  unfold copy_constructed. cbn [memory next]. split; [lia|]. split; [exact (below_tail _ _ _ _ Bs3)|].
  exists u', L. split; [reflexivity|]. split; [exact Cu'|]. split; [reflexivity|]. split; [exact SpL|]. split; [exact NDu'|].
  split; [|exact Nu']. eapply Forall_impl; [|exact Fu']. cbv beta. intros c I. lia.
Qed.

Theorem measured_copy_local : forall E M n a t R,
  table_holds index_domain index_less M a t -> below n M ->
  rows t = enc_terms R -> rows_fit R ->
  wp (copy_local E a)
    (fun s r => copy_constructed M t n s r /\ clone_calls E (S n) (next s) (length R) /\
      completed_clone E t (S n) (next s))
    (fun s e => memory s = M /\ copy_denied E (S n) (next s) (length R) e /\
      stopped_clone E t (S n) (next s) e)
    (State M n).
Proof.
  intros * Table Bound Rows Fit. rewrite <- (copied_count _ _ Rows).
  exact (measured_table_copy E _ _ _ index_steady _ _ _ _ _ _ Table Bound
    (scalar_copyable _ _ Rows Fit) (shallow_terms _ _ Rows)).
Qed.

Theorem measured_failure : forall E M n a t R,
  table_holds index_domain index_less M a t -> below n M ->
  rows t = enc_terms R -> rows_fit R ->
  forall s e, ends (copy_local E a) (State M n) (Raised s e) ->
    memory s = M /\ copy_denied E (S n) (next s) (length R) e /\
    stopped_clone E t (S n) (next s) e.
Proof.
  intros * Table Bound Rows Fit s e [start Raise].
  destruct (measured_copy_local E _ _ _ _ _ Table Bound Rows Fit) as (o & [base End] & Post).
  specialize (Raise (base+start) ltac:(lia)). specialize (End (base+start) ltac:(lia)).
  rewrite Raise in End. injection End as <-. exact Post.
Qed.
