(* detail::OrderedTable's rotate_right from its source, against the right rotation of the node tree. *)

From Stdlib Require Import ZArith List String Bool Arith Lia Sorting.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeCxxLogic NativeCxxDepth NativeCxxHeap NativeCxxHeapLogic NativeCxxHeapDepth
  NativeKernelFrameBuffer NativeKernelOrderedTable NativeKernelOrderedTableRotate.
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
#[local] Arguments allocate : simpl never.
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
#[local] Arguments function_named : simpl never.
#[local] Arguments class_of : simpl never.
#[local] Arguments hmethod : simpl never.
#[local] Arguments dereference_heap : simpl never.

#[local] Arguments depth : simpl never.
#[local] Arguments owner_of : simpl never.
#[local] Arguments deleting : simpl never.
#[local] Arguments refreshed : simpl never.

(* rotate_right(root): the left child takes the node's place; only the holder and the moved nodes change. *)
Theorem rotate_right_spec : forall refuse tk tv less, steady less -> forall M n cq gq cc pre post f p A x kx vx hx B y ky vy hy C,
  lookup cq M = Some (Cell gq (holder cc pre post f (owner y))) -> apart f pre ->
  nodes_in M p (Branch (Branch A x kx vx hx B) y ky vy hy C) ->
  NoDup (cq :: cells (Branch (Branch A x kx vx hx B) y ky vy hy C)) -> below n M ->
  (0 <= depth A < 2 ^ 30)%Z -> (0 <= depth B < 2 ^ 30)%Z -> (0 <= depth C < 2 ^ 30)%Z ->
  wp (table_run refuse tk tv less tb_rotate_right [RLoc (member (at_cell cq) f)])
     (fun s r => map fst (memory s) = map fst M /\ touches (cq :: y :: x :: tops B) M (memory s) /\
        lookup cq (memory s) = Some (Cell gq (holder cc pre post f (owner x))) /\
        nodes_in (memory s) p (hrotate_right (Branch (Branch A x kx vx hx B) y ky vy hy C)) /\ n <= next s)
     (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less St M n cq gq cc pre post f p A x kx vx hx B y ky vy hy C Lq Ap N ND B0 DA DB DC.
  cbn in DA, DB, DC.
 
  destruct N as [[gy Ly] [[[gx Lx] [NA NB]] NC]]. nodup_split.
  assert (Xn : x < n) by exact (lookup_below _ _ _ _ B0 Lx). assert (Yn : y < n) by exact (lookup_below _ _ _ _ B0 Ly).
  assert (Qn : cq < n) by exact (lookup_below _ _ _ _ B0 Lq).
  assert (Dqx : cq <> x) by nd. assert (Dqy : cq <> y) by nd. assert (Dxy : x <> y) by nd.
  destruct B as [|bl b kb vb hb br]; [| destruct NB as [[gb Lb] [Nbl Nbr]]; nodup_split].
  1: pose (X := [cq; y; x]).
  2: assert (Bn : b < n) by exact (lookup_below _ _ _ _ B0 Lb); assert (Dbx : b <> x) by nd; assert (Dby : b <> y) by nd;
     assert (Dbq : b <> cq) by nd; pose (X := [cq; y; x; b]).
  all: table_enter_as tb_rotate_right rotate_right_fn; cbn; tstep.
  all: idtac; [> eapply wp_mono; [eapply (refresh_spec refuse tk tv less St _ _ y _ ky vy Leaf C (Some x)) | |]
   | eapply wp_mono; [eapply (refresh_spec refuse tk tv less St _ _ y _ ky vy (Branch bl b kb vb hb br) C (Some x)) | |]].
  all: ob X.
  all: match goal with H : memory ?t = _ |- _ => destruct t as [Mt nt]; cbn [memory next] in *; subst Mt end.
  all: tstep.
  all: idtac; [> eapply wp_mono; [eapply (refresh_spec refuse tk tv less St _ _ x _ kx vx A (Branch Leaf y ky vy (refreshed Leaf C) C) p) | |]
   | eapply wp_mono; [eapply (refresh_spec refuse tk tv less St _ _ x _ kx vx A
       (Branch (Branch bl b kb vb hb br) y ky vy (refreshed (Branch bl b kb vb hb br) C) C) p) | |]].
  all: ob X.
  all: match goal with H : memory ?t = _ |- _ => destruct t as [Mt' nt']; cbn [memory next] in *; subst Mt' end.
  all: tstep.
  all: cbn [memory next].
  all: split; [rewrite !map_fst_put; reflexivity|].
  all: split; [intros c Cx; cbn [In tops] in Cx; look; reflexivity|].
  all: split; [look; reflexivity|].
  all: split; [|lia].
  all: cbn [hrotate_right nodes_in].
  all: repeat match goal with |- _ /\ _ => split end.
  all: first [ exact I | eexists; look; reflexivity
             | eapply (frame_nodes _ _ _ _ _ X); [eassumption | exact B0 | unfold X; outside_tac
               | unfold X; intros ? ? ?; cbn [In] in *; look; reflexivity] ].
Qed.

