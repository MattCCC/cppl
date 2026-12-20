From Stdlib Require Import ZArith String List Bool Arith Lia Sorting Permutation.
From CppL Require Import NativeOrderedTable NativeOrderedBalance.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeCxxLogic NativeCxxDepth NativeCxxHeap NativeCxxHeapLogic NativeCxxHeapDepth
  NativeKernelFrameBuffer NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableRotateRight NativeKernelOrderedTableBalance NativeKernelOrderedTableRebalance
  NativeKernelOrderedTableHeights NativeKernelOrderedTableInsert.
From CppL Require Import NativeKernelOrderedTableCopy NativeKernelLinearState
  NativeKernelSubscriptAllocation NativeKernelSubtractSchedule.
From CppL Require Import NativeCxxPlatform NativeKernelScalarCloneNode.
Import ListNotations.
Local Open Scope exec_scope.


(* The successful prefix of a source clone. Calls are indexed by
   their entry clock, strictly before a possible failed service. *)
Inductive clone_calls (E : platform) : nat -> nat -> nat -> Prop :=
| NoCalls : forall first limit, first <= limit -> clone_calls E first limit 0
| AddCall : forall first j limit count,
    first <= j -> serves_node E j = None ->
    clone_calls E (S j) limit count -> clone_calls E first limit (S count).

Definition copy_denied E first limit count e :=
  exists paid j, paid < count /\ clone_calls E first j paid /\
    j < limit /\ serves_node E j = Some e.

Theorem clone_window : forall E first limit count,
  clone_calls E first limit count -> first + count <= limit.
Proof. intros * Calls. induction Calls;lia. Qed.

Theorem extend_calls : forall E first limit count, clone_calls E first limit count ->
  forall lo hi, lo <= first -> limit <= hi -> clone_calls E lo hi count.
Proof.
  intros * Run. induction Run as [a b H|a j b k H Paid Rest IH];intros lo hi L R.
  - constructor. lia.
  - econstructor;[|exact Paid|apply IH];lia.
Qed.

Theorem join_calls : forall E first mid k, clone_calls E first mid k ->
  forall last n, clone_calls E mid last n -> clone_calls E first last (k+n).
Proof.
  intros * Start. induction Start as [a b H|a j b k H Paid Rest IH];intros last n More.
  - exact (extend_calls _ _ _ _ More _ _ H (le_n _)).
  - cbn [Nat.add]. econstructor;[exact H|exact Paid|exact (IH _ _ More)].
Qed.

Lemma denied_class : forall E first limit count e, copy_denied E first limit count e ->
  only_allocation e /\ first < limit /\ 0 < count.
Proof.
  intros * (paid & j & Less & Calls & Time & Bad).
  pose proof (clone_window _ _ _ _ Calls).
  split;[exact (serve_kind _ _ _ _ _ Bad)|lia].
Qed.

Theorem denied_here : forall E first j limit count e,
  first <= j -> j < limit -> serves_node E j = Some e -> copy_denied E first limit (S count) e.
Proof.
  intros * L R Bad. exists 0,j. split;[lia|].
  exact (conj (NoCalls _ _ _ L) (conj R Bad)).
Qed.

Theorem denied_after : forall E first mid k last n e,
  clone_calls E first mid k -> copy_denied E mid last n e ->
  copy_denied E first last (k+n) e.
Proof.
  intros * Run (paid & j & Bound & Calls & Time & Bad).
  exists (k+paid),j. split;[lia|]. exact (conj (join_calls _ _ _ _ Run _ _ Calls) (conj Time Bad)).
Qed.

Lemma denial_range : forall E first limit count e,
  copy_denied E first limit count e ->
  forall lo hi n, lo <= first -> limit <= hi -> count <= n -> copy_denied E lo hi n e.
Proof.
  intros * (paid & j & Bound & Calls & Time & Bad) lo hi n Begin End Size.
  exists paid,j. split;[lia|]. split;[exact (extend_calls _ _ _ _ Calls _ _ Begin (le_n _))|].
  exact (conj (Nat.lt_le_trans _ _ _ Time End) Bad).
Qed.

Lemma first_grant : forall E first j mid, first <= j -> j < mid ->
  serves_node E j = None -> clone_calls E first mid 1.
Proof. intros * L R OK. exact (AddCall _ _ _ _ _ L OK (NoCalls _ _ _ R)). Qed.

Lemma denial_left : forall E first j left limit l r e,
  first <= j -> j < left -> serves_node E j = None ->
  copy_denied E left limit (length (cells l)) e ->
  copy_denied E first limit (S (length (cells l) + length (cells r))) e.
Proof.
  intros * L R Yes No.
  pose proof (denied_after _ _ _ _ _ _ _ (first_grant _ _ _ _ L R Yes) No) as Start.
  eapply denial_range;[exact Start|lia|lia|cbn;lia].
Qed.

Lemma denial_right : forall E first j left mid limit l r e,
  first <= j -> j < left -> serves_node E j = None ->
  clone_calls E left mid (length (cells l)) -> copy_denied E mid limit (length (cells r)) e ->
  copy_denied E first limit (S (length (cells l) + length (cells r))) e.
Proof.
  intros * L R Yes Done No.
  exact (denied_after _ _ _ _ _ _ _ (first_grant _ _ _ _ L R Yes)
    (denied_after _ _ _ _ _ _ _ Done No)).
Qed.
