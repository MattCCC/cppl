(* A platform answers a storage request with a Boolean. Here the
   allocator also proposes a byte address at the point of the request.
   Check the entire interval, including alignment and the last byte,
   against both owners before giving the answer to the captured code. *)
From Stdlib Require Import List Sorting.Sorted ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeKernelProgram NativeKernelFrameBuffer
  NativeKernelOrderedTable NativeKernelOrderedTableEqual NativeKernelOrderedTableRotate
  NativeKernelOrderedTableRemovePure NativeKernelOrderedTableRemoveErase
  NativeKernelOrderedTableStorage NativeKernelOrderedTableInsert NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory NativeKernelOrderedTableKeys
  NativeKernelOrderedTableSurvivors NativeKernelOrderedTableBorrow NativeKernelSubscriptRows NativeKernelSubscriptStep NativeKernelSubscriptBorrow
  NativeKernelSubscriptWrite NativeKernelSubscriptReplay NativeKernelSubscriptPlacement NativeWideSource
  NativeCxxMaps NativeKernelOrderedTableOutside.
Import ListNotations.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


Definition allocation_policy (E : platform) (deny : nat -> nat -> request -> bool) : platform :=
  {| object_size := object_size E; object_alignment := object_alignment E;
     row_size := row_size E; row_alignment := row_alignment E;
     shared_size := shared_size E; shared_alignment := shared_alignment E;
     max_size := max_size E; text_limit := text_limit E; inline_text := inline_text E;
     spare := spare E; NativeCxxPlatform.grown := NativeCxxPlatform.grown E;
     buffer := buffer E; turn := turn E;
     refuses := deny;
     object_positive := object_positive E; object_aligned := object_aligned E;
     object_multiple := object_multiple E; object_bounded := object_bounded E;
     row_positive := row_positive E; row_aligned := row_aligned E; row_holds := row_holds E;
     shared_positive := shared_positive E; shared_aligned := shared_aligned E;
     max_size_bytes := max_size_bytes E; max_size_distance := max_size_distance E;
     max_size_largest := max_size_largest E; text_limit_bytes := text_limit_bytes E;
     inline_text_fits := inline_text_fits E;
     spare_natural := spare_natural E |}.


Definition candidate (r : request) (p : Z) := Block p (bytes r).

Definition separate (x y : block) :=
  ((base x + extent x <=? base y) || (base y + extent y <=? base x))%Z.

Definition available E tk tv live p :=
  let r := node_request E in
  ((node_members E tk tv <=? bytes r) &&
   (0 <=? p) && (p + bytes r <=? size_max + 1) &&
   (p mod aligned r =? 0) && forallb (separate (candidate r p)) live)%Z.

(* This policy is used only during the index-key subscript. Its only
   allocating operation is the Node request. Preserve external refusals. *)
Definition node_allocator E tk tv live (address : nat -> Z) :=
  allocation_policy E (fun j i r => orb (refuses E j i r)
    (negb (available E tk tv live (address j)))).

Lemma lay_between : forall bs from x,
  laid from bs -> (from <= base x)%Z -> (0 <= extent x <= difference_max)%Z ->
  (base x + extent x <= size_max + 1)%Z ->
  Forall (fun y => separate x y = true) bs ->
  exists cs, Permutation (x :: bs) cs /\ laid from cs.
Proof.
  induction bs as [|y ys IH]; intros from x L Lo Size Hi Apart.
  - exists [x]. split; [constructor; constructor|]. exact (conj Lo (conj Size Hi)).
  - destruct L as [B [S Tail]]. apply Forall_cons_iff in Apart as [Gap Rest].
    unfold separate in Gap. apply Bool.orb_true_iff in Gap as [Before|After].
    + apply Z.leb_le in Before. exists (x :: y :: ys).
      split; [apply Permutation_refl|]. exact (conj Lo (conj Size (conj Before (conj S Tail)))).
    + apply Z.leb_le in After.
      destruct (IH _ _ Tail After Size Hi Rest) as [cs [P Placed]].
      exists (y :: cs). split; [eapply Permutation_trans; [apply perm_swap|now apply perm_skip]|].
      exact (conj B (conj S Placed)).
Qed.

Lemma available_fits : forall E tk tv f ids p,
  resident E tk tv f ids -> available E tk tv (map f ids) p = true ->
  fits_node E tk tv f ids (candidate (node_request E) p) /\
  (aligned (node_request E) | p)%Z.
Proof.
  intros E tk tv f ids p [[bs [P L]] _] Valid.
  unfold available in Valid. repeat rewrite Bool.andb_true_iff in Valid.
  destruct Valid as [[[[Bytes Lo] Hi] Align] Gaps].
  apply Z.leb_le in Bytes, Lo, Hi. apply Z.eqb_eq in Align.
  split.
  - split; [|exact Bytes].
    assert (G : Forall (fun y => separate (candidate (node_request E) p) y = true) bs).
    { apply (Permutation_Forall P). now rewrite Forall_forall, <- forallb_forall. }
    assert (Size : (0 <= bytes (node_request E) <= difference_max)%Z).
    { split; [pose proof (node_bytes E tk tv); lia|apply object_bounded]. }
    destruct (lay_between bs 0%Z (candidate (node_request E) p) L Lo Size Hi G) as [cs [Q L']].
    exists cs. split; [eapply Permutation_trans; [apply perm_skip; exact P|exact Q]|exact L'].
  - apply Z.mod_divide; [|exact Align].
    destruct (object_aligned E (RClass s_node)) as [a [A Eq]].
    cbn [node_request aligned]. rewrite Eq. apply Z.pow_nonzero; lia.
Qed.

Lemma allocated_node : forall E tk tv f ids address n b,
  resident E tk tv f ids ->
  node_grant (node_allocator E tk tv (map f ids) address) n b ->
  exists j, n <= j < b /\ serve E j 0 [Object (RClass s_node)] = None /\
    fits_node E tk tv f ids (candidate (node_request E) (address j)) /\
    (aligned (node_request E) | address j)%Z.
Proof.
  intros E tk tv f ids address n b Live [j [Time Grant]].
  exists j. split; [exact Time|].
  cbn [serve demand_of bytes node_allocator allocation_policy object_size object_alignment refuses] in Grant |- *.
  rewrite (proj2 (Z.ltb_ge _ _) (object_bounded E (RClass s_node))) in Grant |- *.
  destruct (refuses E j 0 _) eqn:Decision; [discriminate|].
  destruct (available E tk tv (map f ids) (address j)) eqn:Valid; [|discriminate].
  split; [reflexivity|now apply available_fits].
Qed.
