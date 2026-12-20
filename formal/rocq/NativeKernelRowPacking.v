From Stdlib Require Import List Bool Arith ZArith Lia Permutation.
From CppL Require Import NativeCxxPlatform NativeCxxMaps NativeCxxValue NativeCxxMachine NativeCxxRepresentation
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelOwnerStorage
  NativeKernelImageSlices NativeKernelRowSplice NativeKernelImageSplice
  NativeKernelRowFrame NativeKernelSubscriptAllocation NativeKernelImageClearance
  NativeKernelSubscriptReplay NativeKernelOrderedTableStorage NativeKernelNodeSearch
  NativeKernelRowAllocation NativeKernelRowSearch NativeKernelNodePacking NativeKernelFirstRow.
Import ListNotations.

Local Open Scope Z_scope.

Section Plan.
Variable E : platform.
Variables k t : rty.

Lemma room_for_row : forall b bs p,
  row_available E k t (b :: bs) p = true <->
  row_available E k t bs p = true /\ separate (node_at E p) b = true.
Proof.
  intros. unfold row_available, available, node_at. cbn [forallb].
  rewrite !andb_true_iff. tauto.
Qed.

(* Only the rows have uniform size. The reserved child blocks and all
   other live allocation sizes can be arbitrary. *)
Fixpoint row_space bs (n : nat) : Prop :=
  match n with
  | O => True
  | S m => exists p, row_available E k t bs p = true /\ row_space (node_at E p :: bs) m
  end.

Lemma row_space_weaken : forall n xs ys,
  (forall p, row_available E k t xs p = true -> row_available E k t ys p = true) ->
  row_space xs n -> row_space ys n.
Proof.
  induction n as [|n IH]; intros xs ys More Plan; [exact I|].
  destruct Plan as (p & P & Rest). exists p. split; [exact (More p P)|].
  eapply IH; [|exact Rest]. intros q Q. apply room_for_row in Q as [A B].
  apply room_for_row. exact (conj (More _ A) B).
Qed.

Lemma earliest_exchange : forall bs q p, first_row_at E k t bs q ->
  row_available E k t bs p = true -> separate (node_at E q) (node_at E p) = false ->
  forall r, row_available E k t (node_at E p :: bs) r = true ->
    row_available E k t (node_at E q :: bs) r = true.
Proof.
  intros bs q p [_ Least] P Conflict r R.
  apply room_for_row in R as [Good Gap]. apply room_for_row. split; [exact Good|].
  pose proof (Least p P). pose proof (Least r Good).
  unfold separate, node_at, candidate in Conflict, Gap |- *.
  cbn [base extent] in Conflict, Gap |- *.
  apply orb_false_iff in Conflict as [Cross _]. apply Z.leb_gt in Cross.
  apply orb_true_iff in Gap as [Before|After]; apply orb_true_iff.
  - apply Z.leb_le in Before. lia.
  - apply Z.leb_le in After. right. apply Z.leb_le. lia.
Qed.

Theorem earliest_capacity : forall n bs q,
  first_row_at E k t bs q ->
  (row_space bs (S n) <-> row_space (node_at E q :: bs) n).
Proof.
  intros n bs q First. split; [|intro Plan; exists q; exact (conj (proj1 First) Plan)].
  revert bs q First. induction n as [|n IH]; intros bs q First Plan; [exact I|].
  destruct Plan as (p & P & Rest).
  destruct (separate (node_at E q) (node_at E p)) eqn:Gap.
  - exists p. split.
    + apply room_for_row. split; [exact P|now rewrite gap_symmetric].
    + assert (Still : first_row_at E k t (node_at E p :: bs) q).
      { split; [apply room_for_row; exact (conj (proj1 First) Gap)|].
        intros r R. apply room_for_row in R. exact (proj2 First r (proj1 R)). }
      eapply row_space_weaken; [|exact (IH _ _ Still Rest)].
      intros r R. rewrite !room_for_row in R |- *. tauto.
  - exact (row_space_weaken _ _ _ (earliest_exchange _ _ _ First P Gap) Rest).
Qed.

Fixpoint allocate_rows bs (n : nat) : option (list Z) :=
  match n with
  | O => Some []
  | S m => match first_row E k t bs with
           | Some p => option_map (cons p) (allocate_rows (node_at E p :: bs) m)
           | None => None
           end
  end.

Fixpoint row_plan bs (ps : list Z) :=
  match ps with
  | [] => True
  | p :: rest => first_row_at E k t bs p /\ row_plan (node_at E p :: bs) rest
  end.

Theorem row_plan_exact : forall n bs ps, allocate_rows bs n = Some ps <->
  length ps = n /\ row_plan bs ps.
Proof.
  induction n as [|n IH]; intros bs [|p ps]; cbn [allocate_rows length row_plan].
  - split; auto.
  - split; [discriminate|intros [H _]; discriminate].
  - destruct (first_row E k t bs) as [q|]; [destruct (allocate_rows _ _)|];
      split; try discriminate; intros [H _]; discriminate.
  - split.
    + destruct (first_row E k t bs) as [q|] eqn:First; [|discriminate].
      destruct (allocate_rows _ _) as [xs|] eqn:Rest; [|discriminate].
      intros H. injection H as -> ->. apply IH in Rest as [Len Plan].
      rewrite Len. split; [reflexivity|]. split; [now apply first_row_iff|exact Plan].
    + intros [Len [First Plan]]. injection Len as Len. apply first_row_iff in First.
      rewrite First, (proj2 (IH _ _) (conj Len Plan)). reflexivity.
Qed.

Theorem row_capacity_exact : forall n bs,
  row_space bs n <-> exists ps, allocate_rows bs n = Some ps.
Proof.
  induction n as [|n IH]; intros bs.
  - split; [intros; now exists []|intros; exact I].
  - cbn [allocate_rows]. pose proof (first_row_exact E k t bs) as First.
    destruct (first_row E k t bs) as [p|].
    + rewrite (earliest_capacity _ _ _ First), IH. split.
      * intros [ps Plan]. rewrite Plan. now exists (p::ps).
      * intros [ps Run]. destruct (allocate_rows _ _) as [xs|]; [now exists xs|discriminate].
    + split; [intros [p [P _]]; now rewrite First in P|intros [? H]; discriminate].
Qed.

Theorem row_capacity_exhausted : forall n bs,
  allocate_rows bs n = None <-> ~ row_space bs n.
Proof.
  intros. rewrite row_capacity_exact. destruct (allocate_rows bs n) as [ps|].
  - split; [discriminate|intro H; exfalso; apply H; now exists ps].
  - split; [intros _ [? H]; discriminate|reflexivity].
Qed.

Theorem row_plan_permutation : forall n xs ys, Permutation xs ys ->
  allocate_rows xs n = allocate_rows ys n.
Proof.
  induction n as [|n IH]; intros xs ys P; [reflexivity|]. cbn [allocate_rows].
  rewrite (first_row_order _ _ _ _ _ P).
  destruct (first_row E k t ys) as [p|]; [|reflexivity].
  now rewrite (IH _ _ (perm_skip (node_at E p) P)).
Qed.
End Plan.
