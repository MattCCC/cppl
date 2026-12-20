From Stdlib Require Import List Bool Arith ZArith Lia Permutation.
From CppL Require Import NativeCxxPlatform NativeCxxMaps NativeCxxValue NativeCxxMachine NativeCxxRepresentation
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelOwnerStorage
  NativeKernelImageSlices NativeKernelRowSplice NativeKernelImageSplice
  NativeKernelRowFrame NativeKernelSubscriptAllocation NativeKernelImageClearance
  NativeKernelSubscriptReplay NativeKernelOrderedTableStorage NativeKernelNodeSearch
  NativeKernelRowAllocation NativeKernelRowSearch NativeKernelNodePacking.
Import ListNotations.

Local Open Scope Z_scope.

Definition first_row E k t bs :=
  option_map (lower_start (row_available E k t bs) (row_starts E k t bs))
    (seek_row E k t bs).

Definition first_row_at E k t bs q :=
  row_available E k t bs q = true /\
  forall p, row_available E k t bs p = true -> q <= p.

Theorem first_row_exact : forall E k t bs,
  match first_row E k t bs with
  | None => forall p, row_available E k t bs p = false
  | Some q => first_row_at E k t bs q
  end.
Proof.
  intros. unfold first_row. destruct (seek_row E k t bs) as [p|] eqn:S.
  - cbn [option_map]. pose proof (seek_row_sound _ _ _ _ _ S) as P.
    destruct (lower_spec _ (row_starts E k t bs) _ P) as [Q [_ Least]].
    split; [exact Q|]. intros x X.
    destruct (row_start_suffices _ _ _ _ _ X) as [y [Y [Le Valid]]].
    specialize (Least y Y Valid). lia.
  - exact (proj1 (seek_row_exhausted _ _ _ _) S).
Qed.

Theorem first_row_iff : forall E k t bs p,
  first_row E k t bs = Some p <-> first_row_at E k t bs p.
Proof.
  intros. pose proof (first_row_exact E k t bs) as H.
  destruct (first_row E k t bs) as [q|].
  - split; [intros Eq; injection Eq as <-; exact H|].
    intros [P Min]. destruct H as [Q Least]. specialize (Min q Q). specialize (Least p P).
    f_equal. lia.
  - split; [discriminate|]. intros [P _]. now rewrite H in P.
Qed.

Lemma first_row_none : forall E k t bs, first_row E k t bs = None <-> seek_row E k t bs = None.
Proof. intros. unfold first_row. destruct (seek_row E k t bs); cbn [option_map]; split; congruence. Qed.

Lemma row_permutation : forall E k t bs cs p,
  Permutation bs cs -> (row_available E k t bs p = true <-> row_available E k t cs p = true).
Proof.
  intros * P. rewrite !row_placement, !forallb_forall.
  split; intros [M [Sz [L [H [A G]]]]]; repeat split; try assumption; intros b B; apply G.
  - eapply Permutation_in; [symmetry; exact P|exact B].
  - eapply Permutation_in; [exact P|exact B].
Qed.

Theorem first_row_order : forall E k t bs cs,
  Permutation bs cs -> first_row E k t bs = first_row E k t cs.
Proof.
  intros * P. destruct (first_row E k t bs) as [q|] eqn:F; symmetry.
  - apply first_row_iff in F as [Q Min]. apply first_row_iff. split.
    + now apply (proj1 (row_permutation _ _ _ _ _ _ P)).
    + intros p A. apply Min. now apply (proj2 (row_permutation _ _ _ _ _ _ P)).
  - rewrite first_row_none, seek_row_exhausted in *.
    intro p. destruct (row_available E k t cs p) eqn:C; [|reflexivity].
    apply (proj2 (row_permutation _ _ _ _ _ _ P)) in C. now rewrite F in C.
Qed.

Theorem first_row_monotone : forall E k t bs cs p q,
  incl bs cs -> first_row E k t bs = Some p -> first_row E k t cs = Some q -> p <= q.
Proof.
  intros * I P Q. apply first_row_iff in P as [_ Min]. apply first_row_iff in Q as [A _].
  apply Min. rewrite row_placement, forallb_forall in *.
  destruct A as [M [Sz [L [H [D G]]]]]. repeat split; try assumption.
  intros b B. apply G, I, B.
Qed.
