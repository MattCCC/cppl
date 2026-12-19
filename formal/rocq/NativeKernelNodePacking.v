(* All nodes of a copied table have the same size and alignment.
   Moving a leftmost node to the earliest legal start cannot lose space.
   This yields an exact decision even on fragmented unordered heaps. *)
From Stdlib Require Import String List Sorting.Sorted ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxSemantics NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeKernelProgram NativeKernelFrameBuffer
  NativeKernelOrderedTable NativeKernelOrderedTableEqual NativeKernelOrderedTableRotate
  NativeKernelOrderedTableRemovePure NativeKernelOrderedTableRemoveErase
  NativeKernelOrderedTableStorage NativeKernelOrderedTableInsert NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory NativeKernelOrderedTableKeys
  NativeKernelOrderedTableSurvivors NativeKernelOrderedTableBorrow NativeKernelSubscriptRows NativeKernelSubscriptStep NativeKernelSubscriptBorrow
  NativeKernelSubscriptWrite NativeKernelSubscriptReplay NativeKernelSubscriptPlacement NativeWideSource
  NativeCxxMaps NativeKernelOrderedTableOutside NativeKernelSubscriptSubtract
  NativeKernelOrderedTableHeights NativeKernelOrderedTableRemoveSuccessor
  NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelLinear NativeKernelSubscriptAllocation
  NativeKernelSubscriptOperands NativeKernelOrderedTableEnd NativeKernelSubtractEntry NativeKernelSubtractSchedule NativeKernelSubtractTraversal NativeKernelSubtractLoop
  NativeKernelInterface NativeKernelSubtractExits NativeKernelSubtractDiagnostic NativeKernelSubtractReporting NativeKernelSubtractAgreement
  NativeKernelOrderedTableCopy NativeKernelSubtractCopy.
From CppL Require Import NativeKernelSubtractResources NativeKernelSubtractOutcome.
From CppL Require Import NativeKernelNodeSearch.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Open Scope Z_scope.

Definition room_for E := available E (RInt (KU 32)) (RInt (KI 128)).
Definition node_at E := candidate (node_request E).

Fixpoint lower_start (test : Z -> bool) xs (best : Z) :=
  match xs with
  | [] => best
  | x :: tail => lower_start test tail (if test x then Z.min x best else best)
  end.

Lemma lower_spec : forall test xs best, test best = true ->
  let q := lower_start test xs best in
  test q = true /\ q <= best /\ forall x, In x xs -> test x = true -> q <= x.
Proof.
  intros test xs. induction xs as [|x xs IH]; intros best Start; cbn [lower_start].
  - split; [exact Start|]. split; [lia|intros y []].
  - destruct (test x) eqn:X.
    + assert (Valid : test (Z.min x best) = true).
      { destruct (Z.min_spec x best) as [[_ ->]|[_ ->]]; assumption. }
      destruct (IH _ Valid) as (A & B & C). split; [exact A|]. split; [lia|].
      intros y [<-|H] Good; [lia|now apply C].
    + destruct (IH _ Start) as (A & B & C). split; [exact A|]. split; [exact B|].
      intros y [<-|H] Good; [congruence|now apply C].
Qed.

Definition first_gap E bs :=
  option_map (lower_start (room_for E bs) (node_starts E bs))
    (seek_node E (RInt (KU 32)) (RInt (KI 128)) bs).

Definition first_legal E bs q :=
  room_for E bs q = true /\ forall p, room_for E bs p = true -> q <= p.

Theorem first_gap_exact : forall E bs,
  match first_gap E bs with
  | None => forall p, room_for E bs p = false
  | Some q => first_legal E bs q
  end.
Proof.
  intros E bs. unfold first_gap.
  destruct (seek_node _ _ _ _) as [start|] eqn:Found.
  - destruct (lower_spec (room_for E bs) (node_starts E bs) start
      (seek_sound _ _ _ _ _ Found)) as [Good [_ Least]].
    split; [exact Good|]. intros p Valid.
    destruct (boundary_suffices _ _ _ _ _ Valid) as (q & InQ & Le & Q).
    exact (Z.le_trans _ _ _ (Least q InQ Q) Le).
  - exact (proj1 (seek_exhausted _ _ _ _) Found).
Qed.

Lemma room_cons : forall E b bs p,
  room_for E (b :: bs) p = true <->
  room_for E bs p = true /\ separate (node_at E p) b = true.
Proof.
  intros. unfold room_for, node_at, available. cbn [forallb].
  repeat rewrite Bool.andb_true_iff. tauto.
Qed.

Lemma gap_symmetric : forall a b, separate a b = separate b a.
Proof. intros. unfold separate. apply Bool.orb_comm. Qed.

Fixpoint space_for E bs (count : nat) : Prop :=
  match count with
  | O => True
  | S k => exists p, room_for E bs p = true /\ space_for E (node_at E p :: bs) k
  end.

Lemma space_weaken : forall n E xs ys,
  (forall p, room_for E xs p = true -> room_for E ys p = true) ->
  space_for E xs n -> space_for E ys n.
Proof.
  induction n as [|n IH]; intros E xs ys More Plan; [exact I|].
  destruct Plan as (p & P & Rest). exists p. split; [exact (More p P)|].
  eapply IH; [|exact Rest]. intros q Q. apply room_cons in Q as [A B].
  apply room_cons. exact (conj (More _ A) B).
Qed.

(* If p conflicts with the earliest slot q, any remaining node has
   to lie past p. Otherwise q is still the earliest slot after p. *)
Lemma exchange_overlap : forall E bs q p, first_legal E bs q ->
  room_for E bs p = true ->
  separate (node_at E q) (node_at E p) = false ->
  forall r, room_for E (node_at E p :: bs) r = true ->
    room_for E (node_at E q :: bs) r = true.
Proof.
  intros E bs q p [_ Least] P Conflict r R.
  apply room_cons in R as [Good Gap]. apply room_cons. split; [exact Good|].
  pose proof (Least p P). pose proof (Least r Good).
  unfold separate, node_at, candidate in Conflict, Gap |- *.
  cbn [base extent] in Conflict, Gap |- *.
  apply Bool.orb_false_iff in Conflict as [Cross _]. apply Z.leb_gt in Cross.
  apply Bool.orb_true_iff in Gap as [Before|After]; apply Bool.orb_true_iff.
  - apply Z.leb_le in Before. lia.
  - apply Z.leb_le in After. right. apply Z.leb_le. lia.
Qed.

Theorem first_preserves_space : forall n E bs q,
  first_legal E bs q -> space_for E bs (S n) ->
  space_for E (node_at E q :: bs) n.
Proof.
  induction n as [|n IH]; intros E bs q First Plan; [exact I|].
  destruct Plan as (p & P & Rest).
  destruct (separate (node_at E q) (node_at E p)) eqn:Gap.
  - exists p. split.
    + apply room_cons. split; [exact P|now rewrite gap_symmetric].
    + assert (Still : first_legal E (node_at E p :: bs) q).
      { split; [apply room_cons; exact (conj (proj1 First) Gap)|].
        intros r R. apply room_cons in R. exact (proj2 First r (proj1 R)). }
      eapply space_weaken; [|exact (IH _ _ _ Still Rest)].
      intros r R. rewrite !room_cons in R |- *. tauto.
  - exact (space_weaken _ _ _ _ (exchange_overlap _ _ _ _ First P Gap) Rest).
Qed.

Fixpoint place_nodes E bs (count : nat) : option (list Z) :=
  match count with
  | O => Some []
  | S k => match first_gap E bs with
           | Some p => option_map (cons p) (place_nodes E (node_at E p :: bs) k)
           | None => None
           end
  end.

Fixpoint placement E bs (ps : list Z) :=
  match ps with
  | [] => True
  | p :: rest => room_for E bs p = true /\ placement E (node_at E p :: bs) rest
  end.

Theorem place_nodes_sound : forall n E bs ps,
  place_nodes E bs n = Some ps -> length ps = n /\ placement E bs ps.
Proof.
  induction n as [|n IH]; intros E bs ps Run.
  - injection Run as <-. split; [reflexivity|exact I].
  - cbn [place_nodes] in Run. pose proof (first_gap_exact E bs) as First.
    destruct (first_gap E bs) as [p|]; [|discriminate].
    destruct (place_nodes _ _ _) as [rest|] eqn:Tail; [|discriminate].
    injection Run as <-. destruct (IH _ _ _ Tail) as [Len Plan].
    split; [cbn [length]; now rewrite Len|exact (conj (proj1 First) Plan)].
Qed.

Theorem place_nodes_complete : forall n E bs, space_for E bs n ->
  exists ps, place_nodes E bs n = Some ps.
Proof.
  induction n as [|n IH]; intros E bs Space; [now exists []|].
  cbn [place_nodes]. pose proof (first_gap_exact E bs) as First.
  destruct (first_gap E bs) as [p|].
  - destruct (IH _ _ (first_preserves_space _ _ _ _ First Space)) as [ps Run].
    rewrite Run. now exists (p :: ps).
  - destruct Space as (p & Good & _). specialize (First p). congruence.
Qed.

Lemma placed_capacity : forall E ps bs, placement E bs ps -> space_for E bs (length ps).
Proof.
  intros E ps. induction ps as [|p ps IH]; intros bs Plan; [exact I|].
  exists p. exact (conj (proj1 Plan) (IH _ (proj2 Plan))).
Qed.

Theorem no_room_exact : forall E bs n,
  place_nodes E bs n = None <-> ~ space_for E bs n.
Proof.
  intros E bs n. split.
  - intros No Space. destruct (place_nodes_complete _ _ _ Space) as [ps Found]. congruence.
  - intros No. destruct (place_nodes E bs n) as [ps|] eqn:Run; [|reflexivity].
    destruct (place_nodes_sound _ _ _ _ Run) as [Len Plan].
    exfalso. apply No. rewrite <- Len. exact (placed_capacity _ _ _ Plan).
Qed.
