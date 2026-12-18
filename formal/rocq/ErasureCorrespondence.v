(* SPEC: ERASE-002, ERASE-005, ERASE-011, ERASE-017, ERASE-018.
   A declarative decomposition of BOTH byte streams. Each gap is accounted
   for byte by byte, including the final one. Each replacement consumes the
   specified input interval exactly once, in order, even when its size changes. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From CppL Require Import RefinementWire CompilationErasure ErasureUnit.
Import ListNotations CompilationErasure ErasureUnit.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module ErasureCorrespondence.

Lemma count_append : forall a b, line_count (a ++ b) = line_count a + line_count b.
Proof. intros. unfold line_count. now rewrite filter_app, length_app. Qed.

Lemma segment_columns : forall es ds pos xs c,
  column_from c (erase_segment es ds pos xs) = column_from c xs.
Proof.
  intros es ds pos xs. revert pos. induction xs as [|x xs IH]; intros pos c; [reflexivity|].
  cbn [erase_segment column_from].
  rewrite (N.eqb_sym (erase_byte _ _ _ _)), erased_byte_newline, (N.eqb_sym x). apply IH.
Qed.

Definition visible x := negb (existsb (N.eqb x) [32%N;9%N;13%N;10%N]).
Definition aligned (sc rc : nat) xs := sc = rc \/ rest_of_line_blank xs = true.

Lemma visible_column : forall xs i x sc rc,
  aligned sc rc xs -> nth_error xs i = Some x -> visible x = true ->
  column_from sc (firstn i xs) = column_from rc (firstn i xs).
Proof.
  intros xs i. revert xs. induction i as [|i IH]; intros [|y ys] x sc rc A At V;
    try discriminate At; destruct A as [->|B]; try reflexivity.
  - inversion At; subst y. unfold visible in V.
    change ((if N.eqb x 10%N then true else
      existsb (N.eqb x) [32%N;9%N;13%N] && rest_of_line_blank ys) = true) in B.
    cbn [existsb] in V,B.
    destruct (N.eqb x 10%N), (N.eqb x 32%N), (N.eqb x 9%N), (N.eqb x 13%N);
      discriminate.
  - cbn [firstn column_from]. destruct (N.eqb y 10%N) eqn:E; [reflexivity|].
    change ((if N.eqb y 10%N then true else
      existsb (N.eqb y) [32%N;9%N;13%N] && rest_of_line_blank ys) = true) in B.
    rewrite E in B. apply andb_true_iff in B as [_ R].
    eapply IH; [right; exact R|exact At|exact V].
Qed.

Definition region es ds pos (xs ys : list byte) :=
  length ys = length xs /\
  (forall i x, nth_error xs i = Some x ->
    nth_error ys i = Some (erase_byte es ds (pos+i) x)) /\
  (forall i, line_count (firstn i ys) = line_count (firstn i xs) /\
    forall c, column_from c (firstn i ys) = column_from c (firstn i xs)).

Lemma segment_region : forall es ds pos xs,
  region es ds pos xs (erase_segment es ds pos xs).
Proof.
  intros es ds pos xs. split; [apply segment_length|]. split.
  - revert pos. induction xs as [|y ys IH]; intros pos [|i] x At; try discriminate At.
    + inversion At; subst. now rewrite Nat.add_0_r.
    + cbn [erase_segment nth_error]. replace (pos + S i) with (S pos + i) by lia.
      now apply IH.
  - intro i.
    assert (Prefix : firstn i (erase_segment es ds pos xs) = erase_segment es ds pos (firstn i xs)).
    { revert i pos. induction xs as [|x xs IH]; intros [|n] pos; try reflexivity.
      cbn [firstn erase_segment]. now rewrite IH. }
    unfold byte in *. rewrite Prefix. split; [apply segment_preserves_lines|apply segment_columns].
Qed.

(* The exact line of each intersected directive, including its terminating
   newline. Two identical directives on different lines have separate duties. *)
Definition keeps_directive original l d :=
  let written := original_chunk original (replaced l) in
  let offset := start d - start (replaced l) in
  let before := firstn offset written in
  let line := firstn (S (size d)) (skipn offset written) in
  start (replaced l) <= start d /\ 0 < line_count before /\
  0 < size d /\ offset + size d < length written /\ column_from 0 before = 0 /\
  exists tail, line_start (line_count before) (replacement l) = Some tail /\
    last line 0%N = 10%N /\ firstn (S (size d)) tail = line.

Lemma directives_exact : forall original ds l,
  lowering_directives original ds l = true ->
  forall d, In d ds -> overlap (replaced l) d = true -> keeps_directive original l d.
Proof.
  intros original ds l E d I O. unfold lowering_directives in E.
  apply forallb_forall with (x:=d) in E; [|apply filter_In; auto].
  apply andb_true_iff in E as [S D]. apply Nat.leb_le in S.
  unfold directive_at_line in D. repeat rewrite andb_true_iff in D.
  destruct D as [[[[A B] C] F] G]. apply Nat.ltb_lt in A,B,C. apply Nat.eqb_eq in F.
  unfold keeps_directive. repeat split; try assumption.
  destruct (line_start _ _) as [tail|] eqn:T in G; [|discriminate].
  apply andb_true_iff in G as [N L]. apply N.eqb_eq in N. apply byte_equal_sound in L.
  exists tail. auto.
Qed.

Inductive projects es ds original :
    nat -> nat -> nat -> list byte -> list lowering -> list byte -> Prop :=
| LastRegion : forall pos sc rc xs ys,
    region es ds pos xs ys -> projects es ds original pos sc rc xs [] ys
| NextRegion : forall pos sc rc gap kept written l xs ls ys,
    region es ds pos gap kept ->
    pos + length gap = start (replaced l) ->
    length written = size (replaced l) ->
    line_count written = line_count (replacement l) ->
    (forall d, In d ds -> overlap (replaced l) d = true -> keeps_directive original l d) ->
    aligned (column_from sc (gap ++ written)) (column_from rc (kept ++ replacement l)) xs ->
    projects es ds original (finish (replaced l))
      (column_from sc (gap ++ written)) (column_from rc (kept ++ replacement l)) xs ls ys ->
    projects es ds original pos sc rc (gap ++ written ++ xs) (l::ls) (kept ++ replacement l ++ ys).

Lemma transform_projects : forall es ds original ls pos sc rc xs ys,
  transform es ds original pos sc rc xs ls = Some ys ->
  projects es ds original pos sc rc xs ls ys.
Proof.
  intros es ds original ls. induction ls as [|l ls IH]; intros pos sc rc xs ys E.
  - inversion E; subst. constructor. apply segment_region.
  - cbn [transform] in E.
    destruct (_ && _ && _ && _ && _) eqn:G in E; [|discriminate].
    repeat rewrite andb_true_iff in G. destruct G as [[[[A B] C] D] F].
    apply Nat.leb_le in A,B. apply Nat.eqb_eq in C.
    apply orb_true_iff in F. rewrite Nat.eqb_eq in F.
    unfold RefinementWire.bind in E.
    destruct (transform _ _ _ _ _ _ _ _) as [tail|] eqn:R in E; [|discriminate].
    inversion E; subst ys.
    set (n := start (replaced l) - pos) in *.
    assert (X : xs = firstn n xs ++ firstn (size (replaced l)) (skipn n xs) ++
                      skipn (n + size (replaced l)) xs).
    { rewrite Nat.add_comm, <- skipn_skipn, !firstn_skipn. reflexivity. }
    rewrite X at 1. apply NextRegion.
    + apply segment_region.
    + rewrite length_firstn. unfold n in *. lia.
    + rewrite length_firstn, length_skipn. lia.
    + exact C.
    + now apply directives_exact.
    + exact F.
    + now apply IH.
Qed.

Theorem checked_projection : forall p xs ys,
  check p xs ys = true ->
  projects (proof_spans p) (directive_spans p) xs 0 0 0 xs (lowerings p) ys.
Proof.
  intros p xs ys E. apply check_exact in E as [R [_ V]].
  unfold render in R. rewrite V in R. now apply transform_projects.
Qed.
Definition located es ds pos sc rc xs ys i x :=
  exists j, nth_error ys j = Some (erase_byte es ds (pos+i) x) /\
    line_count (firstn j ys) = line_count (firstn i xs) /\
    (visible x = true -> column_from rc (firstn j ys) = column_from sc (firstn i xs)).

Lemma prefix_inside : forall (a b : list byte) i,
  i < length a -> firstn i (a ++ b) = firstn i a.
Proof.
  intros. rewrite firstn_app. replace (i - length a) with 0 by lia.
  cbn [firstn]. apply app_nil_r.
Qed.

Lemma region_whole_lines : forall es ds pos xs ys,
  region es ds pos xs ys -> line_count ys = line_count xs.
Proof.
  intros es ds pos xs ys [L [_ P]]. specialize (P (length xs)).
  rewrite firstn_all2 in P by lia. now rewrite firstn_all in P.
Qed.

Theorem projected_locations : forall es ds original pos sc rc xs ls ys,
  projects es ds original pos sc rc xs ls ys -> aligned sc rc xs ->
  forall i x, nth_error xs i = Some x ->
  (forall l, In l ls -> contains (replaced l) (pos+i) = false) ->
  located es ds pos sc rc xs ys i x.
Proof.
  intros es ds original pos sc rc xs ls ys H.
  induction H as [pos sc rc xs ys [L [At P]]|
    pos sc rc gap kept written l xs ls ys G Offset Size Lines D A R IH];
    intros Align i x N Outside.
  - exists i. split; [now apply At|]. destruct (P i) as [B C].
    split; [exact B|]. intro V. rewrite C. symmetry. eapply visible_column; eauto.
  - pose proof (region_whole_lines _ _ _ _ _ G) as Count.
    destruct G as [L [At P]].
    destruct (lt_dec i (length gap)) as [B|B].
    + exists i. rewrite nth_error_app1 by lia. split.
      * apply At. now rewrite nth_error_app1 in N by lia.
      * rewrite !prefix_inside by lia. destruct (P i) as [E C].
        split; [exact E|]. intro V. rewrite C. symmetry.
        pose proof (visible_column _ _ _ _ _ Align N V) as Same.
        now rewrite prefix_inside in Same by lia.
    + assert (After : length gap + length written <= i).
      { pose proof (Outside l (or_introl eq_refl)) as O.
        destruct (le_dec (length gap + length written) i); [assumption|].
        assert (InL : contains (replaced l) (pos+i) = true).
        { apply contains_exact. unfold finish. lia. }
        congruence. }
      set (k := i - (length gap + length written)).
      assert (Index : i = length (gap ++ written) + k) by (rewrite length_app; unfold k; lia).
      rewrite app_assoc, Index, nth_error_app2 in N by lia.
      replace (length (gap ++ written) + k - length (gap ++ written)) with k in N by lia.
      assert (Offset' : finish (replaced l) + k = pos + i) by (unfold finish,k; lia).
      destruct (IH A k x N) as [j [E [F C]]].
      { intros other Member. rewrite Offset'. apply Outside. now right. }
      exists (length (kept ++ replacement l) + j).
      rewrite !app_assoc, nth_error_app2, <- Offset' by lia.
      replace (length (kept ++ replacement l) + j - length (kept ++ replacement l)) with j by lia.
      split; [exact E|].
      rewrite Index, !firstn_app_2, !count_append, Count, Lines. unfold byte in *. rewrite F.
      split; [reflexivity|]. rewrite !column_append in C. rewrite !column_append. exact C.
Qed.

(* A proof byte is blanked even when a preceding alias changed the byte
   offset. Runtime bytes and directives retain their value and location. *)
Theorem checked_locations : forall p xs ys i x,
  check p xs ys = true -> nth_error xs i = Some x ->
  (forall l, In l (lowerings p) -> contains (replaced l) i = false) ->
  located (proof_spans p) (directive_spans p) 0 0 0 xs ys i x.
Proof.
  intros p xs ys i x E N O. eapply projected_locations; [exact (checked_projection _ _ _ E)|left; reflexivity|exact N|exact O].
Qed.

Lemma lowered_exact : forall xs ds rs remaining ls,
  lower_all xs ds rs remaining = Some ls ->
  Forall2 (fun r l => lower xs ds rs r = Some l) remaining ls.
Proof.
  intros xs ds rs remaining. induction remaining as [|r rest IH]; intros ls E.
  - inversion E. constructor.
  - cbn [lower_all RefinementWire.bind] in E.
    destruct (lower xs ds rs r) as [l|] eqn:L; [|discriminate].
    destruct (lower_all xs ds rs rest) as [tail|]; [|discriminate].
    inversion E; subst. constructor; [exact L|now apply IH].
Qed.

Theorem unit_projection : forall path d, check_unit path d = true ->
  exists xs ys p rs,
    decode_unit path d = Some (xs,ys,p,rs) /\
    Forall2 (fun r l => lower xs (directive_spans p) rs r = Some l) rs (lowerings p) /\
    plan_valid (length xs) p = true /\ line_count xs = line_count ys /\
    projects (proof_spans p) (directive_spans p) xs 0 0 0 xs (lowerings p) ys.
Proof.
  intros path d E. unfold check_unit in E.
  destruct (decode_unit path d) as [[[[xs ys] p] rs]|] eqn:U; [|discriminate].
  apply andb_true_iff in E as [E _].
  pose proof (checked_projection _ _ _ E) as P.
  apply check_exact in E as [_ [L V]]. exists xs,ys,p,rs.
  split; [reflexivity|]. split; [|auto].
  unfold decode_unit in U.
  destruct (read_unit path d) as [[[[[a b] es] ds] recipes]|]; [|discriminate].
  unfold assemble,RefinementWire.bind in U.
  destruct (lower_all _ _ _ _) as [ls|] eqn:Lower in U; [|discriminate].
  inversion U; subst. now apply lowered_exact.
Qed.
End ErasureCorrespondence.
