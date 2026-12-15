(* RFC 0031: a genuinely proved, structural soundness property for the ghost
   transition relation.  No ghost step can introduce a chunk belonging to a
   region absent from the source chunks.  This does NOT establish lifetime,
   overlapping-permission, provenance, source coverage, kernel discharge or
   complete memory safety.  These remain separate open proof obligations. *)
From Stdlib Require Import List ZArith.
From CppL Require Import Resource ResourceRules ResourcePermissionSound.
Import ListNotations.

Definition region_origin (before after : list chunk) : Prop :=
  forall c, In c after ->
    exists old, In old before /\ region_of old = region_of c.

Lemma region_origin_refl : forall chunks, region_origin chunks chunks.
Proof.
  intros chunks c InC. exists c. split; [exact InC|reflexivity].
Qed.

Lemma single_replacement_origin : forall pre old post new,
  (forall c, In c new -> region_of c = region_of old) ->
  region_origin (pre ++ old :: post) ((pre ++ post) ++ new).
Proof.
  intros pre old post new New c InC.
  apply in_app_iff in InC as [Existing|Added].
  - apply in_app_iff in Existing as [Before|After].
    + exists c. split; [apply in_or_app; left; exact Before|reflexivity].
    + exists c. split; [apply in_or_app; right; simpl; right; exact After|reflexivity].
  - exists old. split.
    + apply in_or_app. right. simpl. left. reflexivity.
    + symmetry. now apply New.
Qed.

Lemma two_replacements_origin : forall pre a mid b post new,
  (forall c, In c new -> region_of c = region_of a \/ region_of c = region_of b) ->
  region_origin (pre ++ a :: mid ++ b :: post) ((pre ++ mid ++ post) ++ new).
Proof.
  intros pre a mid b post new New c InC.
  apply in_app_iff in InC as [Existing|Added].
  - apply in_app_iff in Existing as [Before|After].
    + exists c. split; [apply in_or_app; left; exact Before|reflexivity].
    + apply in_app_iff in After as [Middle|End].
      * exists c. split.
        -- apply in_or_app. right. simpl. right. apply in_or_app. left. exact Middle.
        -- reflexivity.
      * exists c. split.
        -- apply in_or_app. right. simpl. right.
           apply in_or_app. right. simpl. right. exact End.
        -- reflexivity.
  - destruct (New _ Added) as [A|B].
    + exists a. split.
      * apply in_or_app. right. simpl. left. reflexivity.
      * symmetry. exact A.
    + exists b. split.
      * apply in_or_app. right. simpl. right.
        apply in_or_app. right. simpl. left. reflexivity.
      * symmetry. exact B.
Qed.

Theorem ghost_transition_region_origin : forall g before after,
  ghost_transition g before after ->
  region_origin (rs_chunks before) (rs_chunks after).
Proof.
  intros g before after Step.
  destruct Step as
    [s pre c post boundary Eq
    |s pre low mid high post v Eq R G A P S
    |s pre high mid low post v Eq R G A P S
    |s pre c post left right Eq Split
    |s pre a mid b post joined Eq FP ST V Sum Joined
    |s pre b mid a post joined Eq FP ST V Sum Joined
    |s pre c post Eq Initialized
    |s pre c post Eq
    |s pre t post Eq
    |s pre g post Eq
    |s pre c post v Eq].
  - cbn [rs_chunks with_chunks]. rewrite Eq.
    apply single_replacement_origin.
    intros x InX. simpl in InX. destruct InX as [<- | [<- | []]]; reflexivity.
  - cbn [rs_chunks with_chunks]. rewrite Eq.
    apply two_replacements_origin.
    intros x InX. simpl in InX. destruct InX as [<- | []]. left. reflexivity.
  - cbn [rs_chunks with_chunks]. rewrite Eq.
    apply two_replacements_origin.
    intros x InX. simpl in InX. destruct InX as [<- | []]. right. reflexivity.
  - cbn [rs_chunks with_chunks]. rewrite Eq.
    apply single_replacement_origin.
    intros x InX. simpl in InX. destruct InX as [<- | [<- | []]].
    + unfold split_chunk in Split.
      destruct (frac_half (ch_perm c)) as [half|] eqn:Halved; [|discriminate].
      inversion Split; subst left right. reflexivity.
    + unfold split_chunk in Split.
      destruct (frac_half (ch_perm c)) as [half|] eqn:Halved; [|discriminate].
      inversion Split; subst left right. reflexivity.
  - cbn [rs_chunks with_chunks]. rewrite Eq.
    apply two_replacements_origin.
    intros x InX. simpl in InX. destruct InX as [<- | []]. left.
    rewrite Joined. reflexivity.
  - cbn [rs_chunks with_chunks]. rewrite Eq.
    apply two_replacements_origin.
    intros x InX. simpl in InX. destruct InX as [<- | []]. right.
    rewrite Joined. reflexivity.
  - cbn [rs_chunks with_chunks]. rewrite Eq.
    apply single_replacement_origin.
    intros x InX. simpl in InX. destruct InX as [<- | []]. reflexivity.
  - cbn [rs_chunks with_chunks]. rewrite Eq.
    rewrite <- (app_nil_r (pre ++ post)).
    apply single_replacement_origin.
    intros x InX. contradiction.
  - cbn [rs_chunks with_releases]. apply region_origin_refl.
  - cbn [rs_chunks with_guarded]. apply region_origin_refl.
  - cbn [rs_chunks with_chunks]. rewrite Eq.
    apply single_replacement_origin.
    intros x InX. simpl in InX. destruct InX as [<- | []]. reflexivity.
Qed.

Lemma region_origin_trans : forall a b c,
  region_origin a b -> region_origin b c -> region_origin a c.
Proof.
  intros a b c AB BC x InC.
  destruct (BC _ InC) as [y [InB Y]].
  destruct (AB _ InB) as [z [InA Z]].
  exists z. split; [exact InA|]. rewrite Z. exact Y.
Qed.

Theorem ghost_trace_region_origin : forall trace before after,
  ghost_trace trace before after ->
  region_origin (rs_chunks before) (rs_chunks after).
Proof.
  intros trace before after H.
  induction H as [s | op ops s middle after Step Rest IH].
  - apply region_origin_refl.
  - eapply region_origin_trans; [eapply ghost_transition_region_origin; exact Step|exact IH].
Qed.

(* Regression examples show that the transition relation accepts the same
   end-append shape as the native SplitPermission/DropChunk operations. *)
Example split_whole_appends_two_halves :
  ghost_transition (GSplitPerm 0) (with_chunks empty_state [test_chunk])
    (with_chunks empty_state
      [with_permission test_chunk {| fnum := 1%Z; fexp := 1 |};
       with_permission test_chunk {| fnum := 1%Z; fexp := 1 |}]).
Proof.
  apply (GhostSplitPermission (with_chunks empty_state [test_chunk]) [] test_chunk []
    (with_permission test_chunk {| fnum := 1%Z; fexp := 1 |})
    (with_permission test_chunk {| fnum := 1%Z; fexp := 1 |})).
  - reflexivity.
  - vm_compute. reflexivity.
Qed.

Example drop_chunk_removes_last_chunk :
  ghost_transition (GDropChunk 0) (with_chunks empty_state [test_chunk]) empty_state.
Proof.
  apply (GhostDropChunk (with_chunks empty_state [test_chunk]) [] test_chunk []).
  reflexivity.
Qed.
