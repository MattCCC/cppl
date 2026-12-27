(* A move may remove a projection of the source. Every surviving
   projection came from that same path. The only possible change of
   view is a malformed Box becoming VMoved. *)
From Stdlib Require Import List Bool Arith ZArith.
From CppL Require Import NativeCxxValue NativeCxxMachine NativeCxxOperands NativeCxxHeapLogic
  NativeKernelEncoding NativeKernelBoxes NativeKernelSelectorReplacement NativeKernelPathReplacement
  NativeUnrBufferReview NativeUnrBufferRoots NativeUnrBufferRecovery NativeUnrBufferRepairShape.
From CppL Require NativeUnrSpecialValues NativeKernelDefine.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Module Special := NativeUnrSpecialValues.
Definition retained_view v w :=
  view v = view w \/
  (exists fs, v = VObj C_Box fs /\ subject v = false /\ w = VMoved).

Lemma move_head : forall v, retained_view v (moved_from v).
Proof.
  intros v. destruct v; try (left; reflexivity).
  rewrite Special.moved_object. destruct (Pos.eqb c s_pair) eqn:Pair.
  - apply Pos.eqb_eq in Pair. subst c. left. reflexivity.
  - destruct (subject (VObj c fields)) eqn:Test.
    + left. unfold view. now rewrite Test.
    + right. exists fields. split; [|now split].
      unfold subject,valid_subject,plain_subject in Test.
      destruct (Pos.eqb c C_Box) eqn:C; [apply Pos.eqb_eq in C; now subst|discriminate].
Qed.

Lemma moved_field : forall f fs,
  field_get f (Special.moved_members fs) = option_map moved_from (field_get f fs).
Proof.
  intros f fs. induction fs as [|[g x] fs IH]; [reflexivity|].
  cbn [Special.moved_members field_get]. destruct (Pos.eqb f g); [reflexivity|exact IH].
Qed.

Lemma move_child : forall st v w, step_get st (moved_from v) = Some w ->
  exists x, step_get st v = Some x /\ w = moved_from x.
Proof.
  intros * Get. destruct v; try solve [destruct st; discriminate].
  - rewrite Special.moved_object in Get. destruct (Pos.eqb c s_pair); destruct st; try discriminate.
    cbn [step_get] in Get |- *. rewrite moved_field in Get.
    destruct (field_get _ _) as [x|]; [exists x; now injection Get as <-|discriminate].
  - destruct st; try discriminate. destruct i; discriminate.
  - destruct st; try discriminate. destruct o as [x|]; [exists x; now injection Get as <-|discriminate].
  - destruct st; try discriminate; destruct good; try discriminate; exists v; now injection Get as <-.
  - destruct st; try discriminate. cbn [step_get moved_from] in Get. cbn [step_get].
    destruct (Nat.eqb _ _); [exists v; now injection Get as <-|discriminate].
  - destruct st; try discriminate. destruct i; discriminate.
Qed.

Lemma moved_projection : forall path v w, path_get path (moved_from v) = Some w ->
  exists x, path_get path v = Some x /\ w = moved_from x.
Proof.
  induction path as [|st tail IH]; intros v w Get; [exists v; now injection Get as <-|].
  cbn [path_get] in Get |- *. destruct (step_get _ _) as [y|] eqn:Read; [|discriminate].
  destruct (move_child _ _ _ Read) as (x & At & ->). rewrite At. now apply IH.
Qed.

(* A containing Box only checks the presence of its unique_ptr member.
   The exceptional change to VMoved does not turn such a member into
   something else, since the changed child was itself a Box. *)
Lemma enclosing : forall st v u old w,
  step_get st v = Some old -> step_set st w v = Some u ->
  retained_view old w -> view v = view u.
Proof.
  intros * Read Put [Same|(fs & -> & _ & ->)].
  - exact (parent_shape _ _ _ _ _ Read Put Same).
  - destruct st,v; try discriminate Read; try discriminate Put.
    + cbn [step_set] in Put. destruct (field_set _ _ _) as [gs|] eqn:SetAt; [|discriminate].
      injection Put as <-. pose proof (NativeKernelDefine.field_set_keys _ _ _ _ SetAt) as Keys.
      destruct fields as [|[a h] [|t fields]]; [discriminate| |].
      * cbn [step_get field_get] in Read. cbn [field_set] in SetAt.
        destruct (Pos.eqb f a); [|discriminate]. injection Read as ->. injection SetAt as <-.
        now rewrite !object_shape.
      * destruct gs as [|[b k] [|r gs]]; try discriminate Keys. now rewrite !many_fields.
    + cbn [step_set] in Put. destruct (Nat.eqb _ _); [|discriminate]. now injection Put as <-.
    + cbn [step_set] in Put. destruct (list_set _ _ _); [|discriminate]. now injection Put as <-.
    + destruct o; [now injection Put as <-|discriminate].
    + destruct good; [now injection Put as <-|discriminate].
    + destruct good; [discriminate|now injection Put as <-].
    + destruct o; [now injection Put as <-|discriminate].
Qed.

Lemma path_move : forall path v old u,
  path_get path v = Some old -> path_set path (moved_from old) v = Some u ->
  forall q w, path_get q u = Some w ->
    exists x, path_get q v = Some x /\ retained_view x w.
Proof.
  induction path as [|st tail IH]; intros v old u Get Put q w Seen.
  - injection Get as ->. injection Put as <-.
    destruct (moved_projection _ _ _ Seen) as (x & Read & ->).
    exists x. exact (conj Read (move_head x)).
  - apply path_write_parts in Put as (x & y & Read & Sub & Write).
    cbn [path_get] in Get. rewrite Read in Get.
    specialize (IH _ _ _ Get Sub).
    destruct q as [|a rest].
    + injection Seen as <-. destruct (IH [] y eq_refl) as (z & Z & Change).
      injection Z as <-. exists v. split; [reflexivity|]. left.
      exact (enclosing _ _ _ _ _ Read Write Change).
    + cbn [path_get] in Seen |- *. destruct (step_same a st) eqn:Test.
      * apply step_same_iff in Test. subst a. rewrite Read.
        assert (Again : step_get st u = Some y).
        { destruct tail as [|b suffix].
          - injection Get as <-. injection Sub as <-. rewrite (selector_readback _ _ _ _ Write).
            destruct st; try reflexivity.
            destruct (selector_row_shape _ _ _ Read) as (l & r & ->). reflexivity.
          - exact (written_child _ _ _ (b::suffix) _ _ _ ltac:(discriminate) Read Sub Write). }
        rewrite Again in Seen. exact (IH _ _ Seen).
      * rewrite (selector_sibling _ _ _ _ Write a) in Seen.
        -- exists w. split; [exact Seen|now left].
        -- intro Eq. apply step_same_iff in Eq. congruence.
Qed.

Theorem move_projection : forall M p old N, fetch M p = Some old ->
  assign false M p (moved_from old) = Some N ->
  forall q w, fetch N q = Some w ->
    exists v, fetch M q = Some v /\ retained_view v w.
Proof.
  intros * Get Put q w Seen. unfold assign in Put. unfold fetch in Get,Seen |- *.
  destruct (lookup (root p) M) as [[g v]|] eqn:Here; [|discriminate Put].
  destruct (current p _); [|discriminate Put]. cbn [contents] in Put,Get.
  destruct (path_set _ _ _) as [u|] eqn:At; [|discriminate]. injection Put as <-.
  destruct (Nat.eq_dec (root q) (root p)) as [Same|Apart].
  - rewrite Same, (lookup_update_same _ _ _ _ Here) in Seen. rewrite Same,Here.
    unfold current in Seen |- *. cbn [generation contents] in Seen |- *.
    destruct (version q); [destruct (Nat.eqb _ _)|]; try discriminate Seen;
      exact (path_move _ _ _ _ Get At _ _ Seen).
  - rewrite (lookup_update_other _ _ _ _ Apart) in Seen.
    exists w. split; [exact Seen|now left].
Qed.

Theorem moved_views : forall M p old N, fetch M p = Some old ->
  assign false M p (moved_from old) = Some N ->
  forall q w, fetch N q = Some w -> exists v, fetch M q = Some v /\
    (subject v = true -> subject w = true) /\ (facts_kind v = true -> facts_kind w = true).
Proof.
  intros * Get Put q w Seen.
  destruct (move_projection _ _ _ _ Get Put _ _ Seen) as (v & Read & Change).
  exists v. split; [exact Read|].
  destruct Change as [Eq|(fs & -> & _ & ->)].
  - injection Eq as _ _ Subj Facts. now rewrite Subj,Facts.
  - split; [reflexivity|discriminate].
Qed.

Theorem move_preserves : forall M p old N P, test P -> fetch M p = Some old ->
  assign false M p (moved_from old) = Some N ->
  forall q, qualifies P (fetch M q) = true -> qualifies P (fetch N q) = true.
Proof.
  intros * Kind Get Put q Before.
  destruct (fetch N q) as [w|] eqn:After; [|reflexivity].
  destruct (moved_views _ _ _ _ Get Put _ _ After) as (v & Read & Subject & Facts).
  rewrite Read in Before. destruct Kind as [->| ->]; [exact (Facts Before)|exact (Subject Before)].
Qed.
