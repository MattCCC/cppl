(* RFC 0031 / MEM-010, MEM-011, MEM-017: necessary permission and
   lifetime conditions for a successful read, write, release and permission
   split.  The definitions below are intentionally only the permission and
   object-state fragment of the resource checker.  They DO NOT model the
   checker's footprint, version, provenance, coverage or discharge rules,
   and therefore DO NOT establish whole-checker soundness or C++ refinement.

   The fragment uses Resource.frac_half, Resource.is_whole and the exact
   resource state constructors, not a second representation of fractions. *)
From Stdlib Require Import Bool List ZArith Lia Ring.
From CppL Require Import Resource Syntax.
Import ListNotations.

Definition may_read (c : chunk) : bool :=
  ostate_eqb (ch_state c) Initialized && frac_canonical (ch_perm c).

Definition may_write (c : chunk) : bool :=
  match ch_state c with
  | Absent => false
  | Indeterminate | Initialized => is_whole (ch_perm c)
  end.

(* This is only a necessary condition for release: the native rule also
   requires matching release authority and complete region coverage. *)
Definition release_state_ok (c : chunk) : bool :=
  ostate_eqb (ch_state c) Absent && is_whole (ch_perm c).

Definition with_permission (c : chunk) (f : frac) : chunk :=
  {| ch_fp := ch_fp c;
     ch_perm := f;
     ch_state := ch_state c;
     ch_version := ch_version c |}.

Lemma is_whole_exact : forall f, is_whole f = true -> f = whole.
Proof.
  intros [n e] H.
  unfold is_whole in H; simpl in H.
  apply andb_true_iff in H as [Hn He].
  apply Z.eqb_eq in Hn.
  apply Nat.eqb_eq in He.
  subst. reflexivity.
Qed.

Lemma whole_permission_canonical : forall f,
  is_whole f = true -> frac_canonical f = true.
Proof.
  intros f H. apply is_whole_exact in H. subst f.
  exact whole_canonical.
Qed.

Lemma read_requires_initialization : forall c,
  may_read c = true -> ch_state c = Initialized.
Proof.
  intros c H.
  unfold may_read in H.
  apply andb_true_iff in H as [H _].
  destruct (ch_state c); simpl in H; try discriminate; reflexivity.
Qed.

Lemma read_requires_canonical_permission : forall c,
  may_read c = true -> frac_canonical (ch_perm c) = true.
Proof.
  intros c H. unfold may_read in H.
  now apply andb_true_iff in H as [_ H].
Qed.

Lemma write_requires_live_object : forall c,
  may_write c = true -> ch_state c <> Absent.
Proof.
  intros c H E. unfold may_write in H. rewrite E in H. discriminate.
Qed.

Lemma write_requires_exclusive_permission : forall c,
  may_write c = true -> ch_perm c = whole.
Proof.
  intros c H. unfold may_write in H.
  destruct (ch_state c); try discriminate;
    now apply is_whole_exact.
Qed.

Lemma release_requires_absent_object : forall c,
  release_state_ok c = true -> ch_state c = Absent.
Proof.
  intros c H. unfold release_state_ok in H.
  apply andb_true_iff in H as [H _].
  destruct (ch_state c); simpl in H; try discriminate; reflexivity.
Qed.

Lemma release_requires_exclusive_permission : forall c,
  release_state_ok c = true -> ch_perm c = whole.
Proof.
  intros c H. unfold release_state_ok in H.
  apply andb_true_iff in H as [_ H].
  now apply is_whole_exact.
Qed.

Lemma half_has_successor_exponent : forall f h,
  frac_half f = Some h -> fnum h = fnum f /\ fexp h = S (fexp f).
Proof.
  intros f h H.
  unfold frac_half in H.
  destruct (frac_canonical f && negb (Nat.eqb (fexp f) max_exp)) eqn:ok;
    [|discriminate].
  inversion H; subst h; simpl. auto.
Qed.

(* Exact dyadic accounting, without rounding or floating arithmetic: two
   permissions produced by half() have exactly their parent's total weight. *)
Lemma half_dyadic_exact : forall f h,
  frac_half f = Some h ->
  (2 * fnum h * 2 ^ Z.of_nat (fexp f) =
   fnum f * 2 ^ Z.of_nat (fexp h))%Z.
Proof.
  intros f h H.
  destruct (half_has_successor_exponent _ _ H) as [N E].
  rewrite N, E, Nat2Z.inj_succ.
  rewrite Z.pow_succ_r by lia.
  ring.
Qed.

Lemma half_never_whole : forall f h,
  frac_half f = Some h -> is_whole h = false.
Proof.
  intros f h H.
  apply half_has_successor_exponent in H as [_ H].
  unfold is_whole.
  rewrite H.
  destruct (fnum h =? 1)%Z; reflexivity.
Qed.

Lemma split_revokes_write : forall c h,
  frac_half (ch_perm c) = Some h ->
  may_write (with_permission c h) = false.
Proof.
  intros c h H.
  unfold may_write, with_permission; simpl.
  destruct (ch_state c); simpl;
    [reflexivity | exact (half_never_whole _ _ H) | exact (half_never_whole _ _ H)].
Qed.

(* The two products of a split keep the same region, generation, object
   lifetime and content version.  This is the identity part of the ghost
   split rule; dyadic conservation is proved below. *)
Lemma split_preserves_footprint : forall c h,
  ch_fp (with_permission c h) = ch_fp c.
Proof. reflexivity. Qed.

Lemma split_preserves_state_and_version : forall c h,
  ch_state (with_permission c h) = ch_state c /\
  ch_version (with_permission c h) = ch_version c.
Proof. split; reflexivity. Qed.

(* Model a split that replaces one resource by two halves.  Both halves
   retain the footprint, lifetime and version; neither authorizes writing. *)
Definition split_chunk (c : chunk) : option (chunk * chunk) :=
  option_map (fun half => (with_permission c half, with_permission c half))
             (frac_half (ch_perm c)).

Theorem permission_split_no_writer : forall c left right,
  split_chunk c = Some (left, right) ->
  may_write left = false /\
  may_write right = false /\
  ch_fp left = ch_fp c /\
  ch_fp right = ch_fp c /\
  ch_state left = ch_state c /\
  ch_state right = ch_state c /\
  ch_version left = ch_version c /\
  ch_version right = ch_version c.
Proof.
  intros c left right H.
  unfold split_chunk in H.
  destruct (frac_half (ch_perm c)) as [h|] eqn:Halved; try discriminate.
  simpl in H. inversion H; subst left right; clear H.
  repeat split; try reflexivity; now apply split_revokes_write.
Qed.

Theorem permission_split_conserves_dyadic : forall c left right,
  split_chunk c = Some (left, right) ->
  fexp (ch_perm left) = fexp (ch_perm right) /\
  ((fnum (ch_perm left) + fnum (ch_perm right)) *
     2 ^ Z.of_nat (fexp (ch_perm c)) =
   fnum (ch_perm c) * 2 ^ Z.of_nat (fexp (ch_perm left)))%Z.
Proof.
  intros c left right H.
  unfold split_chunk in H.
  destruct (frac_half (ch_perm c)) as [half|] eqn:Halved; try discriminate.
  simpl in H. inversion H; subst left right; clear H.
  split; [reflexivity|].
  simpl.
  replace (fnum half + fnum half)%Z with (2 * fnum half)%Z by lia.
  exact (half_dyadic_exact _ _ Halved).
Qed.

(* A fragment of the checker's nine ghost rules.  The successful native
   SplitPermission step in resource/src/check_steps.cpp ERASES the input chunk
   at its index, then APPENDS two halves, rather than inserting them in place.
   The successful DropChunk step just erases the indexed chunk.  Both list
   shapes below follow that exact order.  This is still a semantic model of
   these operations, not a proof about executing their C++ implementations. *)
Inductive permission_step : list chunk -> list chunk -> Prop :=
| PSSplit : forall prefix current suffix left right,
    split_chunk current = Some (left, right) ->
    permission_step (prefix ++ current :: suffix) ((prefix ++ suffix) ++ [left; right])
| PSDrop : forall prefix current suffix,
    permission_step (prefix ++ current :: suffix) (prefix ++ suffix).

Definition writer_subset (original updated : list chunk) : Prop :=
  forall c, In c updated -> may_write c = true -> In c original.

Lemma permission_step_no_new_writer : forall original updated,
  permission_step original updated -> writer_subset original updated.
Proof.
  intros original updated Step c Included Write.
  destruct Step as [prefix current suffix left right Split | prefix current suffix].
  - apply in_app_iff in Included as [Old | New].
    + apply in_app_iff in Old as [Before | After].
      * apply in_or_app. left. exact Before.
      * apply in_or_app. right. simpl. right. exact After.
    + simpl in New. destruct New as [Left | [Right | []]].
      * subst c. pose proof (permission_split_no_writer _ _ _ Split) as [No _].
        rewrite Write in No. discriminate.
      * subst c. pose proof (permission_split_no_writer _ _ _ Split) as [_ [No _]].
        rewrite Write in No. discriminate.
  - apply in_app_iff in Included as [Before | After].
    + apply in_or_app. left. exact Before.
    + apply in_or_app. right. simpl. right. exact After.
Qed.

(* This executable list transformation mirrors C++'s index check, erasure
   and append order for SplitPermission; the kernel's frac_half decides the
   exact permission transformation in both cases. *)
Fixpoint split_at (index : nat) (chunks : list chunk) : option (list chunk) :=
  match index, chunks with
  | O, current :: suffix =>
      match split_chunk current with
      | Some (l, r) => Some (suffix ++ [l; r])
      | None => None
      end
  | S rest, current :: suffix =>
      option_map (cons current) (split_at rest suffix)
  | _, _ => None
  end.

Lemma split_at_appends_halves : forall prefix current suffix left right,
  split_chunk current = Some (left, right) ->
  split_at (length prefix) (prefix ++ current :: suffix) =
    Some ((prefix ++ suffix) ++ [left; right]).
Proof.
  induction prefix as [|head prefix IH]; intros current suffix left right Split.
  - cbn [length app split_at]. rewrite Split. reflexivity.
  - cbn [length app split_at]. rewrite (IH current suffix left right Split). reflexivity.
Qed.

Lemma split_at_no_new_writer : forall index original updated,
  split_at index original = Some updated ->
  writer_subset original updated.
Proof.
  induction index as [|index IH]; intros original updated Result.
  - destruct original as [|current suffix]; cbn [split_at] in Result; try discriminate.
    destruct (split_chunk current) as [[left right]|] eqn:Split; try discriminate.
    inversion Result; subst updated.
    apply (permission_step_no_new_writer _ _ (PSSplit [] current suffix left right Split)).
  - destruct original as [|head suffix]; cbn [split_at] in Result; try discriminate.
    destruct (split_at index suffix) as [rest|] eqn:Step; try discriminate.
    inversion Result; subst updated.
    intros c Included Write.
    simpl in Included. destruct Included as [Here | Later].
    + simpl. left. exact Here.
    + simpl. right. apply (IH _ _ Step); assumption.
Qed.

Inductive permission_run : list chunk -> list chunk -> Prop :=
| PRStop : forall chunks, permission_run chunks chunks
| PRStep : forall before middle after,
    permission_step before middle ->
    permission_run middle after ->
    permission_run before after.

(* An arbitrary finite sequence of these two ghost rules cannot manufacture
   a writer for an existing chunk.  Full resource soundness additionally
   needs guarded ownership, joins, versioning, overlap and all node rules. *)
Theorem permission_run_no_new_writer : forall original updated,
  permission_run original updated -> writer_subset original updated.
Proof.
  intros original updated Run.
  induction Run as [chunks | before middle after Step Run IH].
  - intros c Included _. exact Included.
  - intros c Included Write.
    apply (permission_step_no_new_writer _ _ Step).
    + apply IH; assumption.
    + exact Write.
Qed.

Example max_exponent_cannot_split :
  frac_half {| fnum := 1; fexp := max_exp |} = None.
Proof. vm_compute. reflexivity. Qed.

Example split_whole_yields_two_non_writers :
  let c := {| ch_fp := {| fp_region := 0%nat; fp_gen := 0%nat;
                        fp_lo := Syntax.Lit 0 true 0;
                        fp_hi := Syntax.Lit 0 true 1 |};
              ch_perm := whole; ch_state := Initialized; ch_version := 0%nat |} in
  match frac_half (ch_perm c) with
  | Some h => may_write (with_permission c h) = false
  | None => False
  end.
Proof. vm_compute. reflexivity. Qed.

Definition test_chunk : chunk :=
  {| ch_fp := {| fp_region := 0%nat; fp_gen := 0%nat;
                 fp_lo := Syntax.Lit 0 true 0;
                 fp_hi := Syntax.Lit 0 true 1 |};
     ch_perm := whole; ch_state := Initialized; ch_version := 0%nat |}.

Definition test_tail : chunk :=
  {| ch_fp := ch_fp test_chunk;
     ch_perm := whole; ch_state := Initialized; ch_version := 1%nat |}.

Example split_at_appends_after_existing_chunks :
  split_at 0%nat [test_chunk; test_tail] =
  Some [test_tail;
        with_permission test_chunk {| fnum := 1; fexp := 1 |};
        with_permission test_chunk {| fnum := 1; fexp := 1 |}].
Proof. vm_compute. reflexivity. Qed.

Example split_at_refuses_missing_chunk :
  split_at 2%nat [test_chunk] = None.
Proof. vm_compute. reflexivity. Qed.
