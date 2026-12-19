(* Cross-check the identity of the two arguments with the source
   heap. Independent tables may not even share one owned descendant. *)
From Stdlib Require Import List Arith Bool ZArith Lia.
From CppL Require Import NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeKernelLinearState NativeKernelOrderedTable NativeKernelOrderedTableHistory
  NativeKernelTreeRead NativeKernelTableRead.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition pair_ownership (shared : bool) a b t u :=
  if shared then Nat.eqb a b
  else unique_cells ((a :: cells t) ++ (b :: cells u)).

Definition separate_trees a b t u :=
  forall i, In i (a :: cells t) -> ~ In i (b :: cells u).

Lemma separate_ownership : forall a b t u,
  NoDup (a :: cells t) -> NoDup (b :: cells u) ->
  (pair_ownership false a b t u = true <-> separate_trees a b t u).
Proof.
  intros a b t u L R. cbn [pair_ownership]. rewrite unique_cells_exact. split.
  - intros All i. exact (nodup_app_apart _ _ i All).
  - unfold separate_trees. remember (a :: cells t) as xs. clear Heqxs. rename L into Unique. induction Unique as [|i xs Fresh U IH]; intros Apart.
    + exact R.
    + constructor.
      * rewrite in_app_iff. intros [InL|InR]; [contradiction|exact (Apart i (or_introl eq_refl) InR)].
      * apply IH. intros j H. apply Apart. now right.
Qed.

Definition read_pair shared M n a b R D :=
  if clock_check n M then
    match read_table M a R, read_table M b D with
    | Some t, Some u => if pair_ownership shared a b t u then Some (t,u) else None
    | _,_ => None
    end
  else None.

Definition pair_observation (shared : bool) M n a b R D t u :=
  below n M /\
  table_holds index_domain index_less M a t /\ rows t = enc_terms R /\
  table_holds index_domain index_less M b u /\ rows u = enc_terms D /\
  if shared then a = b /\ t = u else separate_trees a b t u.

Theorem read_pair_exact : forall shared M n a b R D t u,
  rows_fit R -> increasing R -> rows_fit D -> increasing D ->
  (read_pair shared M n a b R D = Some (t,u) <->
   pair_observation shared M n a b R D t u).
Proof.
  intros shared M n a b R D t u Fit I Good J. unfold read_pair, pair_observation. split.
  - destruct (clock_check _ _) eqn:Time; [|discriminate].
    destruct (read_table M a R) as [l|] eqn:Left; [|discriminate].
    destruct (read_table M b D) as [r|] eqn:Right; [|discriminate].
    destruct (pair_ownership _ _ _ _ _) eqn:Check; [|discriminate].
    intros Result. injection Result as -> ->.
    destruct (proj1 (read_table_exact _ _ _ _ Fit I) Left) as [T Rows].
    destruct (proj1 (read_table_exact _ _ _ _ Good J) Right) as [U Donor].
    split; [now apply clock_check_exact|].
    split; [exact T|]. split; [exact Rows|]. split; [exact U|]. split; [exact Donor|].
    destruct shared.
    + apply Nat.eqb_eq in Check. subst b. split; [reflexivity|].
      unfold read_table in Left, Right.
      destruct (read_tree M a (length R)) as [p|] eqn:L; [|discriminate].
      destruct (read_tree M a (length D)) as [q|] eqn:H; [|discriminate].
      destruct (_ && _)%bool in Left; [|discriminate].
      destruct (_ && _)%bool in Right; [|discriminate].
      injection Left as ->. injection Right as ->. exact (proj1 (tree_unique _ _ _ _ _ _ L H)).
    + exact (proj1 (separate_ownership _ _ _ _ (table_owned _ _ _ _ _ T)
        (table_owned _ _ _ _ _ U)) Check).
  - intros (Time & T & Rows & U & Donor & Apart).
    rewrite (proj2 (clock_check_exact _ _) Time),
      (proj2 (read_table_exact _ _ _ _ Fit I) (conj T Rows)),
      (proj2 (read_table_exact _ _ _ _ Good J) (conj U Donor)).
    destruct shared.
    + destruct Apart as [-> _]. cbn [pair_ownership]. now rewrite Nat.eqb_refl.
    + now rewrite (proj2 (separate_ownership _ _ _ _ (table_owned _ _ _ _ _ T)
        (table_owned _ _ _ _ _ U)) Apart).
Qed.

Lemma no_shared_node : forall a b t u i,
  In i (cells t) -> In i (cells u) -> pair_ownership false a b t u = false.
Proof.
  intros a b t u i L R. destruct (pair_ownership false a b t u) eqn:Check; [|reflexivity].
  apply unique_cells_exact in Check.
  exact (False_rect _ (nodup_app_apart _ _ i Check (or_intror L) (or_intror R))).
Qed.

Lemma no_alias_mismatch : forall M n a b R D t u shared,
  read_pair shared M n a b R D = Some (t,u) -> Nat.eqb a b = shared.
Proof.
  intros M n a b R D t u shared. unfold read_pair.
  destruct (clock_check _ _); [|discriminate].
  destruct (read_table M a R) as [l|], (read_table M b D) as [r|]; try discriminate.
  destruct (pair_ownership _ _ _ _ _) eqn:Checked; [|discriminate].
  intros _. destruct shared; [exact Checked|]. apply Nat.eqb_neq. intros ->.
  apply unique_cells_exact in Checked.
  exact (nodup_app_apart _ _ b Checked (or_introl eq_refl) (or_introl eq_refl)).
Qed.
