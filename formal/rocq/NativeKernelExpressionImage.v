(* A linear expression contributes exactly one allocation per row.
   The prefix counts owned blocks, not owners or nonempty allocations.
   Preserve both sides of the slice, including spare capacity. *)
From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxRepresentation NativeKernelObjects NativeKernelEncoding NativeKernelLinearState
  NativeKernelOwnerStorage NativeKernelImageStorage.
Import ListNotations.
Local Open Scope list_scope.

Lemma wide_written : forall low under z,
  written low under (V_wide z) -> fits_wide z.
Proof.
  intros low under z [bs Sp]. pose proof (spells_in_kind _ _ _ _ Sp) as Good.
  unfold in_kind in Good. apply andb_true_iff in Good as [L H].
  apply Z.leb_le in L. apply Z.ltb_lt in H. exact (conj L H).
Qed.

Lemma index_written : forall low under i,
  written low under (V_index i) -> fits_index i.
Proof.
  intros low under i [bs Sp]. pose proof (spells_in_kind _ _ _ _ Sp) as Good.
  unfold in_kind in Good. apply andb_true_iff in Good as [_ H].
  now apply Z.ltb_lt in H.
Qed.

Lemma terms_written : forall low under D,
  written low under (VMap None (RInt (KU 32)) (RInt (KI 128)) (enc_terms D)) ->
  rows_fit D.
Proof.
  intros low under D. induction D as [|[i z] D IH]; [intros; exact I|].
  intros [A [B Tail]]. split; [split|].
  - exact (index_written low under i A).
  - exact (wide_written low under z B).
  - exact (IH Tail).
Qed.

Lemma expression_written : forall low under D y,
  written low under (enc_expression D y) -> rows_fit D /\ fits_wide y.
Proof.
  intros low under D y [Rows [Constant _]].
  exact (conj (terms_written low under D Rows) (wide_written low under y Constant)).
Qed.

Definition term_row := Row (RInt (KU 32)) (RInt (KI 128)).

Lemma expression_needs : forall D y, stored (enc_expression D y) = repeat term_row (length D).
Proof.
  intros D y. induction D as [|[i z] D IH]; [reflexivity|].
  change (term_row :: stored (enc_expression D y) = term_row :: repeat term_row (length D)).
  now rewrite IH.
Qed.

Definition preceding (owners : list value) := length (flat_map stored owners).
Definition window (bs : list block) offset count := firstn count (skipn offset bs).
Definition remainder_blocks (bs : list block) offset count :=
  firstn offset bs ++ skipn count (skipn offset bs).

Lemma window_split : forall pre mid post,
  let bs : list block := pre ++ mid ++ post in
  window bs (length pre) (length mid) = mid /\
  remainder_blocks bs (length pre) (length mid) = pre ++ post.
Proof.
  intros pre mid post bs. unfold window, remainder_blocks, bs.
  assert (Take : forall xs ys : list block, firstn (length xs) (xs ++ ys) = xs).
  { induction xs; intros; cbn; [reflexivity|now rewrite IHxs]. }
  assert (Drop : forall xs ys : list block, skipn (length xs) (xs ++ ys) = ys).
  { induction xs; intros; cbn; auto. }
  rewrite !Drop, !Take. auto.
Qed.

Theorem expression_image : forall E low under pre post im D y,
  read_image E low under (pre ++ enc_expression D y :: post) im = true ->
  let bs := allocations im in
  let nodes := window bs (preceding pre) (length D) in
  let reserve := remainder_blocks bs (preceding pre) (length D) in
  rows_fit D /\ fits_wide y /\ length nodes = length D /\
  Forall2 (houses E) (repeat term_row (length D)) nodes /\
  Forall2 (houses E) (flat_map stored (pre ++ post)) reserve /\
  Permutation (nodes ++ reserve) bs /\ disjoint (nodes ++ reserve).
Proof.
  intros E low under pre post im D y R bs nodes reserve.
  destruct (image_storage _ _ _ _ _ R) as [W [Dis H]].
  apply Forall_app in W as [_ W]. destruct (expression_written _ _ _ _ (Forall_inv W)) as [Fit Y].
  rewrite flat_map_app in H. cbn [flat_map] in H. rewrite expression_needs in H.
  destruct (housed_split _ _ _ _ H) as (xs & more & Layout & Before & Tail).
  destruct (housed_split _ _ _ _ Tail) as (mid & ys & -> & Middle & After).
  pose proof (Forall2_length Before) as Prefix.
  pose proof (Forall2_length Middle) as Count. rewrite repeat_length in Count.
  destruct (window_split xs mid ys) as [Slice Rest].
  assert (Nodes : nodes = mid) by (unfold nodes, bs, preceding; now rewrite Layout, Prefix, Count).
  assert (Outside : reserve = xs ++ ys) by (unfold reserve, bs, preceding; now rewrite Layout, Prefix, Count).
  rewrite Nodes, Outside.
  assert (P : Permutation (mid ++ xs ++ ys) bs).
  { unfold bs. rewrite Layout, !app_assoc. apply Permutation_app_tail, Permutation_app_comm. }
  split; [exact Fit|]. split; [exact Y|]. split; [symmetry; exact Count|].
  split; [exact Middle|]. split.
  - rewrite flat_map_app. now apply Forall2_app.
  - split; [exact P|]. destruct Dis as [sorted [Q L]]. exists sorted.
    split; [eapply Permutation_trans; [exact P|exact Q]|exact L].
Qed.
