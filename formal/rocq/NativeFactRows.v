(* Finite-domain translation validation for the native fact tables.  The
   captured propositions are data, and the proof compares them with the
   existing proven row definitions. The capture procedure and source execution
   are not verified by these statements. *)
From Stdlib Require Import ZArith List Bool Lia.
From CppL Require Import Syntax Semantics.
From CppL Require FloatFacts IntFacts.
Import ListNotations.
Local Open Scope nat_scope.

Definition fact_key := (nat * list ty)%type.
Definition fact_snapshot := list (fact_key * option prop).
Definition row_function := nat -> list ty -> option prop.

Definition int_keys : list fact_key :=
  flat_map (fun k => flat_map (fun w =>
    map (fun s => (k,[TInt w s])) [true;false]) (seq 0 65)) (seq 0 12).
Definition float_formats := [Binary32;Binary64].
Definition float_unary_keys : list fact_key :=
  flat_map (fun k => map (fun f => (k,[TFloat f])) float_formats) (seq 0 59).
Definition float_binary_rows := [15;16;50].
Definition float_binary_keys : list fact_key :=
  flat_map (fun k => flat_map (fun f => flat_map (fun w =>
    map (fun s => (k,[TFloat f;TInt w s])) [true;false]) (seq 0 65))
    float_formats) float_binary_rows.
Definition float_keys := float_unary_keys ++ float_binary_keys.

Definition reference_snapshot (row : row_function) (keys : list fact_key) : fact_snapshot :=
  map (fun key => (key,row (fst key) (snd key))) keys.

Lemma int_key_in : forall k w s, k < 12 -> w <= 64 -> In (k,[TInt w s]) int_keys.
Proof.
  intros k w s K W. unfold int_keys. apply in_flat_map. exists k. split; [apply in_seq; lia|].
  apply in_flat_map. exists w. split; [apply in_seq; lia|].
  apply in_map_iff. exists s. split; [reflexivity|destruct s; simpl; auto].
Qed.

Lemma float_unary_key_in : forall k f, k < 59 -> In (k,[TFloat f]) float_keys.
Proof.
  intros k f K. unfold float_keys, float_unary_keys. apply in_or_app. left.
  apply in_flat_map. exists k. split; [apply in_seq; lia|].
  apply in_map_iff. exists f. split; [reflexivity|]. destruct f; simpl; auto.
Qed.

Lemma float_binary_key_in : forall k f w s,
  In k float_binary_rows -> w <= 64 -> In (k,[TFloat f;TInt w s]) float_keys.
Proof.
  intros k f w s K W. unfold float_keys, float_binary_keys. apply in_or_app. right.
  apply in_flat_map. exists k. split; [exact K|].
  apply in_flat_map. exists f. split; [destruct f; simpl; auto|].
  apply in_flat_map. exists w. split; [apply in_seq; lia|].
  apply in_map_iff. exists s. split; [reflexivity|destruct s; simpl; auto].
Qed.

Lemma int_width_bounds : forall w, int_ok w = true -> 1 <= w <= 64.
Proof.
  intros w E. unfold int_ok in E. apply andb_true_iff in E as [L U].
  apply Nat.leb_le in L,U. lia.
Qed.
Lemma int_type_width_bound : forall w s, int_ty_ok w s = true -> w <= 64.
Proof.
  intros w s E. unfold int_ty_ok in E. apply orb_true_iff in E as [W|Z].
  - apply int_width_bounds in W. lia.
  - apply andb_true_iff in Z as [Z _]. apply Nat.eqb_eq in Z. lia.
Qed.

Theorem int_model_domain : forall k ts P, IntFacts.int_row k ts = Some P -> In (k,ts) int_keys.
Proof.
  intros k ts P E. assert (K : k < 12).
  { destruct (Nat.lt_ge_cases k 12) as [H|H]; [exact H|].
    rewrite (IntFacts.int_row_beyond k ts H) in E. discriminate. }
  destruct k as [|[|[|[|[|[|[|[|[|[|[|[|k]]]]]]]]]]]]; try (exfalso; lia).
  all: destruct ts as [|[w s|id obs|U n|f] [|x xs]]; try discriminate E;
    try destruct s; cbn [IntFacts.int_row] in E; try discriminate E.
  all: match type of E with
  | (if int_ty_ok ?w ?s then _ else _) = _ =>
      destruct (int_ty_ok w s) eqn:W; [|discriminate E];
      apply int_key_in; [lia|eapply int_type_width_bound; eauto]
  | (if int_ty_ok ?w ?s && _ then _ else _) = _ =>
      destruct (int_ty_ok w s) eqn:W; [|simpl in E; discriminate E];
      apply int_key_in; [lia|eapply int_type_width_bound; eauto]
  | (if int_ok ?w then _ else _) = _ =>
      destruct (int_ok w) eqn:W; [|discriminate E];
      apply int_width_bounds in W; apply int_key_in; lia
  end.
Qed.

(* Coverage for every accepting model input, not just for a few widths.
   The original definition itself rejects all other types/row numbers. *)
Theorem float_model_domain : forall k ts P,
  FloatFacts.float_row k ts = Some P -> In (k,ts) float_keys.
Proof.
  intros k ts P E. assert (K : k < 59).
  { destruct (Nat.lt_ge_cases k 59) as [H|H]; [exact H|].
    rewrite (FloatFacts.float_row_beyond k ts H) in E. discriminate. }
  destruct k as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|k]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]; try (exfalso; lia).
  all: destruct ts as [|[w0 s0|id0 obs0|U0 n0|f] [|[w s|id obs|U n|f2] [|x xs]]];
    cbn [FloatFacts.float_row] in E; try discriminate E.
  all: try solve [apply float_unary_key_in; lia].
  all: try match type of E with
  | (if int_ty_ok ?w ?s then _ else _) = _ =>
      destruct (int_ty_ok w s) eqn:W; [|discriminate E];
      apply float_binary_key_in; [simpl; auto|eapply int_type_width_bound; eauto]
  | (if int_ok ?w && ?p then _ else _) = _ =>
      destruct (int_ok w && p) eqn:W; [|discriminate E];
      apply andb_true_iff in W as [W _]; apply int_width_bounds in W;
      apply float_binary_key_in; [simpl; auto|lia]
  | (if int_ok ?w then _ else _) = _ =>
      destruct (int_ok w) eqn:W; [|discriminate E];
      apply int_width_bounds in W; apply float_binary_key_in; [simpl; auto|lia]
  end.
Qed.

Lemma snapshot_member : forall row keys key v,
  In (key,v) (reference_snapshot row keys) -> v = row (fst key) (snd key).
Proof.
  intros row keys key v H. unfold reference_snapshot in H.
  apply in_map_iff in H as [k [E _]]. inversion E; reflexivity.
Qed.

Lemma snapshot_covers : forall row keys key,
  In key keys -> In (key,row (fst key) (snd key)) (reference_snapshot row keys).
Proof.
  intros row keys key H. unfold reference_snapshot. apply in_map_iff.
  exists key. auto.
Qed.

Theorem captured_int_rows_sound : forall rows,
  rows = reference_snapshot IntFacts.int_row int_keys ->
  forall k ts P Abs (I : interp Abs) rho,
  In ((k,ts),Some P) rows -> holds Abs I rho P.
Proof.
  intros rows -> k ts P Abs I rho H.
  apply snapshot_member in H. simpl in H. symmetry in H.
  eapply IntFacts.int_row_sound; eauto.
Qed.
Theorem captured_float_rows_sound : forall rows,
  rows = reference_snapshot FloatFacts.float_row float_keys ->
  forall k ts P Abs (I : interp Abs) rho,
  In ((k,ts),Some P) rows -> holds Abs I rho P.
Proof.
  intros rows -> k ts P Abs I rho H.
  apply snapshot_member in H. simpl in H. symmetry in H.
  eapply FloatFacts.float_row_sound; eauto.
Qed.

Theorem captured_int_rows_complete : forall rows,
  rows = reference_snapshot IntFacts.int_row int_keys ->
  forall k ts P, IntFacts.int_row k ts = Some P -> In ((k,ts),Some P) rows.
Proof.
  intros rows -> k ts P E. pose proof (snapshot_covers IntFacts.int_row int_keys
    (k,ts) (int_model_domain _ _ _ E)) as H. simpl in H. rewrite E in H. exact H.
Qed.
Theorem captured_float_rows_complete : forall rows,
  rows = reference_snapshot FloatFacts.float_row float_keys ->
  forall k ts P, FloatFacts.float_row k ts = Some P -> In ((k,ts),Some P) rows.
Proof.
  intros rows -> k ts P E. pose proof (snapshot_covers FloatFacts.float_row float_keys
    (k,ts) (float_model_domain _ _ _ E)) as H. simpl in H. rewrite E in H. exact H.
Qed.

Example int_key_count : length int_keys = 1560.
Proof. vm_compute. reflexivity. Qed.
Example float_key_count : length float_keys = 898.
Proof. vm_compute. reflexivity. Qed.
