(* Validity Valid(S, R ⊎ F) of a resource state in a runtime state
   (docs/SPEC.md MEM-015, MEM-016; RFC 0031 section 5).

   A runtime state is a valuation rho of the logical variables and a machine
   (ResourceModel.v). A region variable is read through an interpretation
   iota : region -> block * base generation; a chunk of generation g of
   region r is then a concrete chunk of block fst (iota r) at generation
   snd (iota r) + g, its bounds the values of its terms. Validity holds where
   some interpretation makes every chunk and authority of the state, opened
   guarded resources included, together with the frame F of resources held
   elsewhere, concretely valid (ResourceModel.cvalid), and every persistent
   fact true: each provenance of the pointer's value, each extent of its
   block, each null fact of its pointer, and each guarded resource's
   provenance and extents wherever its pointer is not null.

   The frame is concrete, so a step that renames a logical variable, gives a
   pointer variable a new value or binds a fresh region leaves it as it is.
   A syntactic frame, a resource state R2 composed with R as rs_union R R2,
   is the concrete frame frame_of R2 (valid_in_union). *)

From Stdlib Require Import ZArith List Bool Lia Permutation String.
Import ListNotations.
From CppL Require Import Syntax Semantics Resource ResourceTerms ResourceModel.

Open Scope Z_scope.

Definition rinterp : Type := region -> nat * nat.

(* erase_at of the checker: the item at an index removed. *)
Fixpoint remove_at {A : Type} (k : nat) (xs : list A) : list A :=
  match k, xs with
  | _, [] => []
  | O, _ :: rest => rest
  | S k', x :: rest => x :: remove_at k' rest
  end.

Lemma remove_at_perm : forall (A : Type) k (xs : list A) x,
  nth_error xs k = Some x -> Permutation xs (x :: remove_at k xs).
Proof.
  intros A k. induction k as [|k IH]; intros xs x H; destruct xs as [|y xs]; cbn in H; try discriminate.
  - injection H as <-. cbn. reflexivity.
  - cbn. specialize (IH xs x H). eapply perm_trans; [apply perm_skip; exact IH|]. apply perm_swap.
Qed.

Lemma perm_flat_map : forall (A B : Type) (f : A -> list B) xs ys,
  Permutation xs ys -> Permutation (flat_map f xs) (flat_map f ys).
Proof.
  intros A B f xs ys P. induction P as [|x xs ys P IH|x y l|xs ys zs P1 IH1 P2 IH2]; cbn.
  - constructor.
  - apply Permutation_app_head. exact IH.
  - rewrite !app_assoc. apply Permutation_app_tail. apply Permutation_app_comm.
  - eapply perm_trans; eassumption.
Qed.

Lemma perm_swap_tail : forall (A : Type) (a b c : list A), Permutation ((a ++ b) ++ c) ((a ++ c) ++ b).
Proof.
  intros. rewrite <- !app_assoc. apply Permutation_app_head. apply Permutation_app_comm.
Qed.

Lemma forall_sub : forall (A : Type) (P : A -> Prop) xs ys,
  (forall x, In x ys -> In x xs) -> Forall P xs -> Forall P ys.
Proof.
  intros A P xs ys S H. rewrite Forall_forall in *. intros x In. apply H, S, In.
Qed.

(* ------------------------------------------------------------------------ *)
(* Operations on resource states, each as the checker performs it.          *)

(* append(state, added) of check_state.cpp. *)
Definition rs_union (A B : rstate) : rstate :=
  {| rs_chunks := rs_chunks A ++ rs_chunks B; rs_releases := rs_releases A ++ rs_releases B;
     rs_guarded := rs_guarded A ++ rs_guarded B; rs_provs := rs_provs A ++ rs_provs B;
     rs_extents := rs_extents A ++ rs_extents B; rs_null := rs_null A ++ rs_null B;
     rs_stored := rs_stored A ++ rs_stored B |}.

(* The state with the chunk at index k erased (without_taken). *)
Definition drop_chunk (R : rstate) (k : nat) : rstate :=
  {| rs_chunks := remove_at k (rs_chunks R); rs_releases := rs_releases R;
     rs_guarded := rs_guarded R; rs_provs := rs_provs R;
     rs_extents := rs_extents R; rs_null := rs_null R; rs_stored := rs_stored R |}.

(* overwrite_pointer: every provenance and null fact of p erased. The
   checker refuses it where a guarded resource of p is held (unguarded). *)
Definition overwrite (R : rstate) (p : pvar) : rstate :=
  {| rs_chunks := rs_chunks R; rs_releases := rs_releases R; rs_guarded := rs_guarded R;
     rs_provs := filter (fun f => negb (Nat.eqb (pv_ptr f) p)) (rs_provs R);
     rs_extents := rs_extents R;
     rs_null := filter (fun q => negb (Nat.eqb q p)) (rs_null R); rs_stored := rs_stored R |}.

Definition unguarded (R : rstate) (p : pvar) : Prop :=
  forall g, In g (rs_guarded R) -> gd_ptr g <> p.

(* The three linear lists equal as multisets (same_linear), and the facts of
   one among the other's (facts_within). *)
Definition same_linear (A B : rstate) : Prop :=
  Permutation (rs_chunks A) (rs_chunks B) /\ Permutation (rs_releases A) (rs_releases B) /\
  Permutation (rs_guarded A) (rs_guarded B).

Definition facts_within (A B : rstate) : Prop :=
  incl (rs_provs A) (rs_provs B) /\ incl (rs_extents A) (rs_extents B) /\ incl (rs_null A) (rs_null B).

(* The state mentions region r nowhere (state_mentions of a region). *)
Definition region_free (R : rstate) (r : region) : Prop :=
  (forall c, In c (rs_chunks R) -> fp_region (ch_fp c) <> r) /\
  (forall t, In t (rs_releases R) -> rl_region t <> r) /\
  (forall g, In g (rs_guarded R) -> pv_region (gd_prov g) <> r /\
     (forall c, In c (gd_chunks g) -> fp_region (ch_fp c) <> r) /\
     (forall t, In t (gd_releases g) -> rl_region t <> r) /\
     (forall x, In x (gd_extents g) -> ex_region x <> r)) /\
  (forall p, In p (rs_provs R) -> pv_region p <> r) /\
  (forall x, In x (rs_extents R) -> ex_region x <> r).

(* ------------------------------------------------------------------------ *)
(* Machines.                                                                 *)

Definition set_ptr (M : machine) (p : pvar) (v : pval) : machine :=
  {| mc_ptr := fun q => if Nat.eqb q p then v else mc_ptr M q;
     mc_mem := mc_mem M; mc_next := mc_next M |}.

Definition with_mem (M : machine) (mem : nat -> option allocation) (next : nat) : machine :=
  {| mc_ptr := mc_ptr M; mc_mem := mem; mc_next := next |}.

Definition rupdate (iota : rinterp) (r : region) (x : nat * nat) : rinterp :=
  fun r' => if Nat.eqb r' r then x else iota r'.

(* A block, once allocated, keeps its size, storage and form. *)
Definition mem_keeps (mem mem' : nat -> option allocation) : Prop :=
  forall b a, mem b = Some a -> exists a', mem' b = Some a' /\ al_size a' = al_size a /\
    al_storage a' = al_storage a /\ al_form a' = al_form a /\ al_dealloc a' = al_dealloc a.

Lemma mem_keeps_refl : forall mem, mem_keeps mem mem.
Proof. intros mem b a H. exists a. auto. Qed.

Lemma mem_keeps_trans : forall m1 m2 m3, mem_keeps m1 m2 -> mem_keeps m2 m3 -> mem_keeps m1 m3.
Proof.
  intros m1 m2 m3 A B b a H. destruct (A b a H) as (a2 & H2 & S2 & T2 & F2 & D2).
  destruct (B b a2 H2) as (a3 & H3 & S3 & T3 & F3 & D3).
  exists a3. repeat split; congruence.
Qed.

Lemma mem_keeps_set_leaves : forall mem b a lo hi f,
  mem b = Some a -> mem_keeps mem (set_block mem b (set_leaves a lo hi f)).
Proof.
  intros mem b a lo hi f Hb b' a' H. destruct (Nat.eq_dec b' b) as [->|E].
  - rewrite Hb in H. injection H as <-. exists (set_leaves a lo hi f).
    rewrite set_block_same. auto.
  - exists a'. rewrite set_block_other by exact E. auto.
Qed.

Lemma mem_keeps_kill : forall mem b a, mem b = Some a -> mem_keeps mem (set_block mem b (kill a)).
Proof.
  intros mem b a Hb b' a' H. destruct (Nat.eq_dec b' b) as [->|E].
  - rewrite Hb in H. injection H as <-. exists (kill a). rewrite set_block_same. auto.
  - exists a'. rewrite set_block_other by exact E. auto.
Qed.

Lemma mem_keeps_fresh : forall mem b a, mem b = None -> mem_keeps mem (set_block mem b a).
Proof.
  intros mem b a Hb b' a' H. exists a'. rewrite set_block_other; [auto|].
  intros ->. congruence.
Qed.

(* The values of the leaves an initialized chunk of the frame covers are
   kept (MEM-062): what a callee keeps of the storage it was not given, so a
   caller's named contents survive the call. *)
Definition frame_keeps (F : frame) (mem mem' : nat -> option allocation) : Prop :=
  forall c, In c (fr_chunks F) -> cc_state c = Initialized -> forall i, cc_lo c <= i < cc_hi c ->
    forall a, mem (cc_block c) = Some a ->
    exists a', mem' (cc_block c) = Some a' /\ lf_value (al_leaf a' i) = lf_value (al_leaf a i).

Lemma frame_keeps_refl : forall F mem, frame_keeps F mem mem.
Proof. intros F mem c _ _ i _ a H. exists a. split; [exact H|reflexivity]. Qed.

Lemma frame_keeps_trans : forall F m1 m2 m3, frame_keeps F m1 m2 -> frame_keeps F m2 m3 -> frame_keeps F m1 m3.
Proof.
  intros F m1 m2 m3 A B c Hc St i Hi a H. destruct (A c Hc St i Hi a H) as (a2 & H2 & V2).
  destruct (B c Hc St i Hi a2 H2) as (a3 & H3 & V3). exists a3. split; [exact H3|congruence].
Qed.

(* Every leaf of every block keeps its value: no write. *)
Definition values_kept (mem mem' : nat -> option allocation) : Prop :=
  forall b a, mem b = Some a -> exists a', mem' b = Some a' /\ forall i, lf_value (al_leaf a' i) = lf_value (al_leaf a i).

Lemma values_kept_frame : forall F mem mem', values_kept mem mem' -> frame_keeps F mem mem'.
Proof.
  intros F mem mem' K c _ _ i _ a H. destruct (K _ a H) as (a' & H' & V). exists a'. split; [exact H'|apply V].
Qed.

Lemma values_kept_refl : forall mem, values_kept mem mem.
Proof. intros mem b a H. exists a. split; [exact H|intros; reflexivity]. Qed.

Lemma values_kept_trans : forall m1 m2 m3, values_kept m1 m2 -> values_kept m2 m3 -> values_kept m1 m3.
Proof.
  intros m1 m2 m3 A B b a H. destruct (A b a H) as (a2 & H2 & V2). destruct (B b a2 H2) as (a3 & H3 & V3).
  exists a3. split; [exact H3|]. intros i. rewrite V3. apply V2.
Qed.

Lemma values_kept_fresh : forall mem b a, mem b = None -> values_kept mem (set_block mem b a).
Proof.
  intros mem b a Hb b' a' H. exists a'. rewrite set_block_other; [split; [exact H|intros; reflexivity]|].
  intros ->. congruence.
Qed.

Lemma values_kept_kill : forall mem b a, mem b = Some a -> values_kept mem (set_block mem b (kill a)).
Proof.
  intros mem b a Hb b' a' H. destruct (Nat.eq_dec b' b) as [->|E].
  - rewrite Hb in H. injection H as <-. exists (kill a). rewrite set_block_same. split; [reflexivity|intros; reflexivity].
  - exists a'. rewrite set_block_other by exact E. split; [exact H|intros; reflexivity].
Qed.

(* ------------------------------------------------------------------------ *)
(* Guarded resources: opened only where their pointer is not null (MEM-014). *)

Definition is_open (M : machine) (g : guarded) : bool := negb (is_null (mc_ptr M (gd_ptr g))).

Definition open_chunks (M : machine) (gs : list guarded) : list chunk :=
  flat_map (fun g => if is_open M g then gd_chunks g else []) gs.

Definition open_releases (M : machine) (gs : list guarded) : list release :=
  flat_map (fun g => if is_open M g then gd_releases g else []) gs.

Definition itoken (iota : rinterp) (t : release) : ctoken :=
  {| ct_block := fst (iota (rl_region t)); ct_form := rl_form t; ct_dealloc := rl_dealloc t |}.

Definition eff_tokens (iota : rinterp) (M : machine) (R : rstate) : list ctoken :=
  map (itoken iota) (rs_releases R ++ open_releases M (rs_guarded R)).

Definition null_holds (M : machine) (p : pvar) : Prop := mc_ptr M p = PNull.

Lemma in_open_chunks : forall M gs c, In c (open_chunks M gs) ->
  exists g, In g gs /\ is_open M g = true /\ In c (gd_chunks g).
Proof.
  intros M gs c H. unfold open_chunks in H. apply in_flat_map in H as [g [Ing Inc]].
  exists g. destruct (is_open M g); [auto|destruct Inc].
Qed.

Lemma in_open_releases : forall M gs t, In t (open_releases M gs) ->
  exists g, In g gs /\ is_open M g = true /\ In t (gd_releases g).
Proof.
  intros M gs t H. unfold open_releases in H. apply in_flat_map in H as [g [Ing Int]].
  exists g. destruct (is_open M g); [auto|destruct Int].
Qed.

Lemma open_chunks_app : forall M xs ys, open_chunks M (xs ++ ys) = open_chunks M xs ++ open_chunks M ys.
Proof. intros. unfold open_chunks. apply flat_map_app. Qed.

Lemma open_releases_app : forall M xs ys,
  open_releases M (xs ++ ys) = open_releases M xs ++ open_releases M ys.
Proof. intros. unfold open_releases. apply flat_map_app. Qed.

Lemma is_open_ptr : forall M M' g, (forall p, mc_ptr M' p = mc_ptr M p) -> is_open M' g = is_open M g.
Proof. intros M M' g H. unfold is_open. now rewrite H. Qed.

Lemma open_chunks_ptr : forall M M' gs, (forall p, mc_ptr M' p = mc_ptr M p) ->
  open_chunks M' gs = open_chunks M gs.
Proof.
  intros M M' gs H. induction gs as [|g gs IH]; cbn [open_chunks flat_map]; [reflexivity|].
  unfold open_chunks in IH. rewrite IH, (is_open_ptr M M' g H). reflexivity.
Qed.

Lemma open_releases_ptr : forall M M' gs, (forall p, mc_ptr M' p = mc_ptr M p) ->
  open_releases M' gs = open_releases M gs.
Proof.
  intros M M' gs H. induction gs as [|g gs IH]; cbn [open_releases flat_map]; [reflexivity|].
  unfold open_releases in IH. rewrite IH, (is_open_ptr M M' g H). reflexivity.
Qed.

Lemma is_open_set_ptr : forall M p v g, gd_ptr g <> p -> is_open (set_ptr M p v) g = is_open M g.
Proof.
  intros M p v g H. unfold is_open, set_ptr. cbn [mc_ptr].
  now rewrite (proj2 (Nat.eqb_neq _ _) H).
Qed.

Lemma open_chunks_set_ptr : forall M p v gs, (forall g, In g gs -> gd_ptr g <> p) ->
  open_chunks (set_ptr M p v) gs = open_chunks M gs.
Proof.
  intros M p v gs H. induction gs as [|g gs IH]; cbn [open_chunks flat_map]; [reflexivity|].
  unfold open_chunks in IH. rewrite IH by (intros g' In; apply H; right; exact In).
  rewrite is_open_set_ptr by (apply H; left; reflexivity). reflexivity.
Qed.

Lemma open_releases_set_ptr : forall M p v gs, (forall g, In g gs -> gd_ptr g <> p) ->
  open_releases (set_ptr M p v) gs = open_releases M gs.
Proof.
  intros M p v gs H. induction gs as [|g gs IH]; cbn [open_releases flat_map]; [reflexivity|].
  unfold open_releases in IH. rewrite IH by (intros g' In; apply H; right; exact In).
  rewrite is_open_set_ptr by (apply H; left; reflexivity). reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* What a bound term means: its value, an integer (ResourceTerms.value).     *)

Section Values.
Context {Abs : Type} (I : interp Abs).

Lemma value_integer' : forall rho z, value Abs I rho (integer z) = z.
Proof. reflexivity. Qed.

Lemma value_plus' : forall rho a b, value Abs I rho (plus a b) = value Abs I rho a + value Abs I rho b.
Proof.
  intros rho a b. unfold plus.
  destruct (both_foldable a b) as [[x y]|] eqn:F.
  - apply both_foldable_some in F as [-> ->]. reflexivity.
  - destruct (literal_is b 0) eqn:B.
    + apply literal_is_true in B. subst b. rewrite value_integer'. lia.
    + destruct (literal_is a 0) eqn:A.
      * apply literal_is_true in A. subst a. rewrite value_integer'. lia.
      * reflexivity.
Qed.

Lemma value_times' : forall rho a b, value Abs I rho (times a b) = value Abs I rho a * value Abs I rho b.
Proof.
  intros rho a b. unfold times.
  destruct (both_foldable a b) as [[x y]|] eqn:F.
  - apply both_foldable_some in F as [-> ->]. reflexivity.
  - destruct (literal_is b 1) eqn:B.
    + apply literal_is_true in B. subst b. rewrite value_integer'. lia.
    + destruct (literal_is a 1) eqn:A.
      * apply literal_is_true in A. subst a. rewrite value_integer'. lia.
      * reflexivity.
Qed.

Lemma at_most_value : forall rho a b,
  holds Abs I rho (at_most a b) -> value Abs I rho a <= value Abs I rho b.
Proof.
  intros rho a b H. unfold value.
  destruct (Z.le_gt_cases (zv Abs (eval Abs I rho a)) (zv Abs (eval Abs I rho b))) as [Le|Gt];
    [exact Le|].
  exfalso. cbn in H. unfold b2v in H. rewrite (proj2 (Z.leb_gt _ _) Gt) in H. cbn in H. discriminate.
Qed.

Lemma below_value : forall rho a b,
  holds Abs I rho (below a b) -> value Abs I rho a < value Abs I rho b.
Proof.
  intros rho a b H. unfold value.
  destruct (Z.lt_ge_cases (zv Abs (eval Abs I rho a)) (zv Abs (eval Abs I rho b))) as [Lt|Ge];
    [exact Lt|].
  exfalso. cbn in H. unfold b2v in H. rewrite (proj2 (Z.ltb_ge _ _) Ge) in H. cbn in H. discriminate.
Qed.

Lemma equal_value : forall rho a b,
  holds Abs I rho (equal a b) -> value Abs I rho a = value Abs I rho b.
Proof. intros rho a b H. unfold value. cbn in H. now rewrite H. Qed.

Lemma owe_at_most_value : forall rho a b,
  owed_holds Abs I rho (owe_at_most a b) -> value Abs I rho a <= value Abs I rho b.
Proof.
  intros rho a b H. unfold owe_at_most in H.
  destruct (term_eqb a b) eqn:E.
  - apply term_eqb_eq in E. subst. lia.
  - destruct (integer_value a) as [x|] eqn:Va; destruct (integer_value b) as [y|] eqn:Vb;
      try (apply at_most_value; exact H).
    destruct (x <=? y) eqn:L; [|apply at_most_value; exact H].
    apply integer_value_some in Va. apply integer_value_some in Vb. subst.
    rewrite !value_integer'. apply Z.leb_le. exact L.
Qed.

Lemma owe_below_value : forall rho a b,
  owed_holds Abs I rho (owe_below a b) -> value Abs I rho a < value Abs I rho b.
Proof.
  intros rho a b H. unfold owe_below in H.
  destruct (integer_value a) as [x|] eqn:Va; destruct (integer_value b) as [y|] eqn:Vb;
    try (apply below_value; exact H).
  destruct (x <? y) eqn:L; [|apply below_value; exact H].
  apply integer_value_some in Va. apply integer_value_some in Vb. subst.
  rewrite !value_integer'. apply Z.ltb_lt. exact L.
Qed.

Lemma owe_equal_value : forall rho a b,
  owed_holds Abs I rho (owe_equal a b) -> value Abs I rho a = value Abs I rho b.
Proof.
  intros rho a b H. unfold owe_equal in H.
  destruct (term_eqb a b) eqn:E.
  - apply term_eqb_eq in E. now subst.
  - apply equal_value. exact H.
Qed.

End Values.

(* ------------------------------------------------------------------------ *)
(* Validity (MEM-015).                                                       *)

Section Validity.
Context {Abs : Type} (I : interp Abs).

Definition ichunk (iota : rinterp) (rho : list (val Abs)) (c : chunk) : cchunk :=
  {| cc_block := fst (iota (fp_region (ch_fp c)));
     cc_gen := (snd (iota (fp_region (ch_fp c))) + fp_gen (ch_fp c))%nat;
     cc_lo := value Abs I rho (fp_lo (ch_fp c)); cc_hi := value Abs I rho (fp_hi (ch_fp c));
     cc_perm := ch_perm c; cc_state := ch_state c |}.

(* Every chunk the state holds, guarded ones whose pointer is not null
   included, read in the runtime state. *)
Definition eff_chunks (iota : rinterp) (rho : list (val Abs)) (M : machine) (R : rstate) : list cchunk :=
  map (ichunk iota rho) (rs_chunks R ++ open_chunks M (rs_guarded R)).

(* A provenance fact: the pointer's value designates the leaf, generation
   and array object the fact names, the leaf within that object (MEM-013). *)
Definition prov_holds (iota : rinterp) (rho : list (val Abs)) (M : machine) (p : provenance) : Prop :=
  mc_ptr M (pv_ptr p) =
    PAddr (fst (iota (pv_region p))) (snd (iota (pv_region p)) + pv_gen p)%nat
          (value Abs I rho (pv_off p)) (value Abs I rho (pv_lo p)) (value Abs I rho (pv_hi p)) (pv_stride p) /\
  value Abs I rho (pv_lo p) <= value Abs I rho (pv_off p) <= value Abs I rho (pv_hi p).

Definition extent_holds (iota : rinterp) (rho : list (val Abs)) (M : machine) (x : extent) : Prop :=
  exists a, mc_mem M (fst (iota (ex_region x))) = Some a /\
    al_size a = value Abs I rho (ex_leaves x) /\ al_storage a = ex_storage x.

Definition guard_holds (iota : rinterp) (rho : list (val Abs)) (M : machine) (g : guarded) : Prop :=
  pv_ptr (gd_prov g) = gd_ptr g /\
  (is_open M g = true ->
     prov_holds iota rho M (gd_prov g) /\ Forall (extent_holds iota rho M) (gd_extents g)).

Definition facts_hold (iota : rinterp) (rho : list (val Abs)) (M : machine) (R : rstate) : Prop :=
  Forall (prov_holds iota rho M) (rs_provs R) /\ Forall (extent_holds iota rho M) (rs_extents R) /\
  Forall (null_holds M) (rs_null R) /\ Forall (guard_holds iota rho M) (rs_guarded R).

Definition valid_in (iota : rinterp) (rho : list (val Abs)) (M : machine) (R : rstate) (F : frame) : Prop :=
  cvalid (mc_mem M) (eff_chunks iota rho M R ++ fr_chunks F) (eff_tokens iota M R ++ fr_tokens F) /\
  facts_hold iota rho M R.

(* Valid(S, R ⊎ F) of MEM-015 and MEM-016. *)
Definition valid (rho : list (val Abs)) (M : machine) (R : rstate) (F : frame) : Prop :=
  machine_ok M /\ exists iota, valid_in iota rho M R F.

(* S ⊨ Γ. *)
Definition sat (rho : list (val Abs)) (G : list prop) : Prop := Forall (holds Abs I rho) G.

(* A syntactic frame read as resources held elsewhere. *)
Definition frame_of (iota : rinterp) (rho : list (val Abs)) (M : machine) (R : rstate) : frame :=
  {| fr_chunks := eff_chunks iota rho M R; fr_tokens := eff_tokens iota M R |}.

Definition frame_union (F G : frame) : frame :=
  {| fr_chunks := fr_chunks F ++ fr_chunks G; fr_tokens := fr_tokens F ++ fr_tokens G |}.

(* ------------------------------------------------------------------------ *)
(* Validity of composed and rearranged states.                               *)

Lemma eff_chunks_union : forall iota rho M A B,
  Permutation (eff_chunks iota rho M (rs_union A B))
              (eff_chunks iota rho M A ++ eff_chunks iota rho M B).
Proof.
  intros. unfold eff_chunks. cbn [rs_union rs_chunks rs_guarded].
  rewrite open_chunks_app, <- map_app. apply Permutation_map.
  rewrite <- !app_assoc. apply Permutation_app_head.
  rewrite !app_assoc. apply Permutation_app_tail. apply Permutation_app_comm.
Qed.

Lemma eff_tokens_union : forall iota M A B,
  Permutation (eff_tokens iota M (rs_union A B)) (eff_tokens iota M A ++ eff_tokens iota M B).
Proof.
  intros. unfold eff_tokens. cbn [rs_union rs_releases rs_guarded].
  rewrite open_releases_app, <- map_app. apply Permutation_map.
  rewrite <- !app_assoc. apply Permutation_app_head.
  rewrite !app_assoc. apply Permutation_app_tail. apply Permutation_app_comm.
Qed.

Lemma facts_hold_union : forall iota rho M A B,
  facts_hold iota rho M (rs_union A B) <-> facts_hold iota rho M A /\ facts_hold iota rho M B.
Proof.
  intros. unfold facts_hold. cbn [rs_union rs_provs rs_extents rs_null rs_guarded].
  rewrite !Forall_app. tauto.
Qed.

(* The frame property of the composition: R ⊎ R2 is valid with F exactly
   where R is valid with R2's resources held elsewhere, and R2's facts hold. *)
Theorem valid_in_union : forall iota rho M A B F,
  valid_in iota rho M (rs_union A B) F <->
  valid_in iota rho M A (frame_union (frame_of iota rho M B) F) /\ facts_hold iota rho M B.
Proof.
  intros iota rho M A B F. unfold valid_in, frame_union, frame_of. cbn [fr_chunks fr_tokens].
  rewrite facts_hold_union.
  assert (Pc : Permutation (eff_chunks iota rho M (rs_union A B) ++ fr_chunks F)
                           (eff_chunks iota rho M A ++ eff_chunks iota rho M B ++ fr_chunks F)).
  { rewrite app_assoc. apply Permutation_app_tail. apply eff_chunks_union. }
  assert (Pt : Permutation (eff_tokens iota M (rs_union A B) ++ fr_tokens F)
                           (eff_tokens iota M A ++ eff_tokens iota M B ++ fr_tokens F)).
  { rewrite app_assoc. apply Permutation_app_tail. apply eff_tokens_union. }
  split.
  - intros [V [FA FB]]. split; [split; [exact (cvalid_perm _ _ _ _ _ Pc Pt V)|exact FA]|exact FB].
  - intros [[V FA] FB]. split; [|split; assumption].
    exact (cvalid_perm _ _ _ _ _ (Permutation_sym Pc) (Permutation_sym Pt) V).
Qed.

Lemma eff_chunks_perm : forall iota rho M A B,
  Permutation (rs_chunks A) (rs_chunks B) -> Permutation (rs_guarded A) (rs_guarded B) ->
  Permutation (eff_chunks iota rho M A) (eff_chunks iota rho M B).
Proof.
  intros iota rho M A B Pc Pg. unfold eff_chunks, open_chunks.
  apply Permutation_map. apply Permutation_app; [exact Pc|]. apply perm_flat_map. exact Pg.
Qed.

Lemma eff_tokens_perm : forall iota M A B,
  Permutation (rs_releases A) (rs_releases B) -> Permutation (rs_guarded A) (rs_guarded B) ->
  Permutation (eff_tokens iota M A) (eff_tokens iota M B).
Proof.
  intros iota M A B Pr Pg. unfold eff_tokens, open_releases.
  apply Permutation_map. apply Permutation_app; [exact Pr|]. apply perm_flat_map. exact Pg.
Qed.

(* Dropping linear resources and forgetting facts keeps validity: a drop is
   a leak, and no fact is invented (MEM-018). *)
Theorem valid_in_shrink : forall iota rho M A B F dc dr dg,
  Permutation (rs_chunks A) (rs_chunks B ++ dc) ->
  Permutation (rs_releases A) (rs_releases B ++ dr) ->
  Permutation (rs_guarded A) (rs_guarded B ++ dg) ->
  facts_within B A ->
  valid_in iota rho M A F -> valid_in iota rho M B F.
Proof.
  intros iota rho M A B F dc dr dg Pc Pr Pg [Ip [Ix In]] [V (FP & FX & FN & FG)].
  set (X := {| rs_chunks := dc; rs_releases := dr; rs_guarded := dg;
               rs_provs := []; rs_extents := []; rs_null := []; rs_stored := [] |}).
  assert (Ec : Permutation (eff_chunks iota rho M A) (eff_chunks iota rho M B ++ eff_chunks iota rho M X)).
  { eapply perm_trans; [|apply eff_chunks_union]. apply eff_chunks_perm; assumption. }
  assert (Et : Permutation (eff_tokens iota M A) (eff_tokens iota M B ++ eff_tokens iota M X)).
  { eapply perm_trans; [|apply eff_tokens_union]. apply eff_tokens_perm; assumption. }
  split.
  - refine (cvalid_drop_perm _ _ _ (eff_chunks iota rho M X) _ _ (eff_tokens iota M X) _ _ V).
    + eapply perm_trans; [apply Permutation_app_tail; exact Ec|]. apply perm_swap_tail.
    + eapply perm_trans; [apply Permutation_app_tail; exact Et|]. apply perm_swap_tail.
  - split; [exact (forall_sub _ _ _ _ Ip FP)|].
    split; [exact (forall_sub _ _ _ _ Ix FX)|].
    split; [exact (forall_sub _ _ _ _ In FN)|].
    apply (forall_sub _ _ _ _ (fun g Hg => Permutation_in g (Permutation_sym Pg) (in_or_app _ _ _ (or_introl Hg))) FG).
Qed.

(* Arrival at an edge's target (arrive of check_steps.cpp): the same linear
   atoms as multisets, and no fact the edge does not establish. *)
Corollary valid_in_arrive : forall iota rho M A B F,
  same_linear A B -> facts_within B A -> valid_in iota rho M A F -> valid_in iota rho M B F.
Proof.
  intros iota rho M A B F [Pc [Pr Pg]] Fw.
  apply (valid_in_shrink iota rho M A B F [] [] []); try rewrite app_nil_r; assumption.
Qed.

Corollary valid_arrive : forall rho M A B F,
  same_linear A B -> facts_within B A -> valid rho M A F -> valid rho M B F.
Proof.
  intros rho M A B F S W [Ok [iota V]]. split; [exact Ok|]. exists iota.
  exact (valid_in_arrive iota rho M A B F S W V).
Qed.

(* A pointer variable no guarded resource is held under gets a new value:
   the state, with every fact of that pointer erased, stays valid. *)
Theorem valid_in_overwrite : forall iota rho M R F p v,
  unguarded R p -> valid_in iota rho M R F -> valid_in iota rho (set_ptr M p v) (overwrite R p) F.
Proof.
  intros iota rho M R F p v U [V (FP & FX & FN & FG)].
  assert (Ec : eff_chunks iota rho (set_ptr M p v) (overwrite R p) = eff_chunks iota rho M R).
  { unfold eff_chunks. cbn [overwrite rs_chunks rs_guarded]. now rewrite open_chunks_set_ptr. }
  assert (Et : eff_tokens iota (set_ptr M p v) (overwrite R p) = eff_tokens iota M R).
  { unfold eff_tokens. cbn [overwrite rs_releases rs_guarded]. now rewrite open_releases_set_ptr. }
  split; [rewrite Ec, Et; exact V|].
  cbn [overwrite rs_provs rs_extents rs_null rs_guarded].
  split; [|split; [|split]].
  - rewrite Forall_forall in *. intros f Hf. apply filter_In in Hf as [Hf Ne].
    apply negb_true_iff, Nat.eqb_neq in Ne. destruct (FP f Hf) as [Ptr Bd].
    split; [|exact Bd]. unfold set_ptr. cbn [mc_ptr]. now rewrite (proj2 (Nat.eqb_neq _ _) Ne).
  - rewrite Forall_forall in *. intros x Hx. exact (FX x Hx).
  - rewrite Forall_forall in *. intros q Hq. apply filter_In in Hq as [Hq Ne].
    apply negb_true_iff, Nat.eqb_neq in Ne. unfold null_holds, set_ptr. cbn [mc_ptr].
    rewrite (proj2 (Nat.eqb_neq _ _) Ne). exact (FN q Hq).
  - rewrite Forall_forall in *. intros g Hg. destruct (FG g Hg) as [Same Open].
    split; [exact Same|]. rewrite is_open_set_ptr by exact (U g Hg). intros O.
    destruct (Open O) as [[Ptr Bd] Xs]. split; [split; [|exact Bd]|exact Xs].
    unfold set_ptr. cbn [mc_ptr]. rewrite Same in *. rewrite (proj2 (Nat.eqb_neq _ _) (U g Hg)). exact Ptr.
Qed.

(* A region the state does not mention may be bound anew (MEM-008). *)
Lemma ichunk_rupdate : forall iota rho r x c, fp_region (ch_fp c) <> r ->
  ichunk (rupdate iota r x) rho c = ichunk iota rho c.
Proof.
  intros iota rho r x c H. unfold ichunk, rupdate. now rewrite (proj2 (Nat.eqb_neq _ _) H).
Qed.

Lemma itoken_rupdate : forall iota r x t, rl_region t <> r -> itoken (rupdate iota r x) t = itoken iota t.
Proof. intros iota r x t H. unfold itoken, rupdate. now rewrite (proj2 (Nat.eqb_neq _ _) H). Qed.

Lemma prov_holds_rupdate : forall iota rho M r x p, pv_region p <> r ->
  prov_holds (rupdate iota r x) rho M p <-> prov_holds iota rho M p.
Proof.
  intros iota rho M r x p H. unfold prov_holds, rupdate. now rewrite (proj2 (Nat.eqb_neq _ _) H).
Qed.

Lemma extent_holds_rupdate : forall iota rho M r y x, ex_region x <> r ->
  extent_holds (rupdate iota r y) rho M x <-> extent_holds iota rho M x.
Proof.
  intros iota rho M r y x H. unfold extent_holds, rupdate. now rewrite (proj2 (Nat.eqb_neq _ _) H).
Qed.

Theorem valid_in_rupdate : forall iota rho M R F r x,
  region_free R r -> valid_in iota rho M R F -> valid_in (rupdate iota r x) rho M R F.
Proof.
  intros iota rho M R F r x (Fc & Fr & Fg & Fp & Fx) [V (FP & FX & FN & FG)].
  assert (Ec : eff_chunks (rupdate iota r x) rho M R = eff_chunks iota rho M R).
  { unfold eff_chunks. apply map_ext_in. intros c Hc. apply ichunk_rupdate.
    apply in_app_iff in Hc as [Hc|Hc]; [exact (Fc c Hc)|].
    destruct (in_open_chunks _ _ _ Hc) as (g & Hg & _ & Hcg). exact (proj1 (proj2 (Fg g Hg)) c Hcg). }
  assert (Et : eff_tokens (rupdate iota r x) M R = eff_tokens iota M R).
  { unfold eff_tokens. apply map_ext_in. intros t Ht. apply itoken_rupdate.
    apply in_app_iff in Ht as [Ht|Ht]; [exact (Fr t Ht)|].
    destruct (in_open_releases _ _ _ Ht) as (g & Hg & _ & Htg).
    exact (proj1 (proj2 (proj2 (Fg g Hg))) t Htg). }
  split; [rewrite Ec, Et; exact V|].
  split; [|split; [|split]].
  - rewrite Forall_forall in *. intros p Hp. apply prov_holds_rupdate; [exact (Fp p Hp)|exact (FP p Hp)].
  - rewrite Forall_forall in *. intros y Hy. apply extent_holds_rupdate; [exact (Fx y Hy)|exact (FX y Hy)].
  - exact FN.
  - rewrite Forall_forall in *. intros g Hg. destruct (FG g Hg) as [Same Open].
    destruct (Fg g Hg) as (Gp & _ & _ & Gx).
    split; [exact Same|]. intros O. destruct (Open O) as [Pv Xs].
    split; [apply prov_holds_rupdate; assumption|].
    rewrite Forall_forall in *. intros y Hy. apply extent_holds_rupdate; [exact (Gx y Hy)|exact (Xs y Hy)].
Qed.

(* A memory change that keeps every block's metadata and every pointer
   keeps every fact (provenance, extents and null facts are persistent). *)
Theorem facts_hold_mem : forall iota rho M M' R,
  (forall p, mc_ptr M' p = mc_ptr M p) -> mem_keeps (mc_mem M) (mc_mem M') ->
  facts_hold iota rho M R -> facts_hold iota rho M' R.
Proof.
  intros iota rho M M' R Hp Hm (FP & FX & FN & FG).
  assert (Prov : forall f, prov_holds iota rho M f -> prov_holds iota rho M' f).
  { intros f [Ptr Bd]. split; [rewrite Hp; exact Ptr|exact Bd]. }
  assert (Ext : forall x, extent_holds iota rho M x -> extent_holds iota rho M' x).
  { intros x (a & Ha & Sz & St). destruct (Hm _ _ Ha) as (a' & Ha' & Sz' & St' & _).
    exists a'. split; [exact Ha'|]. split; congruence. }
  split; [|split; [|split]].
  - eapply Forall_impl; [exact Prov|exact FP].
  - eapply Forall_impl; [exact Ext|exact FX].
  - eapply Forall_impl; [|exact FN]. intros q H. unfold null_holds in *. rewrite Hp. exact H.
  - eapply Forall_impl; [|exact FG]. intros g [Same Open]. split; [exact Same|].
    rewrite (is_open_ptr M M' g Hp). intros O. destruct (Open O) as [Pv Xs].
    split; [exact (Prov _ Pv)|]. eapply Forall_impl; [exact Ext|exact Xs].
Qed.

Lemma eff_chunks_ptr : forall iota rho M M' R, (forall p, mc_ptr M' p = mc_ptr M p) ->
  eff_chunks iota rho M' R = eff_chunks iota rho M R.
Proof. intros. unfold eff_chunks. now rewrite (open_chunks_ptr M M'). Qed.

Lemma eff_tokens_ptr : forall iota M M' R, (forall p, mc_ptr M' p = mc_ptr M p) ->
  eff_tokens iota M' R = eff_tokens iota M R.
Proof. intros. unfold eff_tokens. now rewrite (open_releases_ptr M M'). Qed.

(* The chunk at index k of the state, read concretely, and the rest. *)
Lemma eff_take : forall iota rho M R k c, nth_error (rs_chunks R) k = Some c ->
  Permutation (eff_chunks iota rho M R) (ichunk iota rho c :: eff_chunks iota rho M (drop_chunk R k)).
Proof.
  intros iota rho M R k c H. unfold eff_chunks. cbn [drop_chunk rs_chunks rs_guarded].
  change (ichunk iota rho c :: map (ichunk iota rho) (remove_at k (rs_chunks R) ++ open_chunks M (rs_guarded R)))
    with (map (ichunk iota rho) ((c :: remove_at k (rs_chunks R)) ++ open_chunks M (rs_guarded R))).
  apply Permutation_map. apply Permutation_app_tail. apply remove_at_perm. exact H.
Qed.

Lemma sat_app : forall rho G H, sat rho (G ++ H) <-> sat rho G /\ sat rho H.
Proof. intros. unfold sat. apply Forall_app. Qed.

End Validity.

Lemma frame_keeps_union_r : forall A F mem mem', frame_keeps (frame_union A F) mem mem' -> frame_keeps F mem mem'.
Proof. intros A F mem mem' H c Hc. apply H. cbn [fr_chunks frame_union]. apply in_or_app. right. exact Hc. Qed.
