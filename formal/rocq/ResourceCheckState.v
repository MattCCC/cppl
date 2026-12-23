(* Decision procedures over resource states for the checking procedure
   (docs/SPEC.md MEM-018, MEM-021; resource/src/check_state.cpp).

   Equality of atoms by their spelling (the checker's operator==), the
   multiset equality of the linear atoms (same_linear, check_state.cpp
   same_multiset) and of the stored leaves (same_stored_b), the inclusion of
   facts (facts_within, subset), the removal of one equal atom
   (check_call.cpp consume), and boolean forms of the scope and shape
   predicates of ResourceInstance.v. Each is proven to give the Prop the
   judgment and the soundness theorems use. *)

From Stdlib Require Import ZArith List Bool Lia Permutation String.
Import ListNotations.
From CppL Require Import Syntax Semantics Resource ResourceTerms ResourceValid ResourceStep ResourceRename
  ResourceJudgment ResourceInstance ResourceCheck.

Local Open Scope nat_scope.

(* ------------------------------------------------------------------------ *)
(* Equality of atoms.                                                        *)

Definition frac_eqb (a b : frac) : bool := Z.eqb (fnum a) (fnum b) && Nat.eqb (fexp a) (fexp b).

Lemma frac_eqb_eq : forall a b, frac_eqb a b = true -> a = b.
Proof.
  intros [x e] [y g] H. unfold frac_eqb in H. cbn [fnum fexp] in H. apply andb_true_iff in H as [H1 H2].
  apply Z.eqb_eq in H1. apply Nat.eqb_eq in H2. subst. reflexivity.
Qed.

Lemma ostate_eqb_eq : forall a b, ostate_eqb a b = true -> a = b.
Proof. intros [] [] H; cbn in H; first [reflexivity|discriminate H]. Qed.

Definition storage_eqb (a b : storage) : bool :=
  match a, b with
  | Automatic, Automatic | Temporary, Temporary | Static, Static | ThreadLocal, ThreadLocal
  | Dynamic, Dynamic | Caller, Caller => true
  | _, _ => false
  end.

Lemma storage_eqb_eq : forall a b, storage_eqb a b = true -> a = b.
Proof. intros [] [] H; cbn in H; first [reflexivity|discriminate H]. Qed.

Definition fp_eqb (a b : footprint) : bool :=
  Nat.eqb (fp_region a) (fp_region b) && Nat.eqb (fp_gen a) (fp_gen b) && term_eqb (fp_lo a) (fp_lo b) &&
  term_eqb (fp_hi a) (fp_hi b).

Lemma fp_eqb_eq : forall a b, fp_eqb a b = true -> a = b.
Proof.
  intros [r g l h] [r' g' l' h'] H. unfold fp_eqb in H. cbn [fp_region fp_gen fp_lo fp_hi] in H.
  rewrite !andb_true_iff in H. destruct H as [[[H1 H2] H3] H4].
  apply Nat.eqb_eq in H1, H2. apply term_eqb_eq in H3, H4. subst. reflexivity.
Qed.

Definition chunk_eqb (a b : chunk) : bool :=
  fp_eqb (ch_fp a) (ch_fp b) && frac_eqb (ch_perm a) (ch_perm b) && ostate_eqb (ch_state a) (ch_state b) &&
  Nat.eqb (ch_version a) (ch_version b).

Lemma chunk_eqb_eq : forall a b, chunk_eqb a b = true -> a = b.
Proof.
  intros [f p s v] [f' p' s' v'] H. unfold chunk_eqb in H. cbn [ch_fp ch_perm ch_state ch_version] in H.
  rewrite !andb_true_iff in H. destruct H as [[[H1 H2] H3] H4].
  apply fp_eqb_eq in H1. apply frac_eqb_eq in H2. apply ostate_eqb_eq in H3. apply Nat.eqb_eq in H4.
  subst. reflexivity.
Qed.

Definition release_eqb (a b : release) : bool :=
  Nat.eqb (rl_region a) (rl_region b) && rform_eqb (rl_form a) (rl_form b) && String.eqb (rl_dealloc a) (rl_dealloc b) &&
  Bool.eqb (rl_owned a) (rl_owned b).

Lemma release_eqb_eq : forall a b, release_eqb a b = true -> a = b.
Proof.
  intros [r f d o] [r' f' d' o'] H. unfold release_eqb in H. cbn [rl_region rl_form rl_dealloc rl_owned] in H.
  rewrite !andb_true_iff in H. destruct H as [[[H1 H2] H3] H4].
  apply Nat.eqb_eq in H1. apply rform_eqb_ok in H2. apply String.eqb_eq in H3. apply Bool.eqb_prop in H4.
  subst. reflexivity.
Qed.

Definition prov_eqb (a b : provenance) : bool :=
  Nat.eqb (pv_ptr a) (pv_ptr b) && Nat.eqb (pv_region a) (pv_region b) && Nat.eqb (pv_gen a) (pv_gen b) &&
  term_eqb (pv_off a) (pv_off b) && term_eqb (pv_lo a) (pv_lo b) && term_eqb (pv_hi a) (pv_hi b) &&
  Nat.eqb (pv_stride a) (pv_stride b).

Lemma prov_eqb_eq : forall a b, prov_eqb a b = true -> a = b.
Proof.
  intros [p r g o l h s] [p' r' g' o' l' h' s'] H. unfold prov_eqb in H.
  cbn [pv_ptr pv_region pv_gen pv_off pv_lo pv_hi pv_stride] in H.
  rewrite !andb_true_iff in H. destruct H as [[[[[[H1 H2] H3] H4] H5] H6] H7].
  apply Nat.eqb_eq in H1, H2, H3, H7. apply term_eqb_eq in H4, H5, H6. subst. reflexivity.
Qed.

Definition extent_eqb (a b : extent) : bool :=
  Nat.eqb (ex_region a) (ex_region b) && term_eqb (ex_leaves a) (ex_leaves b) && storage_eqb (ex_storage a) (ex_storage b).

Lemma extent_eqb_eq : forall a b, extent_eqb a b = true -> a = b.
Proof.
  intros [r n s] [r' n' s'] H. unfold extent_eqb in H. cbn [ex_region ex_leaves ex_storage] in H.
  rewrite !andb_true_iff in H. destruct H as [[H1 H2] H3].
  apply Nat.eqb_eq in H1. apply term_eqb_eq in H2. apply storage_eqb_eq in H3. subst. reflexivity.
Qed.

Fixpoint list_eqb {A : Type} (eqb : A -> A -> bool) (xs ys : list A) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs', y :: ys' => eqb x y && list_eqb eqb xs' ys'
  | _, _ => false
  end.

Lemma list_eqb_eq : forall (A : Type) (eqb : A -> A -> bool), (forall a b, eqb a b = true -> a = b) ->
  forall xs ys, list_eqb eqb xs ys = true -> xs = ys.
Proof.
  intros A eqb E xs. induction xs as [|x xs IH]; intros [|y ys] H; cbn in H; try discriminate H; [reflexivity|].
  apply andb_true_iff in H as [H1 H2]. rewrite (E x y H1), (IH ys H2). reflexivity.
Qed.

Definition guarded_eqb (a b : guarded) : bool :=
  Nat.eqb (gd_ptr a) (gd_ptr b) && prov_eqb (gd_prov a) (gd_prov b) && list_eqb chunk_eqb (gd_chunks a) (gd_chunks b) &&
  list_eqb release_eqb (gd_releases a) (gd_releases b) && list_eqb extent_eqb (gd_extents a) (gd_extents b).

Lemma guarded_eqb_eq : forall a b, guarded_eqb a b = true -> a = b.
Proof.
  intros [p f cs ts xs] [p' f' cs' ts' xs'] H. unfold guarded_eqb in H.
  cbn [gd_ptr gd_prov gd_chunks gd_releases gd_extents] in H.
  rewrite !andb_true_iff in H. destruct H as [[[[H1 H2] H3] H4] H5].
  apply Nat.eqb_eq in H1. apply prov_eqb_eq in H2.
  apply (list_eqb_eq _ _ chunk_eqb_eq) in H3. apply (list_eqb_eq _ _ release_eqb_eq) in H4.
  apply (list_eqb_eq _ _ extent_eqb_eq) in H5. subst. reflexivity.
Qed.

(* A stored leaf (state.hpp Stored, operator==): its holder, the pointer
   variable it is open with, whether its pointer is null and what it owns. *)
Definition nullness_eqb (a b : nullness) : bool :=
  match a, b with
  | SNotNull, SNotNull | SNull, SNull | SMaybeNull, SMaybeNull => true
  | _, _ => false
  end.

Lemma nullness_eqb_eq : forall a b, nullness_eqb a b = true -> a = b.
Proof. intros [] [] H; cbn in H; first [reflexivity|discriminate H]. Qed.

Definition ownership_eqb (a b : ownership) : bool :=
  Nat.eqb (ow_leaves a) (ow_leaves b) && Nat.eqb (ow_stride a) (ow_stride b) && ostate_eqb (ow_state a) (ow_state b) &&
  rform_eqb (ow_form a) (ow_form b) && String.eqb (ow_dealloc a) (ow_dealloc b).

Lemma ownership_eqb_eq : forall a b, ownership_eqb a b = true -> a = b.
Proof.
  intros [n s st f d] [n' s' st' f' d'] H. unfold ownership_eqb in H.
  cbn [ow_leaves ow_stride ow_state ow_form ow_dealloc] in H.
  rewrite !andb_true_iff in H. destruct H as [[[[H1 H2] H3] H4] H5].
  apply Nat.eqb_eq in H1, H2. apply ostate_eqb_eq in H3. apply rform_eqb_ok in H4. apply String.eqb_eq in H5.
  subst. reflexivity.
Qed.

Definition option_eqb {A : Type} (eqb : A -> A -> bool) (a b : option A) : bool :=
  match a, b with
  | Some x, Some y => eqb x y
  | None, None => true
  | _, _ => false
  end.

Lemma option_eqb_eq : forall (A : Type) (eqb : A -> A -> bool), (forall a b, eqb a b = true -> a = b) ->
  forall a b, option_eqb eqb a b = true -> a = b.
Proof.
  intros A eqb E [x|] [y|] H; cbn in H; try discriminate H; [rewrite (E x y H); reflexivity|reflexivity].
Qed.

Lemma nat_eqb_eq : forall a b, Nat.eqb a b = true -> a = b.
Proof. intros a b H. apply Nat.eqb_eq. exact H. Qed.

Definition stored_eqb (a b : stored) : bool :=
  chunk_eqb (sd_holder a) (sd_holder b) && option_eqb Nat.eqb (sd_opened a) (sd_opened b) &&
  nullness_eqb (sd_nullness a) (sd_nullness b) && option_eqb ownership_eqb (sd_owns a) (sd_owns b).

Lemma stored_eqb_eq : forall a b, stored_eqb a b = true -> a = b.
Proof.
  intros [h o n w] [h' o' n' w'] H. unfold stored_eqb in H. cbn [sd_holder sd_opened sd_nullness sd_owns] in H.
  rewrite !andb_true_iff in H. destruct H as [[[H1 H2] H3] H4].
  apply chunk_eqb_eq in H1. apply (option_eqb_eq _ _ nat_eqb_eq) in H2. apply nullness_eqb_eq in H3.
  apply (option_eqb_eq _ _ ownership_eqb_eq) in H4. subst. reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* Multisets and inclusion.                                                  *)

Section Multiset.
Context {A : Type} (eqb : A -> A -> bool) (eqb_eq : forall a b, eqb a b = true -> a = b).

(* consume of check_call.cpp: the first equal item removed. *)
Fixpoint remove_one (x : A) (l : list A) : option (list A) :=
  match l with
  | [] => None
  | y :: rest => if eqb x y then Some rest else option_map (cons y) (remove_one x rest)
  end.

Lemma remove_one_perm : forall x l l', remove_one x l = Some l' -> Permutation l (x :: l').
Proof.
  intros x l. induction l as [|y rest IH]; intros l' H; cbn in H; [discriminate H|].
  destruct (eqb x y) eqn:E.
  - injection H as <-. rewrite (eqb_eq x y E). reflexivity.
  - destruct (remove_one x rest) as [r|] eqn:Er; cbn in H; [|discriminate H]. injection H as <-.
    eapply perm_trans; [apply perm_skip; exact (IH r eq_refl)|]. apply perm_swap.
Qed.

(* Each item of xs removed from l in turn. *)
Fixpoint consume_all (xs l : list A) : option (list A) :=
  match xs with
  | [] => Some l
  | x :: rest => match remove_one x l with Some l1 => consume_all rest l1 | None => None end
  end.

Lemma consume_all_perm : forall xs l r, consume_all xs l = Some r -> Permutation l (xs ++ r).
Proof.
  intros xs. induction xs as [|x rest IH]; intros l r H; cbn in H.
  - injection H as <-. reflexivity.
  - destruct (remove_one x l) as [l1|] eqn:E; [|discriminate H].
    eapply perm_trans; [exact (remove_one_perm x l l1 E)|]. cbn. apply perm_skip. exact (IH l1 r H).
Qed.

(* same_multiset of check_state.cpp. *)
Definition perm_b (xs ys : list A) : bool :=
  match consume_all xs ys with Some [] => true | _ => false end.

Lemma perm_b_perm : forall xs ys, perm_b xs ys = true -> Permutation xs ys.
Proof.
  intros xs ys H. unfold perm_b in H. destruct (consume_all xs ys) as [[|z zs]|] eqn:E; try discriminate H.
  apply Permutation_sym. rewrite <- (app_nil_r xs). exact (consume_all_perm xs ys [] E).
Qed.

(* contains and subset of check_support.hpp and check_state.cpp. *)
Definition mem_b (x : A) (l : list A) : bool := existsb (eqb x) l.

Lemma mem_b_in : forall x l, mem_b x l = true -> In x l.
Proof.
  intros x l H. unfold mem_b in H. apply existsb_exists in H as (y & Hy & E).
  rewrite (eqb_eq x y E). exact Hy.
Qed.

Definition incl_b (xs ys : list A) : bool := forallb (fun x => mem_b x ys) xs.

Lemma incl_b_incl : forall xs ys, incl_b xs ys = true -> incl xs ys.
Proof.
  intros xs ys H x Hx. unfold incl_b in H. rewrite forallb_forall in H. exact (mem_b_in x ys (H x Hx)).
Qed.

End Multiset.

(* ------------------------------------------------------------------------ *)
(* States.                                                                   *)

Definition same_linear_b (A B : rstate) : bool :=
  perm_b chunk_eqb (rs_chunks A) (rs_chunks B) && perm_b release_eqb (rs_releases A) (rs_releases B) &&
  perm_b guarded_eqb (rs_guarded A) (rs_guarded B).

Lemma same_linear_b_ok : forall A B, same_linear_b A B = true -> same_linear A B.
Proof.
  intros A B H. unfold same_linear_b in H. rewrite !andb_true_iff in H. destruct H as [[H1 H2] H3].
  split; [exact (perm_b_perm _ chunk_eqb_eq _ _ H1)|].
  split; [exact (perm_b_perm _ release_eqb_eq _ _ H2)|exact (perm_b_perm _ guarded_eqb_eq _ _ H3)].
Qed.

(* The fourth multiset same_linear of check_state.cpp compares: the stored
   leaves, each with what it is open with or owns (MEM-070). *)
Definition same_stored_b (A B : rstate) : bool := perm_b stored_eqb (rs_stored A) (rs_stored B).

Lemma same_stored_b_ok : forall A B, same_stored_b A B = true -> Permutation (rs_stored A) (rs_stored B).
Proof. intros A B H. exact (perm_b_perm _ stored_eqb_eq _ _ H). Qed.

Definition facts_within_b (A B : rstate) : bool :=
  incl_b prov_eqb (rs_provs A) (rs_provs B) && incl_b extent_eqb (rs_extents A) (rs_extents B) &&
  incl_b Nat.eqb (rs_null A) (rs_null B).

Lemma facts_within_b_ok : forall A B, facts_within_b A B = true -> facts_within A B.
Proof.
  intros A B H. unfold facts_within_b in H. rewrite !andb_true_iff in H. destruct H as [[H1 H2] H3].
  split; [exact (incl_b_incl _ prov_eqb_eq _ _ H1)|].
  split; [exact (incl_b_incl _ extent_eqb_eq _ _ H2)|exact (incl_b_incl _ nat_eqb_eq _ _ H3)].
Qed.

Definition guarded_wf_b (S : rstate) : bool := forallb (fun g => Nat.eqb (pv_ptr (gd_prov g)) (gd_ptr g)) (rs_guarded S).

Lemma guarded_wf_b_ok : forall S, guarded_wf_b S = true -> guarded_wf S.
Proof.
  intros S H. unfold guarded_wf_b in H. unfold guarded_wf. rewrite Forall_forall. rewrite forallb_forall in H.
  intros g Hg. apply Nat.eqb_eq. exact (H g Hg).
Qed.

Lemma forallb_Forall : forall (A : Type) (f : A -> bool) (P : A -> Prop) l, (forall x, f x = true -> P x) ->
  forallb f l = true -> Forall P l.
Proof.
  intros A f P l Hf H. rewrite Forall_forall. rewrite forallb_forall in H. intros x Hx. exact (Hf x (H x Hx)).
Qed.

Definition regions_in_b (p : region -> bool) (S : rstate) : bool :=
  forallb (fun c => p (fp_region (ch_fp c))) (rs_chunks S) && forallb (fun t => p (rl_region t)) (rs_releases S) &&
  forallb (fun g => p (pv_region (gd_prov g)) && forallb (fun c => p (fp_region (ch_fp c))) (gd_chunks g) &&
                    forallb (fun t => p (rl_region t)) (gd_releases g) &&
                    forallb (fun x => p (ex_region x)) (gd_extents g)) (rs_guarded S) &&
  forallb (fun f => p (pv_region f)) (rs_provs S) && forallb (fun x => p (ex_region x)) (rs_extents S).

Lemma regions_in_b_ok : forall p S, regions_in_b p S = true -> regions_in (fun r => p r = true) S.
Proof.
  intros p S H. unfold regions_in_b in H. rewrite !andb_true_iff in H. destruct H as [[[[H1 H2] H3] H4] H5].
  split; [exact (forallb_Forall _ _ _ _ (fun x E => E) H1)|].
  split; [exact (forallb_Forall _ _ _ _ (fun x E => E) H2)|].
  split; [|split; [exact (forallb_Forall _ _ _ _ (fun x E => E) H4)|exact (forallb_Forall _ _ _ _ (fun x E => E) H5)]].
  refine (forallb_Forall _ _ _ _ _ H3). intros g G. rewrite !andb_true_iff in G. destruct G as [[[G1 G2] G3] G4].
  split; [exact G1|]. split; [exact (forallb_Forall _ _ _ _ (fun x E => E) G2)|].
  split; [exact (forallb_Forall _ _ _ _ (fun x E => E) G3)|exact (forallb_Forall _ _ _ _ (fun x E => E) G4)].
Qed.

Definition ptrs_in_b (p : pvar -> bool) (S : rstate) : bool :=
  forallb (fun f => p (pv_ptr f)) (rs_provs S) && forallb p (rs_null S) && forallb (fun g => p (gd_ptr g)) (rs_guarded S).

Lemma ptrs_in_b_ok : forall p S, ptrs_in_b p S = true -> ptrs_in (fun i => p i = true) S.
Proof.
  intros p S H. unfold ptrs_in_b in H. rewrite !andb_true_iff in H. destruct H as [[H1 H2] H3].
  split; [exact (forallb_Forall _ _ _ _ (fun x E => E) H1)|].
  split; [exact (forallb_Forall _ _ _ _ (fun x E => E) H2)|exact (forallb_Forall _ _ _ _ (fun x E => E) H3)].
Qed.

Lemma ptrs_in_lt : forall n S, ptrs_in_b (fun i => i <? n) S = true -> ptrs_in (fun i => i < n) S.
Proof.
  intros n S H. refine (ptrs_in_impl _ _ _ _ (ptrs_in_b_ok _ _ H)). intros i E. apply Nat.ltb_lt. exact E.
Qed.

Lemma regions_in_lt : forall n S, regions_in_b (fun j => j <? n) S = true -> regions_in (fun j => j < n) S.
Proof.
  intros n S H. refine (regions_in_impl _ _ _ _ (regions_in_b_ok _ _ H)). intros j E. apply Nat.ltb_lt. exact E.
Qed.

Fixpoint nodup_b (l : list nat) : bool :=
  match l with
  | [] => true
  | x :: rest => negb (existsb (Nat.eqb x) rest) && nodup_b rest
  end.

Lemma in_existsb_eqb : forall x l, In x l -> existsb (Nat.eqb x) l = true.
Proof. intros x l H. apply existsb_exists. exists x. split; [exact H|apply Nat.eqb_refl]. Qed.

Lemma not_in_b : forall x l, negb (existsb (Nat.eqb x) l) = true -> ~ In x l.
Proof. intros x l H Hin. rewrite (in_existsb_eqb x l Hin) in H. discriminate H. Qed.

Lemma nodup_b_ok : forall l, nodup_b l = true -> NoDup l.
Proof.
  induction l as [|x rest IH]; intros H; cbn in H; [constructor|].
  apply andb_true_iff in H as [H1 H2]. constructor; [exact (not_in_b x rest H1)|exact (IH H2)].
Qed.

Definition is_none {A : Type} (o : option A) : bool := match o with None => true | Some _ => false end.

Lemma is_none_ok : forall (A : Type) (o : option A), is_none o = true -> o = None.
Proof. intros A [x|] H; [discriminate H|reflexivity]. Qed.

Definition is_some {A : Type} (o : option A) : bool := match o with None => false | Some _ => true end.

Lemma is_some_ok : forall (A : Type) (o : option A), is_some o = true -> exists x, o = Some x.
Proof. intros A [x|] H; [exists x; reflexivity|discriminate H]. Qed.
