(* Bounded coefficient operations and forward Reader loops. These are
   success refinements of Normalize's existing polynomial functions.
   Map ordering, native machine evaluation and source translation still
   require their own correspondence proofs. *)
From Stdlib Require Import ZArith List Bool Lia.
From CppL Require Import Syntax Normalize NativeFloatBits.
Import ListNotations.
Open Scope Z_scope.

Definition word_modulus : Z := 2 ^ 64.
Definition machine_modulus (m : Z) : Prop :=
  0 < m /\ exists q, word_modulus = q * m.
Definition coefficient_modulus (m : Z) : Prop := m = 0 \/ machine_modulus m.
Definition math_coefficient (z : Z) : option Z :=
  if ((- (2 ^ 127) + 1 <=? z) && (z <? 2 ^ 127)) then Some z else None.
Definition machine_coefficient (m z : Z) := (z mod word_modulus) mod m.
Definition coefficient (m z : Z) : option Z :=
  if m =? 0 then math_coefficient z else Some (machine_coefficient m z).
Definition coefficient_add (m a b : Z) : option Z :=
  if m =? 0 then math_coefficient (a+b)
  else Some (machine_coefficient m (a mod word_modulus + b mod word_modulus)).
Definition coefficient_mul (m a b : Z) : option Z :=
  if m =? 0 then math_coefficient (a*b)
  else Some (machine_coefficient m (a mod word_modulus * b mod word_modulus)).
Definition coefficient_neg (m a : Z) : option Z :=
  if m =? 0 then math_coefficient (-a)
  else Some (machine_coefficient m (- (a mod word_modulus))).

Lemma word_modulus_positive : 0 < word_modulus.
Proof. unfold word_modulus. apply Z.pow_pos_nonneg; lia. Qed.
Lemma machine_coefficient_exact : forall m z,
  machine_modulus m -> machine_coefficient m z = z mod m.
Proof.
  intros m z [M [q Q]]. unfold machine_coefficient.
  pose proof (Z.div_mod z word_modulus ltac:(pose proof word_modulus_positive; lia)) as E.
  assert (R : z mod word_modulus + (q*(z/word_modulus))*m = z).
  { replace ((q*(z/word_modulus))*m) with ((q*m)*(z/word_modulus)) by ring.
    rewrite <- Q. lia. }
  rewrite <- R at 2. rewrite Z.mod_add by lia. reflexivity.
Qed.
Lemma machine_width_modulus : forall w : Z,
  1 <= w <= 64 -> machine_modulus (2^w).
Proof.
  intros w W. split; [apply Z.pow_pos_nonneg; lia|].
  exists (2^(64-w)). unfold word_modulus.
  rewrite <- Z.pow_add_r by lia. f_equal. lia.
Qed.
Lemma math_coefficient_exact : forall z r,
  math_coefficient z = Some r -> r = z.
Proof. intros z r E. unfold math_coefficient in E. destruct (_ && _); congruence. Qed.
Lemma coefficient_exact : forall m z r,
  coefficient_modulus m -> coefficient m z = Some r -> r = z mod m.
Proof.
  intros m z r M E. unfold coefficient in E.
  destruct (m =? 0) eqn:B.
  - apply Z.eqb_eq in B. subst m. rewrite Zmod_0_r. now apply math_coefficient_exact in E.
  - destruct M as [M|M]; [subst; discriminate|]. inversion E; subst r. now apply machine_coefficient_exact.
Qed.
Lemma coefficient_add_exact : forall m a b r,
  coefficient_modulus m -> coefficient_add m a b = Some r -> r = (a+b) mod m.
Proof.
  intros m a b r M E. unfold coefficient_add in E. destruct (m =? 0) eqn:B.
  - apply Z.eqb_eq in B. subst. rewrite Zmod_0_r. now apply math_coefficient_exact in E.
  - destruct M as [M|M]; [subst; discriminate|]. inversion E; subst r.
    rewrite machine_coefficient_exact by exact M.
    destruct M as [M Q]. rewrite Zplus_mod.
    change ((machine_coefficient m a + machine_coefficient m b) mod m = (a+b) mod m).
    rewrite !machine_coefficient_exact by (split; assumption). symmetry. apply Zplus_mod.
Qed.
Lemma coefficient_mul_exact : forall m a b r,
  coefficient_modulus m -> coefficient_mul m a b = Some r -> r = (a*b) mod m.
Proof.
  intros m a b r M E. unfold coefficient_mul in E. destruct (m =? 0) eqn:B.
  - apply Z.eqb_eq in B. subst. rewrite Zmod_0_r. now apply math_coefficient_exact in E.
  - destruct M as [M|M]; [subst; discriminate|]. inversion E; subst r.
    rewrite machine_coefficient_exact by exact M.
    rewrite Zmult_mod_idemp_l. now apply machine_coefficient_exact.
Qed.

(* The mask used after unsigned arithmetic is the mathematical residue on
   each allowed width. This uses the bit operation theorem rather than a
   hypothesis that the mask is correct. *)
Lemma coefficient_mask_exact : forall w z,
  1 <= w <= 64 -> native_low_bits (z mod word_modulus) w = z mod 2^w.
Proof.
  intros w z W. rewrite native_low_bits_correct by
    (try lia; unfold uint128; pose proof (Z.mod_pos_bound z word_modulus word_modulus_positive);
     unfold word_modulus in *; lia).
  apply machine_coefficient_exact. now apply machine_width_modulus.
Qed.

Definition native_default_polynomial_terms : nat := 256%nat.

Section ReaderExecution.
Variable m : Z.
Variable max_terms : nat.
Hypothesis Hm : coefficient_modulus m.
Fixpoint execute_ins (k : list term) (c : Z) (l : list mono) : option (list mono) :=
  match l with
  | [] => Some [(k,c)]
  | (key,old)::rest =>
      if flist_eqb k key then
        match coefficient_add m old c with
        | Some r => Some (if r =? 0 then rest else (key,r)::rest)
        | None => None end
      else if flt k key then Some ((k,c)::l)
      else option_map (cons (key,old)) (execute_ins k c rest)
  end.
Lemma execute_ins_refines : forall k c l r,
  execute_ins k c l = Some r -> r = ins m k c l.
Proof.
  intros k c l. induction l as [|[key old] rest IH]; intros r E; cbn [execute_ins ins] in *.
  - congruence.
  - destruct (flist_eqb k key).
    + destruct (coefficient_add m old c) as [v|] eqn:V; [|discriminate].
      apply coefficient_add_exact in V; [|exact Hm]. subst v. congruence.
    + destruct (flt k key); [congruence|].
      destruct (execute_ins k c rest) as [v|] eqn:V; cbn [option_map] in E; [|discriminate].
      specialize (IH v ltac:(first [exact V | reflexivity])). inversion E; subst. reflexivity.
Qed.
Definition execute_accumulate_at (p : poly) (k : list term) (raw : Z) : option poly :=
  match coefficient m raw with
  | None => None
  | Some c => if c =? 0 then Some p else
      match k with
      | [] => option_map (fun v => (fst p,v)) (coefficient_add m (snd p) c)
      (* Reader checks the configured limit after each map update. A later
         cancellation cannot recover from an earlier oversized map. *)
      | _ => match execute_ins k c (fst p) with
             | Some l => if Nat.leb (length l) max_terms then Some (l,snd p) else None
             | None => None end
      end
  end.
Lemma execute_accumulate_refines_at : forall p k c r,
  execute_accumulate_at p k c = Some r -> r = accumulate m p k c.
Proof.
  intros p k c r E. unfold execute_accumulate_at in E. unfold accumulate.
  destruct (coefficient m c) as [v|] eqn:V; [|discriminate].
  apply coefficient_exact in V; [|exact Hm]. subst v.
  destruct (c mod m =? 0); [congruence|]. destruct k as [|t ts].
  - destruct (coefficient_add m (snd p) (c mod m)) as [u|] eqn:U; cbn [option_map] in E; [|discriminate].
    apply coefficient_add_exact in U; [|exact Hm]. subst u. congruence.
  - destruct (execute_ins (t::ts) (c mod m) (fst p)) as [l|] eqn:L; cbn [option_map] in E; [|discriminate].
    destruct (Nat.leb (length l) max_terms); [|discriminate].
    apply execute_ins_refines in L. subst l. congruence.
Qed.
Lemma accumulated_residue : forall p k c,
  accumulate m p k (c mod m) = accumulate m p k c.
Proof. intros. unfold accumulate. rewrite mod_mod'. reflexivity. Qed.

Definition execute_scaled_at (p : poly) (kc : mono) (scale : Z) : option poly :=
  match coefficient_mul m (snd kc) scale with
  | Some v => execute_accumulate_at p (fst kc) v | None => None end.
Lemma execute_scaled_refines_at : forall p kc scale r,
  execute_scaled_at p kc scale = Some r -> r = accumulate m p (fst kc) (snd kc * scale).
Proof.
  intros p kc scale r E. unfold execute_scaled_at in E.
  destruct (coefficient_mul m (snd kc) scale) as [v|] eqn:V; [|discriminate].
  apply coefficient_mul_exact in V; [|exact Hm]. subst v.
  apply execute_accumulate_refines_at in E. now rewrite accumulated_residue in E.
Qed.
Fixpoint checked_fold {A B : Type} (step : B -> A -> option B) (xs : list A) (acc : B) : option B :=
  match xs with [] => Some acc | x::rest =>
    match step acc x with Some next => checked_fold step rest next | None => None end end.
Lemma checked_fold_refines : forall (A B : Type) (step : B -> A -> option B) (spec : B -> A -> B),
  (forall a b r, step a b = Some r -> r = spec a b) ->
  forall xs acc r, checked_fold step xs acc = Some r -> r = fold_left spec xs acc.
Proof.
  intros A B step spec H xs. induction xs as [|x xs IH]; intros acc r E; cbn [checked_fold fold_left] in *.
  - congruence.
  - destruct (step acc x) as [v|] eqn:V; [|discriminate]. apply H in V. subst v. eauto.
Qed.
Definition execute_psum_at (into added : poly) (scale : Z) : option poly :=
  match checked_fold (fun p kc => execute_scaled_at p kc scale) (fst added) into with
  | None => None
  | Some p => match coefficient_mul m (snd added) scale with
    | None => None
    | Some c => option_map (fun v => (fst p,v)) (coefficient_add m (snd p) c)
    end end.
Lemma add_residue_right : forall a b,
  (a + b mod m) mod m = (a+b) mod m.
Proof.
  intros a b. destruct Hm as [M|[M Q]].
  - subst m. now rewrite !Zmod_0_r.
  - rewrite Zplus_mod, mod_mod'. symmetry. apply Zplus_mod.
Qed.
Theorem execute_psum_refines_at : forall into added scale r,
  execute_psum_at into added scale = Some r -> r = psum m into added scale.
Proof.
  intros into added scale r E. unfold execute_psum_at in E. unfold psum.
  destruct (checked_fold _ _ _) as [p|] eqn:P; [|discriminate].
  pose proof (checked_fold_refines mono poly _ _ (fun a b v V => execute_scaled_refines_at a b scale v V) _ _ _ P) as H.
  subst p. destruct (coefficient_mul m (snd added) scale) as [c|] eqn:C; [|discriminate].
  apply coefficient_mul_exact in C; [|exact Hm]. subst c.
  destruct (coefficient_add _ _ _) as [z|] eqn:Z; cbn [option_map] in E; [|discriminate].
  apply coefficient_add_exact in Z; [|exact Hm]. rewrite add_residue_right in Z. subst z.
  injection E as <-. reflexivity.
Qed.
Definition execute_pair_at (acc : poly) (lm rm : mono) : option poly :=
  match coefficient_mul m (snd lm) (snd rm) with
  | None => None
  | Some v => execute_accumulate_at acc (fmerge (fst lm) (fst rm)) v end.
Lemma execute_pair_refines_at : forall acc lm rm r,
  execute_pair_at acc lm rm = Some r ->
  r = accumulate m acc (fmerge (fst lm) (fst rm)) (snd lm * snd rm).
Proof.
  intros acc lm rm r E. unfold execute_pair_at in E.
  destruct (coefficient_mul m (snd lm) (snd rm)) as [v|] eqn:V; [|discriminate].
  apply coefficient_mul_exact in V; [|exact Hm]. subst v.
  apply execute_accumulate_refines_at in E. now rewrite accumulated_residue in E.
Qed.
Definition execute_pprod_at (l r : poly) : option poly :=
  checked_fold (fun acc lm => checked_fold (fun acc2 rm => execute_pair_at acc2 lm rm) (each r) acc) (each l) ([],0).
Theorem execute_pprod_refines_at : forall l r p,
  execute_pprod_at l r = Some p -> p = pprod m l r.
Proof.
  intros l r p E. unfold execute_pprod_at in E. unfold pprod.
  eapply checked_fold_refines; [|exact E]. intros acc lm v V.
  eapply checked_fold_refines; [|exact V]. intros a rm b B. eapply execute_pair_refines_at; exact B.
Qed.
End ReaderExecution.

(* The existing consumers use the native default. There is only one evaluator;
   the parameterized form above also handles non-default CoreLimits. *)
Definition execute_accumulate m := execute_accumulate_at m native_default_polynomial_terms.
Definition execute_scaled m := execute_scaled_at m native_default_polynomial_terms.
Definition execute_psum m := execute_psum_at m native_default_polynomial_terms.
Definition execute_pair m := execute_pair_at m native_default_polynomial_terms.
Definition execute_pprod m := execute_pprod_at m native_default_polynomial_terms.
Definition execute_accumulate_refines m := execute_accumulate_refines_at m native_default_polynomial_terms.
Definition execute_scaled_refines m := execute_scaled_refines_at m native_default_polynomial_terms.
Definition execute_psum_refines m := execute_psum_refines_at m native_default_polynomial_terms.
Definition execute_pair_refines m := execute_pair_refines_at m native_default_polynomial_terms.
Definition execute_pprod_refines m := execute_pprod_refines_at m native_default_polynomial_terms.

Definition boundary_poly (n : nat) : poly :=
  (map (fun i => ([Var (S i)],1)) (seq 0 n),0).
Example accumulation_at_256_limit :
  option_map (fun p => length (fst p))
    (execute_accumulate_at 0 256 (boundary_poly 255) [Var 0] 1) = Some 256%nat.
Proof. vm_compute. reflexivity. Qed.
Example oversized_accumulation_refused :
  execute_accumulate_at 0 256 (boundary_poly 256) [Var 0] 1 = None.
Proof. vm_compute. reflexivity. Qed.
Example accumulation_cancel_at_limit :
  option_map (fun p => length (fst p))
    (execute_accumulate_at 0 256 (boundary_poly 256) [Var 1] (-1)) = Some 255%nat.
Proof. vm_compute. reflexivity. Qed.
Example accumulation_custom_limit :
  option_map (fun p => length (fst p))
    (execute_accumulate_at 0 257 (boundary_poly 256) [Var 0] 1) = Some 257%nat.
Proof. vm_compute. reflexivity. Qed.
Example accumulation_custom_small_limit :
  execute_accumulate_at 0 1 (boundary_poly 1) [Var 0] 1 = None.
Proof. vm_compute. reflexivity. Qed.
