(* The runtime model of the resource calculus (docs/SPEC.md MEM-008 to
   MEM-015; RFC 0031 section 5): permission values, a language-independent
   abstract memory, and the concrete resources validity speaks of.

   A block is one allocation. Its number is never reused: the machine
   allocates the next unused number and a release only marks the block no
   longer live, so storage at a reused address is another block (MEM-008).
   Each block has a storage kind, a release form, a size in leaves and a leaf
   function; each leaf has a lifetime generation, an object state and a value
   (MEM-009, MEM-011). A pointer value is null or a block, a generation, a
   leaf offset and the array object [lo, hi] it points into with its element
   stride (MEM-013). Nothing here names a C++ construct.

   A concrete chunk or authority is a resource of Resource.v once its region,
   generation and bounds are read in a runtime state (ResourceValid.v). The
   frame of MEM-016, the resources held elsewhere, is a list of such concrete
   resources. *)

From Stdlib Require Import ZArith List Bool Lia Permutation String.
Import ListNotations.
From CppL Require Import Syntax Resource.

Open Scope Z_scope.

(* ------------------------------------------------------------------------ *)
(* Permission values (MEM-010): fnum / 2^fexp over the common denominator   *)
(* 2^max_exp, so the sum of MEM-010 is integer arithmetic.                  *)

Definition unit_perm : Z := 2 ^ Z.of_nat max_exp.

Definition pvalue (f : frac) : Z := fnum f * 2 ^ Z.of_nat (max_exp - fexp f).

Definition perm_ok (f : frac) : Prop := (fexp f <= max_exp)%nat /\ 0 < fnum f.

Lemma pow2_pos : forall n : nat, 0 < 2 ^ Z.of_nat n.
Proof. intros n. apply Z.pow_pos_nonneg; lia. Qed.

Lemma pow2_add : forall x y : nat, 2 ^ Z.of_nat x * 2 ^ Z.of_nat y = 2 ^ Z.of_nat (x + y).
Proof. intros x y. rewrite Nat2Z.inj_add, Z.pow_add_r by lia. reflexivity. Qed.

Lemma pvalue_pos : forall f, perm_ok f -> 0 < pvalue f.
Proof.
  intros f [_ H]. unfold pvalue. pose proof (pow2_pos (max_exp - fexp f)). nia.
Qed.

Lemma pvalue_whole : pvalue whole = unit_perm.
Proof. reflexivity. Qed.

Lemma perm_ok_whole : perm_ok whole.
Proof. split; cbn; lia. Qed.

Lemma canonical_perm_ok : forall f, frac_canonical f = true -> perm_ok f.
Proof.
  intros f H. unfold frac_canonical in H.
  apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [H _].
  apply andb_true_iff in H as [H1 H2].
  split; [apply Nat.leb_le; exact H1 | apply Z.ltb_lt; exact H2].
Qed.

(* A split halves a permission exactly (GSplitPerm). *)
Lemma half_value : forall f h, frac_half f = Some h -> perm_ok h /\ 2 * pvalue h = pvalue f.
Proof.
  intros f h H. unfold frac_half in H.
  destruct (frac_canonical f) eqn:C; [|cbn in H; discriminate].
  destruct (Nat.eqb (fexp f) max_exp) eqn:M; cbn in H; [discriminate|].
  injection H as <-. apply canonical_perm_ok in C as [Le Pos]. apply Nat.eqb_neq in M.
  unfold perm_ok, pvalue; cbn [fnum fexp]. split; [split; lia|].
  replace (max_exp - fexp f)%nat with (S (max_exp - S (fexp f))) by lia.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. ring.
Qed.

Lemma reduce_spec : forall fuel n e, 0 < n ->
  (fexp (reduce fuel n e) <= e)%nat /\ 0 < fnum (reduce fuel n e) /\
  fnum (reduce fuel n e) * 2 ^ Z.of_nat (e - fexp (reduce fuel n e)) = n.
Proof.
  induction fuel as [|fuel IH]; intros n e Hn.
  - cbn [reduce fexp fnum]. split; [lia|split; [lia|]].
    rewrite Nat.sub_diag. cbn. lia.
  - destruct e as [|e].
    + cbn [reduce fexp fnum]. split; [lia|split; [lia|]]. cbn. lia.
    + cbn [reduce]. destruct (Z.even n) eqn:Ev.
      * apply Z.even_spec in Ev as [k Hk]. subst n.
        assert (Hk2 : (2 * k) / 2 = k) by (rewrite Z.mul_comm; apply Z.div_mul; lia).
        rewrite Hk2.
        destruct (IH k e ltac:(lia)) as [Le [Pos Eq]].
        set (r := reduce fuel k e) in *.
        split; [lia|split; [exact Pos|]].
        replace (S e - fexp r)%nat with (S (e - fexp r)) by lia.
        rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. rewrite <- Eq. ring.
      * cbn [fexp fnum]. split; [lia|split; [lia|]].
        rewrite Nat.sub_diag. cbn. lia.
Qed.

(* Two shares join to their exact sum (GJoinPerm). *)
Lemma sum_value : forall a b c, frac_sum a b = Some c -> perm_ok c /\ pvalue c = pvalue a + pvalue b.
Proof.
  intros a b c H. unfold frac_sum in H.
  destruct (frac_canonical a) eqn:Ca; [|cbn in H; discriminate].
  destruct (frac_canonical b) eqn:Cb; [|cbn in H; discriminate].
  cbn in H.
  apply canonical_perm_ok in Ca as [La Pa]. apply canonical_perm_ok in Cb as [Lb Pb].
  assert (Ea : (fexp a <= Nat.max (fexp a) (fexp b))%nat) by apply Nat.le_max_l.
  assert (Eb : (fexp b <= Nat.max (fexp a) (fexp b))%nat) by apply Nat.le_max_r.
  assert (Em : (Nat.max (fexp a) (fexp b) <= max_exp)%nat) by (apply Nat.max_lub; assumption).
  set (e := Nat.max (fexp a) (fexp b)) in *.
  revert H.
  remember (fnum a * 2 ^ Z.of_nat (e - fexp a) + fnum b * 2 ^ Z.of_nat (e - fexp b)) as n eqn:Hn_def.
  intros H.
  destruct (n <=? 2 ^ Z.of_nat e) eqn:Le; [|discriminate].
  injection H as <-.
  assert (Hn : 0 < n).
  { subst n. pose proof (pow2_pos (e - fexp a)). pose proof (pow2_pos (e - fexp b)). nia. }
  destruct (reduce_spec e n e Hn) as [R1 [R2 R3]].
  revert R1 R2 R3. generalize (reduce e n e) as r. intros r R1 R2 R3.
  split; [split; [lia|exact R2]|].
  unfold pvalue.
  replace (max_exp - fexp r)%nat with ((e - fexp r) + (max_exp - e))%nat by lia.
  replace (max_exp - fexp a)%nat with ((e - fexp a) + (max_exp - e))%nat by lia.
  replace (max_exp - fexp b)%nat with ((e - fexp b) + (max_exp - e))%nat by lia.
  rewrite <- !pow2_add.
  rewrite Z.mul_assoc, R3. subst n. ring.
Qed.

(* ------------------------------------------------------------------------ *)
(* The abstract memory (MEM-008, MEM-009, MEM-011, MEM-013).                *)

Record leaf : Type := { lf_gen : nat; lf_state : ostate; lf_value : Z }.

Record allocation : Type := {
  al_live : bool;          (* false once released: the block stays, never reused *)
  al_storage : storage;
  al_form : rform;
  al_dealloc : string;
  al_size : Z;             (* leaves *)
  al_leaf : Z -> leaf
}.

(* Null, or: block, generation, leaf offset, array object [lo, hi], stride. *)
Inductive pval : Type :=
| PNull : pval
| PAddr : nat -> nat -> Z -> Z -> Z -> nat -> pval.

Record machine : Type := {
  mc_ptr : pvar -> pval;
  mc_mem : nat -> option allocation;
  mc_next : nat
}.

(* Every block at or past mc_next is unused, so the next allocation is fresh. *)
Definition machine_ok (M : machine) : Prop :=
  forall b, (mc_next M <= b)%nat -> mc_mem M b = None.

Definition is_null (v : pval) : bool := match v with PNull => true | _ => false end.

(* ------------------------------------------------------------------------ *)
(* Concrete resources and their validity in a memory (MEM-010 to MEM-012,   *)
(* MEM-015).                                                                 *)

Record cchunk : Type := {
  cc_block : nat; cc_gen : nat; cc_lo : Z; cc_hi : Z; cc_perm : frac; cc_state : ostate
}.

Record ctoken : Type := { ct_block : nat; ct_form : rform; ct_dealloc : string }.

(* The frame of MEM-016: resources held elsewhere. *)
Record frame : Type := { fr_chunks : list cchunk; fr_tokens : list ctoken }.

Definition no_frame : frame := {| fr_chunks := []; fr_tokens := [] |}.

(* A leaf in at least a chunk's object state, initialized counting as live. *)
Definition at_least (c l : ostate) : Prop :=
  match c with
  | Absent => True
  | Indeterminate => l <> Absent
  | Initialized => l = Initialized
  end.

Definition leaf_ok (c : cchunk) (l : leaf) : Prop :=
  lf_gen l = cc_gen c /\ at_least (cc_state c) (lf_state l).

(* A chunk's block exists and its bounds lie within its leaves; a chunk that
   covers a leaf is of a live block (see NOTES: an empty chunk may outlive its
   block's release). *)
Definition chunk_ok (mem : nat -> option allocation) (c : cchunk) : Prop :=
  exists a, mem (cc_block c) = Some a /\ 0 <= cc_lo c /\ cc_lo c <= cc_hi c /\
    cc_hi c <= al_size a /\ (cc_lo c < cc_hi c -> al_live a = true) /\
    perm_ok (cc_perm c) /\
    (forall i, cc_lo c <= i < cc_hi c -> leaf_ok c (al_leaf a i)).

(* An authority's block is live and allocated by its form; an unspecified
   form stands for whichever form that is (MEM-012). *)
Definition token_ok (mem : nat -> option allocation) (t : ctoken) : Prop :=
  exists a, mem (ct_block t) = Some a /\ al_live a = true /\
    (ct_form t = Unspecified \/ (al_form a = ct_form t /\ al_dealloc a = ct_dealloc t)).

Definition coversb (c : cchunk) (b : nat) (i : Z) : bool :=
  Nat.eqb (cc_block c) b && (cc_lo c <=? i) && (i <? cc_hi c).

(* The permissions of the chunks that cover leaf i of block b. *)
Fixpoint load (cs : list cchunk) (b : nat) (i : Z) : Z :=
  match cs with
  | [] => 0
  | c :: rest => (if coversb c b i then pvalue (cc_perm c) else 0) + load rest b i
  end.

(* MEM-015's concrete part: every chunk and authority valid, the
   permissions over each leaf at most 1, one authority per block. *)
Definition cvalid (mem : nat -> option allocation) (cs : list cchunk) (ts : list ctoken) : Prop :=
  Forall (chunk_ok mem) cs /\ (forall b i, load cs b i <= unit_perm) /\
  Forall (token_ok mem) ts /\ NoDup (map ct_block ts).

(* ------------------------------------------------------------------------ *)
(* Facts about coverage and load.                                            *)

Lemma coversb_true : forall c b i,
  coversb c b i = true <-> cc_block c = b /\ cc_lo c <= i < cc_hi c.
Proof.
  intros c b i. unfold coversb. rewrite !andb_true_iff, Nat.eqb_eq, Z.leb_le, Z.ltb_lt.
  tauto.
Qed.

Lemma load_app : forall xs ys b i, load (xs ++ ys) b i = load xs b i + load ys b i.
Proof. induction xs as [|x xs IH]; intros; cbn; [lia|rewrite IH; lia]. Qed.

Lemma load_perm : forall xs ys b i, Permutation xs ys -> load xs b i = load ys b i.
Proof. intros xs ys b i P. induction P; cbn; lia. Qed.

Definition perms_ok (cs : list cchunk) : Prop := Forall (fun c => perm_ok (cc_perm c)) cs.

Lemma load_nonneg : forall cs b i, perms_ok cs -> 0 <= load cs b i.
Proof.
  induction cs as [|c cs IH]; intros b i P; cbn; [lia|].
  inversion P as [|? ? Pc Ps]; subst. specialize (IH b i Ps).
  destruct (coversb c b i); [pose proof (pvalue_pos _ Pc)|]; lia.
Qed.

Lemma nodup_app_l : forall (A : Type) (l l' : list A), NoDup (l ++ l') -> NoDup l.
Proof.
  induction l as [|x l IH]; intros l' H; [constructor|].
  inversion H as [|? ? Nin Nd]; subst. constructor.
  - intros In. apply Nin. apply in_or_app. now left.
  - exact (IH l' Nd).
Qed.

Lemma load_zero_uncovered : forall cs b i, perms_ok cs -> load cs b i <= 0 ->
  forall c, In c cs -> coversb c b i = false.
Proof.
  induction cs as [|c cs IH]; intros b i P L x In; [destruct In|].
  inversion P as [|? ? Pc Ps]; subst. cbn in L. pose proof (load_nonneg cs b i Ps).
  destruct In as [<-|In].
  - destruct (coversb c b i) eqn:E; [|reflexivity].
    pose proof (pvalue_pos _ Pc). lia.
  - apply (IH b i Ps); [|exact In].
    destruct (coversb c b i); [pose proof (pvalue_pos _ Pc)|]; lia.
Qed.

(* A chunk held whole is the only one over each leaf it covers. *)
Lemma whole_exclusive : forall c rest b i,
  perms_ok rest -> load (c :: rest) b i <= unit_perm -> cc_perm c = whole ->
  coversb c b i = true -> forall c', In c' rest -> coversb c' b i = false.
Proof.
  intros c rest b i P L W C c' In'.
  assert (E : load (c :: rest) b i = unit_perm + load rest b i).
  { cbn [load]. rewrite C, W, pvalue_whole. reflexivity. }
  apply (load_zero_uncovered rest b i P); [lia|exact In'].
Qed.

Lemma chunks_perms_ok : forall mem cs, Forall (chunk_ok mem) cs -> perms_ok cs.
Proof.
  intros mem cs H. eapply Forall_impl; [|exact H].
  intros c (a & _ & _ & _ & _ & _ & P & _). exact P.
Qed.

(* ------------------------------------------------------------------------ *)
(* Concrete validity is a property of multisets.                             *)

Lemma forall_perm : forall (A : Type) (P : A -> Prop) xs ys,
  Permutation xs ys -> Forall P xs -> Forall P ys.
Proof.
  intros A P xs ys Pm H. rewrite Forall_forall in *. intros x In.
  apply H. apply (Permutation_in x (Permutation_sym Pm) In).
Qed.

Lemma cvalid_perm : forall mem cs cs' ts ts',
  Permutation cs cs' -> Permutation ts ts' -> cvalid mem cs ts -> cvalid mem cs' ts'.
Proof.
  intros mem cs cs' ts ts' Pc Pt (C & L & T & N).
  split; [exact (forall_perm _ _ _ _ Pc C)|].
  split; [intros b i; rewrite <- (load_perm _ _ b i Pc); apply L|].
  split; [exact (forall_perm _ _ _ _ Pt T)|].
  exact (Permutation_NoDup (Permutation_map ct_block Pt) N).
Qed.

(* Dropping resources keeps validity: a drop is a leak, never a gain. *)
Lemma cvalid_drop : forall mem cs ds ts us,
  cvalid mem (cs ++ ds) (ts ++ us) -> cvalid mem cs ts.
Proof.
  intros mem cs ds ts us (C & L & T & N).
  apply Forall_app in C as [C D]. apply Forall_app in T as [T U].
  split; [exact C|]. split.
  - intros b i. specialize (L b i). rewrite load_app in L.
    pose proof (load_nonneg ds b i (chunks_perms_ok _ _ D)). lia.
  - split; [exact T|]. rewrite map_app in N. exact (nodup_app_l _ _ _ N).
Qed.

Lemma cvalid_drop_perm : forall mem cs cs' ds ts ts' us,
  Permutation cs (cs' ++ ds) -> Permutation ts (ts' ++ us) ->
  cvalid mem cs ts -> cvalid mem cs' ts'.
Proof.
  intros mem cs cs' ds ts ts' us Pc Pt H.
  apply (cvalid_drop mem cs' ds ts' us). exact (cvalid_perm _ _ _ _ _ Pc Pt H).
Qed.

(* ------------------------------------------------------------------------ *)
(* Memory updates.                                                           *)

Definition set_block (mem : nat -> option allocation) (b : nat) (a : allocation) :
    nat -> option allocation :=
  fun b' => if Nat.eqb b' b then Some a else mem b'.

Definition in_range (lo hi i : Z) : bool := (lo <=? i) && (i <? hi).

Lemma in_range_true : forall lo hi i, in_range lo hi i = true <-> lo <= i < hi.
Proof. intros. unfold in_range. rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. tauto. Qed.

(* The leaves [lo, hi) of a block replaced, its other leaves and its
   metadata unchanged. *)
Definition set_leaves (a : allocation) (lo hi : Z) (f : Z -> leaf) : allocation :=
  {| al_live := al_live a; al_storage := al_storage a; al_form := al_form a;
     al_dealloc := al_dealloc a; al_size := al_size a;
     al_leaf := fun i => if in_range lo hi i then f i else al_leaf a i |}.

Definition kill (a : allocation) : allocation :=
  {| al_live := false; al_storage := al_storage a; al_form := al_form a;
     al_dealloc := al_dealloc a; al_size := al_size a; al_leaf := al_leaf a |}.

Lemma set_block_same : forall mem b a, set_block mem b a b = Some a.
Proof. intros. unfold set_block. now rewrite Nat.eqb_refl. Qed.

Lemma set_block_other : forall mem b a b', b' <> b -> set_block mem b a b' = mem b'.
Proof. intros mem b a b' H. unfold set_block. now rewrite (proj2 (Nat.eqb_neq b' b) H). Qed.

(* A chunk none of whose leaves a leaf update touches stays valid. *)
Lemma chunk_ok_set_leaves : forall mem b a lo hi f c,
  mem b = Some a -> chunk_ok mem c ->
  (forall i, cc_block c = b -> cc_lo c <= i < cc_hi c -> lo <= i < hi -> leaf_ok c (f i)) ->
  chunk_ok (set_block mem b (set_leaves a lo hi f)) c.
Proof.
  intros mem b a lo hi f c Hb (a' & Ha' & L0 & L1 & L2 & Live & P & Leaves) New.
  destruct (Nat.eq_dec (cc_block c) b) as [E|E].
  - rewrite E in Ha'. rewrite Hb in Ha'. injection Ha' as <-.
    exists (set_leaves a lo hi f). rewrite E, set_block_same.
    refine (conj eq_refl (conj L0 (conj L1 (conj L2 (conj Live (conj P _)))))).
    intros i Hi. cbn [al_leaf set_leaves]. destruct (in_range lo hi i) eqn:R.
    + apply in_range_true in R. apply New; assumption.
    + apply Leaves. exact Hi.
  - exists a'. rewrite set_block_other by exact E.
    exact (conj Ha' (conj L0 (conj L1 (conj L2 (conj Live (conj P Leaves)))))).
Qed.

Lemma token_ok_set_leaves : forall mem b a lo hi f t,
  mem b = Some a -> token_ok mem t -> token_ok (set_block mem b (set_leaves a lo hi f)) t.
Proof.
  intros mem b a lo hi f t Hb (a' & Ha' & Live & Form).
  destruct (Nat.eq_dec (ct_block t) b) as [E|E].
  - rewrite E in Ha'. rewrite Hb in Ha'. injection Ha' as <-.
    exists (set_leaves a lo hi f). rewrite E, set_block_same. exact (conj eq_refl (conj Live Form)).
  - exists a'. rewrite set_block_other by exact E. exact (conj Ha' (conj Live Form)).
Qed.

(* A release: the block stays with its size, storage and form, no longer
   live. A chunk that covers no leaf of it, and an authority of another
   block, stay valid. *)
Lemma chunk_ok_kill : forall mem b a c,
  mem b = Some a -> chunk_ok mem c ->
  (cc_block c = b -> cc_hi c <= cc_lo c) ->
  chunk_ok (set_block mem b (kill a)) c.
Proof.
  intros mem b a c Hb (a' & Ha' & L0 & L1 & L2 & Live & P & Leaves) Empty.
  destruct (Nat.eq_dec (cc_block c) b) as [E|E].
  - rewrite E in Ha'. rewrite Hb in Ha'. injection Ha' as <-.
    exists (kill a). rewrite E, set_block_same.
    specialize (Empty E).
    refine (conj eq_refl (conj L0 (conj L1 (conj L2 (conj _ (conj P _)))))); intros; lia.
  - exists a'. rewrite set_block_other by exact E.
    exact (conj Ha' (conj L0 (conj L1 (conj L2 (conj Live (conj P Leaves)))))).
Qed.

Lemma token_ok_kill : forall mem b a t,
  ct_block t <> b -> token_ok mem t -> token_ok (set_block mem b (kill a)) t.
Proof.
  intros mem b a t E (a' & Ha' & Live & Form).
  exists a'. rewrite set_block_other by exact E. exact (conj Ha' (conj Live Form)).
Qed.

(* An allocation at an unused number touches nothing already valid. *)
Lemma chunk_ok_fresh : forall mem b a c,
  mem b = None -> chunk_ok mem c -> chunk_ok (set_block mem b a) c.
Proof.
  intros mem b a c Hb (a' & Ha' & Rest). exists a'.
  rewrite set_block_other; [split; assumption|].
  intros E. rewrite E, Hb in Ha'. discriminate.
Qed.

Lemma token_ok_fresh : forall mem b a t,
  mem b = None -> token_ok mem t -> token_ok (set_block mem b a) t.
Proof.
  intros mem b a t Hb (a' & Ha' & Rest). exists a'.
  rewrite set_block_other; [split; assumption|].
  intros E. rewrite E, Hb in Ha'. discriminate.
Qed.

Lemma chunk_block_some : forall mem c, chunk_ok mem c -> exists a, mem (cc_block c) = Some a.
Proof. intros mem c (a & H & _). now exists a. Qed.

Lemma token_block_some : forall mem t, token_ok mem t -> exists a, mem (ct_block t) = Some a.
Proof. intros mem t (a & H & _). now exists a. Qed.

(* ------------------------------------------------------------------------ *)
(* A pointer value as the integer a leaf holds (MEM-070).                    *)

(* Memory holds integers (lf_value). A leaf that holds a pointer holds the
   integer penc gives the pointer's value: its block, generation, offset,
   array object and stride, so two pointers a leaf cannot tell apart are the
   same pointer (penc_inj). Nothing reads the integer back as a number of
   leaves or a block: a read of a stored pointer finds the pointer whose code
   the leaf holds (ResourceStep.read_stored). *)

(* Two positives as one: the bits of a, each marked, then b. *)
Fixpoint pcode (a b : positive) : positive :=
  match a with
  | xH => xI b
  | xO a' => xO (xO (pcode a' b))
  | xI a' => xO (xI (pcode a' b))
  end.

Lemma pcode_inj : forall a b a' b', pcode a b = pcode a' b' -> a = a' /\ b = b'.
Proof.
  induction a as [a IH|a IH|]; intros b [a'|a'|] b' H; cbn [pcode] in H; try discriminate H.
  - injection H as H. destruct (IH b a' b' H) as [-> ->]. split; reflexivity.
  - injection H as H. destruct (IH b a' b' H) as [-> ->]. split; reflexivity.
  - injection H as H. subst. split; reflexivity.
Qed.

Definition zcode (z : Z) : positive :=
  match z with
  | Z0 => xH
  | Zpos p => xO p
  | Zneg p => xI p
  end.

Lemma zcode_inj : forall x y, zcode x = zcode y -> x = y.
Proof.
  intros [|p|p] [|q|q] H; cbn [zcode] in H; try discriminate H; try reflexivity;
    injection H as ->; reflexivity.
Qed.

Definition penc (v : pval) : Z :=
  match v with
  | PNull => 0
  | PAddr b g off lo hi s =>
      Zpos (pcode (zcode (Z.of_nat b)) (pcode (zcode (Z.of_nat g)) (pcode (zcode off)
             (pcode (zcode lo) (pcode (zcode hi) (zcode (Z.of_nat s)))))))
  end.

Theorem penc_inj : forall v w, penc v = penc w -> v = w.
Proof.
  intros [|b g off lo hi s] [|b' g' off' lo' hi' s'] H; cbn [penc] in H; try discriminate H; [reflexivity|].
  injection H as H.
  apply pcode_inj in H as [Hb H]. apply pcode_inj in H as [Hg H]. apply pcode_inj in H as [Ho H].
  apply pcode_inj in H as [Hl H]. apply pcode_inj in H as [Hh Hs].
  apply zcode_inj in Hb, Hg, Ho, Hl, Hh, Hs. apply Nat2Z.inj in Hb, Hg, Hs. subst. reflexivity.
Qed.
