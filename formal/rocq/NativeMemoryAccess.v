(* Object-level access checks layered over NativeOwnedStorage. The address
   token is provenance, not a byte address or a C++ pointer cast. Layout
   records describe one complete object per existing heap cell. Subobject
   and byte-array access are not treated as accesses to a complete object.
   Physical layouts and allocation choices require a platform contract. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeExecution NativeOwnedStorage NativeStatementExecution.
Import ListNotations.
Local Open Scope nat_scope.

Record object_layout := {
  object_base : nat;
  object_bytes : nat;
  object_alignment : nat;
  object_type : nat;
  object_initialized : bool;
  object_writable : bool
}.
Definition layout_ok (address_limit : nat) (l : object_layout) :=
  0 < object_bytes l /\ 0 < object_alignment l /\
  object_base l mod object_alignment l = 0 /\ object_base l + object_bytes l <= address_limit.
Definition layout_okb address_limit l :=
  (0 <? object_bytes l) && (0 <? object_alignment l) &&
  (object_base l mod object_alignment l =? 0) &&
  (object_base l + object_bytes l <=? address_limit).
Lemma layout_okb_exact : forall limit l, layout_okb limit l = true <-> layout_ok limit l.
Proof.
  intros limit l. unfold layout_okb, layout_ok. repeat rewrite andb_true_iff.
  rewrite !Nat.ltb_lt, Nat.eqb_eq, Nat.leb_le. tauto.
Qed.
Definition layout_disjoint (a b : object_layout) :=
  object_base a + object_bytes a <= object_base b \/ object_base b + object_bytes b <= object_base a.
Definition layout_disjointb a b :=
  (object_base a + object_bytes a <=? object_base b) || (object_base b + object_bytes b <=? object_base a).
Lemma layout_disjointb_exact : forall a b, layout_disjointb a b = true <-> layout_disjoint a b.
Proof. intros. unfold layout_disjointb, layout_disjoint. now rewrite orb_true_iff, !Nat.leb_le. Qed.
Lemma layout_disjoint_symmetric : forall a b, layout_disjoint a b -> layout_disjoint b a.
Proof. unfold layout_disjoint; tauto. Qed.

Record laid_memory (A : Type) := {
  laid_heap : memory A;
  laid_layout : nat -> option object_layout;
  laid_limit : nat
}.
Arguments laid_heap {A} _.
Arguments laid_layout {A} _ _.
Arguments laid_limit {A} _.
Definition laid_wf {A} (s : laid_memory A) :=
  memory_wf (laid_heap s) /\
  (forall token, (exists x, cells (laid_heap s) token = Some x) <-> (exists l, laid_layout s token = Some l)) /\
  (forall token l, laid_layout s token = Some l -> layout_ok (laid_limit s) l) /\
  (forall p q a b, p <> q -> laid_layout s p = Some a -> laid_layout s q = Some b -> layout_disjoint a b).
Definition laid_empty {A} limit : laid_memory A :=
  {| laid_heap := empty_memory; laid_layout := fun _ => None; laid_limit := limit |}.
Lemma laid_empty_wf : forall A limit, @laid_wf A (laid_empty limit).
Proof.
  intros A limit. split; [apply empty_memory_wf|]. split.
  - intros token. split; intros [x E]; discriminate.
  - split; intros; discriminate.
Qed.
Lemma laid_live_below : forall A (s : laid_memory A) token l,
  laid_wf s -> laid_layout s token = Some l -> token < next_address (laid_heap s).
Proof.
  intros A s token l [W [B _]] L.
  destruct (proj2 (B token) (ex_intro _ l L)) as [x X].
  destruct (cell_has_owner W token x X) as [i O]. eapply owner_below_next; eauto.
Qed.
Definition layout_fresh {A} (s : laid_memory A) l :=
  layout_okb (laid_limit s) l && forallb (fun token =>
    match laid_layout s token with Some old => layout_disjointb l old | None => true end)
    (seq 0 (next_address (laid_heap s))).
Lemma layout_fresh_exact : forall A (s : laid_memory A) l,
  laid_wf s -> layout_fresh s l = true -> layout_ok (laid_limit s) l /\
    forall token old, laid_layout s token = Some old -> layout_disjoint l old.
Proof.
  intros A s l W F. unfold layout_fresh in F. apply andb_true_iff in F as [L D].
  split; [now apply layout_okb_exact|]. intros token old O.
  pose proof (laid_live_below A s token old W O) as B.
  rewrite forallb_forall in D. specialize (D token ltac:(apply in_seq; lia)).
  rewrite O in D. now apply layout_disjointb_exact.
Qed.
Definition laid_allocate {A} (s : laid_memory A) dst (x : A) l : laid_memory A :=
  {| laid_heap := allocate (laid_heap s) dst x;
     laid_layout := update (laid_layout s) (next_address (laid_heap s)) (Some l);
     laid_limit := laid_limit s |}.
Theorem laid_allocate_wf : forall A (s : laid_memory A) dst x l,
  laid_wf s -> slots (laid_heap s) dst = None -> layout_fresh s l = true ->
  laid_wf (laid_allocate s dst x l).
Proof.
  intros A s dst x l W D F. destruct (layout_fresh_exact A s l W F) as [L Fresh].
  destruct W as [H [Live [Valid Disjoint]]]. unfold laid_wf, laid_allocate. cbn [laid_heap laid_layout laid_limit].
  split; [now apply allocate_preserves_wf|]. split.
  - intros token. destruct (Nat.eq_dec token (next_address (laid_heap s))) as [E|E].
    + subst token. split; intros _.
      * exists l. apply update_same.
      * exists x. cbn [allocate cells]. apply update_same.
    + rewrite allocate_cell_other, update_other by exact E. apply Live.
  - split.
    + intros token old O. destruct (Nat.eq_dec token (next_address (laid_heap s))) as [E|E].
      * subst token. rewrite update_same in O. inversion O; subst old. exact L.
      * rewrite update_other in O by exact E. eapply Valid; eauto.
    + intros p q a b N P Q. destruct (Nat.eq_dec p (next_address (laid_heap s))) as [E|E];
        destruct (Nat.eq_dec q (next_address (laid_heap s))) as [G|G]; try congruence.
      * subst p. rewrite update_same in P. inversion P; subst a. rewrite update_other in Q by exact G. eapply Fresh; eauto.
      * subst q. rewrite update_same in Q. inversion Q; subst b. rewrite update_other in P by exact E.
        apply layout_disjoint_symmetric. eapply Fresh; eauto.
      * rewrite update_other in P by exact E. rewrite update_other in Q by exact G. exact (Disjoint p q a b N P Q).
Qed.
Definition laid_make {A} dst (x : A) l failure : computation (laid_memory A) unit := fun s =>
  match slots (laid_heap s) dst with
  | Some _ => Undefined
  | None => match failure with
      | Some ex => Raised s ex
      | None => if layout_fresh s l then Returned (laid_allocate s dst x l) tt else Undefined end
  end.
Theorem laid_make_safe : forall A (s : laid_memory A) dst x l failure,
  laid_wf s -> slots (laid_heap s) dst = None ->
  (failure = None -> layout_fresh s l = true) ->
  match laid_make dst x l failure s with
  | Returned t _ | Raised t _ => laid_wf t
  | Undefined => False | Terminated => True end.
Proof.
  intros A s dst x l failure W D F. unfold laid_make. rewrite D.
  destruct failure as [ex|]; [exact W|]. rewrite (F eq_refl). exact (laid_allocate_wf A s dst x l W D (F eq_refl)).
Qed.
Theorem laid_make_projection : forall A (s t : laid_memory A) dst x l failure,
  laid_make dst x l failure s = Returned t tt -> box_make dst x failure (laid_heap s) = Returned (laid_heap t) tt.
Proof.
  intros A s t dst x l failure E. unfold laid_make in E. unfold box_make.
  destruct (slots (laid_heap s) dst); [discriminate|]. destruct failure; [discriminate|].
  destruct (layout_fresh s l); [|discriminate]. inversion E; reflexivity.
Qed.

(* The destructor removes metadata only for the owned cell. The token is
   never reused, so even a future allocation at the same numeric address
   cannot revive an earlier pointer's provenance. *)
Definition laid_drop {A} (s : laid_memory A) i : laid_memory A :=
  {| laid_heap := drop (laid_heap s) i;
     laid_layout := match slots (laid_heap s) i with
       | Some (Some token) => update (laid_layout s) token None | _ => laid_layout s end;
     laid_limit := laid_limit s |}.
Lemma laid_drop_cell_layout : forall A (s : laid_memory A) i token,
  laid_wf s -> (exists x, cells (laid_heap (laid_drop s i)) token = Some x) <->
    (exists l, laid_layout (laid_drop s i) token = Some l).
Proof.
  intros A s i token [W [Live _]]. unfold laid_drop. cbn [laid_heap laid_layout drop cells].
  destruct (slots (laid_heap s) i) as [[p|]|] eqn:O; try apply Live.
  destruct (Nat.eq_dec token p) as [E|E].
  - subst. rewrite !update_same. split; intros [x X]; discriminate.
  - rewrite !update_other by exact E. apply Live.
Qed.
Lemma laid_drop_layout_old : forall A (s : laid_memory A) i token l,
  laid_layout (laid_drop s i) token = Some l -> laid_layout s token = Some l.
Proof.
  intros A s i token l E. unfold laid_drop in E. simpl in E.
  destruct (slots (laid_heap s) i) as [[p|]|]; try exact E.
  unfold update in E. destruct (Nat.eqb token p); [discriminate|exact E].
Qed.
Theorem laid_drop_wf : forall A (s : laid_memory A) i,
  laid_wf s -> laid_wf (laid_drop s i).
Proof.
  intros A s i W. pose proof W as [H [Live [Valid Disjoint]]]. split.
  - apply drop_preserves_wf, H.
  - split; [intros; now apply laid_drop_cell_layout|]. split.
    + intros token l E. apply laid_drop_layout_old in E. exact (Valid _ _ E).
    + intros p q a b N P Q. apply laid_drop_layout_old in P,Q. eapply Disjoint; eauto.
Qed.
Definition laid_destroy {A} i : computation (laid_memory A) unit := fun s =>
  match slots (laid_heap s) i with Some _ => Returned (laid_drop s i) tt | None => Undefined end.
Theorem laid_destroy_projection : forall A (s t : laid_memory A) i,
  laid_destroy i s = Returned t tt -> box_destroy i (laid_heap s) = Returned (laid_heap t) tt.
Proof.
  intros A s t i E. unfold laid_destroy in E. unfold box_destroy.
  destruct (slots (laid_heap s) i); [inversion E; reflexivity|discriminate].
Qed.

Record native_pointer := { pointer_token : nat; pointer_offset : nat }.
Record object_access := { access_bytes : nat; access_alignment : nat; access_type : nat }.
Definition pointer_address {A} (s : laid_memory A) p :=
  match laid_layout s (pointer_token p) with
  | Some l => if pointer_offset p <=? object_bytes l then Some (object_base l + pointer_offset p) else None
  | None => None end.
Definition pointer_add {A} (s : laid_memory A) p (delta : Z) : option native_pointer :=
  match laid_layout s (pointer_token p) with
  | Some l => let off := (Z.of_nat (pointer_offset p) + delta)%Z in
      if (pointer_offset p <=? object_bytes l) && (0 <=? off)%Z && (off <=? Z.of_nat (object_bytes l))%Z
      then Some {| pointer_token := pointer_token p; pointer_offset := Z.to_nat off |} else None
  | None => None end.
Theorem pointer_add_exact : forall A (s : laid_memory A) p delta q,
  pointer_add s p delta = Some q -> pointer_token q = pointer_token p /\
  exists l, laid_layout s (pointer_token p) = Some l /\ pointer_offset p <= object_bytes l /\
    pointer_offset q <= object_bytes l /\ Z.of_nat (pointer_offset q) = (Z.of_nat (pointer_offset p) + delta)%Z.
Proof.
  intros A s p delta q E. unfold pointer_add in E.
  destruct (laid_layout s (pointer_token p)) as [l|] eqn:L; [|discriminate].
  destruct ((pointer_offset p <=? object_bytes l) && (0 <=? Z.of_nat (pointer_offset p) + delta)%Z &&
    (Z.of_nat (pointer_offset p) + delta <=? Z.of_nat (object_bytes l))%Z) eqn:B; [|discriminate].
  repeat rewrite andb_true_iff in B. destruct B as [[Old Lo] Hi]. apply Nat.leb_le in Old. apply Z.leb_le in Lo,Hi.
  inversion E; subst q. split; [reflexivity|]. exists l. split; [reflexivity|]. split; [exact Old|]. simpl. split; lia.
Qed.
Definition complete_accessb l p access :=
  (pointer_offset p =? 0) && (access_bytes access =? object_bytes l) &&
  (0 <? access_alignment access) && (object_base l mod access_alignment access =? 0) &&
  (access_type access =? object_type l) && object_initialized l.
Definition complete_access l p access :=
  pointer_offset p = 0 /\ access_bytes access = object_bytes l /\
  0 < access_alignment access /\ object_base l mod access_alignment access = 0 /\
  access_type access = object_type l /\ object_initialized l = true.
Lemma complete_accessb_exact : forall l p access, complete_accessb l p access = true <-> complete_access l p access.
Proof.
  intros. unfold complete_accessb, complete_access. repeat rewrite andb_true_iff.
  rewrite !Nat.eqb_eq, Nat.ltb_lt. tauto.
Qed.
Definition laid_read {A} p access : computation (laid_memory A) A := fun s =>
  match laid_layout s (pointer_token p), cells (laid_heap s) (pointer_token p) with
  | Some l, Some x => if complete_accessb l p access then Returned s x else Undefined
  | _,_ => Undefined end.
Theorem laid_read_exact : forall A (s t : laid_memory A) p access x,
  laid_read p access s = Returned t x -> t = s /\
  exists l, laid_layout s (pointer_token p) = Some l /\
    cells (laid_heap s) (pointer_token p) = Some x /\ complete_access l p access.
Proof.
  intros A s t p access x E. unfold laid_read in E.
  destruct (laid_layout s (pointer_token p)) as [l|] eqn:L; [|discriminate].
  destruct (cells (laid_heap s) (pointer_token p)) as [v|] eqn:V; [|discriminate].
  destruct (complete_accessb l p access) eqn:B; [|discriminate].
  inversion E; subst t v. split; [reflexivity|]. exists l. split; [reflexivity|]. split; [reflexivity|]. now apply complete_accessb_exact.
Qed.
Theorem laid_read_defined : forall A (s : laid_memory A) p access l,
  laid_wf s -> laid_layout s (pointer_token p) = Some l -> complete_access l p access ->
  exists x, laid_read p access s = Returned s x.
Proof.
  intros A s p access l [W [Live _]] L B.
  destruct (proj2 (Live (pointer_token p)) (ex_intro _ l L)) as [x X].
  exists x. unfold laid_read. rewrite L,X. apply complete_accessb_exact in B. now rewrite B.
Qed.
Theorem laid_read_one_past_end_undefined : forall A (s : laid_memory A) p access l,
  laid_wf s -> laid_layout s (pointer_token p) = Some l -> pointer_offset p = object_bytes l ->
  laid_read p access s = Undefined.
Proof.
  intros A s p access l [W [Live [Valid _]]] L Off. unfold laid_read. rewrite L.
  destruct (cells (laid_heap s) (pointer_token p)); [|reflexivity].
  destruct (complete_accessb l p access) eqn:B; [|reflexivity].
  apply complete_accessb_exact in B as [Zero _]. pose proof (Valid _ _ L) as [Positive _]. lia.
Qed.
Theorem laid_read_after_destroy_undefined : forall A (s : laid_memory A) i p access,
  owns (laid_heap s) i (pointer_token p) -> laid_read p access (laid_drop s i) = Undefined.
Proof.
  intros A s i p access O. unfold laid_read, laid_drop. cbn [laid_layout]. unfold owns in O. rewrite O, update_same. reflexivity.
Qed.

(* Store through a live, writable, complete-object reference. The existing
   owner map is retained; only the payload at the proven live token changes. *)
Definition replace_live {A} (s : memory A) token (x : A) : memory A :=
  {| next_address := next_address s; slots := slots s; cells := update (cells s) token (Some x) |}.
Lemma replace_live_wf : forall A (s : memory A) token old x,
  memory_wf s -> cells s token = Some old -> memory_wf (replace_live s token x).
Proof.
  intros A s token old x W Old. constructor.
  - intros a B. change (next_address s <= a) in B. simpl.
    destruct (Nat.eq_dec a token) as [E|E].
    + subst a. rewrite (fresh_addresses W token B) in Old. discriminate.
    + rewrite update_other by exact E. exact (fresh_addresses W a B).
  - intros i a O. change (owns s i a) in O. destruct (Nat.eq_dec a token) as [E|E].
    + subst a. exists x. simpl. apply update_same.
    + destruct (owner_has_cell W i a O) as [v V]. exists v. simpl. now rewrite update_other.
  - intros a v V. simpl in V. destruct (Nat.eq_dec a token) as [E|E].
    + subst a. exact (cell_has_owner W token old Old).
    + rewrite update_other in V by exact E. exact (cell_has_owner W a v V).
  - intros i j a I J. exact (unique_owner W i j a I J).
Qed.
Definition laid_store {A} p access (x : A) : computation (laid_memory A) unit := fun s =>
  match laid_layout s (pointer_token p), cells (laid_heap s) (pointer_token p) with
  | Some l, Some _ => if complete_accessb l p access && object_writable l then
      Returned {| laid_heap := replace_live (laid_heap s) (pointer_token p) x;
                  laid_layout := laid_layout s; laid_limit := laid_limit s |} tt else Undefined
  | _,_ => Undefined end.
Theorem laid_store_wf : forall A (s t : laid_memory A) p access x,
  laid_wf s -> laid_store p access x s = Returned t tt -> laid_wf t.
Proof.
  intros A s t p access x [W [Live Rest]] E. unfold laid_store in E.
  destruct (laid_layout s (pointer_token p)) as [l|] eqn:L; [|discriminate].
  destruct (cells (laid_heap s) (pointer_token p)) as [old|] eqn:Old; [|discriminate].
  destruct (complete_accessb l p access && object_writable l); [|discriminate].
  inversion E; subst t. split; [eapply replace_live_wf; eauto|]. split; [|exact Rest].
  intros token. simpl. destruct (Nat.eq_dec token (pointer_token p)) as [Q|Q].
  - subst. split; intros _; [exists l; exact L|exists x; apply update_same].
  - rewrite update_other by exact Q. apply Live.
Qed.
Theorem laid_store_preserves_other : forall A (s t : laid_memory A) p access x token,
  laid_store p access x s = Returned t tt -> token <> pointer_token p ->
  cells (laid_heap t) token = cells (laid_heap s) token.
Proof.
  intros A s t p access x token E N. unfold laid_store in E.
  destruct (laid_layout s (pointer_token p)) as [l|]; [|discriminate].
  destruct (cells (laid_heap s) (pointer_token p)) as [v|]; [|discriminate].
  destruct (complete_accessb l p access && object_writable l); [|discriminate].
  inversion E; subst. simpl. now rewrite update_other.
Qed.
