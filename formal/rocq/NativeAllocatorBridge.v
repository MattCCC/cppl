(* Connect the existing unique-owner heap and object layouts to allocation
   transactions. Addresses are numerical placement choices; allocation tokens
   remain fresh even when a numerical address is recycled. The allocator's
   placement, ABI and nonthrowing destructor contract are explicit. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeExecution NativeOwnedStorage NativeMemoryAccess.
Import ListNotations.
Local Open Scope nat_scope.

Record allocation_abi := {
  abi_address_limit : nat;
  abi_size_limit : Z;
  abi_ptrdiff_limit : Z;
  abi_stride : nat;
  abi_alignment : nat
}.
Definition abi_valid a :=
  0 < abi_stride a /\ 0 < abi_alignment a /\
  abi_stride a mod abi_alignment a = 0 /\
  (0 <= abi_ptrdiff_limit a <= abi_size_limit a)%Z.
Definition allocation_bytes a (n : nat) := (Z.of_nat n * Z.of_nat (abi_stride a))%Z.
Definition allocation_fits a n : Prop :=
  (0 <= allocation_bytes a n <= abi_size_limit a)%Z /\
  (Z.of_nat n <= abi_ptrdiff_limit a)%Z /\
  n * abi_stride a <= abi_address_limit a.
Definition allocation_fitsb a n :=
  ((0 <=? allocation_bytes a n) && (allocation_bytes a n <=? abi_size_limit a) &&
   (Z.of_nat n <=? abi_ptrdiff_limit a))%Z &&
  (n * abi_stride a <=? abi_address_limit a).
Lemma allocation_fits_exact : forall a n, allocation_fitsb a n = true <-> allocation_fits a n.
Proof.
  intros. unfold allocation_fitsb, allocation_fits. repeat rewrite andb_true_iff.
  rewrite !Z.leb_le, Nat.leb_le. tauto.
Qed.
Lemma allocation_bytes_exact : forall a n,
  allocation_bytes a n = Z.of_nat (n * abi_stride a).
Proof. intros; unfold allocation_bytes; rewrite Nat2Z.inj_mul; reflexivity. Qed.
Lemma allocation_fits_prefix : forall a n k,
  k <= n -> allocation_fits a n -> allocation_fits a k.
Proof.
  intros a n k K [[L U] [D B]]. unfold allocation_fits.
  pose proof (Nat.mul_le_mono_r k n (abi_stride a) K). rewrite allocation_bytes_exact in *. split; [split; lia|]. split; [lia|nia].
Qed.
Lemma allocation_element_extent : forall a n i,
  abi_valid a -> allocation_fits a n -> i < n ->
  (i+1) * abi_stride a <= abi_address_limit a /\
  (allocation_bytes a (i+1) <= abi_size_limit a)%Z.
Proof.
  intros a n i A F I. pose proof (allocation_fits_prefix a n (i+1) ltac:(lia) F) as [[_ B] [_ C]]. auto.
Qed.

(* The allocated payload is a representation, not an array of initialized
   bytes. In particular reserve creates capacity, not live elements. *)
Definition allocation_layout a n base tag :=
  {| object_base := base; object_bytes := n * abi_stride a;
     object_alignment := abi_alignment a; object_type := tag;
     object_initialized := true; object_writable := true |}.
Lemma allocation_layout_valid : forall a n base tag,
  abi_valid a -> 0 < n -> base mod abi_alignment a = 0 ->
  base + n * abi_stride a <= abi_address_limit a ->
  layout_ok (abi_address_limit a) (allocation_layout a n base tag).
Proof.
  intros a n base tag [S [A _]] N B E. unfold layout_ok, allocation_layout; simpl.
  repeat split; try assumption; nia.
Qed.
Definition allocation_placement {A} a n base tag (s : laid_memory A) :=
  (laid_limit s =? abi_address_limit a) && allocation_fitsb a n &&
  layout_fresh s (allocation_layout a n base tag).
Theorem allocation_placement_exact : forall A a n base tag (s : laid_memory A),
  laid_wf s -> allocation_placement a n base tag s = true ->
  laid_limit s = abi_address_limit a /\ allocation_fits a n /\
  layout_ok (laid_limit s) (allocation_layout a n base tag) /\
  forall token old, laid_layout s token = Some old -> layout_disjoint (allocation_layout a n base tag) old.
Proof.
  intros A a n base tag s W E. unfold allocation_placement in E.
  apply andb_true_iff in E as [E Fresh]. apply andb_true_iff in E as [L F].
  apply Nat.eqb_eq in L. apply allocation_fits_exact in F.
  destruct (layout_fresh_exact A s _ W Fresh) as [V D]. auto.
Qed.

(* Model the allocation and construction before publishing any owner change.
   A failed allocation/construction preserves the old heap exactly. A false
   placement predicate is a resource refusal, not pointer UB. *)
Definition allocate_buffer {A} a n base tag dst (x : A) (failure : option exception_kind)
    : computation (laid_memory A) unit := fun s =>
  match slots (laid_heap s) dst with
  | Some _ => Undefined
  | None => match failure with
    | Some ex => Raised s ex
    | None => if allocation_placement a n base tag s then
        Returned (laid_allocate s dst x (allocation_layout a n base tag)) tt
      else Raised s AllocationFailure
    end
  end.
Theorem allocate_buffer_defined : forall A a n base tag dst (x : A) failure (s : laid_memory A),
  slots (laid_heap s) dst = None -> allocate_buffer a n base tag dst x failure s <> Undefined.
Proof.
  intros. unfold allocate_buffer. rewrite H. destruct failure; [discriminate|].
  destruct (allocation_placement a n base tag s); discriminate.
Qed.
Theorem allocate_buffer_success : forall A a n base tag dst (x : A) failure (s t : laid_memory A),
  laid_wf s -> allocate_buffer a n base tag dst x failure s = Returned t tt ->
  laid_wf t /\ read_owned (laid_heap t) dst = Some x /\
  owns (laid_heap t) dst (next_address (laid_heap s)) /\
  laid_layout t (next_address (laid_heap s)) = Some (allocation_layout a n base tag) /\
  allocation_fits a n.
Proof.
  intros A a n base tag dst x failure s t W E. unfold allocate_buffer in E.
  destruct (slots (laid_heap s) dst) eqn:D; [discriminate|]. destruct failure; [discriminate|].
  destruct (allocation_placement a n base tag s) eqn:P; [|discriminate]. inversion E; subst t.
  pose proof (allocation_placement_exact A a n base tag s W P) as [_ [F _]].
  unfold allocation_placement in P. apply andb_true_iff in P as [_ Fresh].
  split; [now apply laid_allocate_wf|]. split; [apply allocate_reads|].
  split; [unfold owns, laid_allocate, allocate; simpl; apply update_same|].
  split; [unfold laid_allocate; simpl; apply update_same|exact F].
Qed.
Theorem allocate_buffer_failure_atomic : forall A a n base tag dst (x : A) failure (s t : laid_memory A) e,
  allocate_buffer a n base tag dst x failure s = Raised t e -> t = s.
Proof.
  intros. unfold allocate_buffer in H. destruct (slots (laid_heap s) dst); [discriminate|].
  destruct failure; [congruence|]. destruct (allocation_placement a n base tag s); congruence.
Qed.

(* Growth uses a second live owner until all construction has succeeded.
   Old storage cannot be reused as placement for the new allocation while
   both are live. Destruction is performed only after successful creation. *)
Definition relocate_buffer {A} a n base tag old fresh (x : A) failure : computation (laid_memory A) unit := fun s =>
  match slots (laid_heap s) old with
  | Some (Some _) =>
      if old =? fresh then Undefined else
      match allocate_buffer a n base tag fresh x failure s with
      | Returned t _ => laid_destroy old t
      | Raised t e => Raised t e | Undefined => Undefined | Terminated => Terminated end
  | _ => Undefined end.
Theorem relocate_buffer_failure_atomic : forall A a n base tag old fresh (x : A) failure (s t : laid_memory A) e,
  relocate_buffer a n base tag old fresh x failure s = Raised t e -> t = s.
Proof.
  intros. unfold relocate_buffer in H. destruct (slots (laid_heap s) old) as [[p|]|]; try discriminate.
  destruct (old =? fresh); [discriminate|].
  destruct (allocate_buffer a n base tag fresh x failure s) as [u []|u ex| |] eqn:E; try discriminate.
  - unfold laid_destroy in H. destruct (slots (laid_heap u) old); discriminate.
  - inversion H; subst. eapply allocate_buffer_failure_atomic; eauto.
Qed.
Theorem relocate_buffer_success : forall A a n base tag old fresh (x : A) failure (s t : laid_memory A) token,
  laid_wf s -> owns (laid_heap s) old token ->
  relocate_buffer a n base tag old fresh x failure s = Returned t tt ->
  laid_wf t /\ slots (laid_heap t) old = None /\
  read_owned (laid_heap t) fresh = Some x /\
  laid_layout t token = None /\
  owns (laid_heap t) fresh (next_address (laid_heap s)).
Proof.
  intros A a n base tag old fresh x failure s t token W O E.
  unfold relocate_buffer in E. unfold owns in O. rewrite O in E.
  destruct (old =? fresh) eqn:N; [discriminate|]. apply Nat.eqb_neq in N.
  destruct (allocate_buffer a n base tag fresh x failure s) as [u []|u ex| |] eqn:B; try discriminate.
  pose proof (allocate_buffer_success A a n base tag fresh x failure s u W B) as [U [Read [New [Layout F]]]].
  assert (Old : owns (laid_heap u) old token).
  { unfold allocate_buffer in B. destruct (slots (laid_heap s) fresh); [discriminate|].
    destruct failure; [discriminate|]. destruct (allocation_placement a n base tag s); [|discriminate].
    inversion B; subst u. unfold owns, laid_allocate, allocate; simpl. now rewrite update_other. }
  unfold laid_destroy in E. unfold owns in Old. rewrite Old in E. inversion E; subst t.
  split; [now apply laid_drop_wf|]. split; [apply drop_slot_same|].
  cbn [laid_drop laid_heap]. split; [rewrite drop_preserves_other_value; [exact Read|exact (proj1 U)|congruence]|].
  split.
  - unfold laid_drop; simpl. rewrite Old, update_same. reflexivity.
  - unfold owns in *. cbn [laid_drop laid_heap]. rewrite drop_slot_other by congruence. exact New.
Qed.
Theorem relocate_buffer_old_pointer_dead : forall A a n base tag old fresh (x : A) failure (s t : laid_memory A) token p access,
  laid_wf s -> owns (laid_heap s) old token -> pointer_token p = token ->
  relocate_buffer a n base tag old fresh x failure s = Returned t tt ->
  laid_read p access t = Undefined.
Proof.
  intros. pose proof (relocate_buffer_success A a n base tag old fresh x failure s t token H H0 H2) as [_ [_ [_ [D _]]]].
  unfold laid_read. now rewrite H1,D.
Qed.

(* A live payload update changes neither its allocation identity nor layout. *)
Definition update_buffer {A} (s : laid_memory A) token (x : A) : laid_memory A :=
  {| laid_heap := replace_live (laid_heap s) token x; laid_layout := laid_layout s; laid_limit := laid_limit s |}.
Lemma update_buffer_wf : forall A (s : laid_memory A) token old x,
  laid_wf s -> cells (laid_heap s) token = Some old -> laid_wf (update_buffer s token x).
Proof.
  intros A s token old x [W [Live Rest]] O. split; [eapply replace_live_wf; eauto|].
  split; [|exact Rest]. intros i. simpl. destruct (Nat.eq_dec i token) as [E|E].
  - subst. rewrite update_same. split; intros _.
    + apply (proj1 (Live token)). exists old. exact O.
    + exists x. reflexivity.
  - rewrite update_other by exact E. apply Live.
Qed.
Lemma update_buffer_read : forall A (s : laid_memory A) owner token (x : A),
  owns (laid_heap s) owner token -> read_owned (laid_heap (update_buffer s token x)) owner = Some x.
Proof. intros. unfold read_owned, update_buffer, replace_live; simpl. unfold owns in H. rewrite H,update_same. reflexivity. Qed.
Lemma update_buffer_other_owner : forall A (s : laid_memory A) owner other token (x : A),
  laid_wf s -> owns (laid_heap s) owner token -> owner <> other ->
  read_owned (laid_heap (update_buffer s token x)) other = read_owned (laid_heap s) other.
Proof.
  intros A s owner other token x [W _] O N. unfold read_owned,update_buffer,replace_live; simpl.
  destruct (slots (laid_heap s) other) as [[p|]|] eqn:P; try reflexivity.
  rewrite update_other; [reflexivity|]. intro E; subst p. apply N. eapply unique_owner; eauto.
Qed.

Lemma laid_drop_other_layout : forall A (s : laid_memory A) old token keep,
  owns (laid_heap s) old token -> keep <> token ->
  laid_layout (laid_drop s old) keep = laid_layout s keep.
Proof. intros. unfold laid_drop; simpl. unfold owns in H. rewrite H. now apply update_other. Qed.
Theorem relocate_buffer_new_layout : forall A a n base tag old fresh (x : A) failure (s t : laid_memory A) token,
  laid_wf s -> owns (laid_heap s) old token ->
  relocate_buffer a n base tag old fresh x failure s = Returned t tt ->
  laid_layout t (next_address (laid_heap s)) = Some (allocation_layout a n base tag) /\
  allocation_fits a n.
Proof.
  intros A a n base tag old fresh x failure s t token W O E.
  pose proof (owner_below_next A (laid_heap s) old token (proj1 W) O) as Below.
  unfold relocate_buffer in E. unfold owns in O. rewrite O in E.
  destruct (old =? fresh) eqn:N; [discriminate|]. apply Nat.eqb_neq in N.
  destruct (allocate_buffer a n base tag fresh x failure s) as [u []|u ex| |] eqn:B; try discriminate.
  pose proof (allocate_buffer_success A a n base tag fresh x failure s u W B) as [_ [_ [_ [L F]]]].
  assert (Old : owns (laid_heap u) old token).
  { unfold allocate_buffer in B. destruct (slots (laid_heap s) fresh); [discriminate|].
    destruct failure; [discriminate|]. destruct (allocation_placement a n base tag s); [|discriminate].
    inversion B; subst u. unfold owns, laid_allocate, allocate; simpl. now rewrite update_other. }
  unfold laid_destroy in E. unfold owns in Old. rewrite Old in E. inversion E; subst t.
  split; [rewrite (laid_drop_other_layout A u old token _ Old) by lia; exact L|exact F].
Qed.
Theorem relocate_buffer_defined : forall A a n base tag old fresh (x : A) failure (s : laid_memory A) token,
  laid_wf s -> owns (laid_heap s) old token -> slots (laid_heap s) fresh = None ->
  relocate_buffer a n base tag old fresh x failure s <> Undefined.
Proof.
  intros A a n base tag old fresh x failure s token W O F E.
  unfold owns in O. unfold relocate_buffer in E. rewrite O in E.
  assert (N : old <> fresh) by (intro H; subst fresh; congruence).
  assert (B : (old =? fresh) = false) by now apply Nat.eqb_neq. rewrite B in E.
  destruct (allocate_buffer a n base tag fresh x failure s) as [u []|u ex| |] eqn:R; try discriminate.
  - assert (Old : slots (laid_heap u) old = Some (Some token)).
    { unfold allocate_buffer in R. rewrite F in R. destruct failure; [discriminate|].
      destruct (allocation_placement a n base tag s); [|discriminate]. inversion R; subst u.
      unfold laid_allocate,allocate; simpl. now rewrite update_other. }
    unfold laid_destroy in E. rewrite Old in E. discriminate.
  - eapply allocate_buffer_defined; [exact F|exact R].
Qed.

(* C++ Reader adds two factor-vector lengths before comparing the monomial
   degree cap. When the ABI stride is at least two bytes and both allocated
   capacities fit size_t, that addition also fits, even for disjoint buffers. *)
Theorem allocation_pair_count_fits : forall a n k,
  2 <= abi_stride a -> allocation_fits a n -> allocation_fits a k ->
  (Z.of_nat (n+k) <= abi_size_limit a)%Z.
Proof.
  intros a n k Stride [[_ N] _] [[_ K] _]. unfold allocation_bytes in N,K.
  rewrite Nat2Z.inj_add. assert (2 <= Z.of_nat (abi_stride a))%Z by lia.
  assert (0 <= Z.of_nat n)%Z by lia. assert (0 <= Z.of_nat k)%Z by lia. nia.
Qed.
