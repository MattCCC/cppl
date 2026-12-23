(* The address space of a target, as a bound on what its allocator grants.

   A platform of NativeCxxPlatform leaves the allocator free: it may grant any
   request of at most difference_max bytes, so its laws allow a run in which
   one block takes nearly half of the 64-bit range. No supported target has
   such a run. Its address space has at most 2^57 bytes (x86-64 with five
   levels of paging; AArch64 with 52-bit addresses has less), and a block lies
   within it.

   `addressable` states that bound with room to spare: no block of 2^62 bytes
   or more is granted. It is a premise about the target, not a law of the
   record: `never_full_not_a_law` shows that the laws do not give even its
   weakest consequence used here. What follows from it is proved:

   - `addressable_never_full`: the allocator grants no block of max_size E t
     elements, for every element type and every library;
   - `granted_below`, `push_fits`: a capacity that was granted leaves room for
     one more element within the limit of the platform, which is the premise
     under which frame_buffer.hpp and the sequence of the platform agree on
     an append;
   - `append_request_fits`: the request of that append has at most
     difference_max bytes, so `serve` never answers it by the size alone.

   `bounded` makes a platform addressable without changing what it does with a
   smaller request, so the premise excludes no layout, library or policy. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform.
Import ListNotations.
Local Open Scope Z_scope.

Definition block_limit : Z := 2 ^ 62.

(* The allocator grants no block of block_limit bytes or more. *)
Definition addressable (E : platform) : Prop :=
  forall op i r, block_limit <= bytes r -> refuses E op i r = true.

(* The allocator grants no block of max_size E t elements of t. *)
Definition never_full (E : platform) (t : rty) : Prop :=
  forall op i, max_size E t * object_size E t <= difference_max ->
    refuses E op i (Request (max_size E t * object_size E t) (object_alignment E t)) = true.

Lemma granted_bytes : forall E op i r, addressable E -> refuses E op i r = false -> bytes r < block_limit.
Proof.
  intros E op i r Space Granted. destruct (Z.lt_ge_cases (bytes r) block_limit) as [Lt|Ge]; [exact Lt|].
  rewrite (Space op i r Ge) in Granted. discriminate Granted.
Qed.

(* A block of max_size E t elements that fits the greatest distance in an
   object is within one element of it: max_size E t is no less than what fits
   (max_size_largest). *)
Lemma full_block_large : forall E t, max_size E t * object_size E t <= difference_max ->
  block_limit <= max_size E t * object_size E t.
Proof.
  intros E t Fits. pose proof (object_positive E t) as Pos. pose proof (object_bounded E t) as Bd.
  pose proof (max_size_largest E t) as Lg.
  pose proof (Z.mul_succ_div_gt difference_max (object_size E t) Pos) as Gt.
  assert (Whole : difference_max / object_size E t * object_size E t <= max_size E t * object_size E t)
    by (apply Z.mul_le_mono_nonneg_r; lia).
  unfold block_limit. unfold difference_max, size_bits in *.
  destruct (Z.le_gt_cases (object_size E t) (2 ^ 62)) as [Small|Big]; [lia|].
  assert (One : 1 <= (2 ^ (64 - 1) - 1) / object_size E t) by (apply Z.div_le_lower_bound; lia).
  nia.
Qed.

Theorem addressable_never_full : forall E t, addressable E -> never_full E t.
Proof. intros E t Space op i Fits. apply Space. cbn [bytes]. apply full_block_large. exact Fits. Qed.

(* The laws of a platform do not give it: the platform of the witnesses of M7
   grants every request, the block of max_size elements among them. *)
Theorem never_full_not_a_law : forall t, ~ never_full plain_platform t.
Proof.
  intros t Never. specialize (Never 0%nat 0%nat).
  assert (Fits : max_size plain_platform t * object_size plain_platform t <= difference_max)
    by (vm_compute; intro C; discriminate C).
  specialize (Never Fits). vm_compute in Never. discriminate Never.
Qed.

Section Granted.
Variable E : platform.
Hypothesis Space : addressable E.

(* A granted count of std::allocator<T>::allocate is below the limit of the
   platform for a sequence of T. *)
Lemma granted_below : forall t op q k,
  serve E op q [Slots t (object_size E t) (Z.of_nat k)] = None -> Z.of_nat k < max_size E t.
Proof.
  intros t op q k Sv. cbn [serve demand_of] in Sv.
  destruct ((Z.of_nat k * object_size E t <? 0) || (size_max <? Z.of_nat k * object_size E t)); [discriminate Sv|].
  cbn [bytes] in Sv.
  destruct (Z.ltb_spec difference_max (Z.of_nat k * object_size E t)) as [Big|Fits]; [discriminate Sv|].
  destruct (refuses E op q (Request (Z.of_nat k * object_size E t) (object_alignment E t))) eqn:Rf;
    [discriminate Sv|].
  pose proof (existing_length E t (Z.of_nat k) Fits) as Le.
  destruct (Z.eq_dec (Z.of_nat k) (max_size E t)) as [Eq|Ne]; [|lia].
  rewrite Eq in Rf, Fits. rewrite (addressable_never_full E t Space op q Fits) in Rf. discriminate Rf.
Qed.

(* So a buffer of capacity cap, granted or none, takes one more element
   within the limit: the premise of an append. *)
Lemma push_fits : forall t n cap, (n <= cap)%nat -> (cap = 0%nat \/ Z.of_nat cap < max_size E t) ->
  (n < cap)%nat \/ Z.of_nat (S n) <= max_size E t.
Proof.
  intros t n cap Le [->|Lt].
  - right. assert (n = 0%nat) as -> by lia.
    pose proof (max_size_largest E t) as Lg. pose proof (object_positive E t) as Pos.
    pose proof (object_bounded E t) as Bd.
    assert (One : 1 <= difference_max / object_size E t) by (apply Z.div_le_lower_bound; lia). lia.
  - destruct (Nat.eq_dec n cap) as [->|Ne]; [right; lia | left; lia].
Qed.

(* The block asked for when a buffer whose cap elements were granted, or
   that has none, takes one more: it has at most difference_max bytes. *)
Theorem append_request_fits : forall t cap,
  cap = 0%nat \/ Z.of_nat cap * object_size E t < block_limit ->
  (Z.of_nat cap + 1) * object_size E t <= difference_max.
Proof.
  intros t cap Held. pose proof (object_positive E t) as Pos. pose proof (object_bounded E t) as Bd.
  destruct Held as [->|Small]; [change (Z.of_nat 0 + 1) with 1; lia|].
  replace ((Z.of_nat cap + 1) * object_size E t) with (Z.of_nat cap * object_size E t + object_size E t) by ring.
  unfold block_limit in Small. unfold difference_max, size_bits in *.
  destruct (Z.le_gt_cases (object_size E t) (2 ^ 62 - 1)) as [Fine|Huge]; [lia|].
  destruct cap as [|c]; [change (Z.of_nat 0) with 0; lia|]. exfalso.
  pose proof (Nat2Z.is_nonneg c) as Nn. rewrite Nat2Z.inj_succ in Small.
  assert (Whole : object_size E t <= Z.succ (Z.of_nat c) * object_size E t) by nia. lia.
Qed.

End Granted.

(* The platform E with an allocator that also refuses every block of
   block_limit bytes or more. *)
Definition bounded (E : platform) : platform :=
  {| object_size := object_size E; object_alignment := object_alignment E; row_size := row_size E;
     row_alignment := row_alignment E; shared_size := shared_size E; shared_alignment := shared_alignment E;
     max_size := max_size E; text_limit := text_limit E; inline_text := inline_text E; spare := spare E;
     grown := grown E; buffer := buffer E;
     refuses := fun op i r => (block_limit <=? bytes r) || refuses E op i r; turn := turn E;
     object_positive := object_positive E; object_aligned := object_aligned E; object_multiple := object_multiple E;
     row_positive := row_positive E; row_aligned := row_aligned E; row_holds := row_holds E;
     shared_positive := shared_positive E; shared_aligned := shared_aligned E; object_bounded := object_bounded E;
     max_size_bytes := max_size_bytes E; max_size_distance := max_size_distance E;
     max_size_largest := max_size_largest E; text_limit_bytes := text_limit_bytes E;
     inline_text_fits := inline_text_fits E; spare_natural := spare_natural E |}.

Theorem bounded_addressable : forall E, addressable (bounded E).
Proof. intros E op i r Big. cbn [refuses bounded]. apply orb_true_iff. left. apply Z.leb_le. exact Big. Qed.

(* Below the limit it answers as E does, and an addressable platform is
   unchanged in every answer. *)
Theorem bounded_same : forall E op i r, bytes r < block_limit -> refuses (bounded E) op i r = refuses E op i r.
Proof.
  intros E op i r Small. cbn [refuses bounded].
  replace (block_limit <=? bytes r) with false by (symmetry; apply Z.leb_gt; exact Small). reflexivity.
Qed.

Theorem bounded_fixed : forall E, addressable E -> forall op i r, refuses (bounded E) op i r = refuses E op i r.
Proof.
  intros E Space op i r. cbn [refuses bounded]. destruct (Z.leb_spec block_limit (bytes r)) as [Big|Small]; [|reflexivity].
  rewrite (Space op i r Big). reflexivity.
Qed.
