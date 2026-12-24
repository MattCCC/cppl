(* The platform a run is on: the sizes and alignments its ABI gives to objects,
   the limits and the growth policy of its standard library, and its allocator.
   Everything the kernel is proved about quantifies over all of them, so no
   proof is about one architecture or one library. What is assumed of a
   platform are the fields below the line in `platform`, each with the rule it
   comes from; they are the contract of the implementation in docs/TRUST.md.

   What a library operation needs from the allocator is a list of `need`s, a
   copy of a value for instance one for every object it owns. The platform turns
   a need into a request of so many bytes, into nothing where the object has the
   room already, or into a refusal of the length itself, which the library makes
   before it asks the allocator for anything. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue.
Import ListNotations.
Local Open Scope Z_scope.

(* Storage for one allocation, as operator new takes it. *)
Record request := Request { bytes : Z; aligned : Z }.

(* The bounds of the 64-bit size_t and ptrdiff_t model. Connecting these
   limits to the native implementation requires checking both widths.
   The size of a pointer need not be the size of an address. *)
Definition size_bits : Z := 64.
Definition size_max : Z := 2 ^ size_bits - 1.
Definition difference_max : Z := 2 ^ (size_bits - 1) - 1.

Inductive need : Type :=
| Elements (t : rty) (n : nat)             (* a new array of n elements *)
| Append (t : rty) (m : nat)               (* a vector of m - 1 elements gets one more *)
| Reserve (t : rty) (n : nat) (k : Z)      (* a vector of n elements gets room for k *)
| Text (n : nat)                           (* a new string of n characters *)
| MoreText (n m : nat)                     (* a string of n characters becomes one of m *)
| Slots (t : rty) (size count : Z)         (* std::allocator<T>::allocate, sizeof(T) given *)
| Object (t : rty)                         (* an object of a unique_ptr *)
| Row (k v : rty)                          (* an entry of a map *)
| Shared.                                  (* an object and its count, of a shared_ptr *)

Record platform : Type := Platform {
  (* The ABI. *)
  object_size : rty -> Z;                  (* sizeof *)
  object_alignment : rty -> Z;             (* alignof *)
  row_size : rty -> rty -> Z;              (* a node of a map, entry and links *)
  row_alignment : rty -> rty -> Z;
  shared_size : Z;                         (* what make_shared asks for *)
  shared_alignment : Z;
  (* The library. An operation is named by the counter of the store when it
     runs, so what one operation finds says nothing about another. *)
  max_size : rty -> Z;                     (* std::vector<T>::max_size() *)
  text_limit : Z;                          (* std::string::max_size() *)
  inline_text : Z;                         (* characters a string holds in itself *)
  spare : nat -> Z;                        (* capacity() - size() the operation finds *)
  grown : nat -> Z -> Z;                   (* the capacity it asks for when it needs so much *)
  buffer : nat -> bool;                    (* the container is the kernel's FrameBuffer *)
  (* The allocator: whether it refuses the i-th request of an operation. It is
     only ever asked for what an object can be. *)
  refuses : nat -> nat -> request -> bool;
  (* The compiler: which operand of an expression that C++ leaves unordered it
     evaluates first; one past the last stands for the leftmost. And the
     library: which comparison a search in a map ordered by a function of the
     program issues next. The search reads the number of the comparison in
     binary, one digit at a counter, the digit being whether the number here
     is odd (NativeCxxMachine.consult, question_of); 0 names none. *)
  turn : nat -> nat;
  (* ---------------------------------------------------------------------- *)
  (* [expr.sizeof], [basic.align]: an object has at least one byte, an
     alignment is a power of two, and the size of an array element is a multiple
     of its alignment. *)
  object_positive : forall t, 0 < object_size t;
  object_aligned : forall t, exists a, 0 <= a /\ object_alignment t = 2 ^ a;
  object_multiple : forall t, (object_alignment t | object_size t);
  row_positive : forall k v, 0 < row_size k v <= difference_max;
  row_aligned : forall k v, exists a, 0 <= a /\ row_alignment k v = 2 ^ a;
  (* An entry of a map has a key and a value. *)
  row_holds : forall k v, object_size k + object_size v <= row_size k v;
  shared_positive : 0 < shared_size <= difference_max;
  shared_aligned : exists a, 0 <= a /\ shared_alignment = 2 ^ a;
  object_bounded : forall t, object_size t <= difference_max;
  (* [container.reqmts]: an array of max_size() elements has a size in bytes,
     and the distance of two iterators a value. *)
  max_size_bytes : forall t, 0 <= max_size t /\ max_size t * object_size t <= size_max;
  max_size_distance : forall t, max_size t <= difference_max;
  (* It is the size of the largest possible container, so no less than what fits
     in the greatest distance. *)
  max_size_largest : forall t, difference_max / object_size t <= max_size t;
  (* [basic.string]: the characters and their terminator have a size. *)
  text_limit_bytes : 0 <= inline_text <= text_limit /\ text_limit + 1 <= size_max;
  inline_text_fits : inline_text <= difference_max;
  spare_natural : forall op, 0 <= spare op
}.

Section Requests.
Variable E : platform.

(* The room asked for when so much is needed: the policy of the library, no
   less than what is needed and no more than the limit. *)
Definition capacity_for (op : nat) (limit wanted : Z) : Z := Z.max wanted (Z.min (grown E op wanted) limit).

Inductive demand : Type :=
| Invalid (asked limit : Z)                (* longer than any such object may be *)
| Enough                                   (* there is room already *)
| Ask (r : request).

Definition array (t : rty) (count : Z) : request := Request (count * object_size E t) (object_alignment E t).
Definition characters (count : Z) : request := Request (count + 1) 1.

(* The capacity an operation finds. Storage comes from the allocator, so there is
   never more of it than that can give. *)
Definition room (op : nat) (t : rty) (n : nat) : Z := Z.min (Z.of_nat n + spare E op) (difference_max / object_size E t).
Definition text_room (op n : nat) : Z := Z.min (Z.of_nat n + spare E op) (difference_max - 1).

Definition demand_of (op : nat) (d : need) : demand :=
  match d with
  | Elements t n =>
      if max_size E t <? Z.of_nat n then Invalid (Z.of_nat n) (max_size E t)
      else if Z.of_nat n =? 0 then Enough else Ask (array t (Z.of_nat n))
  | Append t m =>
      if max_size E t <? Z.of_nat m then Invalid (Z.of_nat m) (max_size E t)
      else if Z.of_nat m <=? room op t (pred m) then Enough
      else Ask (array t (capacity_for op (max_size E t) (Z.of_nat m)))
  | Reserve t n k =>
      if max_size E t <? k then Invalid k (max_size E t)
      else if k <=? room op t n then Enough
      else Ask (array t (capacity_for op (max_size E t) k))
  | Text n =>
      if text_limit E <? Z.of_nat n then Invalid (Z.of_nat n) (text_limit E)
      else if Z.of_nat n <=? inline_text E then Enough
      else Ask (characters (capacity_for op (text_limit E) (Z.of_nat n)))
  | MoreText n m =>
      if text_limit E <? Z.of_nat m then Invalid (Z.of_nat m) (text_limit E)
      else if (Z.of_nat m <=? inline_text E) || (Z.of_nat m <=? text_room op n) then Enough
      else Ask (characters (capacity_for op (text_limit E) (Z.of_nat m)))
  | Slots t size count =>
      if (count * size <? 0) || (size_max <? count * size) then Invalid (if count * size <? 0 then size_max + 1 else count * size) size_max
      else Ask (Request (count * size) (object_alignment E t))
  | Object t => Ask (Request (object_size E t) (object_alignment E t))
  | Row k v => Ask (Request (row_size E k v) (row_alignment E k v))
  | Shared => Ask (Request (shared_size E) (shared_alignment E))
  end.

(* A string and a vector throw std::length_error at their limit; the kernel's
   buffer and std::allocator throw std::bad_array_new_length. *)
Definition invalid_length (op : nat) (d : need) (asked limit : Z) : exception_kind :=
  match d with
  | Text _ | MoreText _ _ => LengthFailure (Some (asked, limit))
  | Slots _ _ _ => ArrayLengthFailure (Some (asked, limit))
  | _ => if buffer E op then ArrayLengthFailure (Some (asked, limit)) else LengthFailure (Some (asked, limit))
  end.

(* The needs of one operation, in order, up to the first that is not met. A
   library whose limit is beyond the greatest distance within an object asks for
   more than any object can be, which no allocator has: that is the size's fault
   and not a refusal, so `refuses` is not asked, and what leaves is a
   std::bad_alloc that keeps the size. std::allocator<T>::allocate throws
   std::bad_array_new_length only for a count whose bytes are no std::size_t
   ([allocator.members]), which is the `Invalid` of `Slots`. For every other
   count it reports that there is no storage: libstdc++ makes the test itself,
   and libc++ leaves it to operator new. *)
Fixpoint serve (op i : nat) (ds : list need) : option exception_kind :=
  match ds with
  | [] => None
  | d :: ds =>
      match demand_of op d with
      | Invalid asked limit => Some (invalid_length op d asked limit)
      | Enough => serve op i ds
      | Ask r =>
          if difference_max <? bytes r then Some (StorageFailure (bytes r, difference_max))
          else if refuses E op i r then Some AllocationFailure else serve op (S i) ds
      end
  end.
End Requests.

(* The four ways in which the library fails to get storage. *)
Definition storage_failure (e : exception_kind) : bool :=
  match e with AllocationFailure | StorageFailure _ | LengthFailure _ | ArrayLengthFailure _ => true | _ => false end.

Lemma serve_kind : forall E op ds i e, serve E op i ds = Some e -> storage_failure e = true.
Proof.
  intros E op ds. induction ds as [|d ds IH]; intros i e H; cbn [serve] in H; [discriminate|].
  destruct (demand_of E op d) as [a l| |r]; [| exact (IH _ _ H) |].
  - injection H as <-. unfold invalid_length. destruct d; destruct (buffer E op); reflexivity.
  - destruct (difference_max <? bytes r); [injection H as <-; reflexivity|].
    destruct (refuses E op i r); [injection H as <-; reflexivity | exact (IH _ _ H)].
Qed.

(* ------------------------------------------------------------------------ *)
(* What is asked of the allocator is always something it can be asked for.   *)

(* The byte count is that of an object there can be, so a std::size_t that did
   not wrap, and the alignment is one. *)
Definition sized_request (r : request) : Prop := 0 <= bytes r <= size_max /\ exists a, 0 <= a /\ aligned r = 2 ^ a.
Definition valid_request (r : request) : Prop := 0 <= bytes r <= difference_max /\ exists a, 0 <= a /\ aligned r = 2 ^ a.

Section Validity.
Variable E : platform.

Lemma capacity_bounds : forall op limit wanted, wanted <= limit -> wanted <= capacity_for E op limit wanted <= limit.
Proof. intros op limit wanted H. unfold capacity_for. lia. Qed.
(* The size of an array within the limit is computed without overflow. *)
Theorem size_computation_exact : forall t n, 0 <= n <= max_size E t -> 0 <= n * object_size E t <= size_max.
Proof.
  intros t n H. pose proof (object_positive E t) as P. pose proof (max_size_bytes E t) as [_ B].
  split; [apply Z.mul_nonneg_nonneg; lia|]. eapply Z.le_trans; [|exact B]. apply Z.mul_le_mono_nonneg_r; lia.
Qed.
Lemma array_valid : forall t n, 0 <= n <= max_size E t -> sized_request (array E t n).
Proof. intros t n H. split; [exact (size_computation_exact t n H) | exact (object_aligned E t)]. Qed.
Lemma characters_valid : forall n, 0 <= n <= text_limit E -> sized_request (characters n).
Proof.
  intros n H. split; [cbn [bytes characters]; pose proof (text_limit_bytes E); lia|]. exists 0. split; [lia | reflexivity].
Qed.
Lemma room_natural : forall op t n, 0 <= room E op t n.
Proof.
  intros op t n. unfold room. pose proof (spare_natural E op). pose proof (object_positive E t).
  assert (0 <= difference_max / object_size E t) by (apply Z.div_pos; [unfold difference_max, size_bits|]; lia). lia.
Qed.
(* The size of every request of the library is computed without overflow,
   whatever the request is for. *)
Theorem demand_sized : forall op d r, demand_of E op d = Ask r -> sized_request r.
Proof.
  intros op d r H. pose proof (inline_text_fits E) as T. destruct (text_limit_bytes E) as [[I _] _]. pose proof (spare_natural E op) as S.
  destruct d as [t n|t m|t n k|n|n m|t w c|t|k v|]; cbn [demand_of] in H.
  - destruct (Z.ltb_spec (max_size E t) (Z.of_nat n)); [discriminate|]. destruct (Z.eqb_spec (Z.of_nat n) 0); [discriminate|].
    injection H as <-. apply array_valid. lia.
  - destruct (Z.ltb_spec (max_size E t) (Z.of_nat m)); [discriminate|].
    destruct (Z.leb_spec (Z.of_nat m) (room E op t (pred m))) as [|R]; [discriminate|]. injection H as <-. apply array_valid.
    pose proof (capacity_bounds op (max_size E t) (Z.of_nat m)). pose proof (room_natural op t (pred m)). lia.
  - destruct (Z.ltb_spec (max_size E t) k); [discriminate|]. destruct (Z.leb_spec k (room E op t n)); [discriminate|].
    injection H as <-. apply array_valid. pose proof (capacity_bounds op (max_size E t) k). pose proof (room_natural op t n). lia.
  - destruct (Z.ltb_spec (text_limit E) (Z.of_nat n)); [discriminate|]. destruct (Z.leb_spec (Z.of_nat n) (inline_text E)); [discriminate|].
    injection H as <-. apply characters_valid. pose proof (capacity_bounds op (text_limit E) (Z.of_nat n)). lia.
  - destruct (Z.ltb_spec (text_limit E) (Z.of_nat m)); [discriminate|].
    destruct ((Z.of_nat m <=? inline_text E) || (Z.of_nat m <=? text_room E op n)); [discriminate|].
    injection H as <-. apply characters_valid. pose proof (capacity_bounds op (text_limit E) (Z.of_nat m)). lia.
  - destruct (Z.ltb_spec (c * w) 0); [discriminate|]. destruct (Z.ltb_spec size_max (c * w)); [discriminate|].
    injection H as <-. split; [cbn [bytes]; lia | exact (object_aligned E t)].
  - injection H as <-. split; [|exact (object_aligned E t)]. cbn [bytes]. pose proof (object_positive E t). pose proof (object_bounded E t).
    unfold size_max, difference_max, size_bits in *. lia.
  - injection H as <-. split; [|exact (row_aligned E k v)]. cbn [bytes]. pose proof (row_positive E k v).
    unfold size_max, difference_max, size_bits in *. lia.
  - injection H as <-. split; [|exact (shared_aligned E)]. cbn [bytes]. pose proof (shared_positive E).
    unfold size_max, difference_max, size_bits in *. lia.
Qed.

(* Why an operation failed. The allocator refused a request for an object there
   can be; or a request was for more bytes than any object can have; or a length
   was more than the limit that its exception names, which is one of the
   library's or that of std::size_t. *)
Definition limit_of (l : Z) : Prop :=
  l = size_max \/ l = text_limit E \/ exists t, l = max_size E t.
Definition justified (e : exception_kind) : Prop :=
  match e with
  | AllocationFailure => exists op i r, valid_request r /\ refuses E op i r = true
  | StorageFailure (asked, limit) => limit = difference_max /\ limit < asked
  | LengthFailure (Some (asked, limit)) | ArrayLengthFailure (Some (asked, limit)) => limit < asked /\ limit_of limit
  | LengthFailure None | ArrayLengthFailure None => False
  | _ => True
  end.
Definition too_long (d : need) : Prop :=
  match d with
  | Elements t n | Append t n => max_size E t < Z.of_nat n
  | Reserve t _ k => max_size E t < k
  | Text n | MoreText _ n => text_limit E < Z.of_nat n
  | Slots _ size count => count * size < 0 \/ size_max < count * size
  | Object _ | Row _ _ | Shared => False
  end.
Theorem demand_invalid : forall op d, (exists a l, demand_of E op d = Invalid a l) <-> too_long d.
Proof.
  intros op d. destruct d as [t n|t m|t n k|n|n m|t w c|t|k v|]; cbn [demand_of too_long].
  - destruct (Z.ltb_spec (max_size E t) (Z.of_nat n)); [split; eauto|]. split; [|lia]. intros (? & ? & K). revert K. destruct (_ =? 0); discriminate.
  - destruct (Z.ltb_spec (max_size E t) (Z.of_nat m)); [split; eauto|]. split; [|lia]. intros (? & ? & K). revert K. destruct (_ <=? _); discriminate.
  - destruct (Z.ltb_spec (max_size E t) k); [split; eauto|]. split; [|lia]. intros (? & ? & K). revert K. destruct (_ <=? _); discriminate.
  - destruct (Z.ltb_spec (text_limit E) (Z.of_nat n)); [split; eauto|]. split; [|lia]. intros (? & ? & K). revert K. destruct (_ <=? _); discriminate.
  - destruct (Z.ltb_spec (text_limit E) (Z.of_nat m)); [split; eauto|]. split; [|lia]. intros (? & ? & K). revert K. destruct (_ || _); discriminate.
  - destruct (Z.ltb_spec (c * w) 0); [split; [auto | intros _; do 2 eexists; reflexivity]|].
    destruct (Z.ltb_spec size_max (c * w)); [split; [auto | intros _; do 2 eexists; reflexivity]|].
    split; [intros (? & ? & K); discriminate K | lia].
  - split; [intros (? & ? & K); discriminate K | tauto].
  - split; [intros (? & ? & K); discriminate K | tauto].
  - split; [intros (? & ? & K); discriminate K | tauto].
Qed.
Lemma invalid_exceeds : forall op d a l, demand_of E op d = Invalid a l -> l < a /\ limit_of l.
Proof.
  intros op d a l H. unfold limit_of. destruct d as [t n|t m|t n k|n|n m|t w c|t|k v|]; cbn [demand_of] in *; try discriminate H.
  - destruct (Z.ltb_spec (max_size E t) (Z.of_nat n)); [|destruct (_ =? 0); discriminate H]. injection H as <- <-. eauto 7.
  - destruct (Z.ltb_spec (max_size E t) (Z.of_nat m)); [|destruct (_ <=? _); discriminate H]. injection H as <- <-. eauto 7.
  - destruct (Z.ltb_spec (max_size E t) k); [|destruct (_ <=? _); discriminate H]. injection H as <- <-. eauto 7.
  - destruct (Z.ltb_spec (text_limit E) (Z.of_nat n)); [|destruct (_ <=? _); discriminate H]. injection H as <- <-. eauto 7.
  - destruct (Z.ltb_spec (text_limit E) (Z.of_nat m)); [|destruct (_ || _); discriminate H]. injection H as <- <-. eauto 7.
  - destruct (Z.ltb_spec (c * w) 0); [cbn [orb] in H; injection H as <- <-; split; [reflexivity | auto]|].
    destruct (Z.ltb_spec size_max (c * w)); [|discriminate H]. injection H as <- <-. auto.
Qed.
(* The exception e is the platform's answer to some operation. *)
Definition served (e : exception_kind) : Prop := exists op i ds, serve E op i ds = Some e.
Theorem serve_justified : forall op ds i e, serve E op i ds = Some e -> justified e.
Proof.
  intros op ds. induction ds as [|d ds IH]; intros i e H; cbn [serve] in H; [discriminate|].
  destruct (demand_of E op d) as [a l| |r] eqn:D; [| exact (IH _ _ H) |].
  - apply invalid_exceeds in D. injection H as <-. unfold invalid_length. destruct d, (buffer E op); exact D.
  - destruct (Z.ltb_spec difference_max (bytes r)) as [B|B].
    + injection H as <-. split; [reflexivity | exact B].
    + destruct (refuses E op i r) eqn:R; [|exact (IH _ _ H)]. injection H as <-. exists op, i, r. split; [|exact R].
      destruct (demand_sized _ _ _ D) as [S A]. split; [lia | exact A].
Qed.
(* The two kinds of std::bad_alloc tell the two reasons apart, on every
   platform: one was refused by the allocator, which was asked for an object
   there can be; the other was never asked for, being larger than any. *)
Corollary served_storage : forall e, served e ->
  match e with
  | AllocationFailure => exists op i r, valid_request r /\ refuses E op i r = true
  | StorageFailure (asked, limit) => limit = difference_max /\ difference_max < asked
  | _ => True
  end.
Proof.
  intros e (op & i & ds & H). apply serve_justified in H. destruct e as [| | | | | |c|c|[a l]]; try exact Logic.I; [exact H|].
  destruct H as [-> H]. split; [reflexivity | exact H].
Qed.

(* What an operation that succeeded says about the lengths it is for: what it
   leaves is no larger than an object can be. *)
Definition held (d : need) : Prop :=
  match d with
  | Elements t n | Append t n => Z.of_nat n * object_size E t <= difference_max
  | Reserve t _ k => k * object_size E t <= difference_max
  | Slots _ size count => 0 <= count * size <= difference_max
  | Text n | MoreText _ n => Z.of_nat n <= difference_max /\ Z.of_nat n <= text_limit E
  | Object _ | Row _ _ | Shared => True
  end.
Lemma within_room : forall op t n k, k <= room E op t n -> k * object_size E t <= difference_max.
Proof.
  intros op t n k H. pose proof (object_positive E t) as P. unfold room in H.
  pose proof (Z.mul_div_le difference_max (object_size E t) P). nia.
Qed.
Lemma granted_array : forall t n c, bytes (array E t c) <= difference_max -> n <= c -> n * object_size E t <= difference_max.
Proof. intros t n c H L. cbn [bytes array] in H. pose proof (object_positive E t). nia. Qed.
Lemma granted_text : forall c n, bytes (characters c) <= difference_max -> n <= c -> n <= difference_max.
Proof. intros c n H L. cbn [bytes characters] in H. lia. Qed.
Lemma held_of : forall op d,
  match demand_of E op d with Invalid _ _ => False | Enough => True | Ask r => bytes r <= difference_max end -> held d.
Proof.
  intros op d H. pose proof (inline_text_fits E) as T. destruct d as [t n|t m|t n k|n|n m|t w c|t|k v|]; cbn [demand_of held] in *; try exact Logic.I.
  - destruct (Z.ltb_spec (max_size E t) (Z.of_nat n)); [contradiction|]. destruct (Z.eqb_spec (Z.of_nat n) 0) as [->|]; [unfold difference_max, size_bits; lia|].
    eapply granted_array; [exact H | lia].
  - destruct (Z.ltb_spec (max_size E t) (Z.of_nat m)); [contradiction|].
    destruct (Z.leb_spec (Z.of_nat m) (room E op t (pred m))) as [R|R]; [exact (within_room _ _ _ _ R)|].
    eapply granted_array; [exact H | apply capacity_bounds; lia].
  - destruct (Z.ltb_spec (max_size E t) k); [contradiction|].
    destruct (Z.leb_spec k (room E op t n)) as [R|R]; [exact (within_room _ _ _ _ R)|].
    eapply granted_array; [exact H | apply capacity_bounds; lia].
  - destruct (Z.ltb_spec (text_limit E) (Z.of_nat n)); [contradiction|]. split; [|assumption].
    destruct (Z.leb_spec (Z.of_nat n) (inline_text E)); [lia|]. eapply granted_text; [exact H | apply capacity_bounds; lia].
  - destruct (Z.ltb_spec (text_limit E) (Z.of_nat m)); [contradiction|]. split; [|assumption].
    destruct (Z.leb_spec (Z.of_nat m) (inline_text E)); [lia|]. cbn [orb] in H.
    destruct (Z.leb_spec (Z.of_nat m) (text_room E op n)) as [R|R]; [unfold text_room in R; lia|].
    eapply granted_text; [exact H | apply capacity_bounds; lia].
  - destruct (Z.ltb_spec (c * w) 0); [contradiction|]. destruct (Z.ltb_spec size_max (c * w)); [contradiction|]. cbn [orb bytes] in H. lia.
Qed.
Theorem serve_held : forall op ds i, serve E op i ds = None -> Forall held ds.
Proof.
  intros op ds. induction ds as [|d ds IH]; intros i H; [constructor|]. cbn [serve] in H.
  pose proof (held_of op d) as D. destruct (demand_of E op d) as [a l| |r]; [discriminate | |].
  - constructor; [exact (D Logic.I) | exact (IH _ H)].
  - destruct (Z.ltb_spec difference_max (bytes r)) as [|B]; [discriminate|].
    destruct (refuses E op i r); [discriminate|]. constructor; [exact (D B) | exact (IH _ H)].
Qed.

(* ------------------------------------------------------------------------ *)
(* An object that exists has a size, so no length computed from it is        *)
(* invalid: copying it, or making room for as many elements that are no      *)
(* larger, never fails with a length error.                                  *)

Theorem existing_length : forall t n, n * object_size E t <= difference_max -> n <= max_size E t.
Proof.
  intros t n H. pose proof (object_positive E t) as P. eapply Z.le_trans; [|exact (max_size_largest E t)].
  apply Z.div_le_lower_bound; lia.
Qed.
Theorem existing_length_of : forall s t n k, n * object_size E t <= difference_max -> object_size E s <= object_size E t ->
  0 <= k <= n -> k <= max_size E s.
Proof.
  intros s t n k H S K. apply existing_length. pose proof (object_positive E s). pose proof (object_positive E t). nia.
Qed.
Theorem existing_copy : forall op t n, Z.of_nat n * object_size E t <= difference_max -> forall a l, demand_of E op (Elements t n) <> Invalid a l.
Proof. intros op t n H a l I. assert (K : exists a l, demand_of E op (Elements t n) = Invalid a l) by eauto. clear I. rename K into I. apply demand_invalid in I. cbn [too_long] in I. apply existing_length in H. lia. Qed.
Theorem existing_reserve : forall op s t m n k, Z.of_nat n * object_size E t <= difference_max -> object_size E s <= object_size E t ->
  0 <= k <= Z.of_nat n -> forall a l, demand_of E op (Reserve s m k) <> Invalid a l.
Proof.
  intros op s t m n k H S K a l J. assert (I : exists a l, demand_of E op (Reserve s m k) = Invalid a l) by eauto. clear J. apply demand_invalid in I. cbn [too_long] in I. pose proof (existing_length_of s t _ _ H S K). lia.
Qed.
(* Two lengths that exist are added without overflow. *)
Theorem existing_sum : forall s t m n, Z.of_nat m * object_size E s <= difference_max -> Z.of_nat n * object_size E t <= difference_max ->
  Z.of_nat m + Z.of_nat n <= size_max.
Proof.
  intros s t m n H K. pose proof (object_positive E s). pose proof (object_positive E t).
  assert (Z.of_nat m <= difference_max) by nia. assert (Z.of_nat n <= difference_max) by nia.
  unfold difference_max, size_max, size_bits in *. lia.
Qed.
Theorem existing_distance : forall t n, n * object_size E t <= difference_max -> n <= difference_max.
Proof. intros t n H. pose proof (object_positive E t). unfold difference_max, size_bits in *. nia. Qed.
End Validity.

(* ------------------------------------------------------------------------ *)
(* Witnesses for both outcomes of a valid request, with the same layout. *)

Definition example_platform (refuse : bool) : platform.
Proof.
  refine {| object_size := fun _ => 16; object_alignment := fun _ => 16;
     row_size := fun _ _ => 64; row_alignment := fun _ _ => 16; shared_size := 32; shared_alignment := 16;
     max_size := fun _ => difference_max / 16; text_limit := difference_max - 1; inline_text := 15;
     spare := fun _ => 0; grown := fun _ wanted => 2 * wanted; buffer := fun _ => false; refuses := fun _ _ _ => refuse;
     turn := fun n => n |}; intros;
    first [exists 4; split; [lia | reflexivity] | exists 1; reflexivity
      | vm_compute; intuition discriminate].
Defined.

Definition plain_platform := example_platform false.

(* A request beyond max_size is rejected before the allocator is consulted.
   Its element count still fits in size_t. *)
Theorem reserve_over_limit : forall E op i t,
  let limit := max_size E t in
  0 <= limit + 1 <= size_max /\
  serve E op i [Reserve t 0 (limit + 1)] =
    Some (invalid_length E op (Reserve t 0 (limit + 1)) (limit + 1) limit).
Proof.
  intros E op i t limit. unfold limit. split.
  - pose proof (max_size_distance E t). pose proof (proj1 (max_size_bytes E t)).
    unfold difference_max, size_max, size_bits in *. lia.
  - cbn [serve demand_of]. rewrite (proj2 (Z.ltb_lt (max_size E t) (max_size E t + 1))) by lia. reflexivity.
Qed.

Lemma reserve_length_failure : forall refuse t,
  let E := example_platform refuse in
  serve E 0 0 [Reserve t 0 (max_size E t + 1)] =
    Some (LengthFailure (Some (max_size E t + 1, max_size E t))).
Proof. intros. exact (proj2 (reserve_over_limit E 0 0 t)). Qed.

Lemma slots_array_failure : forall refuse t,
  serve (example_platform refuse) 0 0 [Slots t 16 (size_max / 16 + 1)] =
    Some (ArrayLengthFailure (Some (((size_max / 16 + 1) * 16), size_max))).
Proof. reflexivity. Qed.

(* A request whose bytes are a std::size_t and more than any object can have
   ends in std::bad_alloc on every platform, whatever its allocator answers. *)
Theorem beyond_distance : forall E op i d ds r,
  demand_of E op d = Ask r -> difference_max < bytes r ->
  serve E op i (d :: ds) = Some (StorageFailure (bytes r, difference_max)).
Proof. intros E op i d ds r D B. cbn [serve]. rewrite D, (proj2 (Z.ltb_lt _ _) B). reflexivity. Qed.

Lemma slots_storage_failure : forall refuse t,
  serve (example_platform refuse) 0 0 [Slots t 16 (difference_max / 16 + 1)] =
    Some (StorageFailure ((difference_max / 16 + 1) * 16, difference_max)).
Proof. reflexivity. Qed.

Lemma object_request_result : forall refuse t,
  serve (example_platform refuse) 0 0 [Object t] =
    if refuse then Some AllocationFailure else None.
Proof. intros [] t; reflexivity. Qed.
