(* A platform that answers as the state of a buffer says.

   Place under the M7 theorem. The theorems of NativeUnrBufferAgreement and
   NativeUnrBufferRuns compare the text of a member function with the
   library operation of source_host under a platform E' that answers, at
   the clock of the operation, as the buffer's header says
   (NativeUnrBufferContracts.answers_as): the spare capacity is capacity -
   size and the capacity asked for is the count needed. push_back(const T&)
   asks in addition that E' answers as E does at the next clock, where the
   copy of the argument asks for its storage.

   Those are premises about E', and a premise that no platform meets would
   make the theorems say nothing. Here is one that meets them, for every
   platform E, every clock and every room: E itself with the spare capacity
   and the growth of that one operation set. At every other clock it
   answers every request as E does.

   This is not the platform of the M7 theorem. That one has to answer so
   for every operation of a run at once and is made by
   NativeUnrAdaptive.adaptive.

   The other premise every theorem has is that the buffer is represented
   (NativeUnrBufferContracts.buffer_at). It holds where the life of a
   buffer begins (`buffer_at_fresh`). The contract of a member function
   that changes the buffer gives it back, and the others leave the buffer's
   cell and its storage as they were. The destructor ends the buffer: its
   contract gives no representation back.

   That a step of client code keeps a buffer represented is proved in
   NativeUnrBufferClient.

   The third premise is about the count: reserve beyond the capacity is
   compared for a count up to max_size E t only. For a represented buffer
   that says exactly that the library operation does not ask for a length
   beyond the limit of its platform (`reserve_count_valid`). A host takes
   the premise in that form, about the configuration of source_host.

   push_back without room has the same bound on its count
   (`append_count_valid`), and there it is no premise. The host's invariant
   holds every capacity at zero or below max_size E t
   (NativeUnrBufferAgreement.kept, kept_push_fits), which a count the
   allocator granted is on a platform that grants no block of 2^62 bytes or
   more (NativeCxxAddressSpace.addressable, granted_below). `full_differs`
   shows what the clause is for: at a buffer of max_size E t elements the
   text and the library operation end an append with different exceptions.

   The limit of the platform, max_size E t, is how long a sequence of the
   library may be. The text has a limit of its own, max_frame, and the two
   differ. Between them the library operation refuses a length the text
   accepts. Above max_frame the text throws by itself, without a request
   (NativeUnrBufferContracts.reserve_contract), where the library operation
   is refused at one. Neither is reached by a count whose bytes lie within
   the greatest distance in an object: such a count is at most max_size E t
   (NativeCxxPlatform.existing_length). So a bound on the lengths of the
   buffers of a run and on the size of their elements puts both out of
   reach. That bound is what trust row frame-length is about. For an append
   it follows from the premise on the platform, as said above. For the
   count of a reserve it is not proved here.

   `fit` is no premise of any theorem about a host and no contract of a
   platform. It says that the limit of the platform is max_frame, and it
   is here to show what goes wrong without the bound. Not every library
   is fit. libc++ is: its vector::max_size() is the smaller of SIZE_MAX /
   sizeof(T) and PTRDIFF_MAX as a count, which is max_frame. libstdc++ is
   not: its limit is PTRDIFF_MAX / sizeof(T), the greatest distance
   divided by the size of an element, about half of max_frame for every
   element of two bytes or more (`library_unfit`), and the platform of the
   witnesses of M7 is such a one (`plain_unfit`). `unfit_differs` proves
   that on a platform that is not fit a count between the two limits ends
   the text and the library operation with different exceptions, whatever
   the platform answers. Under `fit` the premise holds for every count up
   to max_frame (`fit_reserve`, `fit_push`), and `fit_met` gives a fit
   platform for every ABI and every allocator. It does not say which real
   platform is fit: the limit is the one constant a library fixes. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelFrameBuffer NativeUnrBufferMachine NativeUnrBufferSource NativeUnrBufferContracts
  NativeUnrBufferAgreement.
Import ListNotations.
Local Open Scope list_scope.

(* A cell that holds what the default constructor returns
   (NativeUnrBufferContracts.constructor_body) is an empty buffer without
   storage, under every platform and whatever else the store holds. *)
Lemma buffer_at_fresh : forall E t a g h,
  lookup a (memory (client h)) = Some (Cell g (header kernel_anatomy t None 0 0)) ->
  buffer_at E t a g None [] 0 h.
Proof.
  intros E t a g h H. unfold buffer_at. cbn [List.length Z.of_nat].
  pose proof (object_positive E t). pose proof (object_bounded E t).
  split; [exact H|]. split; [apply Nat.le_refl|]. split; [lia|]. split; [constructor | reflexivity].
Qed.

(* E, but the operation at clock c finds room for `room` more elements and
   asks for exactly the capacity it needs. *)
Definition answering (E : platform) (c room : nat) : platform.
Proof.
  refine (Platform (object_size E) (object_alignment E) (row_size E) (row_alignment E) (shared_size E)
            (shared_alignment E) (max_size E) (text_limit E) (inline_text E)
            (fun op => if Nat.eqb op c then Z.of_nat room else NativeCxxPlatform.spare E op)
            (fun op w => if Nat.eqb op c then w else NativeCxxPlatform.grown E op w)
            (buffer E) (NativeCxxPlatform.refuses E) (turn E)
            (object_positive E) (object_aligned E) (object_multiple E) (row_positive E) (row_aligned E)
            (row_holds E) (shared_positive E) (shared_aligned E) (object_bounded E) (max_size_bytes E)
            (max_size_distance E) (max_size_largest E) (text_limit_bytes E) (inline_text_fits E) _).
  intros op. destruct (Nat.eqb op c); [apply Nat2Z.is_nonneg | apply spare_natural].
Defined.

Theorem answers_as_met : forall E c t room, answers_as E (answering E c room) c t room.
Proof.
  intros E c t room. unfold answers_as. cbn [answering object_size object_alignment max_size
    NativeCxxPlatform.spare NativeCxxPlatform.grown NativeCxxPlatform.refuses].
  rewrite Nat.eqb_refl. repeat split; reflexivity.
Qed.

Lemma answering_spare : forall E c room op, op <> c ->
  NativeCxxPlatform.spare (answering E c room) op = NativeCxxPlatform.spare E op.
Proof. intros E c room op N. cbn [answering NativeCxxPlatform.spare]. rewrite (proj2 (Nat.eqb_neq op c) N). reflexivity. Qed.
Lemma answering_grown : forall E c room op w, op <> c ->
  NativeCxxPlatform.grown (answering E c room) op w = NativeCxxPlatform.grown E op w.
Proof. intros E c room op w N. cbn [answering NativeCxxPlatform.grown]. rewrite (proj2 (Nat.eqb_neq op c) N). reflexivity. Qed.

(* At every other clock it answers every request as E does. *)
Theorem answering_elsewhere : forall E c room op i ds, op <> c ->
  serve (answering E c room) op i ds = serve E op i ds.
Proof.
  intros E c room op i ds N.
  assert (D : forall d, demand_of (answering E c room) op d = demand_of E op d).
  { intros d. destruct d; unfold demand_of, NativeCxxPlatform.room, text_room, capacity_for;
      rewrite ?(answering_spare E c room op N), ?(answering_grown E c room op _ N); reflexivity. }
  assert (I : forall d a l, invalid_length (answering E c room) op d a l = invalid_length E op d a l).
  { intros d a l. destruct d; reflexivity. }
  revert i. induction ds as [|d ds IH]; intros i; [reflexivity|].
  cbn [serve]. rewrite D. destruct (demand_of E op d) as [a l| |r]; [rewrite I; reflexivity | apply IH |].
  rewrite IH. reflexivity.
Qed.

(* So the premises the theorems about push_back and reserve put on E' are
   met together: at the operation's clock as the state says, at the clock
   of the copy as E. *)
Corollary answers_met : forall E c t room,
  answers_as E (answering E c room) c t room /\
  forall ds, serve (answering E c room) (S c) 0 ds = serve E (S c) 0 ds.
Proof.
  intros E c t room. split; [apply answers_as_met|]. intros ds. apply answering_elsewhere. lia.
Qed.

(* The request allocator<T>::allocate makes itself is answered alike by
   every platform that answers as the state says: it is for bytes, and
   neither the spare capacity nor the growth nor the limit enters it. *)
Lemma answers_slots : forall E E' c t room, answers_as E E' c t room ->
  forall i s k, serve E' c i [Slots t s k] = serve E c i [Slots t s k].
Proof.
  intros E E' c t room (_ & Al & _ & _ & _ & Rf) i s k. cbn [serve demand_of]. rewrite Al.
  destruct ((k * s <? 0) || (size_max <? k * s))%Z; [reflexivity|].
  destruct (difference_max <? bytes (Request (k * s) (object_alignment E t)))%Z; [reflexivity|].
  rewrite Rf. reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* The two limits.

   `fit`: the limit of the platform is the limit of the text. It is no
   premise of a theorem about a host, and not every library meets it (libc++
   does, libstdc++ does not); what follows shows what a bound on the count
   is needed for. *)
Definition fit (E : platform) : Prop := forall t, (max_frame (object_size E t) <= max_size E t)%Z.
(* The other half holds of every platform. *)
Lemma fit_limit : forall E t, fit E -> max_size E t = max_frame (object_size E t).
Proof. intros E t Ft. pose proof (max_size_frame E t). pose proof (Ft t). lia. Qed.
(* On a fit platform the premise of the theorems about reserve holds for
   every count the text accepts. *)
Lemma fit_reserve : forall E t r cap, fit E -> (Z.of_nat r <= max_frame (object_size E t))%Z ->
  r <= cap \/ (Z.of_nat r <= max_size E t)%Z.
Proof. intros E t r cap Ft Le. right. rewrite (fit_limit E t Ft). exact Le. Qed.
(* And the bound on the count of a push_back, for every represented buffer
   of elements of two bytes or more. The theorems about push_back do not ask
   for it: they have it of every platform that is addressable
   (NativeUnrBufferAgreement.kept_push_fits). *)
Lemma fit_push : forall E t n cap, fit E -> (2 <= object_size E t)%Z -> n <= cap ->
  (Z.of_nat cap * object_size E t <= difference_max)%Z -> n < cap \/ (Z.of_nat (S n) <= max_size E t)%Z.
Proof.
  intros E t n cap Ft Two Le Bytes. destruct (Nat.eq_dec n cap) as [->|Ne]; [right | left; lia].
  rewrite (fit_limit E t Ft). pose proof (append_refusal_unreached E t cap Two Bytes). lia.
Qed.

(* max_frame is a limit a platform can have. *)
Lemma frame_limit_bytes : forall s, (0 < s)%Z -> (0 <= max_frame s /\ max_frame s * s <= size_max)%Z.
Proof.
  intros s Pos. unfold max_frame, size_max, size_bits.
  assert (D : (0 <= (2 ^ 64 - 1) / s)%Z) by (apply Z.div_pos; lia).
  assert (M : ((2 ^ 64 - 1) / s * s <= 2 ^ 64 - 1)%Z) by (rewrite Z.mul_comm; apply Z.mul_div_le; lia).
  split; [apply Z.min_glb; lia|].
  apply Z.le_trans with ((2 ^ 64 - 1) / s * s)%Z; [|exact M].
  apply Z.mul_le_mono_nonneg_r; [lia | apply Z.le_min_r].
Qed.
Lemma frame_limit_distance : forall s, (max_frame s <= difference_max)%Z.
Proof. intros s. unfold max_frame, difference_max, size_bits. change (64 - 1)%Z with 63%Z. apply Z.le_min_l. Qed.
Lemma frame_limit_largest : forall s, (0 < s)%Z -> (difference_max / s <= max_frame s)%Z.
Proof.
  intros s Pos. unfold max_frame, difference_max, size_bits. change (64 - 1)%Z with 63%Z. apply Z.min_glb.
  - apply Z.div_le_upper_bound; [lia | nia].
  - apply Z.div_le_mono; lia.
Qed.
(* E with the limit of the text. *)
Definition fitted (E : platform) : platform :=
  Platform (object_size E) (object_alignment E) (row_size E) (row_alignment E) (shared_size E)
    (shared_alignment E) (fun t => max_frame (object_size E t)) (text_limit E) (inline_text E)
    (NativeCxxPlatform.spare E) (NativeCxxPlatform.grown E) (buffer E) (NativeCxxPlatform.refuses E) (turn E)
    (object_positive E) (object_aligned E) (object_multiple E) (row_positive E) (row_aligned E)
    (row_holds E) (shared_positive E) (shared_aligned E) (object_bounded E)
    (fun t => frame_limit_bytes _ (object_positive E t)) (fun t => frame_limit_distance _)
    (fun t => frame_limit_largest _ (object_positive E t)) (text_limit_bytes E) (inline_text_fits E)
    (spare_natural E).
Lemma fitted_fit : forall E, fit (fitted E).
Proof. intros E t. apply Z.le_refl. Qed.
(* A fit platform exists for every ABI and every allocator. This does not
   say that a real platform is fit: the limit is the one constant changed,
   and it is the one a library fixes. *)
Theorem fit_met : forall E, exists E', fit E' /\
  object_size E' = object_size E /\ object_alignment E' = object_alignment E /\
  NativeCxxPlatform.spare E' = NativeCxxPlatform.spare E /\ NativeCxxPlatform.grown E' = NativeCxxPlatform.grown E /\
  buffer E' = buffer E /\ NativeCxxPlatform.refuses E' = NativeCxxPlatform.refuses E /\ turn E' = turn E.
Proof. intros E. exists (fitted E). split; [apply fitted_fit|]. repeat split. Qed.
(* A library that limits a vector to the greatest distance divided by the
   size of an element is not fit: for an element of two bytes or more that
   is below max_frame. libstdc++ has this limit (PTRDIFF_MAX / sizeof(T)).
   libc++ has not: its limit is the smaller of SIZE_MAX / sizeof(T) and
   PTRDIFF_MAX as a count, which is max_frame. *)
Theorem library_unfit : forall E t, (2 <= object_size E t <= difference_max)%Z ->
  max_size E t = (difference_max / object_size E t)%Z -> ~ fit E.
Proof.
  intros E t [Two Le] Mx Ft. specialize (Ft t). rewrite Mx in Ft. revert Le Ft.
  generalize (object_size E t) Two. clear. intros s Two. unfold max_frame, difference_max, size_bits.
  change (64 - 1)%Z with 63%Z. intros Le Ft.
  assert (A : ((2 ^ 63 - 1) / s < 2 ^ 63 - 1)%Z) by (apply Z.div_lt; lia).
  assert (B : ((2 ^ 63 - 1) / s + 1 <= (2 ^ 64 - 1) / s)%Z).
  { rewrite <- (Z.div_add (2 ^ 63 - 1) 1 s) by lia. apply Z.div_le_mono; lia. }
  lia.
Qed.
(* The platform of the witnesses of M7 (NativeUnrWitness.sample,
   NativeUnrClosed.offer) is such a one: its objects have 16 bytes and its
   limit is difference_max / 16, half of what the text allows. *)
Theorem plain_unfit : ~ fit plain_platform.
Proof. intros Ft. specialize (Ft RUnit). revert Ft. vm_compute. intros H. apply H. reflexivity. Qed.

(* What goes wrong without a bound on the count. Where the platform's limit
   is below the text's, a count between the two is asked of the allocator
   by the text and refused for its bytes, and refused by the library
   operation for the count: two exceptions that differ, whatever the
   platform answers. *)
Theorem unfit_differs : forall E E' c t len room r,
  answers_as E E' c t room -> (max_size E t < Z.of_nat r <= max_frame (object_size E t))%Z ->
  serve E c 0 [Slots t (object_size E t) (Z.of_nat r)] <> serve E' c 0 [Reserve t len (Z.of_nat r)].
Proof.
  intros E E' c t len room r (_ & _ & Mx & _) (Lo & Hi) Eq.
  pose proof (object_positive E t) as Pos. pose proof (max_size_largest E t) as Lg.
  pose proof (frame_limit_distance (object_size E t)) as Fd.
  pose proof (frame_limit_bytes (object_size E t) Pos) as (_ & Fb).
  assert (Bytes : (difference_max < Z.of_nat r * object_size E t <= size_max)%Z).
  { split.
    - pose proof (Z.mul_succ_div_gt difference_max (object_size E t) Pos). nia.
    - apply Z.le_trans with (max_frame (object_size E t) * object_size E t)%Z; [nia | exact Fb]. }
  cbn [serve demand_of] in Eq. rewrite Mx in Eq.
  destruct (Z.ltb_spec (Z.of_nat r * object_size E t) 0) as [Neg|_]; [lia|].
  destruct (Z.ltb_spec size_max (Z.of_nat r * object_size E t)) as [Ov|_]; [lia|]. cbn [orb bytes] in Eq.
  destruct (Z.ltb_spec difference_max (Z.of_nat r * object_size E t)) as [_|Sm]; [|lia].
  destruct (Z.ltb_spec (max_size E t) (Z.of_nat r)) as [_|Ge]; [|lia].
  cbn [invalid_length] in Eq. destruct (buffer E' c); [|discriminate Eq].
  injection Eq as _ Ed. lia.
Qed.

(* What goes wrong without the clause of NativeUnrBufferAgreement.kept on
   the capacity. A buffer that is full at max_size E t elements can be
   represented: its bytes may lie within the greatest distance. An append
   there is refused by the library operation for its count. The text
   refuses by its own max_size() where that is the same number, and
   otherwise asks its allocator for a block beyond the greatest distance.
   The right side is the exception NativeUnrBufferContracts.pushed_back
   gives the text there. The two are never the same exception, whatever the
   platforms answer. *)
Theorem full_differs : forall E E' c t n,
  answers_as E E' c t 0 -> Z.of_nat n = max_size E t ->
  serve E' c 0 [Append t (S n)] <>
  (if (Z.of_nat n =? max_frame (object_size E t))%Z then Some (ArrayLengthFailure None)
   else serve E c 0 [Slots t (object_size E t) (Z.of_nat (S n))]).
Proof.
  intros E E' c t n (_ & _ & Mx & _) Full Eq.
  pose proof (object_positive E t) as Pos. pose proof (max_size_largest E t) as Lg.
  pose proof (max_size_distance E t) as Md.
  assert (Lib : serve E' c 0 [Append t (S n)] =
                Some (invalid_length E' c (Append t (S n)) (Z.of_nat (S n)) (max_size E' t))).
  { cbn [serve demand_of]. rewrite (proj2 (Z.ltb_lt (max_size E' t) (Z.of_nat (S n)))) by lia. reflexivity. }
  rewrite Lib in Eq. cbn [invalid_length] in Eq.
  destruct (Z.eqb_spec (Z.of_nat n) (max_frame (object_size E t))) as [Last|More].
  - destruct (buffer E' c); discriminate Eq.
  - assert (Big : (difference_max < Z.of_nat (S n) * object_size E t)%Z).
    { pose proof (Z.mul_succ_div_gt difference_max (object_size E t) Pos) as Gt.
      assert (object_size E t * Z.succ (difference_max / object_size E t) <=
              object_size E t * Z.of_nat (S n))%Z by (apply Z.mul_le_mono_nonneg_l; lia).
      lia. }
    cbn [serve demand_of] in Eq.
    destruct (Z.ltb_spec (Z.of_nat (S n) * object_size E t) 0) as [Neg|_]; [lia|]. cbn [orb] in Eq.
    destruct (Z.ltb_spec size_max (Z.of_nat (S n) * object_size E t)) as [Over|Within].
    + (* More than std::size_t holds: refused before the allocator is asked. *)
      cbn [invalid_length] in Eq. destruct (buffer E' c); [|discriminate Eq]. injection Eq as _ Es.
      unfold size_max, difference_max, size_bits in *. lia.
    + (* More than the greatest distance. The numbers in the two exceptions
         agree only for an element of one byte, and there the count is
         max_frame. *)
      cbn [bytes] in Eq.
      destruct (Z.ltb_spec difference_max (Z.of_nat (S n) * object_size E t)) as [_|Small]; [|lia].
      destruct (buffer E' c); [|discriminate Eq]. injection Eq as Ew Ed.
      assert (One : object_size E t = 1%Z).
      { apply (Z.mul_reg_l _ _ (Z.of_nat (S n))); [lia|]. rewrite Z.mul_1_r. symmetry. exact Ew. }
      apply More. rewrite One. unfold max_frame. rewrite Z.div_1_r.
      unfold difference_max, size_bits in *. lia.
Qed.

(* ------------------------------------------------------------------------ *)
(* The count, read on the library operation.

   For a represented buffer the premise about the count is exactly that the
   request of the library operation is not for a length beyond the limit of
   its platform. This is the form in which a host takes it: as a premise
   about the configuration of source_host at a member call. Such a count
   is within the limit of the text too (`valid_count_frame`), so the text
   does not throw by itself. *)
Lemma valid_count_frame : forall E t k, (k <= max_size E t)%Z -> (k <= max_frame (object_size E t))%Z.
Proof. intros E t k Le. pose proof (max_size_frame E t). lia. Qed.
Lemma reserve_count_valid : forall E E' c t len r cap, max_size E' t = max_size E t ->
  (Z.of_nat cap * object_size E t <= difference_max)%Z ->
  (r <= cap \/ (Z.of_nat r <= max_size E t)%Z) <->
  (forall a l, demand_of E' c (Reserve t len (Z.of_nat r)) <> Invalid a l).
Proof.
  intros E E' c t len r cap Mx Bytes. pose proof (existing_length E t _ Bytes) as Cap. cbn [demand_of].
  rewrite Mx. split.
  - intros Le a l. destruct (Z.ltb_spec (max_size E t) (Z.of_nat r)) as [Lt|_]; [lia|].
    destruct (Z.of_nat r <=? room E' c t len)%Z; discriminate.
  - intros H. right. destruct (Z.ltb_spec (max_size E t) (Z.of_nat r)) as [Lt|Le]; [|exact Le].
    exfalso. exact (H _ _ eq_refl).
Qed.
Lemma append_count_valid : forall E E' c t n cap, max_size E' t = max_size E t ->
  (Z.of_nat cap * object_size E t <= difference_max)%Z ->
  (n < cap \/ (Z.of_nat (S n) <= max_size E t)%Z) <->
  (forall a l, demand_of E' c (Append t (S n)) <> Invalid a l).
Proof.
  intros E E' c t n cap Mx Bytes. pose proof (existing_length E t _ Bytes) as Cap. cbn [demand_of].
  rewrite Mx. split.
  - intros Le a l. destruct (Z.ltb_spec (max_size E t) (Z.of_nat (S n))) as [Lt|_]; [lia|].
    destruct (Z.of_nat (S n) <=? room E' c t (pred (S n)))%Z; discriminate.
  - intros H. right. destruct (Z.ltb_spec (max_size E t) (Z.of_nat (S n))) as [Lt|Le]; [|exact Le].
    exfalso. exact (H _ _ eq_refl).
Qed.
