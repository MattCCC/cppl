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

   What is not proved here: that a step of client code keeps a buffer
   represented. That is an invariant of the host, which is not written. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeUnrBufferMachine NativeUnrBufferSource NativeUnrBufferContracts.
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
