(* What the host of FrameBuffer says to source_host for a member call.

   Place under the M7 theorem. NativeUnrAdaptive.adaptive composes a host P
   with a machine A whose platform P chooses as it goes: `pol y n` is what
   the platform of A says at the count n of its clock while P is in y
   (NativeUnrPlatforms.reply, replying). P is the host that runs
   frame_buffer.hpp from its text and A the machine of source_host, which
   holds a buffer as a sequence of the library.

   For a member call that begins at the client clock n on a buffer with
   `room` spare slots, the host says `member_pol E n room`:
   - at the count n, where the library operation asks for the storage of
     the sequence, the reply read off the header: the spare capacity is
     capacity - size and the capacity asked for is the count needed. The
     allocator and the choice are those of the platform E of the text;
   - at every other count what E itself says. push_back(const T&) copies
     its argument at the count n + 1, and the copy asks E there.

   The theorems of NativeUnrBufferAgreement and NativeUnrBufferRuns are
   stated for a platform E' with two premises, `answers_as E E' n t room`
   and, for push_back(const T&), that E' serves as E at n + 1. Every
   platform `replying E pi` whose pi says `member_pol E n room` at those
   two counts meets them (`member_pol_answers`, `member_pol_serves`). The
   requests of the host's own run are answered by such a platform as by E
   (`member_pol_slots` for allocator<T>::allocate, `member_pol_serves` for
   the copy), so a request the one refuses the other refuses.

   Outside a member call the host says what E says, `reply_at E`, and
   `reply_serves` and `reply_turn` are what a step of client code needs.

   What is not here: the host, and the assembly with the lemma. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeUnrBufferMachine NativeUnrBufferContracts NativeUnrBufferAnswers NativeUnrPlatforms.
Import ListNotations.
Local Open Scope list_scope.

(* The reply the header gives: `room` is capacity - size. *)
Definition header_reply (E : platform) (n room : nat) : reply :=
  Reply (Z.of_nat room) (fun w => w) (buffer E n) (NativeCxxPlatform.refuses E n) (turn E n) (Nat2Z.is_nonneg room).
Definition member_pol (E : platform) (n room : nat) (m : nat) : reply :=
  if Nat.eqb m n then header_reply E n room else reply_at E m.

(* A platform that says at one count what E says serves there as E. *)
Theorem reply_serves : forall E pi m, pi m = reply_at E m ->
  forall i ds, serve (replying E pi) m i ds = serve E m i ds.
Proof.
  intros E pi m H i ds. rewrite serve_now, H, <- (serve_now E (reply_at E) m ds i), replying_same. reflexivity.
Qed.
Theorem reply_turn : forall E pi m, pi m = reply_at E m -> turn (replying E pi) m = turn E m.
Proof. intros E pi m H. cbn [replying turn]. rewrite H. reflexivity. Qed.

(* A platform that says the header's reply at the count of the call answers
   there as the buffer's state says. *)
Theorem header_reply_answers : forall E pi n t room, pi n = header_reply E n room ->
  answers_as E (replying E pi) n t room.
Proof.
  intros E pi n t room H. unfold answers_as.
  cbn [replying object_size object_alignment max_size NativeCxxPlatform.spare NativeCxxPlatform.grown
       NativeCxxPlatform.refuses].
  rewrite H. cbn [header_reply r_spare r_grown r_refuses].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; intros; reflexivity.
Qed.

(* The premises of the theorems about a member call, for every platform
   that says what the host says at the two counts the call can reach. *)
Theorem member_pol_answers : forall E pi n t room, pi n = member_pol E n room n ->
  answers_as E (replying E pi) n t room.
Proof.
  intros E pi n t room H. apply header_reply_answers. rewrite H. unfold member_pol. rewrite Nat.eqb_refl. reflexivity.
Qed.
Theorem member_pol_serves : forall E pi n room m, m <> n -> pi m = member_pol E n room m ->
  forall i ds, serve (replying E pi) m i ds = serve E m i ds.
Proof.
  intros E pi n room m Ne H. apply reply_serves. rewrite H. unfold member_pol.
  rewrite (proj2 (Nat.eqb_neq m n) Ne). reflexivity.
Qed.
(* The request of allocator<T>::allocate, which the host makes at the count
   of the call, is answered by such a platform as by E. *)
Theorem member_pol_slots : forall E pi n t room, pi n = member_pol E n room n ->
  forall i s k, serve (replying E pi) n i [Slots t s k] = serve E n i [Slots t s k].
Proof. intros E pi n t room H. exact (answers_slots E (replying E pi) n t room (member_pol_answers E pi n t room H)). Qed.
