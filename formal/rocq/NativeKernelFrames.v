(* The FrameBuffers of a run under one invariant.

   Three things are related. E is the platform. F is the source store, in
   which the functions of kernel/include/cppl/kernel/frame_buffer.hpp run on
   FrameBuffer objects and on the arrays they own (NativeKernelFrameBuffer).
   S is the checker's store, in which each buffer is a sequence. `frames E F S
   bs` says that every buffer of the table bs is a live FrameBuffer of F that
   owns its array, that no two of them share one, and that the sequence of S
   that stands for it has the same elements.

   The table records how much room a buffer has, since the next call depends
   on it, but the claims a caller needs do not: `buffer_in` names a buffer by
   its object, its sequence, its element type and its elements only, and
   `same_content` compares two tables without their room. A call that
   reallocates changes where an array is and how much room there is, and
   nothing else. That is `moved_storage`, and `reframe` is the one step that
   every operation goes through: the buffer that was called satisfies its own
   relation again, and every other buffer keeps its content because its
   object and its array are cells the call did not write.

   A sequence of calls planned for some table can be run from any table of
   the same content, with the same content at the end
   (`interleaving_same_content`). Two parts of a run that each leave the
   content they found therefore compose, wherever the first one left the
   arrays (`keeps_content_app`, `frames_two_parts`). This replaces a separate proof
   for each history of capacities.

   What is here and what is not. The calls are those of
   NativeKernelFrameBufferEdits: reserve, a copy of an element of the buffer
   itself, pop_back and clear, on any number of buffers of any element types.
   A push of a value from outside a buffer has the same step in
   NativeKernelFrameBufferExternal.push_recorded and is not yet one of the
   commands of a sequence. Nothing here says which sequence of calls a run of
   `check` issues; that is stated for the checker's own store in
   NativeKernelFramesState. *)
From Stdlib Require Import List ZArith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic
  NativeKernelProgram NativeKernelFrameBuffer NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory
  NativeKernelFrameBufferIsolation NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence
  NativeKernelFrameBufferShared.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

(* ------------------------------------------------------------------------ *)
(* The invariant.                                                            *)

(* Every cell of the source store is below its counter, so that an array
   allocated later is a cell no buffer has; and the buffers are represented
   together. *)
Definition frames (E : platform) (F S : state) (bs : buffers) : Prop :=
  below (next F) (memory F) /\ together E F S bs.

(* The object in cell a of the source store is a buffer of the table: the
   sequence in cell c stands for it, its elements have type t and are xs. *)
Definition buffer_in (bs : buffers) (a c : nat) (t : rty) (xs : list value) : Prop :=
  exists b, bs a = Some b /\ vector_cell b = c /\ element_type b = t /\
    NativeKernelFrameBufferShared.elements b = xs.

(* What the invariant says of one buffer: a live FrameBuffer with some array
   and some room holds the elements, and the sequence is those elements. *)
Lemma buffer_in_holds : forall E F S bs a c t xs,
  frames E F S bs -> buffer_in bs a c t xs ->
  (exists data cap, holds t (object_size E t) (memory F) a data xs cap) /\
  exists g, lookup c (memory S) = Some (Cell g (VVec t xs)).
Proof.
  intros E F S bs a c t xs [_ [Rep _]] (b & A & <- & <- & <-).
  destruct (Rep a b A) as [_ [[data H] L]].
  split; [exists data, (space b); exact H | exact L].
Qed.

(* Two buffers of the table are two objects with two arrays and two
   sequences. *)
Lemma buffers_apart : forall E F S bs a b i j,
  frames E F S bs -> bs a = Some b -> bs i = Some j -> a <> i ->
  vector_cell b <> vector_cell j /\ separate (memory F) a i.
Proof. intros E F S bs a b i j [_ [_ Sep]] A I Ne. exact (Sep a b i j A I Ne). Qed.

(* ------------------------------------------------------------------------ *)
(* Storage that moved.                                                       *)

(* What a call on the buffer in cell a does to the source store from M, whose
   cells are below n, to N. The object is a FrameBuffer before and after. Its
   array is the one it had or a new one at or above n. Every other cell of M,
   but the array it had, is in N as it was. *)
Definition moved_storage (n a : nat) (M N : heap) : Prop := confined M n a N.

Lemma moved_storage_none : forall t w M n a d xs cap,
  holds t w M a d xs cap -> moved_storage n a M M.
Proof. intros t w M n a d xs cap H. exact (same_cells t w M n a d xs cap H). Qed.

(* An element was written or ended in the array the buffer has. *)
Lemma moved_storage_in_place : forall t w M n a d xs cap ys,
  holds t w M a d xs cap -> moved_storage n a M (stored t M a d ys cap).
Proof. intros t w M n a d xs cap ys H. exact (store_cells t w M n a d xs cap ys H). Qed.

(* relocate: the elements are in a new array b, the old one is released. *)
Lemma moved_storage_relocated : forall t w M n a d xs cap b ys k,
  holds t w M a d xs cap -> n <= b -> moved_storage n a M (moved_to t M a d b ys k).
Proof.
  intros t w M n a d xs cap b ys k H New. unfold moved_storage, moved_to.
  exact (replace_cells t w M n a d xs cap b (List.length ys) k (slots t ys k) H New).
Qed.

(* The reframe step. A call on buffer a moved its storage, wrote no sequence
   but its own, and left the buffer related again with elements ys and room
   size. Then all the buffers are related again; only the entry of a has
   changed. *)
Theorem reframe : forall E M n V m bs a b N p W l ys size,
  frames E (State M n) (State V m) bs -> bs a = Some b ->
  moved_storage n a M N -> below p N ->
  (forall z, z <> vector_cell b -> lookup z W = lookup z V) ->
  buffer_rep E (element_type b) a (vector_cell b) (State N p) (State W l) ys size ->
  frames E (State N p) (State W l)
    (replace_buffer bs a (Buffer (vector_cell b) (element_type b) ys size)).
Proof.
  intros E M n V m bs a b N p W l ys size [B T] A Mv Bp Keep New.
  split; [exact Bp|].
  exact (shared_update E M n V m bs a b N p W l ys size B T A New Mv Keep).
Qed.

(* The other buffers keep their content through the step. *)
Lemma reframe_content : forall bs a b ys size i c t xs, i <> a ->
  buffer_in bs i c t xs ->
  buffer_in (replace_buffer bs a (Buffer (vector_cell b) (element_type b) ys size)) i c t xs.
Proof.
  intros bs a b ys size i c t xs Ne (j & I & Rest). exists j. split; [|exact Rest].
  unfold replace_buffer. destruct (Nat.eq_dec i a) as [Eq|_]; [exfalso; exact (Ne Eq) | exact I].
Qed.

(* The buffer that was called has the content the call gave it. *)
Lemma reframe_called : forall bs a b ys size,
  buffer_in (replace_buffer bs a (Buffer (vector_cell b) (element_type b) ys size))
    a (vector_cell b) (element_type b) ys.
Proof.
  intros bs a b ys size. exists (Buffer (vector_cell b) (element_type b) ys size). split.
  - unfold replace_buffer. destruct (Nat.eq_dec a a) as [_|Ne]; [reflexivity | exfalso; exact (Ne eq_refl)].
  - repeat split.
Qed.

(* ------------------------------------------------------------------------ *)
(* Content without room.                                                     *)

(* The same objects stand for the same sequences with the same elements. *)
Definition same_content (bs ds : buffers) : Prop :=
  forall a,
    option_map vector_cell (bs a) = option_map vector_cell (ds a) /\
    option_map element_type (bs a) = option_map element_type (ds a) /\
    option_map NativeKernelFrameBufferShared.elements (bs a) =
      option_map NativeKernelFrameBufferShared.elements (ds a).

Lemma same_content_refl : forall bs, same_content bs bs.
Proof. intros bs a. repeat split. Qed.

Lemma same_content_sym : forall bs ds, same_content bs ds -> same_content ds bs.
Proof. intros bs ds H a. destruct (H a) as (A & B & C). repeat split; congruence. Qed.

Lemma same_content_trans : forall bs ds es,
  same_content bs ds -> same_content ds es -> same_content bs es.
Proof.
  intros bs ds es H K a. destruct (H a) as (A & B & C). destruct (K a) as (A' & B' & C').
  repeat split; congruence.
Qed.

Lemma same_content_buffer_in : forall bs ds a c t xs,
  same_content bs ds -> buffer_in bs a c t xs -> buffer_in ds a c t xs.
Proof.
  intros bs ds a c t xs Like (b & A & C & T & X). destruct (Like a) as (L1 & L2 & L3).
  rewrite A in L1, L2, L3.
  destruct (ds a) as [d|] eqn:D; cbn [option_map] in L1, L2, L3; [|discriminate L1].
  injection L1 as L1. injection L2 as L2. injection L3 as L3.
  exists d. split; [exact D|]. repeat split; congruence.
Qed.

(* A call that changed only the room of a buffer left the content. *)
Lemma room_same_content : forall bs a b size, bs a = Some b ->
  same_content bs
    (replace_buffer bs a
       (Buffer (vector_cell b) (element_type b) (NativeKernelFrameBufferShared.elements b) size)).
Proof.
  intros bs a b size A i. unfold replace_buffer.
  destruct (Nat.eq_dec i a) as [->|_]; [|repeat split].
  rewrite A. repeat split.
Qed.

(* ------------------------------------------------------------------------ *)
(* Calls do not depend on room.                                              *)

(* What a call makes of the elements is the same whatever room there is. *)
Lemma changes_room : forall xs cap op ys size cap',
  changes xs cap op ys size -> exists size', changes xs cap' op ys size'.
Proof.
  intros xs cap op ys size cap' H. destruct H as [k K|k x Nx Cx|Ne|].
  - exists (Nat.max cap' k). constructor. exact K.
  - exists (Nat.max cap' (S (List.length xs))). constructor; assumption.
  - exists cap'. constructor. exact Ne.
  - exists cap'. constructor.
Qed.

(* A call that is legal for a table is legal for every table of the same
   content, and gives the same content. *)
Lemma dispatch_same_content : forall bs c ds bs',
  dispatch bs c ds -> same_content bs bs' ->
  exists ds', dispatch bs' c ds' /\ same_content ds ds'.
Proof.
  intros bs c ds bs' D Like. destruct D as [a b op ys size A Step].
  destruct (Like a) as (L1 & L2 & L3). rewrite A in L1, L2, L3.
  destruct (bs' a) as [b'|] eqn:A'; cbn [option_map] in L1, L2, L3; [|discriminate L1].
  injection L1 as Cell. injection L2 as Kind. injection L3 as Same.
  destruct (changes_room _ _ _ _ _ (space b') Step) as [size' Step'].
  rewrite Same in Step'.
  exists (replace_buffer bs' a (Buffer (vector_cell b') (element_type b') ys size')). split.
  - rewrite Cell, Kind. exact (issue bs' a b' op ys size' A' Step').
  - intros i. unfold replace_buffer. destruct (Nat.eq_dec i a) as [->|_]; [|exact (Like i)].
    rewrite Cell, Kind. repeat split.
Qed.

(* The same for a sequence of calls. This is the reframe lemma for a whole
   part of a run: where the arrays are when it starts, and how much room
   they have, does not change what it does to the elements. *)
Theorem interleaving_same_content : forall bs cs last,
  interleaving bs cs last -> forall bs', same_content bs bs' ->
  exists last', interleaving bs' cs last' /\ same_content last last'.
Proof.
  intros bs cs last Path. induction Path as [bs|bs c ds cs last Step Path IH]; intros bs' Like.
  - exists bs'. split; [constructor | exact Like].
  - destruct (dispatch_same_content _ _ _ _ Step Like) as [ds' [Step' Like']].
    destruct (IH ds' Like') as [last' [Path' Final]].
    exists last'. split; [exact (invoke bs' c ds' cs last' Step' Path') | exact Final].
Qed.

Lemma interleaving_app : forall bs cs mid,
  interleaving bs cs mid -> forall ds last, interleaving mid ds last ->
  interleaving bs (cs ++ ds) last.
Proof.
  intros bs cs mid Path. induction Path as [bs|bs c ms cs mid Step Path IH]; intros ds last Rest.
  - exact Rest.
  - cbn [app]. exact (invoke bs c ms (cs ++ ds) last Step (IH ds last Rest)).
Qed.

(* Two parts of a run, one after the other. The second was planned for the
   content the first was planned to leave. *)
Theorem interleaving_then : forall bs cs mid ds last mid',
  interleaving bs cs mid' -> same_content mid mid' -> interleaving mid ds last ->
  exists last', interleaving bs (cs ++ ds) last' /\ same_content last last'.
Proof.
  intros bs cs mid ds last mid' First Like Second.
  destruct (interleaving_same_content _ _ _ Second mid' Like) as [last' [Second' Final]].
  exists last'. split; [exact (interleaving_app _ _ _ First _ _ Second') | exact Final].
Qed.

(* A part of a run that leaves the content it found: every push is undone by
   a pop before it ends, as in a call of validate_proposition or check_under. *)
Definition keeps_content (bs : buffers) (cs : list command) : Prop :=
  exists last, interleaving bs cs last /\ same_content bs last.

Lemma keeps_content_same_content : forall bs bs' cs,
  same_content bs bs' -> keeps_content bs cs -> keeps_content bs' cs.
Proof.
  intros bs bs' cs Like [last [Path Kept]].
  destruct (interleaving_same_content _ _ _ Path bs' Like) as [last' [Path' Final]].
  exists last'. split; [exact Path'|].
  exact (same_content_trans _ _ _ (same_content_sym _ _ Like) (same_content_trans _ _ _ Kept Final)).
Qed.

(* Two such parts, one after the other, are such a part: the calls of a rule
   with two premises, or of an implication, a conjunction or a disjunction. *)
Theorem keeps_content_app : forall bs cs ds, keeps_content bs cs -> keeps_content bs ds -> keeps_content bs (cs ++ ds).
Proof.
  intros bs cs ds [mid [First Same]] [last [Second Kept]].
  destruct (interleaving_same_content _ _ _ Second mid Same) as [last' [Second' Final]].
  exists last'. split; [exact (interleaving_app _ _ _ First _ _ Second') |].
  exact (same_content_trans _ _ _ Kept Final).
Qed.

(* ------------------------------------------------------------------------ *)
(* The source runs each call, and the sequence follows it.                   *)

(* One call. The source function runs from its text in F. On a return the
   buffers are related again for the new table, with the allocations it made
   in order, and the checker's operation under any schedule that covers them
   returns the same and ends in the related store. On a failure the source
   store is as it was and the checker's operation fails alike. *)
Theorem frames_step : forall E F S bs c ds,
  frames E F S bs -> dispatch bs c ds ->
  wp (source_call E c)
    (fun s r => r = RVal VUnit /\
      exists es W, chronological (next F) (next s) es /\
        frames E s (State W (next S + List.length es)) ds /\
        preserved bs (memory S) W /\
        forall f, covers f (next S) es -> wp (checker_call E f c)
          (fun u w => u = State W (next S + List.length es) /\ w = r) (fun _ _ => False) S)
    (failed E (counterpart c) (memory F) (next F) (memory S) (next S) (action c)) F.
Proof.
  intros E [M n] [V m] bs c ds [B T] D. cbn [memory next] in *.
  eapply wp_mono; [exact (shared_step E M n V m bs c ds B T D)| |intros ? ? X; exact X].
  intros s r [R [Bs [es [W [Order [Next [Keep Check]]]]]]].
  split; [exact R|]. exists es, W. split; [exact Order|].
  split; [split; [exact Bs | exact Next]|]. split; [exact Keep | exact Check].
Qed.

(* Any sequence of calls. *)
Theorem frames_history : forall E bs cs last,
  interleaving bs cs last -> forall F S, frames E F S bs ->
  wp (run_edits (source_call E) cs)
    (fun s _ => NativeKernelFrameBufferShared.success E bs cs last (next F) (memory S) (next S) s)
    (NativeKernelFrameBufferShared.stopped E bs cs last (next F) (memory S) (next S)) F.
Proof.
  intros E bs cs last Path [M n] [V m] [B T]. cbn [memory next] in *.
  exact (shared_history E bs cs last Path M n V m B T).
Qed.

(* Two parts that each leave the content they found, run one after the other
   from the source: nothing is asked about where the first one leaves the
   arrays, or with how much room. *)
Theorem frames_two_parts : forall E bs cs ds,
  keeps_content bs cs -> keeps_content bs ds -> forall F S, frames E F S bs ->
  exists last, same_content bs last /\
    wp (run_edits (source_call E) (cs ++ ds))
      (fun s _ =>
         NativeKernelFrameBufferShared.success E bs (cs ++ ds) last (next F) (memory S) (next S) s)
      (NativeKernelFrameBufferShared.stopped E bs (cs ++ ds) last (next F) (memory S) (next S)) F.
Proof.
  intros E bs cs ds First Second F S Fr.
  destruct (keeps_content_app bs cs ds First Second) as [last [Path Kept]].
  exists last. split; [exact Kept|]. exact (frames_history E bs (cs ++ ds) last Path F S Fr).
Qed.
