(* FrameBuffer's own refusal of a length, and what the endpoint of `check`
   says of it.

   The source. kernel/include/cppl/kernel/frame_buffer.hpp has

     static constexpr std::size_t max_size() noexcept      (lines 53 to 57)
       the smaller of PTRDIFF_MAX and SIZE_MAX / sizeof(T)
     T* allocate(std::size_t count)                        (lines 88 to 92)
       if (count > max_size()) throw std::bad_array_new_length{};
       return allocator_.allocate(count);
     append                                                (lines 113, 114)
       if (size_ == max_size()) throw std::bad_array_new_length{};

   The exception of the first statement of `allocate`, and the one of
   `append`, is thrown by the kernel's own text. No request has reached the
   allocator, the platform has refused nothing, and the limit is no limit of
   the platform's library: it is fixed by the size of the element alone
   (NativeKernelFrameBuffer.max_frame). The run of the source says so:
   `slots_result` is `ArrayLengthFailure None` beyond `max_frame`, with no
   pair of a count and a limit, because there is no platform answer to name.

   The endpoint. NativeObligations.failure_of E e says what stopped a run that
   ended in the exception e: an operation whose count the library found
   invalid against a limit of the platform (`limit_of`), or a valid request
   the allocator refused, or a request larger than the largest object. Each of
   these names a pair or is AllocationFailure. `ArrayLengthFailure None` is
   none of them (`refusal_not_failure`), and no sequence of platform answers
   is it (`refusal_unserved`).

   Why the endpoint is nevertheless proved today. The run it speaks of
   (NativeObligations.run) does not execute frame_buffer.hpp. It treats a
   FrameBuffer as a library sequence: reserve is the need `Reserve t n k`,
   whose count the platform's `max_size E t` limits, and the flag `buffer E
   op`, which the platform chooses freely for each operation, turns the
   length_error of a vector into `ArrayLengthFailure (Some (k, max_size E
   t))`. That exception does have a pair and a platform limit, so
   `failure_of` holds of it. It is not what the source raises
   (`checker_reserve_differs`): the source never compares with `max_size E
   t`, it compares with `max_frame`, which is at least as large
   (NativeKernelFrameBufferSteps.frame_limit), and what it raises has no
   pair.

   The counterexample, with numbers. Take a platform with object_size E
   (RClass C_Proposition) = 2^62; the contracts of NativeCxxPlatform ask only
   0 < object_size <= difference_max and do not relate the size of a class to
   the sizes of its members. Then max_frame is (2^64 - 1) / 2^62 = 3, and
   max_size E (RClass C_Proposition) is 1, 2 or 3. Take evidence with an
   arithmetic step of four facts and the default limits (max_arithmetic_facts
   = 256). kernel/src/check.cpp line 203 is

     facts.reserve(arithmetic->facts.size());

   on a FrameBuffer<Proposition>. The source: reserve(4) calls allocate(4), 4
   > max_size() = 3, and std::bad_array_new_length leaves `check`, whose two
   handlers catch SubstitutionOverflow and InvalidBoxAccess only. That is
   `ArrayLengthFailure None`, by `frame_reserve_refuses`. The run of the
   endpoint: `Reserve t 0 4` is `Invalid 4 (max_size E t)`, and the exception
   is `ArrayLengthFailure (Some (4, max_size E t))` or, where the platform
   says `buffer E op = false`, `LengthFailure (Some (4, max_size E t))`, a
   std::length_error that FrameBuffer never throws. For the same platform and
   a step of two or three facts with max_size E t below that count, the
   source asks the allocator for 2^63 bytes or more while the run of the
   endpoint again reports an invalid count.

   On an ABI in which a Proposition is small this call of reserve cannot
   refuse: the count is at most max_arithmetic_facts, a 32-bit number, so a
   refusal needs sizeof(Proposition) above 2^32. The model's platforms are
   not restricted in that way, and a statement for all of them has to say
   what the source does there.

   What is proved here is the general form, for every platform and every
   element type: `explicit_refusal_differs`. A platform with the numbers
   above is not constructed in this module. The corrected endpoint statements
   stand in NativeKernelFramesEndpoint and, for the registered file, in the
   coordinator's hunk tmp/recovery/m7-frames/shared/02; they are not provable
   for a run that does not execute frame_buffer.hpp. *)
From Stdlib Require Import ZArith List String Bool Arith Lia.
From CppL Require Import NativeObligations.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeCxxLogic NativeCxxHeap
  NativeCxxHeapLogic
  NativeKernelFrameBuffer NativeKernelFrameBufferAppend NativeKernelFrameBufferGrowth NativeKernelFrameBufferSteps.
Import ListNotations.

(* ------------------------------------------------------------------------ *)
(* The endpoint does not allow the exception the source raises.              *)

(* A length the library found invalid always names the count and the limit. *)
Lemma invalid_length_named : forall E op d asked limit,
  invalid_length E op d asked limit <> ArrayLengthFailure None.
Proof.
  intros E op d asked limit. unfold invalid_length.
  destruct d; cbv beta iota; try discriminate; destruct (buffer E op); discriminate.
Qed.

Lemma refusal_unjustified : forall E, ~ justified E (ArrayLengthFailure None).
Proof. intros E H. exact H. Qed.

(* No sequence of answers of the platform is the exception. *)
Lemma refusal_unserved : forall E, ~ served E (ArrayLengthFailure None).
Proof.
  intros E (op & i & ds & S). exact (serve_justified E op ds i (ArrayLengthFailure None) S).
Qed.

(* No operation of the platform accounts for it. *)
Theorem refusal_not_failure : forall E, ~ NativeObligations.failure_of E (ArrayLengthFailure None).
Proof.
  intros E (op & part & d & H).
  destruct (demand_of E op d) as [asked limit| |r]; cbv beta iota in H.
  - destruct H as [H _]. exact (invalid_length_named E op d asked limit (eq_sym H)).
  - exact H.
  - destruct H as [[H _]|[H _]]; discriminate H.
Qed.

(* ------------------------------------------------------------------------ *)
(* The source raises it.                                                     *)

(* Beyond max_frame the array is refused before the allocator is asked. *)
Lemma slots_refused : forall E t width k out,
  slots_result E t width k out -> (max_frame width < Z.of_nat k)%Z ->
  out = Some (ArrayLengthFailure None).
Proof.
  intros E t width k out H Far. unfold slots_result in H.
  destruct (Z.ltb_spec (max_frame width) (Z.of_nat k)) as [_|Near]; [exact H | exfalso; lia].
Qed.

(* reserve(k) with k beyond max_frame: the explicit exception and nothing
   else, and the store as it was. *)
Theorem frame_reserve_refuses : forall E t width M n a data xs cap r k,
  sizeof_ok width -> holds t width M a data xs cap -> below n M -> gives M r (VSize k) -> word k ->
  (max_frame width < Z.of_nat k)%Z ->
  wp (frame_run E t width fb_reserve [RLoc (at_cell a); r])
     (fun _ _ => False)
     (fun s e => e = ArrayLengthFailure None /\ memory s = M) (State M n).
Proof.
  intros E t width M n a data xs cap r k W H B G K Far.
  eapply wp_mono; [exact (frame_reserve_recorded E t width M n a data xs cap r k W H B G K)| |].
  - intros s v [R _]. unfold reserve_result in R.
    destruct (Z.leb_spec (Z.of_nat k) (Z.of_nat cap)) as [Le|_]; cbv beta iota in R.
    + pose proof (holds_max _ _ _ _ _ _ _ H) as Max. lia.
    + pose proof (slots_refused E t width k None R Far) as Bad. discriminate Bad.
  - intros s e [R [_ [Hm _]]]. split; [|exact Hm]. unfold reserve_result in R.
    destruct (Z.leb_spec (Z.of_nat k) (Z.of_nat cap)) as [_|_]; cbv beta iota in R.
    + discriminate R.
    + pose proof (slots_refused E t width k (Some e) R Far) as Bad. injection Bad as Bad. exact Bad.
Qed.

(* The same for an append that needs one element more than max_frame. *)
Lemma append_refused : forall E t width cap k r x out,
  append_result E t width cap k r x out ->
  (Z.of_nat cap <= max_frame width)%Z -> (max_frame width < Z.of_nat k)%Z ->
  out = Some (ArrayLengthFailure None).
Proof.
  intros E t width cap k r x out [a [R H]] Max Far. unfold reserve_result in R.
  destruct (Z.leb_spec (Z.of_nat k) (Z.of_nat cap)) as [Le|_]; cbv beta iota in R; [exfalso; lia|].
  pose proof (slots_refused E t width k a R Far) as Bad. subst a. exact H.
Qed.

(* ------------------------------------------------------------------------ *)
(* The run of the endpoint raises something else.                            *)

Lemma reserve_demand_invalid : forall E op t n k, (max_size E t < k)%Z ->
  demand_of E op (Reserve t n k) = Invalid k (max_size E t).
Proof.
  intros E op t n k Far. cbn [demand_of].
  destruct (Z.ltb_spec (max_size E t) k) as [_|Near]; [reflexivity | exfalso; lia].
Qed.

(* reserve on the library sequence, with a count beyond the platform's
   max_size: an exception that names the count and that limit. *)
Theorem checker_reserve_differs : forall E op i t n k, (max_size E t < k)%Z ->
  exists e, serve E op i [Reserve t n k] = Some e /\ e <> ArrayLengthFailure None.
Proof.
  intros E op i t n k Far. exists (invalid_length E op (Reserve t n k) k (max_size E t)). split.
  - cbn [serve]. rewrite (reserve_demand_invalid E op t n k Far). reflexivity.
  - apply invalid_length_named.
Qed.

(* The counterexample in general form. For every platform, every element
   type and every count beyond the source's limit: the source ends reserve in
   `ArrayLengthFailure None` with its store as it was; the library sequence
   that stands for the buffer in the run of the endpoint fails with another
   exception, whatever operation and request it is taken to be; and the
   endpoint's `failure_of` is false of what the source raised. *)
Theorem explicit_refusal_differs : forall E t M n a data xs cap r k op i,
  holds t (object_size E t) M a data xs cap -> below n M -> gives M r (VSize k) -> word k ->
  (max_frame (object_size E t) < Z.of_nat k)%Z ->
  wp (frame_run E t (object_size E t) fb_reserve [RLoc (at_cell a); r])
     (fun _ _ => False)
     (fun s e => e = ArrayLengthFailure None /\ memory s = M) (State M n) /\
  (exists e, serve E op i [Reserve t (List.length xs) (Z.of_nat k)] = Some e /\
     e <> ArrayLengthFailure None) /\
  ~ NativeObligations.failure_of E (ArrayLengthFailure None).
Proof.
  intros E t M n a data xs cap r k op i H B G K Far. split; [|split].
  - exact (frame_reserve_refuses E t (object_size E t) M n a data xs cap r k (element_width E t) H B G K Far).
  - apply checker_reserve_differs. pose proof (frame_limit E t) as Limit. lia.
  - apply refusal_not_failure.
Qed.
