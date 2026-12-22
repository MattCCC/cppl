(* The endings of `check` once its FrameBuffers run from their source.

   NativeKernelFramesRefusal shows that the exception frame_buffer.hpp throws
   for a length beyond its own limit is no failure the platform gave, and that
   the registered endings of tools/formal/audit/NativeObligations.v admit it
   nowhere. This module states the endings that are true of the source, beside
   the registered ones and without changing them, and says how the two are
   related. Nothing here is registered: the registered statements change only
   by the coordinator's hunk tmp/recovery/m7-frames/shared/02, which waits for
   the run of `check` that executes frame_buffer.hpp.

   Two things change, and each in the direction of the source.

   1. A FrameBuffer is no sequence of the platform's library. The registered
      `failure_of` reads an invalid count through `invalid_length`, in which
      the platform's flag `buffer E op` turns the std::length_error of a
      vector into a std::bad_array_new_length that names the platform's
      max_size. No text of the kernel raises that. `platform_failure` is
      `failure_of` without it: it is the stronger of the two
      (`platform_failure_of`).

   2. The exception the source does raise is an ending of its own,
      `refuses_length`: it is `ArrayLengthFailure None`, and it occurs only
      where a buffer of `check` is asked for more elements than the largest
      frame of its element type. What `check` asks is bounded by the limits
      of the call (`frame_request`), so on a platform whose Type, Assumption
      and Proposition are objects of at most 2^31 bytes the ending does not
      occur (`refusal_excluded`), and the corrected endings are then the
      registered ones without the flag. It is never mistaken for a failure of
      the platform (`refusal_is_no_failure`, `refusal_is_not_served`).

   The endings on return, on undefined behaviour and on termination are the
   registered ones, by definition. So what is published is sound for the
   corrected refinement exactly as for the registered one
   (`refinement_at_source_suffices`), and the corrected exact ending gives the
   corrected refinement (`exact_at_source_suffices`) and, for every run that
   does not end in FrameBuffer's refusal, the registered exact ending
   (`exact_at_source_registered`).

   These statements are not proved of any run here. *)
From Stdlib Require Import String List ZArith Bool Lia.
From CppL Require Import NativeKernelFrameBuffer NativeKernelFramesRefusal.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear KernelFuel EvidenceReplay ContextAdmission
  NativeExecution NativeTypeAdmission NativeKernelObjects NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxPermutations
  NativeCxxRepresentation NativeKernelProgram NativeKernelEncoding NativeKernelRepresentation NativeCxxLogic KernelEntry
  NativeObligations.
Import ListNotations.

(* The element of `assumptions`, as NativeKernelChecker names it. *)
Abbreviation C_Assumption := ltac:(kernel_symbol "Assumption"%string) (only parsing).

(* ------------------------------------------------------------------------ *)
(* What stops an operation of the platform's library.                        *)

(* `failure_of` for operations that are not a FrameBuffer's. *)
Definition platform_failure (E : platform) (e : exception_kind) : Prop :=
  exists op part d,
    match demand_of E op d with
    | Enough => False
    | Invalid asked limit =>
        buffer E op = false /\
        e = invalid_length E op d asked limit /\ (limit < asked)%Z /\ limit_of E limit
    | Ask r =>
        (e = AllocationFailure /\ valid_request r /\ refuses E op part r = true) \/
        (e = ArrayLengthFailure (Some (bytes r, difference_max)) /\ (difference_max < bytes r)%Z)
    end.

Lemma platform_failure_of : forall E e, platform_failure E e -> NativeObligations.failure_of E e.
Proof.
  intros E e (op & part & d & H). exists op, part, d.
  destruct (demand_of E op d) as [asked limit| |r]; cbv beta iota in H |- *.
  - destruct H as [_ H]. exact H.
  - exact H.
  - exact H.
Qed.

(* ------------------------------------------------------------------------ *)
(* FrameBuffer's own refusal.                                                *)

(* The largest count FrameBuffer<T> accepts: max_size() of frame_buffer.hpp,
   lines 53 to 57. *)
Definition largest_frame (E : platform) (t : rty) : Z := Z.min difference_max (size_max / object_size E t).

Lemma largest_frame_source : forall E t, largest_frame E t = max_frame (object_size E t).
Proof. intros E t. reflexivity. Qed.

(* What `check` asks of its buffers, kernel/src/check.cpp. `locals` is a
   FrameBuffer<Type> and `assumptions` a FrameBuffer<Assumption>. Every
   push_back onto either (lines 60, 101, 169, 397, 551 and 572) is made by an
   activation of validate_proposition or check_under, is undone by that
   activation before it returns, and is followed only by activations one
   deeper; an activation deeper than max_term_depth returns at once (lines 50
   and 126). So a push leaves at most one element more than max_term_depth.
   `facts` is a FrameBuffer<Proposition>, reserved once (line 203) for a number
   of facts that line 199 found to be at most max_arithmetic_facts, and filled
   with no more than that. *)
Definition frame_request (l : core_limits) (t : rty) (k : nat) : Prop :=
  ((t = RClass C_Type \/ t = RClass C_Assumption) /\
     (k <= S (NativeKernelEncoding.max_term_depth l))%nat) \/
  (t = RClass C_Proposition /\ (k <= NativeKernelEncoding.max_arithmetic_facts l)%nat).

(* The kernel's own text refuses the length: frame_buffer.hpp, lines 89, 90
   and 113, 114. No request has reached the allocator, and the exception names
   no answer of the platform. *)
Definition refuses_length (c : call) (e : exception_kind) : Prop :=
  e = ArrayLengthFailure None /\
  exists t k, frame_request (limits c) t k /\ (largest_frame (machine c) t < Z.of_nat k)%Z.

Lemma refusal_is_no_failure : forall c e, refuses_length c e -> ~ NativeObligations.failure_of (machine c) e.
Proof. intros c e [E _]. rewrite E. apply refusal_not_failure. Qed.

Lemma refusal_is_not_served : forall c e, refuses_length c e -> ~ served (machine c) e.
Proof. intros c e [E _]. rewrite E. apply refusal_unserved. Qed.

Lemma refusal_is_storage : forall c e, refuses_length c e -> storage_failure e = true.
Proof. intros c e [E _]. rewrite E. reflexivity. Qed.

(* Where the three element types are objects of at most 2^31 bytes and the
   two limits are below the largest values of their 32-bit members, no length
   `check` asks for is refused. *)
Theorem refusal_excluded : forall c e,
  (forall t, t = RClass C_Type \/ t = RClass C_Assumption \/ t = RClass C_Proposition ->
     (object_size (machine c) t <= 2 ^ 31)%Z) ->
  (Z.of_nat (NativeKernelEncoding.max_term_depth (limits c)) < 4294967295)%Z ->
  (Z.of_nat (NativeKernelEncoding.max_arithmetic_facts (limits c)) < 4294967296)%Z ->
  ~ refuses_length c e.
Proof.
  intros c e Small Depth Facts [_ (t & k & Req & Far)].
  assert (Class : t = RClass C_Type \/ t = RClass C_Assumption \/ t = RClass C_Proposition).
  { destruct Req as [[[T|T] _]|[T _]]; [left; exact T | right; left; exact T | right; right; exact T]. }
  assert (Count : (Z.of_nat k <= 4294967296)%Z).
  { destruct Req as [[_ Le]|[_ Le]]; lia. }
  pose proof (object_positive (machine c) t) as Positive.
  pose proof (Small t Class) as Size.
  assert (Frame : (2 ^ 33 - 1 <= largest_frame (machine c) t)%Z).
  { unfold largest_frame. apply Z.min_glb.
    - unfold difference_max, size_bits. lia.
    - apply Z.div_le_lower_bound; [exact Positive|]. unfold size_max, size_bits. lia. }
  lia.
Qed.

(* ------------------------------------------------------------------------ *)
(* The endings.                                                              *)

(* `ends_well` with the exceptional ending of the source. *)
Definition ends_well_at_source (c : call) (o : option (outcome state rv)) : Prop :=
  match o with
  | Some (Raised after e) =>
      memory after = memory (before c) /\ (platform_failure (machine c) e \/ refuses_length c e)
  | _ => NativeObligations.ends_well c o
  end.

(* `ends_exactly` with the exceptional ending of the source. *)
Definition ends_exactly_at_source (c : call) (o : option (outcome state rv)) : Prop :=
  match o with
  | Some (Raised after e) =>
      left_as_it_was c after /\ storage_failure e = true /\
      ((served (machine c) e /\ platform_failure (machine c) e) \/ refuses_length c e)
  | _ => NativeObligations.ends_exactly c o
  end.

Definition refinement_at_source : Prop := forall c, callable c -> ends_well_at_source c (run c).
Definition exact_at_source : Prop := forall c, callable c -> ends_exactly_at_source c (run c).

(* The corrected exact ending is one of the endings of the corrected
   refinement. The case of a return is that of NativeObligations.exact_suffices. *)
Theorem exact_at_source_suffices : exact_at_source -> refinement_at_source.
Proof.
  intros X c Hc. specialize (X c Hc).
  destruct (run c) as [[t r|t x| |]|];
    cbn [ends_exactly_at_source ends_well_at_source ends_exactly ends_well] in *; try exact X.
  - destruct X as [V (_ & _ & _ & A2 & A3 & _)]. split; [|split; assumption].
    destruct V as [(P & -> & HP) | (v & ->)]; [|exact I].
    cbn [verdict_of]. split; [|exists P; exact HP]. destruct HP as [-> _]. reflexivity.
  - destruct X as [(HM & _) (_ & F)]. split; [exact HM|].
    destruct F as [[_ F]|F]; [left; exact F | right; exact F].
Qed.

(* A run that does not end in FrameBuffer's refusal ends as the registered
   statement says. *)
Theorem exact_at_source_registered : forall c o,
  ends_exactly_at_source c o ->
  (forall after, o <> Some (Raised after (ArrayLengthFailure None))) ->
  NativeObligations.ends_exactly c o.
Proof.
  intros c o H Not. destruct o as [[after r|after e| |]|]; try exact H.
  cbn [ends_exactly_at_source] in H. cbn [ends_exactly].
  destruct H as [L [Store [[V F]|[R _]]]].
  - split; [exact L|]. split; [exact Store|]. split; [exact V|]. exact (platform_failure_of _ _ F).
  - subst e. exact (Not after eq_refl).
Qed.

(* What is published holds in every model, for the corrected refinement as
   for the registered one: the proof is that of
   NativeObligations.refinement_suffices, which reads the ending of a return
   only. *)
Theorem refinement_at_source_suffices : refinement_at_source -> native_kernel_soundness.
Proof.
  intros R c after r published Hc Run V. specialize (R c Hc). rewrite Run in R.
  cbn [ends_well_at_source ends_well] in R. rewrite V in R.
  destruct R as [[Same [P [Goal [e [n [l [_ Accept]]]]]]] _].
  exists P. split; [now rewrite Same, Goal|]. intro M.
  eapply kernel_check_at_normal_sound; [|exact Accept].
  intros s k K sg. exact (check_certificate_sound s k K sg).
Qed.
