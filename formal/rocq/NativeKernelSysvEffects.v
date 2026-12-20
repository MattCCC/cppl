From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelObjects NativeX86Bytes NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideEmpty
  NativeWideMemory NativeWideFields NativeWideInputs NativeX86Copy NativeX86Empty
  NativeX86Result NativeX86Image NativeX86Epilogue NativeX86Stack NativeWideCaller NativeWideImage NativeX86Registers NativeWideReturn NativeWideFinish
  NativeX86Entry NativeX86Clone NativeWideFrame NativeWideInvocation.
From CppL Require Import NativeKernelSysvFrames NativeKernelSysvSave NativeKernelSysvCall NativeKernelSysvBack.
From CppL Require Import NativeKernelSysvInputs.
From CppL Require Import NativeKernelSysvExit.
From CppL Require Import NativeKernelSysvBytes.
Import ListNotations.
Local Open Scope Z_scope.

(* Both the successful stores and the arithmetic error edge have a
   precise frame for byte observations outside the local constant. *)
Definition separated_copy (z : cpu) :=
  data_words (mem z) /\ field_fits (regs z 4) /\ result_fits (regs z 3) /\
  field_fits (regs z 14) /\ separated (regs z 4) (regs z 14) /\ mem z (regs z 14) = 0.

Theorem trace_to_success : forall z out pc, separated_copy z ->
  after_copy z = Some (ResultStored pc out) ->
  pc = 407 /\
  forall a, untouched_result (regs z 3) a ->
    a < regs z 4 + 16 \/ regs z 4 + 32 <= a -> out a = view (mem z) a.
Proof.
  intros * (W & S & D & Q & A & Empty) Run.
  destruct (empty_execution 44 z W S Q A Empty) as (u & t & Tr & _ & _ & Words & Frame).
  destruct (publish_constant 388 z t (empty_registers _ _ _ _ Tr) Words S D Frame)
    as (bytes & Stores & Fields & Keep).
  rewrite (follow_empty _ _ _ Tr) in Run. destruct (ofl t);[discriminate|].
  rewrite Stores in Run. injection Run as <- <-. exact (conj eq_refl Keep).
Qed.

Theorem trace_to_overflow : forall z t pc, separated_copy z ->
  after_copy z = Some (OverflowEdge pc t) ->
  pc = 246 /\ data_words (mem t) /\
  (forall a, a <> offset (regs z 4) 16 -> a <> offset (regs z 4) 24 -> mem t a = mem z a) /\
  in_kind (KI 128) (read_wide (mem z) (regs z 15) - read_wide (mem z) (regs z 14)) = false.
Proof.
  intros * (W & S & D & Q & A & Empty) Run.
  destruct (empty_execution 44 z W S Q A Empty) as (u & v & Tr & Flag & Value & Words & Frame).
  rewrite (follow_empty _ _ _ Tr) in Run. destruct (ofl v) eqn:Test.
  - injection Run as <- <-. exact (conj eq_refl (conj Words (conj Frame (eq_sym Flag)))).
  - destruct (run_stores result_code 388 v) as [[bytes nextpc]|];discriminate.
Qed.

Theorem overflow_frame : forall z t pc, separated_copy z ->
  after_copy z = Some (OverflowEdge pc t) ->
  forall a, a < regs z 4 + 16 \/ regs z 4 + 32 <= a -> view (mem t) a = view (mem z) a.
Proof.
  intros * Ready Run a Outside.
  destruct (trace_to_overflow _ _ _ Ready Run) as (_ & _ & Keep & _).
  destruct (field_offsets _ (proj1 (proj2 Ready))) as (Low & High & _).
  apply view_ext_at. pose proof (containing_word_bounds a). apply Keep;lia.
Qed.

Theorem result_outside : forall p a, a < p \/ p+64 <= a -> untouched_result p a.
Proof. unfold untouched_result. intros. lia. Qed.

Theorem result_padding : forall p a, p+8 <= a < p+16 \/ p+32 <= a < p+48 \/
  p+49 <= a < p+64 -> untouched_result p a.
Proof. unfold untouched_result. intros. lia. Qed.

Theorem result_write_set : forall z out pc, separated_copy z ->
  after_copy z = Some (ResultStored pc out) ->
  forall a, out a <> view (mem z) a ->
  regs z 4 + 16 <= a < regs z 4 + 32 \/
  regs z 3 <= a < regs z 3 + 8 \/ regs z 3 + 16 <= a < regs z 3 + 32 \/ a = regs z 3 + 48.
Proof.
  intros * Ready Run a Diff.
  pose proof (proj2 (trace_to_success _ _ _ Ready Run) a) as Keep.
  unfold untouched_result in Keep. destruct (Z.eq_dec a (regs z 3+48)) as [Eq|Ne];[lia|].
  assert (Contra : ~ (((a < regs z 3 \/ regs z 3+8 <= a) /\
    (a < regs z 3+16 \/ regs z 3+32 <= a)) /\ (a < regs z 4+16 \/ regs z 4+32 <= a))).
  { intros [P Q]. apply Diff. apply Keep;tauto. }
  lia.
Qed.
