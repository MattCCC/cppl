From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelObjects NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideEmpty
  NativeWideMemory NativeWideFields NativeWideInputs NativeX86Copy NativeX86Empty
  NativeX86Result NativeX86Image NativeX86Epilogue NativeX86Stack NativeWideCaller NativeWideImage NativeWideFinish
  NativeX86Entry NativeX86Clone NativeWideFrame NativeWideInvocation.
From CppL Require Import NativeKernelSysvFrames NativeKernelSysvSave NativeKernelSysvCall NativeKernelSysvBack.
From CppL Require Import NativeKernelSysvInputs.
Import ListNotations.
Local Open Scope Z_scope.

(* Integer addresses in the instruction model. This check cannot
   establish allocation, pointer provenance, or liveness on a host. *)
Definition base16 (p : Z) := (p mod 16 =? 0).
Definition stack_extent s := (64 <=? s) && (s+144 <? radix) && base16 s.
Definition expression_extent p := (0 <=? p) && (p+32 <=? radix) && base16 p.
Definition result_extent p := expression_extent p && (p+64 <=? radix).
Definition stack_clear s p width := (p+width <=? s-64) || (s+144 <=? p).
Definition output_clear dst p := (p+32 <=? dst) || (dst+64 <=? p).
Definition separate_inputs p q := (p+32 <=? q) || (q+32 <=? p).
Definition check_placement s p q dst :=
  stack_extent s && expression_extent p && expression_extent q &&
  result_extent dst && stack_clear s p 32 && stack_clear s q 32 && stack_clear s dst 64.

Theorem base16_spec : forall p, base16 p = true <-> (16 | p).
Proof. intro p. unfold base16. rewrite Z.eqb_eq. apply Z.mod_divide. lia. Qed.

Theorem stack_extent_spec : forall s, stack_extent s = true <-> room_for_frames s.
Proof.
  intro s. unfold stack_extent,room_for_frames.
  rewrite !andb_true_iff,Z.leb_le,Z.ltb_lt,base16_spec. tauto.
Qed.

Theorem expression_extent_spec : forall p, expression_extent p = true <-> field_fits p.
Proof.
  intro p. unfold expression_extent,field_fits.
  rewrite !andb_true_iff,!Z.leb_le,base16_spec. tauto.
Qed.

Theorem result_extent_spec : forall p, result_extent p = true <-> result_fits p.
Proof. intros. unfold result_extent,result_fits. now rewrite andb_true_iff,expression_extent_spec,Z.leb_le. Qed.

Theorem stack_clear_spec : forall s p width, stack_clear s p width = true <-> outside_frames s p width.
Proof. intros. unfold stack_clear,outside_frames. now rewrite orb_true_iff,!Z.leb_le. Qed.

Theorem check_placement_spec : forall s p q dst, check_placement s p q dst = true <->
  placed_arguments s p q dst.
Proof.
  intros *. unfold check_placement.
  rewrite !andb_true_iff,stack_extent_spec,!expression_extent_spec,result_extent_spec,!stack_clear_spec.
  split;[intro Good;constructor;tauto|intros [];tauto].
Qed.

Theorem separate_inputs_spec : forall p q, separate_inputs p q = true <-> separated p q.
Proof. intros. unfold separate_inputs,separated. now rewrite orb_true_iff,!Z.leb_le. Qed.

Theorem output_clear_spec : forall dst p, output_clear dst p = true <->
  forall a, p <= a < p+32 -> a < dst \/ dst+64 <= a.
Proof.
  intros *. unfold output_clear. rewrite orb_true_iff,!Z.leb_le. split;[intros;lia|].
  intro All. destruct (Z_le_gt_dec p dst) as [Le|Gt].
  - destruct (Z_le_gt_dec (p+32) dst);[lia|]. specialize (All dst ltac:(lia)). lia.
  - specialize (All p ltac:(lia)). lia.
Qed.
