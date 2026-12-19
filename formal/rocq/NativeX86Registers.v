(* The successful JNO successor reads the two result registers without
   reloading the stack slot. The return buffer stays in rbx. *)
From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeWideSubtract NativeX86Wide NativeX86Linear
  NativeWideMemory NativeX86Copy NativeX86Empty NativeX86Result.
Local Open Scope Z_scope.

Definition result_ready s t :=
  regs t 3 = regs s 3 /\ regs t 4 = regs s 4 /\
  regs t 0 = low (mem t) (regs s 4) /\ regs t 1 = high (mem t) (regs s 4).

Lemma stored_registers : forall (r : bank) m p l h,
  r 0 = l -> r 1 = h ->
  r 0 = low (write_wide m p l h) p /\ r 1 = high (write_wide m p l h) p.
Proof.
  intros r m p l h L H. unfold low, high, write_wide, put.
  rewrite !Z.eqb_refl, (proj2 (Z.eqb_neq _ _) (separate_halves p)). split; assumption.
Qed.

Ltac replay_moves X decoding :=
  unfold execute in X; rewrite decoding in X;
  cbn [body fold_left step reg base displacement operation_of regs mem cf ofl
       put Z.eqb Pos.eqb relative branch] in X;
  injection X as Hcpu _.

Lemma direct_registers : forall pc s t next,
  execute direct_code pc s = Some (t, next) -> result_ready s t.
Proof.
  intros pc s t next X. replay_moves X direct_decode. subst t.
  split; [reflexivity|]. split; [reflexivity|].
  cbn [regs mem]. apply stored_registers; reflexivity.
Qed.

Lemma loop_exit_registers : forall pc s t next,
  execute constant_code pc s = Some (t, next) -> result_ready s t.
Proof.
  intros pc s t next X. replay_moves X constant_decode. subst t.
  split; [reflexivity|]. split; [reflexivity|].
  cbn [regs mem]. apply stored_registers; reflexivity.
Qed.

Lemma empty_registers : forall pc s u t, empty_trace pc s u t -> result_ready s t.
Proof.
  intros pc s u t [X Y]. pose proof (direct_registers _ _ _ _ Y) as R.
  replay_moves X copy_decode. subst u. exact R.
Qed.

Definition untouched_result p a :=
  (a < p \/ p + 8 <= a) /\ (a < p + 16 \/ p + 32 <= a) /\ a <> p + 48.

Theorem successful_stores : forall pc s t, result_ready s t -> data_words (mem t) ->
  field_fits (regs s 4) -> result_fits (regs s 3) ->
  exists out, run_stores result_code pc t = Some (out, offset pc 19) /\
    returned_bytes out (regs s 3) (mem t (regs s 4)) (read_wide (mem t) (regs s 4)) /\
    (forall a, untouched_result (regs s 3) a -> out a = view (mem t) a).
Proof.
  intros pc s t (B & S & L & H) W P R.
  rewrite result_stores by (rewrite ?B, ?S; assumption). rewrite B, S, L, H. eexists. split; [reflexivity|].
  split.
  - apply result_fields; first [assumption | apply W].
  - intros a (N & A & T). apply result_frame; assumption.
Qed.
