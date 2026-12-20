From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Normalize Certificate Linear NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinearState.
From CppL Require Import NativeKernelLinear NativeKernelSubtractDiagnostic
  NativeKernelSubtractAgreement NativeKernelSubtractDecision.
From CppL Require Import NativeKernelRowFault.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope exec_scope.

(* Track the exact error in the interpreter through row updates, insertion,
   zero erasure and constant subtraction. The general subtract_spec forgets
   these diagnostics when exposing the kernel interface. *)
Theorem subtract_diagnostic_spec : forall refuse a b rows1 k1 rows2 k2 M n,
  below n M -> gives M a (enc_expression rows1 k1) -> gives M b (enc_expression rows2 k2) ->
  rows_fit rows1 -> increasing rows1 -> fits_wide k1 -> rows_fit rows2 -> increasing rows2 -> fits_wide k2 ->
  pure (builder_subtract refuse a b) M n
    (precise_answer rows1 rows2 k1 k2) only_allocation.
Proof.
  intros refuse a b rows1 k1 rows2 k2 M n B A C R1 I1 K1 R2 I2 K2. unfold builder_subtract. numerals.
  enter. repeat bind. shapes.
  repeat (lazymatch goal with |- wp (copy _ _) _ _ _ => fail | _ => step end).
  lazymatch goal with |- wp (copy _ ?v) ?Q _ (State ?Mc ?m) =>
    assert (Hc : forall m', m <= m' -> Q (State Mc m') v); [|apply wp_copy; [copying_tac | apply Hc; lia | apply Hc; lia | failing; go]] end.
  intros m' Lm. cbv beta. go.
  eapply (wp_each_row (fun i s => exists g' n', S m' <= n' /\
      increasing (subtract_rows (firstn i rows2) rows1) /\ rows_fit (subtract_rows (firstn i rows2) rows1) /\
      s = State ((m', Cell g' (VObj C_Expression
      [(F_terms, VMap None (RInt (KU 32)) (RInt (KI 128)) (enc_terms (subtract_rows (firstn i rows2) rows1)));
       (F_constant, V_wide k1)])) :: M1) n') M1).
  - eapply fetch_member; [exact F0 | reflexivity].
  - cbn [memory]. extends_tac.
  - exists 0, (S m'). split; [lia | split; [exact I1 | split; [exact R1 | reflexivity]]].
  - intros i r q s Hi Fq Rq (g' & n' & Ln & IR & FR & ->). unfold enc_terms in Hi. rewrite nth_error_map in Hi.
    destruct (nth_error rows2 i) as [[v c]|] eqn:E; [|discriminate]. injection Hi as <-. cbn [fst snd] in Fq.
    pose proof (every_nth _ _ _ _ _ R2 E) as [Iv Wc]. cbn [fst snd] in Iv, Wc.
    assert (Next : subtract_rows (firstn (S i) rows2) rows1 = subtract_row v c (subtract_rows (firstn i rows2) rows1))
      by (rewrite (firstn_snoc _ _ _ _ E); apply subtract_rows_snoc).
    rewrite Next. clear Next.
    remember (subtract_rows (firstn i rows2) rows1) as Rr eqn:ER.
    numerals. go. cbn [map fst]. go.
    cbn [fst map_order]. rewrite (convert_in_kind (KU 32)) by (apply in_range; cbn; lia).
    eapply wp_position_increasing; [exact IR | cbv beta iota]. destruct (has_key v Rr) eqn:Hk; cbn [snd fst]; go.
    + destruct (found_row Rr v IR Hk) as [old NJ]. pose proof (subtract_row_found Rr v c old IR NJ) as SR.
      repeat row_step NJ. cbn [snd].
      assert (Lj : below_count v Rr < List.length (enc_terms Rr)) by (rewrite length_terms; apply nth_error_Some; congruence).
      destruct (in_kind (KI 128) (old - c)) eqn:Fit; [rewrite (convert_in_kind _ _ Fit)|].
      all: row_store NJ Lj. all: rewrite replace_terms.
      all: match goal with |- context [replace_at ?j (?v, ?z) ?R] =>
        assert (NJ2 : nth_error (replace_at j (v, z) R) j = Some (v, z)) by (apply nth_replace_at; rewrite length_terms in Lj; exact Lj) end.
      all: do 3 row_step NJ2. all: cbn [snd]; rewrite ?Fit; cbn [negb].
      2: { go. leave. right. left. split;[reflexivity|].
           exact (found_fault rows1 rows2 i v c old Rr E ER IR FR NJ Fit). }
      assert (Fw : fits_wide (old - c)) by (apply wide_in_kind; exact Fit).
      assert (FR' : rows_fit (replace_at (below_count v Rr) (v, (old - c)%Z) Rr))
        by (apply every_replace; [exact FR | cbn [fst snd]; split; [unfold fits_index; numerals; lia | exact Fw]]).
      pose proof (increasing_subtract_row Rr v c IR) as IS. rewrite SR in IS. numerals.
      do 40 row_step NJ2.
      repeat row_step NJ2.
      pose proof (keys_replace _ _ _ _ (old - c)%Z NJ) as KR.
      destruct (Z.eqb_spec (old - c) 0) as [Hz|Hz]; go.
      * cbn [fst map_order]. rewrite (convert_in_kind (KU 32)) by (apply in_range; cbn; lia).
        eapply wp_position_increasing; [exact (sorted_keys _ _ (eq_sym KR) IR) | cbv beta iota].
        rewrite (below_keys _ _ v KR), (has_keys _ _ v KR), Hk. cbn [fst snd Nat.add]. go.
        rewrite remove_terms. rewrite SR. replace (old - c =? 0)%Z with true by (symmetry; apply Z.eqb_eq; exact Hz).
        replace (old - c =? 0)%Z with true in IS by (symmetry; apply Z.eqb_eq; exact Hz).
        do 2 eexists. split; [|split; [exact IS | split; [apply every_remove; exact FR' | reflexivity]]]. lia.
      * rewrite SR. replace (old - c =? 0)%Z with false by (symmetry; apply Z.eqb_neq; exact Hz).
        replace (old - c =? 0)%Z with false in IS by (symmetry; apply Z.eqb_neq; exact Hz).
        do 2 eexists. split; [|split; [exact IS | split; [exact FR' | reflexivity]]]. lia.
    + pose proof (subtract_row_missing Rr v c IR Hk) as SR. destruct (insert_missing Rr v 0%Z IR Hk) as (IR' & Hk' & Bj).
      assert (NJ : nth_error (insert_at (below_count v Rr) (v, 0%Z) Rr) (below_count v Rr) = Some (v, 0%Z))
        by (apply nth_insert_at, below_count_le).
      assert (Lj : below_count v Rr < List.length (enc_terms (insert_at (below_count v Rr) (v, 0%Z) Rr)))
        by (rewrite length_terms; apply nth_error_Some; congruence).
      assert (FR0 : rows_fit (insert_at (below_count v Rr) (v, 0%Z) Rr))
        by (apply every_insert; [exact FR | cbn [fst snd]; split; [unfold fits_index; numerals; lia | unfold fits_wide; numerals; lia]]).
      cbn [fst Nat.add]. rewrite (convert_in_kind (KU 32)) by (apply in_range; cbn; lia). rewrite insert_terms.
      remember (insert_at (below_count v Rr) (v, 0%Z) Rr) as R' eqn:ER'.
      repeat row_step NJ. cbn [snd].
      destruct (in_kind (KI 128) (0 - c)) eqn:Fit; [rewrite (convert_in_kind _ _ Fit)|].
      all: row_store NJ Lj. all: rewrite replace_terms.
      all: match goal with |- context [replace_at ?j (?v, ?z) ?R] =>
        assert (NJ2 : nth_error (replace_at j (v, z) R) j = Some (v, z)) by (apply nth_replace_at; rewrite length_terms in Lj; exact Lj) end.
      all: do 3 row_step NJ2. all: cbn [snd]; rewrite ?Fit; cbn [negb].
      2: { go. leave. right. left. split;[reflexivity|].
           exact (missing_fault rows1 rows2 i v c Rr E ER FR Hk Fit). }
      assert (Fw : fits_wide (0 - c)) by (apply wide_in_kind; exact Fit).
      assert (FR' : rows_fit (replace_at (below_count v Rr) (v, (0 - c)%Z) R'))
        by (apply every_replace; [exact FR0 | cbn [fst snd]; split; [unfold fits_index; numerals; lia | exact Fw]]).
      pose proof (increasing_subtract_row Rr v c IR) as IS. rewrite SR in IS. rewrite <- ?ER' in IS. numerals.
      do 40 row_step NJ2.
      repeat row_step NJ2.
      pose proof (keys_replace _ _ _ _ (0 - c)%Z NJ) as KR.
      destruct (Z.eqb_spec (0 - c) 0) as [Hz|Hz]; go.
      * cbn [fst map_order]. rewrite (convert_in_kind (KU 32)) by (apply in_range; cbn; lia).
        eapply wp_position_increasing; [exact (sorted_keys _ _ (eq_sym KR) IR') | cbv beta iota].
        rewrite (below_keys _ _ v KR), (has_keys _ _ v KR), Hk', Bj. cbn [fst snd Nat.add]. go.
        rewrite remove_terms. rewrite SR. rewrite <- ?ER'. replace (0 - c =? 0)%Z with true by (symmetry; apply Z.eqb_eq; exact Hz).
        replace (0 - c =? 0)%Z with true in IS by (symmetry; apply Z.eqb_eq; exact Hz).
        do 2 eexists. split; [|split; [exact IS | split; [apply every_remove; exact FR' | reflexivity]]]. lia.
      * rewrite SR. rewrite <- ?ER'. replace (0 - c =? 0)%Z with false by (symmetry; apply Z.eqb_neq; exact Hz).
        replace (0 - c =? 0)%Z with false in IS by (symmetry; apply Z.eqb_neq; exact Hz).
        do 2 eexists. split; [|split; [exact IS | split; [exact FR' | reflexivity]]]. lia.
  - intros s (g' & n' & Ln & IR & FR & ->). rewrite length_terms, firstn_all in *.
    repeat (lazymatch goal with |- wp (overflowing _ _ _ _) _ _ _ => fail | _ => step end). unfold overflowing. do 4 step.
    destruct (in_kind (KI 128) (k1 - k2)) eqn:Fit; [rewrite (convert_in_kind _ _ Fit)|]. all: go.
    + leave. left. split;[reflexivity|]. split;[exact IR|].
      split;[exact FR|apply wide_in_kind;exact Fit].
    + leave. right. right. split;[reflexivity|]. exact (conj FR Fit).
Qed.
