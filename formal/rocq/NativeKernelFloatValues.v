(* What kernel/src/float_terms.cpp computes with: the values of FloatKernel.v,
   which floating.cpp computes, their bounds, and the functions of the other
   sources it calls. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require FloatRound FloatEncode FloatOps FloatKernel.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelTerms NativeKernelFactSteps NativeTermOrder.
From CppL Require NativeKernelFloating NativeKernelDescriptions NativeKernelRing NativeKernelComparison.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

Abbreviation floating name := ltac:(function_number "kernel/src/floating.cpp" name 0%nat) (only parsing).
Abbreviation terms name nth := ltac:(function_number "kernel/src/term.cpp" name nth) (only parsing).
Abbreviation types name nth := ltac:(function_number "kernel/src/types.cpp" name nth) (only parsing).
Abbreviation arithmetic name nth := ltac:(function_number "kernel/src/arithmetic.cpp" name nth) (only parsing).
Abbreviation E_KClass := ltac:(kernel_symbol "floating::KClass") (only parsing).
Abbreviation V_result z := (VOpt (RInt (KU 64)) (Some (VInt (KU 64) z))) (only parsing).
Definition kclass_number (k : FloatKernel.kclass) : Z :=
  match k with FloatKernel.CNaN => 0%Z | FloatKernel.CInf => 1%Z | FloatKernel.CZero => 2%Z | FloatKernel.CFin => 3%Z end.

Definition canonical (F : fmt) (x : Z) : Prop := FloatEncode.canonicalb (fformat F) x = true.

Lemma span_word : forall F, (2 * FloatEncode.span (fformat F) <= 2 ^ 64)%Z.
Proof. intros []; apply Z.leb_le; vm_compute; reflexivity. Qed.
Lemma canonical_operand : forall F x, canonical F x -> (0 <= x < 2 * FloatEncode.span (fformat F))%Z.
Proof. intros F x H. exact (FloatKernel.canonical_range (fformat F) x H). Qed.
Lemma canonical_word : forall F x, canonical F x -> (0 <= x < 2 ^ 64)%Z.
Proof. intros F x H. pose proof (canonical_operand F x H). pose proof (span_word F). lia. Qed.
Lemma encoded_word : forall F v, FloatOps.valid (fformat F) v -> fits_word (FloatEncode.encode (fformat F) v).
Proof. intros F v H. apply canonical_word with F. exact (FloatEncode.encode_canonical (fformat F) v H). Qed.

Lemma kadd_word : forall F x y, canonical F x -> canonical F y -> fits_word (FloatKernel.kadd (fformat F) x y).
Proof. intros F x y X Y. rewrite FloatKernel.kadd_correct by assumption. apply encoded_word, FloatOps.fadd_valid. Qed.
Lemma ksub_word : forall F x y, canonical F x -> canonical F y -> fits_word (FloatKernel.ksub (fformat F) x y).
Proof. intros F x y X Y. rewrite FloatKernel.ksub_correct by assumption. apply encoded_word, FloatOps.fadd_valid. Qed.
Lemma kmul_word : forall F x y, canonical F x -> canonical F y -> fits_word (FloatKernel.kmul (fformat F) x y).
Proof. intros F x y X Y. rewrite FloatKernel.kmul_correct by assumption. apply encoded_word, FloatOps.fmul_valid. Qed.
Lemma kdiv_word : forall F x y, canonical F x -> canonical F y -> fits_word (FloatKernel.kdiv (fformat F) x y).
Proof.
  intros F x y X Y. rewrite FloatKernel.kdiv_correct by assumption.
  apply encoded_word, FloatOps.fdiv_valid, FloatEncode.decode_valid.
Qed.
Lemma kneg_word : forall F x, canonical F x -> fits_word (FloatKernel.kneg (fformat F) x).
Proof.
  intros F x X. rewrite FloatKernel.kneg_correct by assumption.
  apply encoded_word, FloatKernel.fneg_valid, FloatEncode.decode_valid.
Qed.
Lemma kconvert_word : forall G F x, canonical G x -> fits_word (FloatKernel.kconvert (fformat G) (fformat F) x).
Proof. intros G F x X. rewrite FloatKernel.kconvert_correct by assumption. apply encoded_word, FloatOps.fconvert_valid. Qed.
Lemma kof_int_word : forall F z, fits_word (FloatKernel.kof_int (fformat F) z).
Proof.
  intros F z. rewrite FloatKernel.kof_int_correct. apply encoded_word. unfold FloatOps.of_int.
  apply FloatOps.eval_valid; [cbn; lia | intros r E; discriminate].
Qed.

(* A machine type wraps as the model does, and a representable value stays. *)
Lemma wrapped_twrap : forall w s z, int_ok w = true -> wrapped w (sign_number s) z = twrap w s z.
Proof.
  intros w s z H. pose proof (machine_signed w s) as Ms. rewrite H in Ms.
  unfold int_ok in H. apply andb_prop in H as [H1 H2]. apply Nat.leb_le in H1, H2.
  unfold wrapped, twrap. destruct w as [|w']; [lia|]. unfold unbounded. cbn [Nat.eqb andb]. rewrite Ms.
  unfold wrap, modulus, max_int. destruct s; cbn [sign_number Nat.eqb andb]; [|reflexivity].
  destruct (Z.leb_spec (2 ^ (Z.of_nat (S w') - 1)) (z mod 2 ^ Z.of_nat (S w'))),
    (Z.ltb_spec (2 ^ (Z.of_nat (S w') - 1) - 1) (z mod 2 ^ Z.of_nat (S w'))); cbn [andb]; first [reflexivity | lia].
Qed.
Lemma twrap_wide : forall w s z, int_ok w = true -> fits_wide (twrap w s z).
Proof.
  intros w s z H. unfold int_ok in H. apply andb_prop in H as [H1 H2]. apply Nat.leb_le in H1, H2.
  pose proof (Z.pow_le_mono_r 2 (Z.of_nat w) 64 ltac:(lia) ltac:(lia)).
  pose proof (Z.pow_pos_nonneg 2 (Z.of_nat w - 1) ltac:(lia) ltac:(lia)).
  assert (P : (2 ^ Z.of_nat w = 2 * 2 ^ (Z.of_nat w - 1))%Z) by (rewrite <- Z.pow_succ_r by lia; f_equal; lia).
  unfold twrap. destruct w as [|w']; [lia|]. unfold wrap, modulus, max_int.
  pose proof (Z.mod_pos_bound z (2 ^ Z.of_nat (S w')) ltac:(lia)).
  unfold fits_wide. numerals. destruct s; cbn [andb]; [destruct (Z.ltb _ _)|]; lia.
Qed.
Lemma representable_twrap : forall w s z, representable w (sign_number s) z = true -> twrap w s z = z.
Proof.
  intros w s z H. unfold representable, unbounded in H. destruct w as [|w']; [reflexivity|].
  cbn [Nat.eqb andb] in H. rewrite machine_signed in H.
  destruct (int_ok (S w')) eqn:Ok; [|discriminate]. cbn [andb] in H. apply andb_prop in H as [L U].
  apply Z.leb_le in L, U. unfold lowest_value, highest_value in L, U. rewrite machine_signed, Ok in L, U.
  unfold int_ok in Ok. apply andb_prop in Ok as [H1 H2]. apply Nat.leb_le in H1, H2.
  pose proof (Z.pow_pos_nonneg 2 (Z.of_nat (S w') - 1) ltac:(lia) ltac:(lia)).
  assert (P : (2 ^ Z.of_nat (S w') = 2 * 2 ^ (Z.of_nat (S w') - 1))%Z) by (rewrite <- Z.pow_succ_r by lia; f_equal; lia).
  unfold twrap, wrap, modulus, max_int. destruct s; cbn [sign_number Nat.eqb andb] in *.
  - destruct (Z.leb_spec 0 z).
    + rewrite Z.mod_small by lia. destruct (Z.ltb_spec (2 ^ (Z.of_nat (S w') - 1) - 1) z); cbn [andb]; lia.
    + rewrite <- (Z.mod_unique_pos z (2 ^ Z.of_nat (S w')) (-1) (z + 2 ^ Z.of_nat (S w'))) by lia.
      destruct (Z.ltb_spec (2 ^ (Z.of_nat (S w') - 1) - 1) (z + 2 ^ Z.of_nat (S w'))); cbn [andb]; lia.
  - rewrite Z.mod_small by lia. reflexivity.
Qed.
Lemma supported_twrap : forall w s z, representable w (sign_number s) z = true -> int_ty_ok w s = true.
Proof.
  intros w s z H. unfold representable in H. rewrite <- supported_signed. unfold supported_int.
  destruct (unbounded w (sign_number s)); [apply orb_true_r|]. apply andb_prop in H as [H _]. apply andb_prop in H as [H _].
  rewrite H. reflexivity.
Qed.

(* The order of fadd's and fmul's operands. *)
Lemma tlt_reverse : forall a b, tlt b a = match tcmp a b with Gt => true | _ => false end.
Proof. intros a b. unfold tlt. rewrite (term_compare_reverse b a). destruct (tcmp a b); reflexivity. Qed.

(* A vector of words. *)
Fixpoint words (vs : list value) : option (list Z) :=
  match vs with
  | [] => Some []
  | VInt (KU b) z :: rest => if Z.eqb b 64 then option_map (cons z) (words rest) else None
  | _ => None
  end.
Lemma words_map : forall vs xs, words vs = Some xs -> vs = map (VInt (KU 64)) xs.
Proof.
  induction vs as [|v vs IH]; intros xs H; cbn [words] in H.
  - injection H as <-. reflexivity.
  - destruct v; try discriminate H. destruct k; try discriminate H.
    destruct (Z.eqb_spec bits 64) as [->|]; [|discriminate H].
    destruct (words vs) as [ys|] eqn:W; [|discriminate H]. cbn [option_map] in H. injection H as <-.
    rewrite (IH ys eq_refl). reflexivity.
Qed.

Lemma float_arity_positive : forall o, 1 <= float_arity (fop_number o) <= 2.
Proof. intros []; cbn; lia. Qed.
Lemma float_arity_bound : forall o, float_arity o <= 2.
Proof. intros o. unfold float_arity. destruct (_ || _); [lia|]. destruct (_ || _); lia. Qed.


(* The literal operand of a format: its bits, nothing for an operand that is
   not a literal, or an error. *)
Definition operand_read (t : term) (F : fmt) (r : rv) : Prop :=
  (r = RVal (VExp (ROpt (RInt (KU 64))) (RClass C_CoreError) true (VOpt (RInt (KU 64)) None)) /\ flit_bits t = None) \/
  (exists x, t = FLit F x /\ canonical F x /\
     r = RVal (VExp (ROpt (RInt (KU 64))) (RClass C_CoreError) true (VOpt (RInt (KU 64)) (Some (VInt (KU 64) x))))) \/
  (exists e, r = RVal (VExp (ROpt (RInt (KU 64))) (RClass C_CoreError) false e) /\ core_error e).

(* A value FloatKernel.v computes, under a name that no tactic evaluates. *)
Definition computed (z e : Z) : Prop := z = e.
Definition word_result (e : Z) (r : rv) : Prop := exists z, r = RVal (V_result z) /\ fits_word z /\ computed z e.
Definition wide_result (e : Z) (r : rv) : Prop :=
  exists z, r = RVal (VOpt (RInt (KI 128)) (Some (V_wide z))) /\ fits_wide z /\ computed z e.
Ltac uncomputed := repeat match goal with N : computed ?z _ |- _ => unfold computed in N; subst z end.

(* A comparison and a class as FloatKernel.v decides them, named likewise. *)
Definition decided {A} (c e : A) : Prop := c = e.
Definition order_result (e : option comparison) (r : rv) : Prop :=
  exists c, r = RVal (VOpt ROrder (option_map VOrder c)) /\ decided c e.
Definition class_result (e : FloatKernel.kclass) (r : rv) : Prop :=
  exists k, r = RVal (VEnum E_KClass (kclass_number k)) /\ decided k e.
Definition bool_result (e : bool) (r : rv) : Prop := exists c, r = RVal (VBool c) /\ decided c e.
(* A term, named likewise: fold's value is computed by FloatKernel.v. *)
Definition term_result (e : term) (r : rv) : Prop :=
  exists u, r = RVal (VExp (RClass C_Term) (RClass C_CoreError) true (enc_of_term u)) /\ decided u e.
Ltac undecided := repeat match goal with N : decided _ _ |- _ => unfold decided in N; rewrite <- N; clear N end.


(* ------------------------------------------------------------------------ *)
(* What float_terms.cpp calls, with the values FloatKernel.v computes under
   names: floating.cpp, literal_integer and compare of arithmetic.cpp, and the
   descriptions in error messages. The specifications they come from are not
   exported here, so that a proof finds these.                              *)

Lemma canonicalb_spec : forall refuse a b F x M n,
  below n M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> (0 <= x < 2 ^ 64)%Z ->
  pure (kernel refuse (floating "floating::canonicalb") [a; b]) M n
    (bool_result (FloatEncode.canonicalb (fformat F) x)) nothing.
Proof. intros. eapply pure_weaken; [eapply NativeKernelFloatingFields.canonicalb_spec; eassumption | | auto]. intros r Y; unfold yields in Y; subst r; eexists; split; reflexivity. Qed.
Lemma classify_spec : forall refuse a b F x M n,
  below n M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> (0 <= x < 2 ^ 64)%Z ->
  pure (kernel refuse (floating "floating::classify") [a; b]) M n
    (class_result (FloatKernel.classify (fformat F) x)) nothing.
Proof. intros. eapply pure_weaken; [eapply NativeKernelFloatingFields.classify_spec; eassumption | | auto]. intros r Y; unfold yields in Y; subst r; eexists; split; reflexivity. Qed.
(* The values FloatKernel.v computes, named; their operands are canonical. *)
Ltac named_word ok word :=
  intros; eapply pure_weaken; [eapply ok; eauto using canonical_word, canonical_operand | | auto];
  intros r Y; unfold yields in Y; subst r; eexists; split; [reflexivity | split; [apply word; assumption | reflexivity]].
Lemma kadd_spec : forall refuse a b c F x y M n,
  below n M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> gives M c (VInt (KU 64) y) ->
  canonical F x -> canonical F y ->
  pure (kernel refuse (floating "floating::kadd") [a; b; c]) M n (word_result (FloatKernel.kadd (fformat F) x y)) nothing.
Proof. named_word NativeKernelFloatingArithmetic.kadd_spec kadd_word. Qed.
Lemma ksub_spec : forall refuse a b c F x y M n,
  below n M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> gives M c (VInt (KU 64) y) ->
  canonical F x -> canonical F y ->
  pure (kernel refuse (floating "floating::ksub") [a; b; c]) M n (word_result (FloatKernel.ksub (fformat F) x y)) nothing.
Proof. named_word NativeKernelFloatingArithmetic.ksub_spec ksub_word. Qed.
Lemma kmul_spec : forall refuse a b c F x y M n,
  below n M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> gives M c (VInt (KU 64) y) ->
  canonical F x -> canonical F y ->
  pure (kernel refuse (floating "floating::kmul") [a; b; c]) M n (word_result (FloatKernel.kmul (fformat F) x y)) nothing.
Proof. named_word NativeKernelFloatingArithmetic.kmul_spec kmul_word. Qed.
Lemma kdiv_spec : forall refuse a b c F x y M n,
  below n M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> gives M c (VInt (KU 64) y) ->
  canonical F x -> canonical F y ->
  pure (kernel refuse (floating "floating::kdiv") [a; b; c]) M n (word_result (FloatKernel.kdiv (fformat F) x y)) only_allocation.
Proof. named_word NativeKernelFloatingArithmetic.kdiv_spec kdiv_word. Qed.
Lemma kneg_spec : forall refuse a b F x M n,
  below n M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> canonical F x ->
  pure (kernel refuse (floating "floating::kneg") [a; b]) M n (word_result (FloatKernel.kneg (fformat F) x)) nothing.
Proof. named_word NativeKernelFloatingArithmetic.kneg_spec kneg_word. Qed.
Lemma kof_int_spec : forall refuse a b F z M n,
  below n M -> gives M a (V_fmt F) -> gives M b (V_wide z) -> fits_wide z ->
  pure (kernel refuse (floating "floating::kof_int") [a; b]) M n (word_result (FloatKernel.kof_int (fformat F) z)) nothing.
Proof.
  intros. eapply pure_weaken; [eapply NativeKernelFloating.kof_int_spec; eassumption | | auto].
  intros r Y; unfold yields in Y; subst r; eexists; split; [reflexivity | split; [apply kof_int_word | reflexivity]].
Qed.
Lemma kconvert_spec : forall refuse a b c G F x M n,
  below n M -> gives M a (V_fmt G) -> gives M b (V_fmt F) -> gives M c (VInt (KU 64) x) -> canonical G x ->
  pure (kernel refuse (floating "floating::kconvert") [a; b; c]) M n
    (word_result (FloatKernel.kconvert (fformat G) (fformat F) x)) nothing.
Proof. named_word NativeKernelFloating.kconvert_spec kconvert_word. Qed.
Lemma kcompare_spec : forall refuse a b c F x y M n,
  below n M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> gives M c (VInt (KU 64) y) ->
  (0 <= x < 2 ^ 64)%Z -> (0 <= y < 2 ^ 64)%Z ->
  pure (kernel refuse (floating "floating::kcompare") [a; b; c]) M n
    (order_result (FloatKernel.kcompare (fformat F) x y)) nothing.
Proof. intros. eapply pure_weaken; [eapply NativeKernelFloating.kcompare_spec; eassumption | | auto]. intros r Y; unfold yields in Y; subst r; eexists; split; reflexivity. Qed.
Lemma ksignbit_spec : forall refuse a b F x M n,
  below n M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> (0 <= x < 2 ^ 64)%Z ->
  pure (kernel refuse (floating "floating::ksignbit") [a; b]) M n
    (yields (VBool (FloatKernel.ksignbit (fformat F) x))) nothing.
Proof. exact NativeKernelFloating.ksignbit_spec. Qed.
Lemma int_ok_width : forall w, int_ok w = true -> fits_width w.
Proof. intros w H. unfold int_ok in H. apply andb_prop in H as [_ H]. apply Nat.leb_le in H. unfold fits_width. lia. Qed.
Lemma ktrunc_wrap_spec : forall refuse a b c F x w s M n,
  below n M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> gives M c (enc_int w (sign_number s)) ->
  int_ok w = true -> canonical F x ->
  pure (kernel refuse (floating "floating::ktrunc_wrap") [a; b; c]) M n
    (wide_result (twrap w s (FloatKernel.ktrunc (fformat F) x))) only_allocation.
Proof.
  intros. eapply pure_weaken; [eapply NativeKernelFloating.ktrunc_wrap_spec; eauto using canonical_word, int_ok_width | | auto].
  intros r Y; unfold yields in Y; subst r. rewrite machine_signed, H3, (wrapped_twrap w s _ H3).
  eexists; split; [reflexivity | split; [apply twrap_wide; assumption | reflexivity]].
Qed.
Lemma describe_operation_spec : forall refuse a o M n, below n M -> gives M a (VEnum E_FloatOp (Z.of_nat o)) -> fits_byte o ->
  pure (kernel refuse (terms "describe" 1) [a]) M n some_text only_allocation.
Proof. intros. eapply NativeKernelDescriptions.describe_float_primitive_spec; eauto. Qed.
Lemma describe_term_spec : forall refuse a t M n, below n M -> gives M a (enc_of_term t) -> term_fits t ->
  pure (kernel refuse (terms "describe" 2) [a]) M n some_text only_allocation.
Proof. intros. eapply NativeKernelDescriptions.describe_tree_spec; eauto. Qed.
Lemma describe_bits_spec : forall refuse a z M n, below n M -> gives M a (VInt (KU 64) z) -> fits_word z ->
  pure (kernel refuse (terms "describe_float_bits" 0) [a]) M n some_text only_allocation.
Proof. intros. eapply NativeKernelDescriptions.describe_float_bits_spec; eauto. Qed.
Lemma describe_format_spec : forall refuse a k M n, below n M -> gives M a (VEnum E_FloatFormat (Z.of_nat k)) ->
  pure (kernel refuse (types "describe" 2) [a]) M n some_text only_allocation.
Proof. intros. eapply pure_weaken; [eapply NativeKernelDescriptions.describe_format_spec; eauto | | auto]. intros r Y; unfold yields in Y; subst r; eexists; reflexivity. Qed.
Lemma describe_type_spec : forall refuse a T M n, below n M -> gives M a (enc_ty T) -> ty_fits T ->
  pure (kernel refuse (types "describe" 3) [a]) M n some_text only_allocation.
Proof. intros. eapply pure_weaken; [eapply NativeKernelDescriptions.describe_type_spec; eauto | | auto]. intros r Y; unfold yields in Y; subst r; eexists; reflexivity. Qed.
Lemma literal_integer_spec : forall refuse a w s v M n,
  below n M -> gives M a (VObj C_Literal [(F_type, enc_int w (sign_number s)); (F_value, V_wide v)]) ->
  int_ty_ok w s = true -> fits_width w -> fits_wide v ->
  pure (kernel refuse (arithmetic "literal_integer" 0) [a]) M n (yields (V_wide (twrap w s v))) only_allocation.
Proof. exact NativeKernelRing.literal_integer_spec. Qed.
Lemma compare_spec : forall refuse a b t u M n,
  below n M -> gives M a (enc_of_term t) -> gives M b (enc_of_term u) -> term_fits t -> term_fits u ->
  pure (kernel refuse (arithmetic "compare" 0) [a; b]) M n (yields (VOrder (tcmp t u))) only_allocation.
Proof. exact (NativeKernelComparison.compare_refines_proof NativeKernelDescriptions.describe_type_spec). Qed.
#[export] Hint Resolve canonicalb_spec classify_spec kadd_spec ksub_spec kmul_spec kdiv_spec kneg_spec kof_int_spec
  kconvert_spec kcompare_spec ksignbit_spec ktrunc_wrap_spec describe_operation_spec describe_term_spec describe_bits_spec
  describe_format_spec describe_type_spec literal_integer_spec compare_spec : kernel_specs.
