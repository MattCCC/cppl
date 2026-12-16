(* kernel/src/float_terms.cpp run from its source: the type of a float literal
   and of a float primitive is Typing.type_of's, and normalize_float_primitive
   is Normalize.nfprim. The values are FloatKernel.v's, which floating.cpp
   computes; its statements, and those of the functions that describe objects
   in error messages, are hypotheses here. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require FloatRound FloatEncode FloatOps FloatKernel.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelTerms NativeKernelFacts NativeTermOrder.
From CppL Require NativeKernelArithmetic.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

Abbreviation here name nth := ltac:(function_number "kernel/src/float_terms.cpp" name nth) (only parsing).
Abbreviation floating name := ltac:(function_number "kernel/src/floating.cpp" name 0%nat) (only parsing).
Abbreviation terms name nth := ltac:(function_number "kernel/src/term.cpp" name nth) (only parsing).
Abbreviation types name nth := ltac:(function_number "kernel/src/types.cpp" name nth) (only parsing).
Abbreviation arithmetic name nth := ltac:(function_number "kernel/src/arithmetic.cpp" name nth) (only parsing).
Abbreviation E_KClass := ltac:(kernel_symbol "floating::KClass") (only parsing).
Abbreviation V_result z := (VOpt (RInt (KU 64)) (Some (VInt (KU 64) z))) (only parsing).
Definition kclass_number (k : FloatKernel.kclass) : Z :=
  match k with FloatKernel.CNaN => 0%Z | FloatKernel.CInf => 1%Z | FloatKernel.CZero => 2%Z | FloatKernel.CFin => 3%Z end.

(* ------------------------------------------------------------------------ *)
(* What this file takes: floating.cpp computes FloatKernel.v ...             *)

Definition canonicalb_refines : Prop := forall refuse fuel a b F x M n,
  below n M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> (0 <= x < 2 ^ 64)%Z ->
  pure (kernel refuse fuel (floating "floating::canonicalb") [a; b]) M n
    (yields (VBool (FloatEncode.canonicalb (fformat F) x))) nothing.
Definition classify_refines : Prop := forall refuse fuel a b F x M n,
  below n M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> (0 <= x < 2 ^ 64)%Z ->
  pure (kernel refuse fuel (floating "floating::classify") [a; b]) M n
    (yields (VEnum E_KClass (kclass_number (FloatKernel.classify (fformat F) x)))) nothing.
Definition kadd_refines : Prop := forall refuse fuel a b c F x y M n,
  below n M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> gives M c (VInt (KU 64) y) ->
  (0 <= x < 2 ^ 64)%Z -> (0 <= y < 2 ^ 64)%Z ->
  pure (kernel refuse fuel (floating "floating::kadd") [a; b; c]) M n
    (yields (V_result (FloatKernel.kadd (fformat F) x y))) nothing.
Definition ksub_refines : Prop := forall refuse fuel a b c F x y M n,
  below n M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> gives M c (VInt (KU 64) y) ->
  (0 <= x < 2 ^ 64)%Z -> (0 <= y < 2 * FloatEncode.span (fformat F))%Z ->
  pure (kernel refuse fuel (floating "floating::ksub") [a; b; c]) M n
    (yields (V_result (FloatKernel.ksub (fformat F) x y))) nothing.
Definition kmul_refines : Prop := forall refuse fuel a b c F x y M n,
  below n M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> gives M c (VInt (KU 64) y) ->
  (0 <= x < 2 ^ 64)%Z -> (0 <= y < 2 ^ 64)%Z ->
  pure (kernel refuse fuel (floating "floating::kmul") [a; b; c]) M n
    (yields (V_result (FloatKernel.kmul (fformat F) x y))) nothing.
Definition kdiv_refines : Prop := forall refuse fuel a b c F x y M n,
  below n M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> gives M c (VInt (KU 64) y) ->
  (0 <= x < 2 ^ 64)%Z -> (0 <= y < 2 ^ 64)%Z ->
  pure (kernel refuse fuel (floating "floating::kdiv") [a; b; c]) M n
    (yields (V_result (FloatKernel.kdiv (fformat F) x y))) nothing.
Definition kneg_refines : Prop := forall refuse fuel a b F x M n,
  below n M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> (0 <= x < 2 * FloatEncode.span (fformat F))%Z ->
  pure (kernel refuse fuel (floating "floating::kneg") [a; b]) M n
    (yields (V_result (FloatKernel.kneg (fformat F) x))) nothing.
Definition kof_int_refines : Prop := forall refuse fuel a b F z M n,
  below n M -> gives M a (V_fmt F) -> gives M b (V_wide z) -> fits_wide z ->
  pure (kernel refuse fuel (floating "floating::kof_int") [a; b]) M n
    (yields (V_result (FloatKernel.kof_int (fformat F) z))) nothing.
Definition kconvert_refines : Prop := forall refuse fuel a b c G F x M n,
  below n M -> gives M a (V_fmt G) -> gives M b (V_fmt F) -> gives M c (VInt (KU 64) x) -> (0 <= x < 2 ^ 64)%Z ->
  pure (kernel refuse fuel (floating "floating::kconvert") [a; b; c]) M n
    (yields (V_result (FloatKernel.kconvert (fformat G) (fformat F) x))) nothing.
Definition kcompare_refines : Prop := forall refuse fuel a b c F x y M n,
  below n M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> gives M c (VInt (KU 64) y) ->
  (0 <= x < 2 ^ 64)%Z -> (0 <= y < 2 ^ 64)%Z ->
  pure (kernel refuse fuel (floating "floating::kcompare") [a; b; c]) M n
    (yields (VOpt ROrder (option_map VOrder (FloatKernel.kcompare (fformat F) x y)))) nothing.
Definition ksignbit_refines : Prop := forall refuse fuel a b F x M n,
  below n M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> (0 <= x < 2 ^ 64)%Z ->
  pure (kernel refuse fuel (floating "floating::ksignbit") [a; b]) M n
    (yields (VBool (FloatKernel.ksignbit (fformat F) x))) nothing.
Definition ktrunc_wrap_refines : Prop := forall refuse fuel a b c F x w s M n,
  below n M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> gives M c (enc_int w s) -> fits_width w ->
  (0 <= x < 2 ^ 64)%Z ->
  pure (kernel refuse fuel (floating "floating::ktrunc_wrap") [a; b; c]) M n
    (yields (VOpt (RInt (KI 128))
       (if machine w s then Some (V_wide (wrapped w s (FloatKernel.ktrunc (fformat F) x))) else None))) nothing.

(* ... the functions that describe an operation, a term, the bits of a
   literal, a format and a type give a text ... *)
Definition describe_operation_refines : Prop := describes (terms "describe" 1) (fun z => VEnum E_FloatOp z) (fun _ => True).
Definition describe_term_refines : Prop := describes (terms "describe" 2) enc_of_term term_fits.
Definition describe_bits_refines : Prop := describes (terms "describe_float_bits" 0) (fun z => VInt (KU 64) z) (fun _ => True).
Definition describe_format_refines : Prop := describes (types "describe" 2) (fun z => VEnum E_FloatFormat z) (fun _ => True).
(* ... in one statement, for the reason float_kernel_refines gives. *)
Definition descriptions_refine : Prop :=
  describe_operation_refines /\ describe_term_refines /\ describe_bits_refines /\ describe_format_refines /\
  describe_type_refines.

(* ------------------------------------------------------------------------ *)
(* The model's values.                                                       *)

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

(* ------------------------------------------------------------------------ *)
(* Steps of this file's proofs.                                              *)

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

(* An operation whose arity the run has compared, by its number: those of
   another arity are excluded. *)
Ltac arity_excluded :=
  exfalso; match goal with D : context [float_arity ?k] |- _ =>
    let v := eval vm_compute in (float_arity k) in change (float_arity k) with v in D; lia end.
(* A test the run stops at: the facts it is decided by. Only the test is
   searched, never the whole program. *)
Ltac decide_test c :=
  first
    [ match c with context [float_arity ?o] =>
        let k := eval vm_compute in (float_arity o) in lazymatch k with O => idtac | S _ => idtac end;
        change (float_arity o) with k end
    | match c with context [machine ?w (sign_number ?s)] => rewrite (machine_signed w s) end
    | match c with context [supported_int ?w (sign_number ?s)] => rewrite (supported_signed w s) end
    | match c with context [int_ok ?w] => match goal with K : int_ok w = true |- _ => rewrite K end end
    | match c with context [admit_native_type ?x] =>
        match goal with K : admit_native_type x = _ |- _ => rewrite K end end
    | match c with context [tcmp ?x ?y] => match goal with K : tcmp x y = _ |- _ => rewrite K end end
    | match c with context [tcmp ?x ?y] => let K := fresh "K" in destruct (tcmp x y) eqn:K end
    | match c with context [match ?x with _ => _ end] => is_var x; destruct x end ].

(* The elements of a span as the loop over it reads them. *)
Ltac element_facts :=
  lazymatch goal with
  | |- wp (for_each ?ps _) _ _ _ =>
      let rec go ps :=
        lazymatch ps with
        | nil => idtac
        | cons (Place ?r ?v (?pth ++ [PIdx ?k])) ?rest =>
            match goal with
            | Lc : lookup (root ?sp) ?M = Some ?c, Cc : current ?sp ?c = true,
              Pc : path_get (path ?sp) (contents ?c) = Some (VVec ?t (window ?bf ?vs ?af)) |- _ =>
                let H := fresh "Fe" in
                first [ assert (H : fetch M (Place r v (pth ++ [PIdx k])) = Some (nth 0 vs VUnit))
                          by (eapply (fetch_window M sp c t bf vs af 0); [exact Lc | exact Cc | exact Pc | reflexivity | lia])
                      | assert (H : fetch M (Place r v (pth ++ [PIdx k])) = Some (nth 1 vs VUnit))
                          by (eapply (fetch_window M sp c t bf vs af 1); [exact Lc | exact Cc | exact Pc | reflexivity | lia]) ];
                cbn [nth map] in H
            end; go rest
        end in
      go ps
  end.
Ltac span_loop :=
  lazymatch goal with |- wp (for_each ?ps ?body) ?Q ?E ?s =>
    let ps' := eval cbn [map seq] in ps in change (wp (for_each ps' body) Q E s); element_facts; cbn [for_each];
    (* The span's storage is older than the cells the loop allocates. *)
    match goal with Lc : lookup (root ?sp) ?M = Some _, Bn : below ?n ?M |- _ => pose proof (Bn _ _ Lc) end end.

Ltac cell_fact M k :=
  lazymatch goal with _ : fetch M (at_cell k) = Some _ |- _ => fail | _ => idtac end;
  match M with context [(k, {| generation := _; contents := ?v |})] =>
    let F := fresh "Fk" in assert (F : fetch M (at_cell k) = Some v) by fetch_tac end.
(* The same for an element of a cell, by its path. *)
Ltac place_fact M b :=
  lazymatch goal with _ : fetch M b = Some _ |- _ => fail | _ => idtac end;
  let k := eval cbn [root] in (root b) in let q := eval cbn [path] in (path b) in
  match M with context [(k, {| generation := _; contents := ?v |})] =>
    let w := eval cbn [path_get step_get field_get nth_error Z.to_nat app Pos.eqb] in (path_get q v) in
    lazymatch w with Some ?x => let F := fresh "Fk" in assert (F : fetch M b = Some x) by fetch_tac end end.
(* A type that does not live in the operand vector, which the call moves: the move
   leaves it behind, and reading it is undefined. *)
Definition apart (b : rv) (p : nat) : Prop := forall q, b = RLoc q -> root q <> p.
Lemma fetch_update_apart : forall p c N q, root q <> p -> fetch (update p c N) q = fetch N q.
Proof.
  intros p c N q R. unfold fetch. induction N as [|[x e] N IH]; cbn [update lookup]; [reflexivity|].
  destruct (Nat.eqb_spec p x) as [<-|D]; cbn [lookup]; [destruct (Nat.eqb_spec (root q) p); [contradiction | reflexivity] | ].
  destruct (Nat.eqb (root q) x); [reflexivity | exact IH].
Qed.
Ltac term_extra :=
  match goal with
  | Ap : apart (RLoc ?q) ?p, A : fetch ?N ?q = Some _, B : below ?n ?N |- wp (peek ?q) _ _ (State ?M _) =>
      match M with context [update p ?c N] =>
        pose proof (eq_trans (fetch_update_apart p c N q (Ap q eq_refl)) A);
        assert (below n (update p c N)) by (apply below_update; exact B); clear A end
  | H : term_fits (_ _) |- _ => progress cbn [term_fits every] in H; try (destruct H as [? H])
  | Y : some_text ?r |- _ => is_var r; let s := fresh "text" in destruct Y as [s Y]; subst r
  | Y : operand_read ?t _ ?r |- _ =>
      is_var r; unfold operand_read in Y;
      let Nt := fresh "Nt" in let x := fresh "x" in let Et := fresh "Et" in let Cx := fresh "Cx" in
      let e := fresh "e" in let k := fresh "k" in let s := fresh "text" in let K := fresh "K" in let Ee := fresh "Ee" in
      destruct Y as [[Y Nt] | [(x & Et & Cx & Y) | (e & Y & (k & s & K & Ee))]]; subst r;
      [ try (cbn [flit_bits] in Nt; discriminate Nt)
      | first [subst t | injection Et; intros ? ?; subst x]; pose proof (canonical_operand _ _ Cx); pose proof (canonical_word _ _ Cx)
      | subst e ]
  | Y : word_result _ ?r |- _ =>
      is_var r; let z := fresh "z" in let Wz := fresh "Wz" in let Nz := fresh "Nz" in
      destruct Y as (z & Y & Wz & Nz); subst r; unfold fits_word in Wz
  | Y : wide_result _ ?r |- _ =>
      is_var r; let z := fresh "z" in let Wz := fresh "Wz" in let Nz := fresh "Nz" in
      destruct Y as (z & Y & Wz & Nz); subst r; unfold fits_wide in Wz
  | Y : order_result _ ?r |- _ =>
      is_var r; let c := fresh "c" in let Nc := fresh "Nc" in destruct Y as (c & Y & Nc); subst r; destruct c as [[| |]|]
  | Y : class_result _ ?r |- _ =>
      is_var r; let k := fresh "k" in let Nk := fresh "Nk" in destruct Y as (k & Y & Nk); subst r; destruct k
  | Y : term_result _ ?r |- _ =>
      is_var r; let u := fresh "u" in let Nu := fresh "Nu" in destruct Y as (u & Y & Nu); subst r
  | Y : bool_result _ ?r |- _ =>
      is_var r; let c := fresh "c" in let Nc := fresh "Nc" in destruct Y as (c & Y & Nc); subst r; destruct c
  | H : _ /\ _ |- _ => destruct H
  | H : every _ (_ :: _) |- _ => cbn [every term_fits ty_fits] in H
  | |- wp (if ?c then _ else _) _ _ _ => decide_test c
  | |- wp (for_each (map _ (seq (List.length _) _)) _) _ _ _ => span_loop
  | |- (0 <= Z.of_nat (float_arity ?o) <= _)%Z => pose proof (float_arity_bound o); lia
  | |- (0 <= Z.of_nat ?k <= _)%Z =>
      lazymatch k with context [List.length _] => idtac end;
      unfold fits_size in *; cbn [List.length] in *; rewrite ?length_map in *; numerals; lia
  | |- wp (switch (VEnum _ (Z.of_nat ?o)) _) _ _ _ => is_var o; enumerate o 16 idtac ltac:(idtac); try arity_excluded
  (* An object in a cell of the frame that a specification reads, or a part
     of it: what the cell holds now. *)
  | |- wp (kernel _ _ _ ?args) _ _ (State ?M _) => match args with context [RLoc (at_cell ?k)] => cell_fact M k end
  | |- wp (kernel _ _ _ ?args) _ _ (State ?M _) =>
      match args with context [RLoc ?p] => let b := base_place p in lazymatch b with Place _ _ _ => place_fact M b end end
  | |- wp (part ?p _) _ _ (State ?M _) =>
      let b := base_place p in lazymatch b with at_cell ?k => cell_fact M k | Place _ _ _ => place_fact M b end
  end.
Ltac term_step := first [term_extra | fact_extra | copy_once | step].
Ltac term_run := repeat (repeat term_step; try (split_if; try excluded)).

(* Bounds the floating statements ask for. *)
Ltac operand_ranges :=
  repeat match goal with
  | H : canonical ?F ?x |- _ =>
      lazymatch goal with _ : (0 <= x < 2 * FloatEncode.span _)%Z |- _ => fail | _ => idtac end;
      pose proof (canonical_operand F x H); pose proof (canonical_word F x H)
  end.
#[local] Hint Extern 2 ((0 <= _ < _)%Z) => first [assumption | numerals; lia] : kernel_specs.
#[local] Hint Extern 1 (fits_type (encode_native_type _)) => apply ty_fits_iff; fits_tac : kernel_specs.
#[local] Hint Resolve is_supported_type_spec : kernel_specs.

Ltac failed := leave; right; eexists; split; [reflexivity|]; do 2 eexists; split; [|reflexivity]; lia.

(* ------------------------------------------------------------------------ *)
(* The local functions.                                                      *)

(* The functions whose values the proofs keep named, in one statement: as
   separate hypotheses the search would take them over the named forms. *)
Definition float_kernel_refines : Prop :=
  canonicalb_refines /\ classify_refines /\ kadd_refines /\ ksub_refines /\ kmul_refines /\ kdiv_refines /\ kneg_refines /\
  kof_int_refines /\ kconvert_refines /\ kcompare_refines /\ ktrunc_wrap_refines.

Section Terms.
Hypothesis kernel_ok : float_kernel_refines.
Hypothesis ksignbit_ok : ksignbit_refines.
Hypothesis descriptions_ok : descriptions_refine.

Ltac description_part := destruct descriptions_ok as (? & ? & ? & ? & ?); assumption.
Local Lemma describe_operation_ok : describe_operation_refines. Proof. description_part. Qed.
Local Lemma describe_term_ok : describe_term_refines. Proof. description_part. Qed.
Local Lemma describe_bits_ok : describe_bits_refines. Proof. description_part. Qed.
Local Lemma describe_format_ok : describe_format_refines. Proof. description_part. Qed.
Local Lemma describe_type_ok : describe_type_refines. Proof. description_part. Qed.

Ltac kernel_part := destruct kernel_ok as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ?); assumption.
Local Lemma canonicalb_ok : canonicalb_refines. Proof. kernel_part. Qed.
Local Lemma classify_ok : classify_refines. Proof. kernel_part. Qed.
Local Lemma kadd_ok : kadd_refines. Proof. kernel_part. Qed.
Local Lemma ksub_ok : ksub_refines. Proof. kernel_part. Qed.
Local Lemma kmul_ok : kmul_refines. Proof. kernel_part. Qed.
Local Lemma kdiv_ok : kdiv_refines. Proof. kernel_part. Qed.
Local Lemma kneg_ok : kneg_refines. Proof. kernel_part. Qed.
Local Lemma kof_int_ok : kof_int_refines. Proof. kernel_part. Qed.
Local Lemma kconvert_ok : kconvert_refines. Proof. kernel_part. Qed.
Local Lemma kcompare_ok : kcompare_refines. Proof. kernel_part. Qed.
Local Lemma ktrunc_wrap_ok : ktrunc_wrap_refines. Proof. kernel_part. Qed.

Local Lemma canonicalb_spec : forall refuse fuel a b F x M n,
  below n M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> (0 <= x < 2 ^ 64)%Z ->
  pure (kernel refuse fuel (floating "floating::canonicalb") [a; b]) M n
    (bool_result (FloatEncode.canonicalb (fformat F) x)) nothing.
Proof. intros. eapply pure_weaken; [eapply canonicalb_ok; eassumption | | auto]. intros r Y; unfold yields in Y; subst r; eexists; split; reflexivity. Qed.
Local Lemma classify_spec : forall refuse fuel a b F x M n,
  below n M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> (0 <= x < 2 ^ 64)%Z ->
  pure (kernel refuse fuel (floating "floating::classify") [a; b]) M n
    (class_result (FloatKernel.classify (fformat F) x)) nothing.
Proof. intros. eapply pure_weaken; [eapply classify_ok; eassumption | | auto]. intros r Y; unfold yields in Y; subst r; eexists; split; reflexivity. Qed.
(* The values FloatKernel.v computes, named; their operands are canonical. *)
Ltac named_word ok word :=
  intros; eapply pure_weaken; [eapply ok; eauto using canonical_word, canonical_operand | | auto];
  intros r Y; unfold yields in Y; subst r; eexists; split; [reflexivity | split; [apply word; assumption | reflexivity]].
Local Lemma kadd_spec : forall refuse fuel a b c F x y M n,
  below n M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> gives M c (VInt (KU 64) y) ->
  canonical F x -> canonical F y ->
  pure (kernel refuse fuel (floating "floating::kadd") [a; b; c]) M n (word_result (FloatKernel.kadd (fformat F) x y)) nothing.
Proof. named_word kadd_ok kadd_word. Qed.
Local Lemma ksub_spec : forall refuse fuel a b c F x y M n,
  below n M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> gives M c (VInt (KU 64) y) ->
  canonical F x -> canonical F y ->
  pure (kernel refuse fuel (floating "floating::ksub") [a; b; c]) M n (word_result (FloatKernel.ksub (fformat F) x y)) nothing.
Proof. named_word ksub_ok ksub_word. Qed.
Local Lemma kmul_spec : forall refuse fuel a b c F x y M n,
  below n M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> gives M c (VInt (KU 64) y) ->
  canonical F x -> canonical F y ->
  pure (kernel refuse fuel (floating "floating::kmul") [a; b; c]) M n (word_result (FloatKernel.kmul (fformat F) x y)) nothing.
Proof. named_word kmul_ok kmul_word. Qed.
Local Lemma kdiv_spec : forall refuse fuel a b c F x y M n,
  below n M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> gives M c (VInt (KU 64) y) ->
  canonical F x -> canonical F y ->
  pure (kernel refuse fuel (floating "floating::kdiv") [a; b; c]) M n (word_result (FloatKernel.kdiv (fformat F) x y)) nothing.
Proof. named_word kdiv_ok kdiv_word. Qed.
Local Lemma kneg_spec : forall refuse fuel a b F x M n,
  below n M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> canonical F x ->
  pure (kernel refuse fuel (floating "floating::kneg") [a; b]) M n (word_result (FloatKernel.kneg (fformat F) x)) nothing.
Proof. named_word kneg_ok kneg_word. Qed.
Local Lemma kof_int_spec : forall refuse fuel a b F z M n,
  below n M -> gives M a (V_fmt F) -> gives M b (V_wide z) -> fits_wide z ->
  pure (kernel refuse fuel (floating "floating::kof_int") [a; b]) M n (word_result (FloatKernel.kof_int (fformat F) z)) nothing.
Proof.
  intros. eapply pure_weaken; [eapply kof_int_ok; eassumption | | auto].
  intros r Y; unfold yields in Y; subst r; eexists; split; [reflexivity | split; [apply kof_int_word | reflexivity]].
Qed.
Local Lemma kconvert_spec : forall refuse fuel a b c G F x M n,
  below n M -> gives M a (V_fmt G) -> gives M b (V_fmt F) -> gives M c (VInt (KU 64) x) -> canonical G x ->
  pure (kernel refuse fuel (floating "floating::kconvert") [a; b; c]) M n
    (word_result (FloatKernel.kconvert (fformat G) (fformat F) x)) nothing.
Proof. named_word kconvert_ok kconvert_word. Qed.
Local Lemma kcompare_spec : forall refuse fuel a b c F x y M n,
  below n M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> gives M c (VInt (KU 64) y) ->
  (0 <= x < 2 ^ 64)%Z -> (0 <= y < 2 ^ 64)%Z ->
  pure (kernel refuse fuel (floating "floating::kcompare") [a; b; c]) M n
    (order_result (FloatKernel.kcompare (fformat F) x y)) nothing.
Proof. intros. eapply pure_weaken; [eapply kcompare_ok; eassumption | | auto]. intros r Y; unfold yields in Y; subst r; eexists; split; reflexivity. Qed.
Local Lemma ksignbit_spec : forall refuse fuel a b F x M n,
  below n M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> (0 <= x < 2 ^ 64)%Z ->
  pure (kernel refuse fuel (floating "floating::ksignbit") [a; b]) M n
    (yields (VBool (FloatKernel.ksignbit (fformat F) x))) nothing.
Proof. exact ksignbit_ok. Qed.
Lemma int_ok_width : forall w, int_ok w = true -> fits_width w.
Proof. intros w H. unfold int_ok in H. apply andb_prop in H as [_ H]. apply Nat.leb_le in H. unfold fits_width. lia. Qed.
Local Lemma ktrunc_wrap_spec : forall refuse fuel a b c F x w s M n,
  below n M -> gives M a (V_fmt F) -> gives M b (VInt (KU 64) x) -> gives M c (enc_int w (sign_number s)) ->
  int_ok w = true -> canonical F x ->
  pure (kernel refuse fuel (floating "floating::ktrunc_wrap") [a; b; c]) M n
    (wide_result (twrap w s (FloatKernel.ktrunc (fformat F) x))) nothing.
Proof.
  intros. eapply pure_weaken; [eapply ktrunc_wrap_ok; eauto using canonical_word, int_ok_width | | auto].
  intros r Y; unfold yields in Y; subst r. rewrite machine_signed, H3, (wrapped_twrap w s _ H3).
  eexists; split; [reflexivity | split; [apply twrap_wide; assumption | reflexivity]].
Qed.
Local Lemma describe_operation_spec : forall refuse fuel a z M n, below n M -> gives M a (VEnum E_FloatOp z) ->
  pure (kernel refuse fuel (terms "describe" 1) [a]) M n some_text only_allocation.
Proof. intros. eapply describe_operation_ok; eauto. Qed.
Local Lemma describe_term_spec : forall refuse fuel a t M n, below n M -> gives M a (enc_of_term t) -> term_fits t ->
  pure (kernel refuse fuel (terms "describe" 2) [a]) M n some_text only_allocation.
Proof. intros. eapply describe_term_ok; eauto. Qed.
Local Lemma describe_bits_spec : forall refuse fuel a z M n, below n M -> gives M a (VInt (KU 64) z) ->
  pure (kernel refuse fuel (terms "describe_float_bits" 0) [a]) M n some_text only_allocation.
Proof. intros. eapply describe_bits_ok; eauto. Qed.
Local Lemma describe_format_spec : forall refuse fuel a z M n, below n M -> gives M a (VEnum E_FloatFormat z) ->
  pure (kernel refuse fuel (types "describe" 2) [a]) M n some_text only_allocation.
Proof. intros. eapply describe_format_ok; eauto. Qed.
Local Lemma describe_type_spec : forall refuse fuel a T M n, below n M -> gives M a (enc_ty T) -> ty_fits T ->
  pure (kernel refuse fuel (types "describe" 3) [a]) M n some_text only_allocation.
Proof. intros. eapply pure_weaken; [eapply describe_type_ok; eauto | | auto]. intros r Y; unfold yields in Y; subst r; eexists; reflexivity. Qed.
Local Lemma literal_integer_spec : forall refuse fuel a w s v M n,
  below n M -> gives M a (VObj C_Literal [(F_type, enc_int w (sign_number s)); (F_value, V_wide v)]) ->
  int_ty_ok w s = true -> fits_width w -> fits_wide v ->
  pure (kernel refuse fuel (arithmetic "literal_integer" 0) [a]) M n (yields (V_wide (twrap w s v))) only_allocation.
Proof. exact NativeKernelArithmetic.literal_integer_spec. Qed.
Local Lemma compare_spec : forall refuse fuel a b t u M n,
  below n M -> gives M a (enc_of_term t) -> gives M b (enc_of_term u) -> term_fits t -> term_fits u ->
  pure (kernel refuse fuel (arithmetic "compare" 0) [a; b]) M n (yields (VOrder (tcmp t u))) only_allocation.
Proof. exact (NativeKernelArithmetic.compare_refines_proof describe_type_ok). Qed.
#[local] Hint Resolve canonicalb_spec classify_spec kadd_spec ksub_spec kmul_spec kdiv_spec kneg_spec kof_int_spec
  kconvert_spec kcompare_spec ksignbit_spec ktrunc_wrap_spec describe_operation_spec describe_term_spec describe_bits_spec
  describe_format_spec describe_type_spec literal_integer_spec compare_spec : kernel_specs.

(* An error: the object the caller returns. *)
Lemma fail_spec : forall refuse fuel a b k s M n,
  below n M -> gives M a (VEnum E_CoreErrorKind k) -> gives M b (VStr s) ->
  pure (kernel refuse fuel (here "fail" 0) [a; b]) M n
    (yields (VUnexpected (VObj C_CoreError [(F_kind, VEnum E_CoreErrorKind k); (F_detail, VStr s)]))) only_allocation.
Proof. intros refuse fuel a b k s M n B A1 A2. enter. unfold pure. term_run. all: close. Qed.

Lemma is_format_spec : forall refuse fuel a f M n,
  below n M -> gives M a (VEnum E_FloatFormat (Z.of_nat f)) ->
  pure (kernel refuse fuel (here "is_format" 0) [a]) M n (yields (VBool (Nat.ltb f 2))) only_allocation.
Proof.
  intros refuse fuel a f M n B A. enter. unfold pure. term_run.
  all: leave; unfold yields; do 2 f_equal; truths.
Qed.

Lemma beyond_bound_spec : forall refuse fuel a z M n,
  below n M -> gives M a (VEnum E_FloatOp z) ->
  pure (kernel refuse fuel (here "beyond_bound" 0) [a]) M n
    (fun r => exists e, r = RVal (VUnexpected e) /\ core_error e) only_allocation.
Proof.
  intros refuse fuel a z M n B A. enter. inline (here "fail" 0). unfold pure. term_run.
  all: leave; eexists; split; [reflexivity|]; do 2 eexists; split; [|reflexivity]; lia.
Qed.

Lemma boolean_spec : forall refuse fuel a b M n,
  below n M -> gives M a (VBool b) ->
  pure (kernel refuse fuel (here "boolean" 0) [a]) M n (yields (enc_of_term (ubit b))) only_allocation.
Proof. intros refuse fuel a b M n B A. destruct b; enter; inline_terms; unfold pure; term_run; close. Qed.
#[local] Hint Resolve is_format_spec boolean_spec : kernel_specs.

Lemma literal_operand_spec : forall refuse fuel a b t F M n,
  below n M -> gives M (RLoc a) (enc_of_term t) -> term_fits t -> gives M b (V_fmt F) ->
  pure (kernel refuse fuel (here "literal_operand" 0) [RLoc a; b]) M n (operand_read t F) only_allocation.
Proof.
  intros refuse fuel a b t F M n B A1 T A2. references.
  destruct t as [i | w s v | d ts | o w s ts | D i u | D u x | G x | o U ts]; cbn [term_fits] in T.
  7: pose proof (byte_fmt G); pose proof (byte_fmt F);
     cbn [fits_word] in T.
  all: enter; inline (here "fail" 0); unfold pure; term_run.
  all: leave; unfold operand_read.
  all: try solve [left; split; reflexivity].
  all: try solve [right; right; eexists; split; [reflexivity|]; do 2 eexists; split; [|reflexivity]; lia].
  all: right; left; exists x; split; [f_equal; destruct G, F; cbn in *; congruence | split; [unfold canonical, decided in *; first [congruence | rewrite Z.mod_small in * by (unfold fits_word in T; lia); congruence]|]].
  all: rewrite Z.mod_small by (unfold fits_word in T; lia); reflexivity.
Qed.
#[local] Hint Resolve literal_operand_spec : kernel_specs.

(* The operands fold takes: as many as the operation has, canonical in the
   format they are read in, under an annotation of the operation's kind. *)
Definition foldable (o : fop) (T : ty) (F : fmt) (xs : list Z) : Prop :=
  Forall (canonical F) xs /\
  match o, T, xs with
  | (FAdd | FSub | FMul | FDiv | FEq | FLt | FLe | FUnord), TFloat G, [_; _] => G = F
  | (FNeg | IsNan | IsInf | IsFinite | Signbit), TFloat G, [_] => G = F
  | FConvert, TFloat _, [_] => True
  | FTrunc, TInt w _, [_] => int_ok w = true
  | _, _, _ => False
  end.
Ltac folded_value :=
  uncomputed; undecided; leave; unfold term_result; lazymatch goal with |- exists u, _ /\ decided u ?e => exists e end; split; reflexivity.
Lemma fold_spec : forall refuse fuel a b c d o T F vs xs M n,
  below n M -> gives M a (VEnum E_FloatOp (Z.of_nat (fop_number o))) -> gives M (RLoc b) (enc_ty T) -> ty_fits T ->
  gives M (RLoc c) (VVec (RInt (KU 64)) vs) -> words vs = Some xs -> gives M d (V_fmt F) -> foldable o T F xs ->
  pure (kernel refuse fuel (here "fold" 0) [a; RLoc b; RLoc c; d]) M n
    (term_result (nfprim o T (map (FLit F) xs))) only_allocation.
Proof.
  intros refuse fuel a b c d o T F vs xs M n B A1 A2 Ty A3 Ws A4 [Cs Sh]. references.
  apply words_map in Ws. subst vs.
  destruct o; destruct T as [w s|i us|U k|G]; destruct xs as [|x [|y [|z xs]]]; simpl in Sh; try contradiction.
  all: repeat match goal with H : Forall _ (_ :: _) |- _ => inversion_clear H end.
  all: try subst G; operand_ranges.
  all: unfold nfprim; cbn [map flit_bits fold1 fold2 order2].
  all: enter; inline_terms; inline (here "beyond_bound" 0); inline (here "fail" 0); unfold pure; term_run.
  all: folded_value.
Qed.
#[local] Hint Extern 3 (foldable _ _ _ _) =>
  unfold foldable; split; [repeat constructor; assumption | first [reflexivity | assumption | exact Logic.I]] : kernel_specs.
#[local] Hint Resolve fold_spec : kernel_specs.
(* The bits fold is given, and an integer literal's value read in its own type. *)
#[local] Hint Extern 1 (words _ = Some _) => reflexivity : kernel_specs.
#[local] Hint Extern 1 (fits_wide (twrap _ _ _)) => rewrite representable_twrap by assumption; assumption : kernel_specs.

(* ------------------------------------------------------------------------ *)
(* The exported functions.                                                   *)

Lemma float_literal_type_spec : float_literal_type_refines.
Proof.
  intros refuse fuel a F b M n B A Fb Wb.
  destruct F as [|[|F]].
  3: destruct a as [va|qa|qa]; cbn [gives] in A; [subst va | | contradiction];
     enter; inline (here "fail" 0); unfold pure; term_run; failed.
  all: [> change (Z.of_nat 0) with (Z.of_nat (fmt_number Binary32)) in A
       | change (Z.of_nat 1) with (Z.of_nat (fmt_number Binary64)) in A].
  all: destruct a as [va|qa|qa]; cbn [gives] in A; [subst va | | contradiction].
  all: enter; inline (here "fail" 0); inline (type_header "Type::floating" 0); unfold pure; term_run.
  all: try failed.
  all: leave; left; match goal with |- context [fmt_number ?G] => exists (TFloat G) end;
    split; [reflexivity|]; split; [exact Logic.I|].
  all: eexists; split; [reflexivity|]; intros sig G; cbn [type_of]; unfold decided in *;
    match goal with |- context [FloatEncode.canonicalb ?f ?x] => replace (FloatEncode.canonicalb f x) with true by assumption end;
    reflexivity.
Qed.

(* float_primitive_type, by the number of argument types. *)
Definition primitive_typed (o : nat) (A : raw_type) (Us : list ty) : Prop := forall refuse fuel a b c M n,
  below n M -> gives M a (VEnum E_FloatOp (Z.of_nat o)) -> gives M b (enc_type A) -> shown M c (map enc_ty Us) ->
  fits_byte o -> fits_type A -> fits_size (List.length Us) -> every ty_fits Us ->
  pure (kernel refuse fuel (here "float_primitive_type" 0) [a; b; c]) M n
    (expects (RClass C_Type) enc_ty (fun T => ty_fits T /\
       exists o' A', fop_of o = Some o' /\ type_of_native A = Some A' /\
         forall sig G us, map (type_of sig G) us = map Some Us -> type_of sig G (FPrim o' A' us) = Some T)) only_allocation.

(* The type the model gives, from the decisions the run took. *)
Ltac typed_close :=
  leave; left; first [exists u1; split; [reflexivity|] | eexists; split; [reflexivity|]]; split; [first [assumption | exact Logic.I | cbn; unfold fits_width; lia]|];
  eexists _, _; split; [reflexivity|]; split; [apply type_of_encoded|];
  intros sig G us E; destruct us as [|v0 [|v1 [|v2 us]]]; try discriminate E; cbn [map] in E; injection E; intros;
  cbn [type_of]; repeat match goal with H : int_ok ?w = true |- context [int_ok ?w] => rewrite H end;
  repeat match goal with H : type_of _ _ ?u = Some _ |- context [type_of _ _ ?u] => rewrite H end;
  repeat match goal with H : (match ?x with _ => _ end) = _ |- _ => is_var x; destruct x; try discriminate H end;
  repeat match goal with D : (true = true <-> _) |- _ => destruct D as [D _]; specialize (D eq_refl) end;
  repeat match goal with H : _ = _ |- _ => progress subst end;
  cbn; rewrite ?ty_eqb_refl, ?teq_some; reflexivity.
Ltac primitive_proof A :=
  intros refuse fuel a b c M n B A1 A2 Sh Bo FA LU WU;
  destruct (admit_native_type A) as [A'|] eqn:Ad;
  [ pose proof (admitted_native_type_inverse _ _ Ad) as EA; subst A; apply ty_fits_iff in FA;
    change (enc_type (encode_native_type A')) with (enc_ty A') in A2;
    unfold fits_byte in Bo; cbn [every map] in WU;
    (destruct b as [vb|qb|qb]; cbn [gives] in A2; [subst vb | | contradiction]);
    enter; inline (here "fail" 0); unfold pure; term_run; first [failed | typed_close]
  | destruct b as [vb|qb|qb]; cbn [gives] in A2; [subst vb | | contradiction];
    enter; inline (here "fail" 0); unfold pure; term_run; failed ].

Lemma primitive_typed_none : forall o A, primitive_typed o A [].
Proof. intros o A. primitive_proof A. Qed.
Lemma primitive_typed_one : forall o A U0, primitive_typed o A [U0].
Proof. intros o A U0. primitive_proof A. Qed.
Lemma primitive_typed_two : forall o A U0 U1, primitive_typed o A [U0; U1].
Proof. intros o A U0 U1. primitive_proof A. Qed.
Lemma primitive_typed_more : forall o A U0 U1 U2 Us, primitive_typed o A (U0 :: U1 :: U2 :: Us).
Proof. intros o A U0 U1 U2 Us. primitive_proof A. Qed.

Lemma float_primitive_type_spec : forall refuse fuel a b c o A Us M n,
  below n M -> gives M a (VEnum E_FloatOp (Z.of_nat o)) -> gives M b (enc_type A) -> shown M c (map enc_ty Us) ->
  fits_byte o -> fits_type A -> fits_size (List.length Us) -> every ty_fits Us ->
  pure (kernel refuse fuel (here "float_primitive_type" 0) [a; b; c]) M n
    (expects (RClass C_Type) enc_ty (fun T => ty_fits T /\
       exists o' A', fop_of o = Some o' /\ type_of_native A = Some A' /\
         forall sig G us, map (type_of sig G) us = map Some Us -> type_of sig G (FPrim o' A' us) = Some T)) only_allocation.
Proof.
  intros refuse fuel a b c o A Us. revert refuse fuel a b c. change (primitive_typed o A Us).
  destruct Us as [|U0 [|U1 [|U2 Us]]];
    [apply primitive_typed_none | apply primitive_typed_one | apply primitive_typed_two | apply primitive_typed_more].
Qed.

Lemma float_primitive_type_shown : forall refuse fuel a b c o A Us M n,
  below n M -> gives M a (VEnum E_FloatOp (Z.of_nat o)) -> gives M b (enc_type A) -> shown M c (map enc_ty Us) ->
  fits_byte o -> fits_type A -> fits_size (List.length Us) -> every ty_fits Us ->
  pure (kernel refuse fuel (float_term_function "float_primitive_type" 0) [a; b; c]) M n
    (expects (RClass C_Type) enc_ty (fun T => ty_fits T /\
       exists o' A', fop_of o = Some o' /\ type_of_native A = Some A' /\
         forall sig G us, map (type_of sig G) us = map Some Us -> type_of sig G (FPrim o' A' us) = Some T)) only_allocation.
Proof. exact float_primitive_type_spec. Qed.

(* normalize_float_primitive: the operands are moved in. *)
Definition normalizes (o : fop) (T : ty) (ts : list term) : Prop := forall refuse fuel a b g p N n,
  apart b p -> below n N -> gives N a (VEnum E_FloatOp (Z.of_nat (fop_number o))) -> gives N b (enc_ty T) ->
  ty_fits T -> fits_size (List.length ts) -> every term_fits ts ->
  lookup p N = Some (Cell g (VVec (RClass C_Term) (map enc_of_term ts))) ->
  let after t := exists g', (n <= next t)%nat /\ memory t = update p (Cell g' VMoved) N in
  wp (kernel refuse fuel (here "normalize_float_primitive" 0) [a; b; RMove (at_cell p)])
    (fun t r => after t /\ expects (RClass C_Term) enc_of_term (fun u => term_fits u /\ u = nfprim o T ts) r)
    (fun t e => after t /\ only_allocation e) (State N n).

Ltac normalized :=
  cbv beta; split; [eexists; split; [cbn [next]; lia | cbn [memory]; reflexivity] |].
Ltac normalized_error := normalized; right; eexists; split; [reflexivity|]; do 2 eexists; split; [|reflexivity]; lia.
(* An exception: allocation failure only, with the operands moved. *)
Ltac normalized_raised := normalized; first [reflexivity | assumption].
(* A unary operation on an operand that is not a float literal does not fold. *)
Lemma fold1_open : forall o T a d, flit_bits a = None -> o <> FOfInt -> fold1 o T a d = d.
Proof. intros o T a d N O. destruct a; try discriminate N; destruct o, T; try reflexivity; contradiction. Qed.
Lemma nfprim_open : forall o T a, flit_bits a = None -> o <> FOfInt -> nfprim o T [a] = FPrim o T [a].
Proof. intros o T a N O. exact (fold1_open o T a _ N O). Qed.
(* What the model's normal form is, by the decisions taken. *)
Ltac known_forms :=
  repeat match goal with
  | H : flit_bits ?a = None |- context [nfprim ?o ?T [?a]] => rewrite (nfprim_open o T a H) by discriminate
  end;
  cbn [nfprim flit_bits fold1 fold2 order2 map]; rewrite ?tlt_reverse;
  repeat match goal with
  | H : ?e = _ |- context [?e] => lazymatch e with flit_bits _ => rewrite H | tcmp _ _ => rewrite H end
  end;
  cbn [fold1 fold2 order2 fcmp fclass ubit];
  repeat match goal with
  | H : flit_bits ?a = None |- context [fold1 ?o ?T ?a ?d] => rewrite (fold1_open o T a d H) by discriminate
  end.
(* An operand that is not a literal, by its constructor. *)
Ltac open_operands :=
  repeat match goal with
  | Nt : flit_bits ?t = None |- _ => is_var t; destruct t; cbn [flit_bits] in Nt; try discriminate Nt; clear Nt
  end.
Lemma bit_wide : forall b, fits_wide (Z.b2z b).
Proof. intros []; unfold fits_wide; cbn; lia. Qed.
Ltac result_fits :=
  repeat match goal with
  | H : term_fits (_ _) |- _ => progress cbn [term_fits every] in H
  | H : ty_fits (_ _) |- _ => progress cbn [ty_fits every] in H
  end;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  cbn [term_fits every List.length ty_fits]; repeat split;
  first [ assumption | exact Logic.I | apply bit_wide | apply kof_int_word
        | apply kadd_word; assumption | apply ksub_word; assumption | apply kmul_word; assumption
        | apply kdiv_word; assumption | apply kneg_word; assumption | apply kconvert_word; assumption
        | apply twrap_wide; assumption | unfold fits_width, fits_size, fits_wide in *; cbn [List.length] in *; numerals; lia ].
Ltac normalized_good :=
  repeat match goal with N : decided ?u _ |- _ => is_var u; unfold decided in N; subst u end;
  uncomputed; undecided; normalized; left;
  lazymatch goal with |- exists u, _ /\ _ /\ u = ?e => exists e end; split; [| split; [| reflexivity]];
  [ try reflexivity; known_forms; first [reflexivity | try open_operands; rewrite ?representable_twrap by assumption; reflexivity]
  | known_forms; first [result_fits | try open_operands; result_fits] ].
(* The tree an operand's node is read from. *)
Ltac unstick :=
  lazymatch goal with
  | |- wp (load _) _ _ (State ?M _) => match M with context [enc_of_term ?t] => is_var t; destruct t end
  | |- wp (peek _) _ _ (State ?M _) => match M with context [enc_of_term ?t] => is_var t; destruct t end
  end.
Ltac normalize_start :=
  let refuse := fresh "refuse" in let fuel := fresh "fuel" in let a := fresh "a" in let b := fresh "b" in
  let g := fresh "g" in let p := fresh "p" in let N := fresh "N" in let n := fresh "n" in
  let Ap := fresh "Ap" in let B := fresh "B" in let A1 := fresh "A1" in let A2 := fresh "A2" in let Ty := fresh "Ty" in
  let Ls := fresh "Ls" in let Ws := fresh "Ws" in let Lp := fresh "Lp" in let after := fresh "after" in
  intros refuse fuel a b g p N n Ap B A1 A2 Ty Ls Ws Lp after; subst after; pose proof (B _ _ Lp);
  destruct b as [vb|qb|qb]; cbn [gives] in A2; [subst vb; clear Ap | | contradiction];
  [| pose proof (fetch_root _ _ _ _ A2 B)];
  cbn [every List.length map] in Ws, Ls, Lp |- *.
Ltac normalize_run :=
  enter; inline_terms; inline (here "fail" 0); term_run;
  try solve [normalized_error | normalized_raised];
  repeat (unstick; term_run; try solve [normalized_error | normalized_raised]);
  normalized_good.

(* An operation given as many operands as it does not take. *)
Lemma normalize_arity : forall o T ts, List.length ts <> float_arity (fop_number o) -> normalizes o T ts.
Proof.
  intros o T ts L. normalize_start.
  all: destruct (admit_native_type (encode_native_type T)) as [T'|] eqn:Ad;
    [ destruct o; destruct ts as [|t0 [|t1 [|t2 ts]]]; cbn in L; try (exfalso; apply L; reflexivity);
      cbn [every List.length map] in Ws, Ls, Lp |- * | ].
  all: enter; inline (here "fail" 0); term_run; try solve [normalized_error | normalized_raised].
  all: repeat (unstick; term_run; try solve [normalized_error | normalized_raised]).
Qed.

(* One lemma per operation, for every type annotation and way the type is passed. *)
Ltac normalize_each T := normalize_start;
  destruct (admit_native_type (encode_native_type T)) as [T'|] eqn:Ad; destruct T as [w s|i us|U k|G];
  normalize_run.
Lemma normalize_sub : forall T t0 t1, normalizes FSub T [t0; t1].
Proof. intros T t0 t1. normalize_each T. Qed.
Lemma normalize_div : forall T t0 t1, normalizes FDiv T [t0; t1].
Proof. intros T t0 t1. normalize_each T. Qed.
Lemma normalize_eq : forall T t0 t1, normalizes FEq T [t0; t1].
Proof. intros T t0 t1. normalize_each T. Qed.
Lemma normalize_lt : forall T t0 t1, normalizes FLt T [t0; t1].
Proof. intros T t0 t1. normalize_each T. Qed.
Lemma normalize_le : forall T t0 t1, normalizes FLe T [t0; t1].
Proof. intros T t0 t1. normalize_each T. Qed.
Lemma normalize_unord : forall T t0 t1, normalizes FUnord T [t0; t1].
Proof. intros T t0 t1. normalize_each T. Qed.
Lemma normalize_add : forall T t0 t1, normalizes FAdd T [t0; t1].
Proof. intros T t0 t1. normalize_each T. Qed.
Lemma normalize_mul : forall T t0 t1, normalizes FMul T [t0; t1].
Proof. intros T t0 t1. normalize_each T. Qed.
Lemma normalize_neg : forall T t0, normalizes FNeg T [t0].
Proof. intros T t0. normalize_each T. Qed.
Lemma normalize_is_nan : forall T t0, normalizes IsNan T [t0].
Proof. intros T t0. normalize_each T. Qed.
Lemma normalize_is_inf : forall T t0, normalizes IsInf T [t0].
Proof. intros T t0. normalize_each T. Qed.
Lemma normalize_is_finite : forall T t0, normalizes IsFinite T [t0].
Proof. intros T t0. normalize_each T. Qed.
Lemma normalize_signbit : forall T t0, normalizes Signbit T [t0].
Proof. intros T t0. normalize_each T. Qed.
Lemma normalize_trunc : forall T t0, normalizes FTrunc T [t0].
Proof. intros T t0. normalize_each T. Qed.
Lemma normalize_convert : forall T t0, normalizes FConvert T [t0].
Proof. intros T t0. normalize_each T. Qed.
Lemma normalize_of_int : forall T t0, normalizes FOfInt T [t0].
Proof. intros T t0. normalize_each T. Qed.

Lemma normalize_float_primitive_spec : forall refuse fuel a b o T ts g p N n, apart b p ->
  below n N -> gives N a (VEnum E_FloatOp (Z.of_nat (fop_number o))) -> gives N b (enc_ty T) ->
  ty_fits T -> fits_size (List.length ts) -> every term_fits ts ->
  lookup p N = Some (Cell g (VVec (RClass C_Term) (map enc_of_term ts))) ->
  let after t := exists g', (n <= next t)%nat /\ memory t = update p (Cell g' VMoved) N in
  wp (kernel refuse fuel (float_term_function "normalize_float_primitive" 0) [a; b; RMove (at_cell p)])
    (fun t r => after t /\ expects (RClass C_Term) enc_of_term (fun u => term_fits u /\ u = nfprim o T ts) r)
    (fun t e => after t /\ only_allocation e) (State N n).
Proof.
  intros refuse fuel a b o T ts. revert refuse fuel a b. change (normalizes o T ts).
  destruct (Nat.eq_dec (List.length ts) (float_arity (fop_number o))) as [L|L]; [|exact (normalize_arity o T ts L)].
  destruct o; destruct ts as [|t0 [|t1 [|t2 ts]]]; cbn in L; try discriminate L.
  all: first [ apply normalize_sub | apply normalize_div | apply normalize_eq | apply normalize_lt | apply normalize_le
             | apply normalize_unord | apply normalize_add | apply normalize_mul | apply normalize_neg | apply normalize_is_nan
             | apply normalize_is_inf | apply normalize_is_finite | apply normalize_signbit | apply normalize_trunc
             | apply normalize_convert | apply normalize_of_int ].
Qed.

End Terms.

#[export] Hint Resolve fail_spec is_format_spec beyond_bound_spec boolean_spec literal_operand_spec fold_spec : kernel_specs.
#[export] Hint Extern 3 (foldable _ _ _ _) =>
  unfold foldable; split; [repeat constructor; assumption | first [reflexivity | assumption | exact Logic.I]] : kernel_specs.
#[export] Hint Resolve float_literal_type_spec float_primitive_type_shown normalize_float_primitive_spec : kernel_specs.
