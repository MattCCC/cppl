(* The kernel's descriptions of its objects, run from their source. The text
   of a type is exact, because it takes part in the order of terms; the other
   texts only appear in errors, and what is proved of them is that making them
   changes nothing and fails in no way but for memory. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Normalize NativeTypeKey NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxDecimal NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelSizes NativeKernelTypes
  NativeKernelBoxes NativeKernelInterface.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

Abbreviation of_type name nth := ltac:(function_number "kernel/src/types.cpp" name nth) (only parsing).
Abbreviation of_term name nth := ltac:(function_number "kernel/src/term.cpp" name nth) (only parsing).
Abbreviation of_proposition name nth := ltac:(function_number "kernel/src/proposition.cpp" name nth) (only parsing).

Ltac some_text_tac := leave; first [eexists; reflexivity | reflexivity | assumption].
(* The text of a part, and the questions about the type that T encodes. *)
Ltac texts :=
  run; repeat match goal with
  | Y : some_text ?r |- _ => destruct Y as [? ->]; run
  | D : form _ = _ |- _ => cbn [form] in D; first [discriminate D | clear D]
  | D : form _ <> _ |- _ => cbn [form] in D; first [contradiction D; reflexivity | clear D]
  end.

(* A loop that appends to a string, its newest object: what is known of the
   text before each element, and what each step makes of it. *)
Lemma wp_each_appended : forall A (enc : A -> value) (Ra : A -> Prop) (I : nat -> string -> Prop) M0 m p t ts body a g text rest n Q E,
  fetch M0 p = Some (VVec t (map enc ts)) -> every Ra ts -> extends M0 rest -> below m M0 -> m <= a -> I 0 text ->
  (forall j x q pre g' n' (K : state -> control -> Prop),
     nth_error ts j = Some x -> fetch M0 q = Some (enc x) -> Ra x -> root q = root p -> n <= n' -> I j pre ->
     extends M0 ((a, Cell g' (VStr pre)) :: rest) ->
     (forall post g'' n'', I (S j) post -> n' <= n'' -> K (State ((a, Cell g'' (VStr post)) :: rest) n'') CNext) ->
     wp (body q) K E (State ((a, Cell g' (VStr pre)) :: rest) n')) ->
  (forall post g' n', I (List.length ts) post -> n <= n' -> Q (State ((a, Cell g' (VStr post)) :: rest) n') CNext) ->
  wp (ps <- elements (RLoc p) ; for_each ps body) Q E (State ((a, Cell g (VStr text)) :: rest) n).
Proof.
  intros A enc Ra I M0 m p t ts body a g text rest n Q E F RA X B0 L0 H0 Hbody Hend.
  assert (X' : forall g' w, extends M0 ((a, Cell g' w) :: rest)) by (intros; eapply extends_cons; eauto).
  eapply (wp_each_element (fun i s => exists post g' n', I i post /\ n <= n' /\ s = State ((a, Cell g' (VStr post)) :: rest) n') M0);
    [exact F | apply X' | exists text, g, n; auto | | ].
  - intros i w q s Hi Fq Rq (pre & g' & n' & Ip & Ln & ->). rewrite nth_error_map in Hi.
    destruct (nth_error ts i) as [x|] eqn:Ex; [|discriminate]. injection Hi as <-.
    pose proof (every_nth _ _ _ _ _ RA Ex) as Rx. eapply (Hbody i x q pre g' n'); eauto.
    intros post g'' n'' Hp L'. exists post, g'', n''. repeat split; [assumption | lia].
  - intros s (post & g' & n' & Ip & Ln & ->). rewrite length_map in *. eapply Hend; eauto.
Qed.
Ltac appending enc Ra I :=
  lazymatch goal with |- wp (ps <- elements (RLoc ?p) ; _) _ _ _ =>
    match goal with B : below ?n ?M, F : fetch ?M _ = Some _ |- _ =>
      eapply (wp_each_appended _ enc Ra I M n); [fetch_tac | first [assumption | fits_tac] | extends_tac | exact B | lia | | | ] end end.

(* Numbers. *)
Lemma describe_wide_spec : forall refuse a k M n,
  below n M -> gives M a (V_wide (Z.of_nat k)) -> fits_wide (Z.of_nat k) ->
  pure (kernel refuse (of_type "describe" 0) [a]) M n (yields (VStr (decimal_nat k))) only_allocation.
Proof.
  intros refuse a k M n B A W. numerals. enter. repeat bind. run.
  { leave. assert (k = 0) as -> by lia. reflexivity. }
  rewrite Z.abs_eq in * by lia.
  lazymatch goal with |- wp (repeat _ _ _) _ _ (State ((?d, _) :: (?r, _) :: ?N) _) =>
    eapply (wp_repeat (fun left s => exists text u g g' m, digits_of k left text u /\ left <= k /\ n <= m /\ S r <= m /\ S d <= m /\
      s = State ((d, Cell g (VStr text)) :: (r, Cell g' (VInt (KU 128) (Z.of_nat left))) :: N) m) _ _ _ _ _ k) end.
  { eexists "", _, _, _, _. split; [apply digits_start|]. repeat split; lia. }
  intros left s (text & u & g & g' & m & Dg & Lk & Hm & Hr & Hd & ->). run; try (exfalso; lia).
  - (* The digits are written backwards. *)
    leave. assert (left = 0) as -> by lia. f_equal. f_equal. exact (digits_end k text u ltac:(lia) Dg).
  - (* Another digit. *)
    exists (left / 10). split; [apply Nat.div_lt; lia|]. eexists _, _, _, _, (S m). split; [exact (digits_step k left text u ltac:(lia) Dg)|].
    assert (left / 10 <= left) by (apply Nat.Div0.div_le_upper_bound; lia).
    repeat split; try lia. rewrite Nat2Z.inj_div. pose proof (Nat.mod_upper_bound left 10 ltac:(lia)).
    replace (Z.to_N ((48 + Z.of_nat left mod 10) mod 256)) with (48 + N.of_nat (left mod 10))%N; [reflexivity|].
    replace (Z.of_nat left mod 10)%Z with (Z.of_nat (left mod 10)) by (rewrite Nat2Z.inj_mod; reflexivity). rewrite Z.mod_small by lia. lia.
Qed.
Lemma describe_any_wide_spec : forall refuse a z M n,
  below n M -> gives M a (V_wide z) -> fits_wide z ->
  pure (kernel refuse (of_type "describe" 0) [a]) M n some_text only_allocation.
Proof.
  intros refuse a z M n B A W. numerals. enter. repeat bind. run.
  all: try solve [some_text_tac].
  all: lazymatch goal with |- wp (repeat _ _ _) _ _ (State ((?d, _) :: (?r, _) :: ?N) _) =>
    eapply (wp_repeat (fun k s => exists left text g g' m, k = Z.to_nat left /\ (0 <= left <= Z.abs z)%Z /\ n <= m /\ S r <= m /\ S d <= m /\
      s = State ((d, Cell g (VStr text)) :: (r, Cell g' (VInt (KU 128) left)) :: N) m) _ _ _ _ _ (Z.to_nat (Z.abs z))) end.
  all: try (eexists _, "", _, _, _; repeat split; lia).
  all: intros ? s (left & text & g & g' & m & -> & Hl & Hm & Hr & Hd & ->); run; try solve [some_text_tac].
  all: eexists (Z.to_nat _); split; [|eexists _, _, _, _, _; split; [reflexivity | split; [|split; [|split; [|split; [|reflexivity]]]]]]; try lia.
  all: pose proof (Z.div_lt left 10 ltac:(lia) ltac:(lia)); lia.
Qed.
#[export] Hint Resolve describe_wide_spec describe_any_wide_spec : kernel_specs.

(* The text of an integer type; the model knows two signs. *)
Lemma describe_int_spec : forall refuse a w s M n,
  below n M -> gives M a (enc_int w (sign_number s)) -> fits_width w ->
  pure (kernel refuse (of_type "describe" 1) [a]) M n (yields (VStr (type_order_key (TInt w s)))) only_allocation.
Proof.
  intros refuse a w s M n B A W. numerals. enter. repeat bind. shapes. destruct s; run.
  all: leave; unfold unbounded in *; cbn [type_order_key sign_number Nat.eqb andb] in *;
    rewrite ?andb_true_r, ?andb_false_r in *; repeat match goal with H : Nat.eqb ?x 0 = _ |- _ => rewrite H end;
    first [reflexivity | exfalso; first [lia | congruence] | exact (f_equal (fun t => RVal (VStr ("i" ++ t))) (spelled w)) | exact (f_equal (fun t => RVal (VStr ("u" ++ t))) (spelled w))].
Qed.
Lemma describe_any_int_spec : forall refuse a w s M n,
  below n M -> gives M a (enc_int w s) -> fits_width w ->
  pure (kernel refuse (of_type "describe" 1) [a]) M n some_text only_allocation.
Proof. intros refuse a w s M n B A W. numerals. enter. repeat bind. shapes. run. all: some_text_tac. Qed.
#[export] Hint Resolve describe_int_spec describe_any_int_spec : kernel_specs.
Lemma describe_format_spec : forall refuse a k M n,
  below n M -> gives M a (VEnum E_FloatFormat (Z.of_nat k)) ->
  pure (kernel refuse (of_type "describe" 2) [a]) M n
    (yields (VStr (match k with 0 => "binary32" | 1 => "binary64" | _ => "binary?" end))) only_allocation.
Proof.
  intros refuse a k M n B A. enter. repeat bind. run.
  all: leave; destruct k as [|[|k]]; first [reflexivity | exfalso; lia].
Qed.
#[export] Hint Resolve describe_format_spec : kernel_specs.

(* The text of a type of the model. *)
#[local] Opaque decimal_nat type_order_key observations_key DecimalString.NilZero.string_of_int Z.to_int.
Lemma describe_type_spec : describe_type_refines.
Proof.
  intros refuse a T M n B A W. bounded (type_size T) by j. revert a T M n B A W.
  induction j as [|j IH]; intros a T M n B A W Z; [lia|].
  enter. repeat bind. destruct T as [w s | i ts | U k | Fm]; known_bounds.
  - run. leave. reflexivity.
  - rewrite key_value_spelling. run.
    appending enc_ty ty_fits (fun j text => text ++ observations_key (skipn j ts) =
      "value[" ++ (decimal_nat (String.length i) ++ (":" ++ (i ++ ("]{" ++ observations_key ts))))).
    + rewrite spelled, skipn_O, !key_app_assoc. reflexivity.
    + intros i0 x q0 pre g1 m1 Kont Hj Fq Rx _ Ln Ip Xq Next. run.
      eapply Next; [|lia]. rewrite <- Ip.
      assert (S : skipn i0 ts = x :: skipn (S i0) ts) by
        (clear - Hj; revert ts Hj; induction i0; intros [|y ts] Hj; try discriminate; cbn in *; [congruence | auto]).
      rewrite S. cbn [observations_key]. rewrite !key_app_assoc. reflexivity.
    + intros post g' n' Ip Ln. run. leave. rewrite skipn_all in Ip. cbn [observations_key] in Ip.
      do 2 f_equal. replace post with (post ++ "") by (clear; induction post; cbn; congruence). rewrite Ip, !key_app_assoc. reflexivity.
  - rewrite key_indexed_spelling. run. all: cbn [List.length] in *; try lia.
    leave. rewrite !key_app_assoc. reflexivity.
  - run. leave. destruct Fm; reflexivity.
Qed.
Definition describe_type_rule := rule describe_type_spec.
#[export] Hint Resolve describe_type_rule | 1 : kernel_specs.

(* Any object of the class. *)
Lemma describe_any_type_spec : describes (of_type "describe" 3) enc_type fits_type.
Proof.
  intros refuse a T M n B A W. bounded (raw_type_size T) by j. revert a T M n B A W.
  induction j as [|j IH]; intros a T M n B A W Z; [lia|].
  enter. repeat bind. destruct T as [w s | i ts | x ts | Fm |]; try contradiction; known_members; shapes.
  - texts. some_text_tac.
  - texts. appending enc_type fits_type (fun (_ : nat) (_ : string) => True).
    + exact Logic.I.
    + intros i0 x q0 pre g1 m1 Kont Hj Fq Rx _ Ln _ Xq Next. texts. all: eapply Next; [exact Logic.I | lia].
    + intros post g1 m1 _ Ln. texts. some_text_tac.
  - destruct ts as [|T [|T' ts]]; known_members; texts; cbn [List.length map] in *; first [lia | some_text_tac].
  - texts. some_text_tac.
Qed.

(* Names of primitives. *)
Lemma describe_primitive_spec : describes (of_term "describe" 0) (fun o => VEnum E_PrimOp (Z.of_nat o)) fits_byte.
Proof. intros refuse a o M n B A O. enter. repeat bind. run. all: some_text_tac. Qed.
Lemma describe_float_primitive_spec : describes (of_term "describe" 1) (fun o => VEnum E_FloatOp (Z.of_nat o)) fits_byte.
Proof. intros refuse a o M n B A O. enter. repeat bind. run. all: some_text_tac. Qed.

(* The bits of a float literal, four at a time. *)
Lemma text_has : forall n s, n < String.length s -> exists c, String.get n s = Some c.
Proof.
  induction n as [|n IH]; intros [|c s] H; cbn [String.length] in H; try lia; cbn [String.get]; [eauto | apply IH; lia].
Qed.
Lemma describe_float_bits_spec : describes (of_term "describe_float_bits" 0) (VInt (KU 64)) fits_word.
Proof.
  intros refuse a z M n B A W. numerals. enter. repeat bind. run.
  lazymatch goal with |- wp (repeat _ _ _) _ _ (State ((?i, _) :: (?t, _) :: ?N) _) =>
    eapply (wp_repeat (fun v s => exists k text g g' m, v = Z.to_nat (k + 4) /\ (-4 <= k <= 60)%Z /\ S i <= m /\ S t <= m /\ n <= m /\
      s = State ((i, Cell g (VInt (KI 32) k)) :: (t, Cell g' (VStr text)) :: N) m) _ _ _ _ _ 64) end.
  { eexists _, _, _, _, _. repeat split; lia. }
  intros ? s (k & text & g & g' & m & -> & Hk & Hi & Ht & Hm & ->). run; try solve [some_text_tac].
  all: lazymatch goal with
    | |- (0 <= ?x / ?y <= _)%Z =>
        pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) ltac:(lia)); pose proof (quotient_bounds x y ltac:(lia) ltac:(lia)); lia
    | |- context [index_value (VInt _ ?z)] =>
        assert (0 <= z < 16)%Z by (change 15%Z with (Z.ones 4); rewrite Z.land_ones by lia; apply Z.mod_pos_bound; lia);
        unfold index_value; rewrite (proj2 (Z.leb_le 0 z)) by lia; run
    | |- _ => idtac
    end.
  all: try solve [some_text_tac].
  all: lazymatch goal with
    | |- context [String.get ?i ?s] => destruct (text_has i s) as [c Hc]; [cbn [String.length]; lia | rewrite Hc; run]
    | |- _ => idtac
    end.
  all: eexists (Z.to_nat (_ + 4)); split; [|eexists _, _, _, _, _; split; [reflexivity | split; [|split; [|split; [|split; [|reflexivity]]]]]]; lia.
Qed.
Definition describe_any_type_rule := rule describe_any_type_spec.
#[export] Hint Resolve describe_any_type_rule | 2 : kernel_specs.
Definition describe_primitive_rule := rule describe_primitive_spec.
#[export] Hint Resolve describe_primitive_rule | 1 : kernel_specs.
Definition describe_float_primitive_rule := rule describe_float_primitive_spec.
#[export] Hint Resolve describe_float_primitive_rule | 1 : kernel_specs.
Definition describe_float_bits_rule := rule describe_float_bits_spec.
#[export] Hint Resolve describe_float_bits_rule | 1 : kernel_specs.

(* Terms and their argument lists describe each other. *)
Definition terms_described (refuse : platform) (j : nat) : Prop := forall a t M n,
  below n M -> gives M a (enc_term t) -> fits_term t -> native_term_size t < j ->
  pure (kernel refuse (of_term "describe" 2) [a]) M n some_text only_allocation.
Definition arguments_described (refuse : platform) (j : nat) : Prop := forall a ts M n,
  below n M -> gives M a (VVec (RClass C_Term) (map enc_term ts)) -> fits_size (List.length ts) -> every fits_term ts ->
  total native_term_size ts < j -> pure (kernel refuse (of_term "describe_arguments" 0) [a]) M n some_text only_allocation.
Lemma describe_arguments_step : forall refuse j, terms_described refuse j -> arguments_described refuse j.
Proof.
  intros refuse j IH a ts M n B A L W Z. unfold terms_described in IH. numerals. enter. repeat bind. run.
  lazymatch goal with |- wp (repeat _ _ _) _ _ (State ((?i, _) :: (?t, _) :: ?N) _) =>
    eapply (wp_repeat (fun v s => exists k text g g' m, v = List.length ts - k /\ k <= List.length ts /\ S i <= m /\ S t <= m /\ n <= m /\
      s = State ((i, Cell g (VInt (KU 64) (Z.of_nat k))) :: (t, Cell g' (VStr text)) :: N) m) _ _ _ _ _ (List.length ts)) end.
  { eexists 0, _, _, _, _. repeat split; lia. }
  intros ? s (k & text & g & g' & m & -> & Hk & Hi & Ht & Hm & ->). run; try solve [some_text_tac].
  all: try (exfalso; rewrite length_map in *; lia).
  all: destruct (nth_error ts k) as [x|] eqn:Ex; [|exfalso; apply nth_error_None in Ex; lia]; pose proof (every_nth _ _ _ _ _ W Ex) as Wx.
  all: replace (index_value (VInt (KU 64) (Z.of_nat k))) with (Some k) by
    (unfold index_value; rewrite (proj2 (Z.leb_le 0 (Z.of_nat k))) by lia; rewrite Nat2Z.id; reflexivity); run; try (exfalso; rewrite length_map in *; lia).
  all: eapply (wp_part M0); [exact F | cbn [memory]; extends_tac | cbn [step_get]; rewrite nth_error_map, Ex; reflexivity | intros q Fq Rq; texts].
  all: exists (List.length ts - S k); split; [lia|]; eexists (S k), _, _, _, _; split; [reflexivity | split; [|split; [|split; [|split; [|]]]]]; try lia.
  all: repeat f_equal; lia.
Qed.
Lemma describe_terms_below : forall refuse j, terms_described refuse j.
Proof.
  intros refuse. induction j as [|j IHt]; intros a t M n B A W Z; [lia|].
  pose proof (describe_arguments_step refuse j IHt) as IHa. unfold arguments_described in IHa. unfold terms_described in IHt.
  enter. repeat bind. destruct t as [i | w s v | d ts | o w s ts | Dm i ts | Dm ts | Fm b | o T ts]; known_members; shapes; texts.
  all: some_text_tac.
Qed.
Lemma describe_term_spec : describes (of_term "describe" 2) enc_term fits_term.
Proof. intros refuse a t M n B A W. exact (describe_terms_below refuse _ a t M n B A W (Nat.lt_succ_diag_r _)). Qed.
Lemma describe_arguments_spec : forall refuse a ts M n,
  below n M -> gives M a (VVec (RClass C_Term) (map enc_term ts)) -> fits_size (List.length ts) -> every fits_term ts ->
  pure (kernel refuse (of_term "describe_arguments" 0) [a]) M n some_text only_allocation.
Proof.
  intros refuse a ts M n B A L W.
  exact (describe_arguments_step refuse _ (describe_terms_below refuse _) a ts M n B A L W (Nat.lt_succ_diag_r _)).
Qed.
Definition describe_term_rule := rule describe_term_spec.
#[export] Hint Resolve describe_term_rule | 1 : kernel_specs.
Definition describe_arguments_rule := rule describe_arguments_spec.
#[export] Hint Resolve describe_arguments_rule | 1 : kernel_specs.

Lemma describe_proposition_spec : describes (of_proposition "describe" 0) enc_prop fits_prop.
Proof.
  intros refuse a P M n B A W. bounded (native_prop_size P) by j. revert a P M n B A W.
  induction j as [|j IH]; intros a P M n B A W Z; [lia|].
  enter. repeat bind. destruct P; known_members; shapes; texts.
  all: some_text_tac.
Qed.
Definition describe_proposition_rule := rule describe_proposition_spec.
#[export] Hint Resolve describe_proposition_rule | 1 : kernel_specs.

(* The same for the objects of the model's trees. *)
Lemma describe_tree_spec : describes (of_term "describe" 2) enc_of_term term_fits.
Proof. intros refuse a t M n B A W. eapply describe_term_spec; [exact B | exact A | apply term_fits_iff, W]. Qed.
Lemma describe_statement_spec : describes (of_proposition "describe" 0) enc_of_prop prop_fits.
Proof. intros refuse a P M n B A W. eapply describe_proposition_spec; [exact B | exact A | apply prop_fits_iff, W]. Qed.
Definition describe_tree_rule := rule describe_tree_spec.
#[export] Hint Resolve describe_tree_rule | 2 : kernel_specs.
Definition describe_statement_rule := rule describe_statement_spec.
#[export] Hint Resolve describe_statement_rule | 2 : kernel_specs.
