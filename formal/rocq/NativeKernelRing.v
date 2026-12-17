(* Ring operations and integer bounds in kernel/src/arithmetic.cpp. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelPolynomials.
From CppL Require Import NativeCxxDepth NativeCxxProgramDepth NativeKernelSizes.
From CppL Require NativeComparatorLaws NativeTermIdentity NativeTermOrder.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
#[local] Unset Lia Cache.
Local Open Scope nat_scope.

Abbreviation here name nth := ltac:(function_number "kernel/src/arithmetic.cpp" name nth) (only parsing).
Abbreviation term_header name nth := ltac:(function_number "kernel/include/cppl/kernel/term.hpp" name nth) (only parsing).

Lemma inlined_term_literal : inlined (term_header "Term::literal" 0). Proof. constructor. Qed.
Lemma inlined_term_primitive : inlined (term_header "Term::primitive" 0). Proof. constructor. Qed.
Lemma inlined_is_arithmetic : inlined (term_function "is_arithmetic" 0). Proof. constructor. Qed.
Lemma inlined_arity : inlined (term_function "arity" 1). Proof. constructor. Qed.
Lemma inlined_fail : inlined (here "fail" 0). Proof. constructor. Qed.
Lemma inlined_overflow : inlined (here "overflow" 0). Proof. constructor. Qed.
#[local] Hint Resolve inlined_term_literal inlined_term_primitive inlined_is_arithmetic inlined_arity : inlined_functions.
#[export] Hint Resolve inlined_fail inlined_overflow : inlined_functions.

(* ------------------------------------------------------------------------ *)
(* Integer types, and machine steps the tactics of NativeKernelLogic leave.  *)

Lemma supported_sign : forall w s, supported_int w (sign_number s) = int_ty_ok w s.
Proof.
  intros w []; unfold supported_int, NativeKernelTypes.machine, unbounded, int_ty_ok; cbn [sign_number Nat.ltb Nat.leb Nat.eqb];
    destruct (int_ok w), (Nat.eqb w 0); reflexivity.
Qed.
Lemma unbounded_sign : forall w s, unbounded w (sign_number s) = Nat.eqb w 0 && s.
Proof. intros w []; unfold unbounded; cbn [sign_number Nat.eqb]; destruct (Nat.eqb w 0); reflexivity. Qed.
Lemma machine_sign : forall w s, NativeKernelTypes.machine w (sign_number s) = int_ok w.
Proof. intros w []; unfold NativeKernelTypes.machine; cbn [sign_number Nat.ltb Nat.leb]; destruct (int_ok w); reflexivity. Qed.
Lemma supported_cases : forall w s, int_ty_ok w s = true -> (w = 0%nat /\ s = true) \/ (1 <= w <= 64)%nat.
Proof.
  intros w s H. unfold int_ty_ok, int_ok in H. apply orb_true_iff in H as [H|H].
  - apply andb_prop in H as [H1 H2]. apply Nat.leb_le in H1, H2. right. lia.
  - apply andb_prop in H as [H1 H2]. apply Nat.eqb_eq in H1. left. split; assumption.
Qed.
Lemma machine_ok : forall w, (1 <= w <= 64)%nat -> int_ok w = true.
Proof. intros w H. unfold int_ok. apply andb_true_intro. split; apply Nat.leb_le; lia. Qed.
Lemma power_bounds : forall w, (w <= 64)%nat -> (1 <= 2 ^ Z.of_nat w <= 18446744073709551616)%Z.
Proof.
  intros w H. split; [pose proof (Z.pow_pos_nonneg 2 (Z.of_nat w)); lia|].
  change 18446744073709551616%Z with (2 ^ 64)%Z. apply Z.pow_le_mono_r; lia.
Qed.
Lemma half_bounds : forall w, (1 <= w <= 64)%nat ->
  (1 <= 2 ^ (Z.of_nat w - 1) <= 9223372036854775808)%Z /\ (2 ^ Z.of_nat w = 2 * 2 ^ (Z.of_nat w - 1))%Z.
Proof.
  intros w H. split; [split|].
  - pose proof (Z.pow_pos_nonneg 2 (Z.of_nat w - 1)). lia.
  - change 9223372036854775808%Z with (2 ^ 63)%Z. apply Z.pow_le_mono_r; lia.
  - rewrite <- Z.pow_succ_r by lia. f_equal. lia.
Qed.
(* A supported type is @Z, or a machine type of either signedness, whose
   powers are bounded numerals. *)
Ltac supported_case w s H :=
  destruct (supported_cases w s H) as [[-> ->] | ?];
  [| let P := fresh "P" in let Q := fresh "P" in let R := fresh "P" in
     pose proof (power_bounds w ltac:(lia)) as P; pose proof (half_bounds w ltac:(lia)) as [Q R];
     assert (int_ok w = true) by (apply machine_ok; lia); assert (Nat.eqb w 0 = false) by (apply Nat.eqb_neq; lia);
     destruct s].

(* std::strong_ordering of integers, static_cast of an enumeration, and a
   subscript of a vector of the caller. *)
Lemma wp_order_ints : forall refuse k x l y c (Q : state -> value -> Prop) E s,
  both k l = Some c -> in_kind c x = true -> in_kind c y = true -> Q s (VOrder (Z.compare x y)) ->
  wp (binary refuse BSpaceship (VInt k x) (VInt l y)) Q E s.
Proof. intros refuse k x l y c Q E s H X Y K. unfold binary, order_int. rewrite H, !convert_in_kind by assumption. apply wp_ret, K. Qed.
Lemma wp_cast_enum : forall k e z z' (Q : state -> value -> Prop) E s,
  convert k z = z' -> Q s (VInt k z') -> wp (cast (RInt k) (VEnum e z)) Q E s.
Proof. intros k e z z' Q E s C H. subst. apply wp_ret, H. Qed.
Lemma wp_initialize_braced : forall refuse layout k l z (Q : state -> value -> Prop) E s,
  in_kind k z = true -> Q s (VInt k z) -> wp (initialize refuse layout (RInt k) (VInit [VInt l z])) Q E s.
Proof. intros refuse layout k l z Q E s H K. unfold initialize, conversion_depth. cbn [coerce]. rewrite H. apply wp_ret, K. Qed.
Lemma wp_subscript_at : forall M p t xs i x (Q : state -> rv -> Prop) E s,
  fetch M p = Some (VVec t xs) -> extends M (memory s) -> nth_error xs i = Some x ->
  (forall q, fetch M q = Some x -> root q = root p -> Q s (RLoc q)) ->
  wp (subscript (RLoc p) (VInt (KU 64) (Z.of_nat i))) Q E s.
Proof.
  intros M p t xs i x Q E s F X N K. unfold subscript. cbn [index_value].
  replace (0 <=? Z.of_nat i)%Z with true by (symmetry; apply Z.leb_le; lia). rewrite Nat2Z.id.
  apply wp_chain_ret. apply wp_chain. eapply wp_load; [eapply fetch_extends; eauto | reflexivity |].
  assert (L : (i < List.length xs)%nat) by (apply nth_error_Some; congruence).
  cbv beta iota. rewrite (proj2 (Nat.ltb_lt _ _) L). apply wp_chain. eapply (wp_part M); [exact F | exact X | exact N |].
  intros q Fq Rq. apply wp_ret. apply K; assumption.
Qed.


(* ------------------------------------------------------------------------ *)
(* Residues.                                                                  *)

Lemma word_divides : forall w, (0 <= w <= 64)%Z -> (2 ^ w | 18446744073709551616)%Z.
Proof.
  intros w H. exists (2 ^ (64 - w))%Z. change 18446744073709551616%Z with (2 ^ 64)%Z.
  rewrite <- Z.pow_add_r by lia. f_equal. lia.
Qed.
Lemma land_ones_mod : forall a w, (0 <= w <= 64)%Z -> Z.land (a mod 18446744073709551616) (2 ^ w - 1) = (a mod 2 ^ w)%Z.
Proof.
  intros a w H. replace (2 ^ w - 1)%Z with (Z.ones w) by (rewrite Z.ones_equiv; lia).
  rewrite Z.land_ones by lia. apply Z.mod_mod_divide, word_divides, H.
Qed.
Lemma mod_word_sum : forall x y,
  ((x mod 18446744073709551616 + y mod 18446744073709551616) mod 18446744073709551616 = (x + y) mod 18446744073709551616)%Z.
Proof. intros. rewrite <- Zplus_mod. reflexivity. Qed.
Lemma mod_word_product : forall x y,
  ((x mod 18446744073709551616 * (y mod 18446744073709551616)) mod 18446744073709551616 = (x * y) mod 18446744073709551616)%Z.
Proof. intros. rewrite <- Zmult_mod. reflexivity. Qed.
Lemma mod_word_negate : forall x,
  ((18446744073709551616 - 1 - x mod 18446744073709551616 + 1) mod 18446744073709551616 = (- x) mod 18446744073709551616)%Z.
Proof.
  intros x. replace (18446744073709551616 - 1 - x mod 18446744073709551616 + 1)%Z
    with (- x + (x / 18446744073709551616 + 1) * 18446744073709551616)%Z
    by (pose proof (Z.div_mod x 18446744073709551616 ltac:(lia)); lia).
  apply Z_mod_plus_full.
Qed.
(* What a residue's operations leave, at a supported machine width. *)
Lemma residue_mask : forall a w, (1 <= w <= 64)%nat ->
  Z.land (a mod 18446744073709551616) (2 ^ Z.of_nat w - 1) = (a mod tmod w)%Z.
Proof. intros a [|w] H; [lia|]. cbn [tmod]. unfold modulus. apply land_ones_mod. lia. Qed.
Lemma tmod_machine : forall w, (1 <= w)%nat -> tmod w = (2 ^ Z.of_nat w)%Z. Proof. intros [|w] H; [lia | reflexivity]. Qed.
Lemma wrap_value : forall w s c, (1 <= w <= 64)%nat ->
  twrap w s c = (if s && (2 ^ (Z.of_nat w - 1) <=? c mod 2 ^ Z.of_nat w) then c mod 2 ^ Z.of_nat w - 2 ^ Z.of_nat w
                 else c mod 2 ^ Z.of_nat w)%Z.
Proof.
  intros [|w] s c H; [lia|]. cbn [twrap]. unfold wrap, max_int, modulus. destruct s; cbn [andb]; [|reflexivity].
  destruct (Z.ltb_spec (2 ^ (Z.of_nat (S w) - 1) - 1) (c mod 2 ^ Z.of_nat (S w))),
           (Z.leb_spec (2 ^ (Z.of_nat (S w) - 1)) (c mod 2 ^ Z.of_nat (S w))); lia.
Qed.
Lemma twrap_unbounded : forall s c, twrap 0 s c = c.
Proof. reflexivity. Qed.
Lemma wrapped_twrap : forall w s z, int_ty_ok w s = true -> wrapped w (sign_number s) z = twrap w s z.
Proof.
  intros w s z H. unfold wrapped. rewrite unbounded_sign, machine_sign. destruct (supported_cases w s H) as [[-> ->]|R]; [reflexivity|].
  rewrite (proj2 (Nat.eqb_neq w 0) ltac:(lia)), machine_ok by lia. cbn [andb]. rewrite wrap_value by lia.
  destruct s; reflexivity.
Qed.
Lemma representable_machine : forall w s z, (1 <= w <= 64)%nat -> representable w (sign_number s) z = tin_rangeb w s z.
Proof.
  intros [|w] s z H; [lia|]. unfold representable, tin_rangeb, in_rangeb, lowest_value, highest_value, min_int, max_int.
  rewrite unbounded_sign, machine_sign, machine_ok by lia. destruct s; reflexivity.
Qed.
Lemma tin_range_wide : forall w s z, int_ty_ok w s = true -> fits_wide z -> fits_wide (twrap w s z).
Proof.
  intros w s z H Z. destruct (supported_cases w s H) as [[-> ->]|R]; [exact Z|].
  pose proof (twrap_in_range w s z) as T. destruct w as [|w]; [lia|]. cbn [tin_range] in T. unfold Semantics.in_range, min_int, max_int in T.
  pose proof (Z.pow_le_mono_r 2 (Z.of_nat (S w)) 64 ltac:(lia) ltac:(lia)).
  pose proof (Z.pow_le_mono_r 2 (Z.of_nat (S w) - 1) 64 ltac:(lia) ltac:(lia)).
  pose proof (Z.pow_pos_nonneg 2 (Z.of_nat (S w) - 1) ltac:(lia) ltac:(lia)).
  unfold fits_wide. destruct s; lia.
Qed.
(* A decided range test as bounds, and its conversion as the identity. *)
Lemma in_kind_outside : forall k z, in_kind k z = false -> ~ (lowest k <= z <= highest k)%Z.
Proof. intros k z H R. rewrite (in_range k z R) in H. discriminate. Qed.
Lemma representable_unbounded : forall z, representable 0 (sign_number true) z =
  ((-170141183460469231731687303715884105727 <=? z) && (z <=? 170141183460469231731687303715884105727))%Z.
Proof. reflexivity. Qed.
Ltac kinds :=
  repeat match goal with
  | D : representable 0 (sign_number true) ?z = true |- _ =>
      let R := fresh "R" in let R' := fresh "R" in
      rewrite representable_unbounded in D; apply andb_prop in D as [R R']; apply Z.leb_le in R; apply Z.leb_le in R'
  | D : representable 0 (sign_number true) ?z = false |- _ =>
      rewrite representable_unbounded in D; apply andb_false_iff in D as [D|D]; apply Z.leb_gt in D
  | D : in_kind ?k ?z = true |- _ =>
      let R := fresh "R" in pose proof (in_kind_range k z D) as R;
      lazymatch type of R with (?l <= _ <= ?h)%Z =>
        let l' := eval vm_compute in l in let h' := eval vm_compute in h in change (l' <= z <= h')%Z in R end;
      rewrite ?(convert_in_kind k z D) in *; clear D
  | D : in_kind ?k ?z = false |- _ =>
      let R := fresh "R" in pose proof (in_kind_outside k z D) as R;
      lazymatch type of R with ~ (?l <= _ <= ?h)%Z =>
        let l' := eval vm_compute in l in let h' := eval vm_compute in h in change (~ (l' <= z <= h')%Z) in R end;
      clear D
  end.
Ltac type_test :=
  rewrite ?unbounded_sign, ?machine_sign, ?supported_sign;
  repeat match goal with
  | H : Nat.eqb ?w 0 = _ |- context [Nat.eqb ?w 0] => rewrite H
  | H : int_ok ?w = _ |- context [int_ok ?w] => rewrite H
  | H : int_ty_ok ?w ?s = _ |- context [int_ty_ok ?w ?s] => rewrite H
  end;
  cbn [andb orb negb Nat.eqb sign_number].
Ltac extra_step :=
  lazymatch goal with
  | |- wp (if ?b then _ else _) _ _ _ =>
      match b with
      | context [unbounded _ _] => progress type_test
      | context [NativeKernelTypes.machine _ _] => progress type_test
      | context [supported_int _ _] => progress type_test
      (* tests on unknown integers, which the evaluation of step unfolds *)
      | context [representable _ _ _] => split_if; kinds
      | context [in_kind _ _] => split_if; kinds
      end
  | |- wp (binary _ BSpaceship (VInt _ _) (VInt _ _)) _ _ _ => eapply wp_order_ints; [reflexivity | range | range | cbv beta iota]
  | |- wp (cast (RInt _) (VEnum _ _)) _ _ _ => eapply wp_cast_enum; [convert_tac | cbv beta iota]
  | |- wp (initialize _ _ _ (VOrder _)) _ _ _ => apply wp_initialize_same; [reflexivity | cbv beta iota]
  | |- wp (subscript (RLoc ?p) (VInt (KU 64) (Z.of_nat _))) _ _ _ =>
      let b := base_place p in
      match goal with H : fetch ?M b = Some _ |- _ =>
        let q := fresh "q" in let F := fresh "F" in let R := fresh "R" in
        eapply (wp_subscript_at M); [fetch_tac | cbn [memory]; extends_tac | eassumption | intros q F R; cbv beta iota] end
  (* a part of a local object below younger cells *)
  | |- wp (part ?p _) _ _ _ =>
      eapply wp_part_at; [cbn [root member memory at_cell]; lookup_tac
                         | unfold current; cbn [version generation member at_cell]; rewrite ?Nat.eqb_refl; reflexivity
                         | cbn [generation]; match goal with |- context [extend ?g ?q ?st] =>
                             let r := eval unfold extend, is_dynamic, member, at_cell in (extend g q st) in
                             let r := eval cbn [root version path List.app] in r in change (extend g q st) with r end;
                           cbv beta iota]
  | |- wp (swap (RLoc _) (RLoc _)) _ _ _ => unfold swap
  | |- wp (overflowing _ (VInt _ _) (VInt _ _) (VPtr (Some _))) _ _ _ => unfold overflowing; cbv beta iota zeta
  (* the result of __builtin_*_overflow, decided by whether it overflows *)
  | |- wp (store _ _ (VInt ?k (convert ?k ?z))) _ _ _ =>
      lazymatch goal with |- context [in_kind k z] => let K := fresh "K" in destruct (in_kind k z) eqn:K; kinds end
  end.
(* A value of the type the program computes, named with its bounds, so that the
   evaluation of the semantics does not unfold it. *)
Lemma wrapped_wide : forall w s c, int_ty_ok w s = true -> fits_wide c -> fits_wide (wrapped w (sign_number s) c).
Proof. intros w s c S C. rewrite wrapped_twrap by exact S. apply tin_range_wide; assumption. Qed.
Ltac hide_value t L :=
  let z := fresh "z" in let Ez := fresh "Ez" in let Z := fresh "Z" in
  remember t as z eqn:Ez; assert (Z : fits_wide z) by (rewrite Ez; apply L; [assumption | fits_tac]);
  change (-170141183460469231731687303715884105728 <= z < 170141183460469231731687303715884105728)%Z in Z.
Ltac hide_values :=
  lazymatch goal with |- wp ?m _ _ _ =>
    match m with
    | context [wrapped ?w (sign_number ?s) ?c] => hide_value (wrapped w (sign_number s) c) (wrapped_wide w s c)
    | context [twrap ?w ?s ?c] => hide_value (twrap w s c) (tin_range_wide w s c)
    end
  end.
(* a value the proof has already decided *)
Ltac known_values :=
  match goal with
  | L : lit_value ?w ?s ?t = _ |- context [lit_value ?w ?s ?t] => rewrite L; cbn [option_map]
  | L : has_type ?r ?u = _ |- context [has_type ?r ?u] => rewrite L
  end.
(* {a, b} for a std::vector<Term> of two terms: the allocation and the two
   terms as they are, without the coercion of each written out. *)
Lemma initialize_terms2 : forall refuse x y,
  initialize refuse kernel_layout (RVec (RClass C_Term)) (VInit [enc_of_term x; enc_of_term y]) =
  (allocate refuse;; ret (VVec (RClass C_Term) [enc_of_term x; enc_of_term y])).
Proof. intros refuse x y. destruct x, y; reflexivity. Qed.
Lemma initialize_nodes2 : forall refuse xs ys,
  initialize refuse kernel_layout (RVec (RClass C_Term)) (VInit [VObj C_Term xs; VObj C_Term ys]) =
  (allocate refuse;; ret (VVec (RClass C_Term) [VObj C_Term xs; VObj C_Term ys])).
Proof. reflexivity. Qed.
Ltac go' :=
  repeat lazymatch goal with
  (* Wide{...} of an unknown integer: its range decides, or the run stops here *)
  | |- wp (initialize _ _ (RInt _) (VInit [VInt _ _])) _ _ _ => eapply wp_initialize_braced; [solve [range] | cbv beta iota]
  (* a range that range left open, about the length of a known list *)
  | |- (_ <= _ <= _)%Z => solve [cbn [List.length map] in *; rewrite ?length_map in *; lia]
  | |- wp (part _ (PIdx (Z.to_nat ?z))) _ _ _ => closed_number z; let k := eval vm_compute in (Z.to_nat z) in change (Z.to_nat z) with k
  | |- wp (initialize _ kernel_layout (RVec (RClass _)) (VInit [enc_of_term _; enc_of_term _])) _ _ _ => rewrite initialize_terms2
  | |- wp (initialize _ kernel_layout (RVec (RClass _)) (VInit [_; _])) _ _ _ =>
      rewrite ?enc_term_lit; rewrite initialize_nodes2
  | _ => first [hide_values | known_values | extra_step | step]
  end.
Ltac clean_types := rewrite ?machine_sign, ?unbounded_sign, ?supported_sign in *.
Ltac run' := repeat (go'; try (split_if; kinds; try (exfalso; first [congruence | lia | clean_types; congruence
  | cbn [sign_number List.length] in *; rewrite ?length_map in *; lia]))).


(* A result of a function returning std::expected<Wide, CoreError>. *)
Definition wide (z : Z) : value := V_wide z.
Definition ring_result (w : nat) (z : Z) : rv -> Prop :=
  expects (RInt (KI 128)) wide (fun x => x = (z mod tmod w)%Z /\ coefficient_range w x).

Lemma mask_spec : forall refuse a w s M n,
  below n M -> gives M a (V_int w s) -> (1 <= w <= 64)%nat ->
  pure (kernel refuse (here "mask" 0) [a]) M n (yields (VInt (KU 64) (2 ^ Z.of_nat w - 1))) only_allocation.
Proof.
  intros refuse a w s M n B A W. pose proof (power_bounds w ltac:(lia)) as P. numerals. enter. repeat bind. shapes. run'.
  - assert (w = 64%nat) as -> by lia. leave. reflexivity.
  - leave. f_equal. f_equal. rewrite Z.mul_1_l, (Z.mod_small (2 ^ Z.of_nat w)) by (split; [lia|];
      apply (Z.pow_lt_mono_r 2 (Z.of_nat w) 64); lia).
    rewrite Z.mod_small; [reflexivity|]. split; [lia|]. pose proof (Z.pow_lt_mono_r 2 (Z.of_nat w) 64 ltac:(lia) ltac:(lia) ltac:(lia)). lia.
Qed.
#[export] Hint Resolve mask_spec : kernel_specs.

Lemma half_spec : forall refuse a w s M n,
  below n M -> gives M a (V_int w s) -> (1 <= w <= 64)%nat ->
  pure (kernel refuse (here "half" 0) [a]) M n (yields (VInt (KU 64) (2 ^ (Z.of_nat w - 1)))) only_allocation.
Proof.
  intros refuse a w s M n B A W. pose proof (half_bounds w W) as [P _]. numerals. enter. repeat bind. shapes. run'.
  leave. f_equal. f_equal. rewrite ?Z.mul_1_l, ?Z.mod_small by lia. reflexivity.
Qed.
#[export] Hint Resolve half_spec : kernel_specs.

Lemma residue_spec : forall refuse a c M n,
  below n M -> gives M a (V_wide c) -> fits_wide c ->
  pure (kernel refuse (here "residue" 0) [a]) M n (yields (VInt (KU 64) (c mod 18446744073709551616)%Z)) only_allocation.
Proof.
  intros refuse a c M n B A C. numerals. enter. repeat bind. shapes. run'.
  leave. f_equal. f_equal. power_numeral. apply Z.mod_mod_divide. exists 18446744073709551616%Z. reflexivity.
Qed.
#[export] Hint Resolve residue_spec : kernel_specs.

Ltac leave_ring :=
  leave; first [ right; eexists; split; [reflexivity | unfold core_error; do 2 eexists; split; [| reflexivity]; lia]
               | left; eexists; split; [reflexivity | ] ].
Ltac close_ring :=
  rewrite ?mod_word_sum, ?mod_word_product, ?residue_mask, ?tmod_machine, ?coefficient_range_unbounded by lia;
  split; [reflexivity | first [apply coefficient_range_mod; lia | cbn [coefficient_range]; power_numeral; lia]].
(* A Wide returned as a Wide, when the semantics could not see it in range. *)
Lemma centered_small : forall z, (-170141183460469231731687303715884105728 <= z < 170141183460469231731687303715884105728)%Z ->
  ((z + 170141183460469231731687303715884105728) mod 340282366920938463463374607431768211456 - 170141183460469231731687303715884105728)%Z = z.
Proof. intros z H. rewrite Z.mod_small by lia. lia. Qed.
Lemma rval_wide : forall x y, x = y -> RVal (V_wide x) = RVal (V_wide y).
Proof. intros x y ->. reflexivity. Qed.
(* A Wide result: the residues read at the width, then the tests decided. *)
Ltac close_wide :=
  leave; subst; unfold yields; apply rval_wide; unfold min_int, max_int in *; cbn [tmod twrap] in *;
  rewrite ?residue_mask, ?tmod_machine in * by lia; rewrite ?wrap_value by lia; rewrite ?Z.mod_mod by lia;
  booleans; rewrite ?centered_small by lia; lia.

Lemma ring_add_spec : forall refuse a b c w s x y M n,
  below n M -> gives M a (V_int w s) -> gives M b (V_wide x) -> gives M c (V_wide y) ->
  int_ty_ok w s = true -> fits_width w -> fits_wide x -> fits_wide y ->
  pure (kernel refuse (here "ring_add" 0) [a; b; c]) M n (ring_result w (x + y)) only_allocation.
Proof.
  intros refuse a b c w s x y M n B A1 A2 A3 S W X Y. unfold ring_result.
  supported_case w s S; numerals; enter; repeat bind; shapes; run'.
  all: leave_ring; close_ring.
Qed.
#[export] Hint Resolve ring_add_spec : kernel_specs.

Lemma ring_multiply_spec : forall refuse a b c w s x y M n,
  below n M -> gives M a (V_int w s) -> gives M b (V_wide x) -> gives M c (V_wide y) ->
  int_ty_ok w s = true -> fits_width w -> fits_wide x -> fits_wide y ->
  pure (kernel refuse (here "ring_multiply" 0) [a; b; c]) M n (ring_result w (x * y)) only_allocation.
Proof.
  intros refuse a b c w s x y M n B A1 A2 A3 S W X Y. unfold ring_result.
  supported_case w s S; numerals; enter; repeat bind; shapes; run'.
  all: leave_ring; close_ring.
Qed.
#[export] Hint Resolve ring_multiply_spec : kernel_specs.

(* The negation of a coefficient of the type: its magnitude does not grow. *)
Lemma ring_negate_spec : forall refuse a b w s c M n,
  below n M -> gives M a (V_int w s) -> gives M b (V_wide c) -> int_ty_ok w s = true -> fits_width w -> coefficient_range w c ->
  pure (kernel refuse (here "ring_negate" 0) [a; b]) M n (yields (V_wide ((- c) mod tmod w))) only_allocation.
Proof.
  intros refuse a b w s c M n B A1 A2 S W C.
  supported_case w s S; pose proof (fun H => coefficient_range_wide _ c H C) as Cw; specialize (Cw ltac:(lia)); cbn [coefficient_range] in C;
    numerals; enter; repeat bind; shapes; run'.
  all: leave; f_equal; f_equal; rewrite ?coefficient_range_unbounded, ?mod_word_negate, ?residue_mask by lia; reflexivity.
Qed.
#[export] Hint Resolve ring_negate_spec : kernel_specs.

Lemma minus_one_spec : forall refuse a w s M n,
  below n M -> gives M a (V_int w s) -> int_ty_ok w s = true -> fits_width w ->
  pure (kernel refuse (here "minus_one" 0) [a]) M n (yields (V_wide (tmod w - 1))) only_allocation.
Proof.
  intros refuse a w s M n B A S W. supported_case w s S; numerals; enter; repeat bind; shapes; run'.
  all: close_wide.
Qed.
#[export] Hint Resolve minus_one_spec : kernel_specs.

Lemma coefficient_of_spec : forall refuse a b w s v M n,
  below n M -> gives M a (V_int w s) -> gives M b (V_wide v) -> int_ty_ok w s = true -> fits_width w -> fits_wide v ->
  pure (kernel refuse (here "coefficient_of" 0) [a; b]) M n (ring_result w v) only_allocation.
Proof.
  intros refuse a b w s v M n B A1 A2 S W V. unfold ring_result.
  supported_case w s S; numerals; enter; repeat bind; shapes; run'.
  all: leave_ring; close_ring.
Qed.
#[export] Hint Resolve coefficient_of_spec : kernel_specs.

(* value_of, integer_at and literal_integer read a value in the type's range. *)
Lemma value_of_spec : forall refuse a b w s c M n,
  below n M -> gives M a (V_int w s) -> gives M b (V_wide c) -> int_ty_ok w s = true -> fits_width w -> fits_wide c ->
  pure (kernel refuse (here "value_of" 0) [a; b]) M n (yields (V_wide (twrap w s c))) only_allocation.
Proof.
  intros refuse a b w s c M n B A1 A2 S W C.
  supported_case w s S; numerals; enter; repeat bind; shapes; run'.
  all: close_wide.
Qed.
#[export] Hint Resolve value_of_spec : kernel_specs.

Lemma integer_at_spec : forall refuse a b w s v M n,
  below n M -> gives M a (V_int w s) -> gives M b (V_wide v) -> int_ty_ok w s = true -> fits_width w -> fits_wide v ->
  pure (kernel refuse (here "integer_at" 0) [a; b]) M n (yields (V_wide (twrap w s v))) only_allocation.
Proof.
  intros refuse a b w s v M n B A1 A2 S W V.
  supported_case w s S; numerals; enter; repeat bind; shapes; run'.
  all: close_wide.
Qed.
#[export] Hint Resolve integer_at_spec : kernel_specs.

Lemma literal_integer_spec : forall refuse a w s v M n,
  below n M -> gives M a (VObj C_Literal [(F_type, V_int w s); (F_value, V_wide v)]) ->
  int_ty_ok w s = true -> fits_width w -> fits_wide v ->
  pure (kernel refuse (here "literal_integer" 0) [a]) M n (yields (V_wide (twrap w s v))) only_allocation.
Proof.
  intros refuse a w s v M n B A S W V. pose proof (tin_range_wide w s v S V) as T. numerals. enter. repeat bind. run'. leave. reflexivity.
Qed.
#[export] Hint Resolve literal_integer_spec : kernel_specs.

Lemma literal_of_spec : forall refuse a b w s c M n,
  below n M -> gives M a (V_int w s) -> gives M b (V_wide c) -> int_ty_ok w s = true -> fits_width w -> fits_wide c ->
  pure (kernel refuse (here "literal_of" 0) [a; b]) M n (yields (enc_of_term (litw w s c))) only_allocation.
Proof.
  intros refuse a b w s c M n B A1 A2 S W C. pose proof (tin_range_wide w s c S C) as T.
  numerals. enter. repeat bind. run'.
  all: leave; subst; rewrite wrapped_twrap by exact S; unfold litw; rewrite enc_term_lit; reflexivity.
Qed.
#[export] Hint Resolve literal_of_spec : kernel_specs.

Lemma lowest_spec : forall refuse a w s M n,
  below n M -> gives M a (V_int w s) -> (1 <= w <= 64)%nat ->
  pure (kernel refuse (here "lowest" 0) [a]) M n (yields (V_wide (min_int w s))) only_allocation.
Proof.
  intros refuse a w s M n B A W. pose proof (half_bounds w W) as [P _].
  destruct s; numerals; enter; repeat bind; shapes; run'; close_wide.
Qed.
Lemma highest_spec : forall refuse a w s M n,
  below n M -> gives M a (V_int w s) -> (1 <= w <= 64)%nat ->
  pure (kernel refuse (here "highest" 0) [a]) M n (yields (V_wide (max_int w s))) only_allocation.
Proof.
  intros refuse a w s M n B A W. pose proof (half_bounds w W) as [P Q]. pose proof (power_bounds w ltac:(lia)).
  destruct s; numerals; enter; repeat bind; shapes; run'; close_wide.
Qed.
#[export] Hint Resolve lowest_spec highest_spec : kernel_specs.
