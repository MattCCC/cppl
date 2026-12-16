(* The functions of kernel/src/arithmetic.cpp, run from their source: the order
   of terms, the polynomials of a ring of integers, and the normal form of an
   integer primitive. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelPolynomials.
From CppL Require NativeComparatorLaws NativeTermIdentity NativeTermOrder.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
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
Proof. intros refuse k x l y c Q E s H X Y K. unfold binary, order_int. rewrite H, !convert_in_kind by assumption. exact K. Qed.
Lemma wp_cast_enum : forall k e z z' (Q : state -> value -> Prop) E s,
  convert k z = z' -> Q s (VInt k z') -> wp (cast (RInt k) (VEnum e z)) Q E s.
Proof. intros k e z z' Q E s C H. subst. exact H. Qed.
Lemma wp_initialize_braced : forall refuse layout k l z (Q : state -> value -> Prop) E s,
  in_kind k z = true -> Q s (VInt k z) -> wp (initialize refuse layout (RInt k) (VInit [VInt l z])) Q E s.
Proof. intros refuse layout k l z Q E s H K. unfold initialize, conversion_depth. cbn [coerce]. rewrite H. exact K. Qed.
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
Ltac go' :=
  repeat lazymatch goal with
  (* Wide{...} of an unknown integer: its range decides, or the run stops here *)
  | |- wp (initialize _ _ (RInt _) (VInit [VInt _ _])) _ _ _ => eapply wp_initialize_braced; [solve [range] | cbv beta iota]
  (* a range that range left open, about the length of a known list *)
  | |- (_ <= _ <= _)%Z => solve [cbn [List.length map] in *; rewrite ?length_map in *; lia]
  | |- wp (part _ (PIdx (Z.to_nat ?z))) _ _ _ => closed_number z; let k := eval vm_compute in (Z.to_nat z) in change (Z.to_nat z) with k
  | _ => first [hide_values | known_values | extra_step | step]
  end.
Ltac clean_types := rewrite ?machine_sign, ?unbounded_sign, ?supported_sign in *.
Ltac run' := repeat (go'; try (split_if; kinds; try (exfalso; first [congruence | lia | clean_types; congruence
  | cbn [sign_number List.length] in *; rewrite ?length_map in *; lia]))).


(* A result of a function returning std::expected<Wide, CoreError>. *)
Definition wide (z : Z) : value := V_wide z.
Definition ring_result (w : nat) (z : Z) : rv -> Prop :=
  expects (RInt (KI 128)) wide (fun x => x = (z mod tmod w)%Z /\ coefficient_range w x).

Lemma mask_spec : forall refuse fuel a w s M n,
  below n M -> gives M a (V_int w s) -> (1 <= w <= 64)%nat ->
  pure (kernel refuse fuel (here "mask" 0) [a]) M n (yields (VInt (KU 64) (2 ^ Z.of_nat w - 1))) only_allocation.
Proof.
  intros refuse fuel a w s M n B A W. pose proof (power_bounds w ltac:(lia)) as P. numerals. enter. repeat bind. shapes. run'.
  - assert (w = 64%nat) as -> by lia. leave. reflexivity.
  - leave. f_equal. f_equal. rewrite Z.mul_1_l, (Z.mod_small (2 ^ Z.of_nat w)) by (split; [lia|];
      apply (Z.pow_lt_mono_r 2 (Z.of_nat w) 64); lia).
    rewrite Z.mod_small; [reflexivity|]. split; [lia|]. pose proof (Z.pow_lt_mono_r 2 (Z.of_nat w) 64 ltac:(lia) ltac:(lia) ltac:(lia)). lia.
Qed.
#[export] Hint Resolve mask_spec : kernel_specs.

Lemma half_spec : forall refuse fuel a w s M n,
  below n M -> gives M a (V_int w s) -> (1 <= w <= 64)%nat ->
  pure (kernel refuse fuel (here "half" 0) [a]) M n (yields (VInt (KU 64) (2 ^ (Z.of_nat w - 1)))) only_allocation.
Proof.
  intros refuse fuel a w s M n B A W. pose proof (half_bounds w W) as [P _]. numerals. enter. repeat bind. shapes. run'.
  leave. f_equal. f_equal. rewrite ?Z.mul_1_l, ?Z.mod_small by lia. reflexivity.
Qed.
#[export] Hint Resolve half_spec : kernel_specs.

Lemma residue_spec : forall refuse fuel a c M n,
  below n M -> gives M a (V_wide c) -> fits_wide c ->
  pure (kernel refuse fuel (here "residue" 0) [a]) M n (yields (VInt (KU 64) (c mod 18446744073709551616)%Z)) only_allocation.
Proof.
  intros refuse fuel a c M n B A C. numerals. enter. repeat bind. shapes. run'.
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

Lemma ring_add_spec : forall refuse fuel a b c w s x y M n,
  below n M -> gives M a (V_int w s) -> gives M b (V_wide x) -> gives M c (V_wide y) ->
  int_ty_ok w s = true -> fits_width w -> fits_wide x -> fits_wide y ->
  pure (kernel refuse fuel (here "ring_add" 0) [a; b; c]) M n (ring_result w (x + y)) only_allocation.
Proof.
  intros refuse fuel a b c w s x y M n B A1 A2 A3 S W X Y. unfold ring_result.
  supported_case w s S; numerals; enter; repeat bind; shapes; run'.
  all: leave_ring; close_ring.
Qed.
#[export] Hint Resolve ring_add_spec : kernel_specs.

Lemma ring_multiply_spec : forall refuse fuel a b c w s x y M n,
  below n M -> gives M a (V_int w s) -> gives M b (V_wide x) -> gives M c (V_wide y) ->
  int_ty_ok w s = true -> fits_width w -> fits_wide x -> fits_wide y ->
  pure (kernel refuse fuel (here "ring_multiply" 0) [a; b; c]) M n (ring_result w (x * y)) only_allocation.
Proof.
  intros refuse fuel a b c w s x y M n B A1 A2 A3 S W X Y. unfold ring_result.
  supported_case w s S; numerals; enter; repeat bind; shapes; run'.
  all: leave_ring; close_ring.
Qed.
#[export] Hint Resolve ring_multiply_spec : kernel_specs.

(* The negation of a coefficient of the type: its magnitude does not grow. *)
Lemma ring_negate_spec : forall refuse fuel a b w s c M n,
  below n M -> gives M a (V_int w s) -> gives M b (V_wide c) -> int_ty_ok w s = true -> fits_width w -> coefficient_range w c ->
  pure (kernel refuse fuel (here "ring_negate" 0) [a; b]) M n (yields (V_wide ((- c) mod tmod w))) only_allocation.
Proof.
  intros refuse fuel a b w s c M n B A1 A2 S W C.
  supported_case w s S; pose proof (fun H => coefficient_range_wide _ c H C) as Cw; specialize (Cw ltac:(lia)); cbn [coefficient_range] in C;
    numerals; enter; repeat bind; shapes; run'.
  all: leave; f_equal; f_equal; rewrite ?coefficient_range_unbounded, ?mod_word_negate, ?residue_mask by lia; reflexivity.
Qed.
#[export] Hint Resolve ring_negate_spec : kernel_specs.

Lemma minus_one_spec : forall refuse fuel a w s M n,
  below n M -> gives M a (V_int w s) -> int_ty_ok w s = true -> fits_width w ->
  pure (kernel refuse fuel (here "minus_one" 0) [a]) M n (yields (V_wide (tmod w - 1))) only_allocation.
Proof.
  intros refuse fuel a w s M n B A S W. supported_case w s S; numerals; enter; repeat bind; shapes; run'.
  all: close_wide.
Qed.
#[export] Hint Resolve minus_one_spec : kernel_specs.

Lemma coefficient_of_spec : forall refuse fuel a b w s v M n,
  below n M -> gives M a (V_int w s) -> gives M b (V_wide v) -> int_ty_ok w s = true -> fits_width w -> fits_wide v ->
  pure (kernel refuse fuel (here "coefficient_of" 0) [a; b]) M n (ring_result w v) only_allocation.
Proof.
  intros refuse fuel a b w s v M n B A1 A2 S W V. unfold ring_result.
  supported_case w s S; numerals; enter; repeat bind; shapes; run'.
  all: leave_ring; close_ring.
Qed.
#[export] Hint Resolve coefficient_of_spec : kernel_specs.

(* value_of, integer_at and literal_integer read a value in the type's range. *)
Lemma value_of_spec : forall refuse fuel a b w s c M n,
  below n M -> gives M a (V_int w s) -> gives M b (V_wide c) -> int_ty_ok w s = true -> fits_width w -> fits_wide c ->
  pure (kernel refuse fuel (here "value_of" 0) [a; b]) M n (yields (V_wide (twrap w s c))) only_allocation.
Proof.
  intros refuse fuel a b w s c M n B A1 A2 S W C.
  supported_case w s S; numerals; enter; repeat bind; shapes; run'.
  all: close_wide.
Qed.
#[export] Hint Resolve value_of_spec : kernel_specs.

Lemma integer_at_spec : forall refuse fuel a b w s v M n,
  below n M -> gives M a (V_int w s) -> gives M b (V_wide v) -> int_ty_ok w s = true -> fits_width w -> fits_wide v ->
  pure (kernel refuse fuel (here "integer_at" 0) [a; b]) M n (yields (V_wide (twrap w s v))) only_allocation.
Proof.
  intros refuse fuel a b w s v M n B A1 A2 S W V.
  supported_case w s S; numerals; enter; repeat bind; shapes; run'.
  all: close_wide.
Qed.
#[export] Hint Resolve integer_at_spec : kernel_specs.

Lemma literal_integer_spec : forall refuse fuel a w s v M n,
  below n M -> gives M a (VObj C_Literal [(F_type, V_int w s); (F_value, V_wide v)]) ->
  int_ty_ok w s = true -> fits_width w -> fits_wide v ->
  pure (kernel refuse fuel (here "literal_integer" 0) [a]) M n (yields (V_wide (twrap w s v))) only_allocation.
Proof.
  intros refuse fuel a w s v M n B A S W V. pose proof (tin_range_wide w s v S V) as T. numerals. enter. repeat bind. run'. leave. reflexivity.
Qed.
#[export] Hint Resolve literal_integer_spec : kernel_specs.

Lemma literal_of_spec : forall refuse fuel a b w s c M n,
  below n M -> gives M a (V_int w s) -> gives M b (V_wide c) -> int_ty_ok w s = true -> fits_width w -> fits_wide c ->
  pure (kernel refuse fuel (here "literal_of" 0) [a; b]) M n (yields (enc_of_term (litw w s c))) only_allocation.
Proof.
  intros refuse fuel a b w s c M n B A1 A2 S W C. pose proof (tin_range_wide w s c S C) as T.
  numerals. enter. repeat bind. run'.
  all: leave; subst; rewrite wrapped_twrap by exact S; unfold litw; rewrite enc_term_lit; reflexivity.
Qed.
#[export] Hint Resolve literal_of_spec : kernel_specs.

Lemma lowest_spec : forall refuse fuel a w s M n,
  below n M -> gives M a (V_int w s) -> (1 <= w <= 64)%nat ->
  pure (kernel refuse fuel (here "lowest" 0) [a]) M n (yields (V_wide (min_int w s))) only_allocation.
Proof.
  intros refuse fuel a w s M n B A W. pose proof (half_bounds w W) as [P _].
  destruct s; numerals; enter; repeat bind; shapes; run'; close_wide.
Qed.
Lemma highest_spec : forall refuse fuel a w s M n,
  below n M -> gives M a (V_int w s) -> (1 <= w <= 64)%nat ->
  pure (kernel refuse fuel (here "highest" 0) [a]) M n (yields (V_wide (max_int w s))) only_allocation.
Proof.
  intros refuse fuel a w s M n B A W. pose proof (half_bounds w W) as [P Q]. pose proof (power_bounds w ltac:(lia)).
  destruct s; numerals; enter; repeat bind; shapes; run'; close_wide.
Qed.
#[export] Hint Resolve lowest_spec highest_spec : kernel_specs.

(* ------------------------------------------------------------------------ *)
(* The order of terms.                                                        *)

Lemma op_rank_number : forall o, op_rank o = op_number o.
Proof. intros []; reflexivity. Qed.
Lemma fop_rank_number : forall o, fop_rank o = fop_number o.
Proof. intros []; reflexivity. Qed.
Lemma fmt_rank_number : forall F, fmt_rank F = fmt_number F.
Proof. intros []; reflexivity. Qed.
Lemma sign_compare : forall s s', Z.compare (Z.of_nat (sign_number s)) (Z.of_nat (sign_number s')) = bcmp s s'.
Proof. intros [] []; reflexivity. Qed.
Lemma sign_compare_nat : forall s s', Nat.compare (sign_number s) (sign_number s') = bcmp s s'. Proof. intros [] []; reflexivity. Qed.
Lemma lex_eq_r : forall c, lex c Eq = c.
Proof. intros []; reflexivity. Qed.
Lemma tcmp_call : forall d ts d' us, tcmp (Call d ts) (Call d' us) = lex (Nat.compare d d') (lcmp ts us).
Proof. reflexivity. Qed.
Lemma tcmp_prim : forall o w s ts o' w' s' us, tcmp (Prim o w s ts) (Prim o' w' s' us) =
  lex (Nat.compare (op_number o) (op_number o')) (lex (lex (Nat.compare w w') (bcmp s s')) (lcmp ts us)).
Proof. intros. rewrite <- !op_rank_number. cbn [tcmp]. rewrite NativeTermOrder.order_lex_assoc. reflexivity. Qed.
Lemma tcmp_lit : forall w s v w' s' v', tcmp (Lit w s v) (Lit w' s' v') =
  lex (lex (Nat.compare w w') (bcmp s s')) (Z.compare v v').
Proof. intros. cbn [tcmp]. rewrite NativeTermOrder.order_lex_assoc. reflexivity. Qed.
Lemma tcmp_proj : forall D i u D' i' u', tcmp (Proj D i u) (Proj D' i' u') =
  lex (type_order_cmp D D') (lex (Nat.compare i i') (lcmp [u] [u'])).
Proof. intros. cbn [tcmp lcmp]. rewrite lex_eq_r. reflexivity. Qed.
Lemma tcmp_elem : forall D u x D' u' x', tcmp (Elem D u x) (Elem D' u' x') =
  lex (type_order_cmp D D') (lcmp [u; x] [u'; x']).
Proof. intros. cbn [tcmp lcmp]. rewrite lex_eq_r. reflexivity. Qed.
Lemma tcmp_fprim : forall o T ts o' T' us, tcmp (FPrim o T ts) (FPrim o' T' us) =
  lex (Nat.compare (fop_number o) (fop_number o')) (lex (type_order_cmp T T') (lcmp ts us)).
Proof. intros. rewrite <- !fop_rank_number. reflexivity. Qed.
Lemma tcmp_flit : forall F b F' b', tcmp (FLit F b) (FLit F' b') =
  lex (Nat.compare (fmt_number F) (fmt_number F')) (Z.compare b b').
Proof. intros. rewrite <- !fmt_rank_number. reflexivity. Qed.

(* The comparisons the C++ makes, as those of the model. *)
Ltac orders :=
  rewrite ?Nat2Z.inj_compare, ?sign_compare, ?sign_compare_nat in *;
  unfold type_order_cmp in *.
(* Each test std::is_neq(order) decided, then the order the model computes. *)
Ltac orders_decided :=
  repeat match goal with
  | D : ?x = ?b |- _ =>
      lazymatch b with true => idtac | false => idtac end;
      match x with context [?c] =>
        lazymatch type of c with comparison => idtac end;
        lazymatch c with Eq => fail | Lt => fail | Gt => fail | _ => idtac end;
        let E := fresh "E" in destruct c eqn:E; cbn in D; try discriminate D; clear D
      end
  end.
Ltac close_order :=
  leave; unfold yields; orders; orders_decided;
  rewrite ?tcmp_call, ?tcmp_prim, ?tcmp_lit, ?tcmp_proj, ?tcmp_elem, ?tcmp_fprim, ?tcmp_flit;
  unfold type_order_cmp;
  repeat match goal with H : ?c = _ |- context [?c] =>
    lazymatch type of c with comparison => idtac end; lazymatch c with Eq => fail | Lt => fail | Gt => fail | _ => rewrite H end end;
  cbn [lex tcmp rank Nat.compare]; try reflexivity.

(* compare_lists: the first difference of the common prefix, then the sizes. *)
Lemma lcmp_skip : forall ts us i, (i <= List.length ts)%nat -> (i <= List.length us)%nat ->
  (forall j t u, (j < i)%nat -> nth_error ts j = Some t -> nth_error us j = Some u -> tcmp t u = Eq) ->
  lcmp ts us = lcmp (skipn i ts) (skipn i us).
Proof.
  intros ts us i. revert ts us. induction i as [|i IH]; intros [|t ts] [|u us] Lt Lu H; cbn [List.length] in *; try lia; [reflexivity ..|].
  cbn [lcmp skipn]. rewrite (H 0%nat t u ltac:(lia) eq_refl eq_refl). cbn [lex].
  apply IH; [lia | lia |]. intros j x y J X Y. apply (H (S j) x y); [lia | exact X | exact Y].
Qed.
Lemma lcmp_end : forall ts us, (Nat.min (List.length ts) (List.length us) = 0)%nat ->
  lcmp ts us = Nat.compare (List.length ts) (List.length us).
Proof. intros [|t ts] [|u us] H; cbn in *; try lia; reflexivity. Qed.
Lemma skipn_nth : forall A (l : list A) i x, nth_error l i = Some x -> skipn i l = x :: skipn (S i) l.
Proof. intros A l i. revert l. induction i as [|i IH]; intros [|y l] x H; try discriminate; cbn in *; [congruence | auto]. Qed.
(* The order of the lists: the first order of their common prefix that is not
   Eq, or the order of their sizes. *)
Lemma lcmp_found : forall ts us i t u, nth_error ts i = Some t -> nth_error us i = Some u ->
  (forall j t u, (j < i)%nat -> nth_error ts j = Some t -> nth_error us j = Some u -> tcmp t u = Eq) ->
  tcmp t u <> Eq -> lcmp ts us = tcmp t u.
Proof.
  intros ts us i t u Et Eu H N.
  assert ((i < List.length ts)%nat) by (apply nth_error_Some; congruence).
  assert ((i < List.length us)%nat) by (apply nth_error_Some; congruence).
  rewrite (lcmp_skip ts us i) by (try lia; exact H). rewrite (skipn_nth _ ts i t Et), (skipn_nth _ us i u Eu).
  cbn [lcmp]. destruct (tcmp t u); cbn [lex]; congruence.
Qed.
Lemma lcmp_sizes : forall ts us,
  (forall j t u, (j < Nat.min (List.length ts) (List.length us))%nat -> nth_error ts j = Some t -> nth_error us j = Some u ->
     tcmp t u = Eq) ->
  lcmp ts us = Nat.compare (List.length ts) (List.length us).
Proof.
  intros ts us H. rewrite (lcmp_skip ts us (Nat.min (List.length ts) (List.length us))) by (try lia; exact H).
  rewrite lcmp_end by (rewrite !length_skipn; lia). rewrite !length_skipn.
  destruct (Nat.compare_spec (List.length ts) (List.length us));
    [apply Nat.compare_eq_iff | apply Nat.compare_lt_iff | apply Nat.compare_gt_iff]; lia.
Qed.
Lemma prefix_next : forall ts us i t u,
  (forall j t u, (j < i)%nat -> nth_error ts j = Some t -> nth_error us j = Some u -> tcmp t u = Eq) ->
  nth_error ts i = Some t -> nth_error us i = Some u -> tcmp t u = Eq ->
  (forall j t' u', (j < S i)%nat -> nth_error ts j = Some t' -> nth_error us j = Some u' -> tcmp t' u' = Eq).
Proof.
  intros ts us i t u H Et Eu E j t' u' J Et' Eu'. destruct (Nat.eq_dec j i) as [->|N]; [congruence | apply (H j); [lia | assumption ..]].
Qed.

Section Order.
Hypothesis describe_ok : describe_type_refines.
Lemma describe_spec : forall refuse fuel a T M n,
  below n M -> gives M a (enc_ty T) -> ty_fits T ->
  pure (kernel refuse fuel (type_function "describe" 3) [a]) M n (yields (VStr (type_order_key T))) only_allocation.
Proof. exact describe_ok. Qed.
#[local] Hint Resolve describe_spec : kernel_specs.

Lemma compare_types_spec : forall refuse fuel a b w s w' s' M n,
  below n M -> gives M a (V_int w s) -> gives M b (V_int w' s') -> fits_width w -> fits_width w' ->
  pure (kernel refuse fuel (here "compare_types" 0) [a; b]) M n (yields (VOrder (lex (Nat.compare w w') (bcmp s s')))) only_allocation.
Proof.
  intros refuse fuel a b w s w' s' M n B A1 A2 W W'. pose proof (byte_sign s). pose proof (byte_sign s').
  numerals. enter. repeat bind. shapes. run'. all: close_order.
Qed.
#[local] Hint Resolve compare_types_spec : kernel_specs.

(* The premises of the specifications the induction assumes, with numerals. *)
#[local] Hint Extern 2 (every _ _) => fits_tac : kernel_specs.
#[local] Hint Extern 3 (Z.lt _ _) => cbn [List.length map]; lia : kernel_specs.
(* The arguments of a projection or an element, a list of one or two terms. *)
#[local] Hint Extern 1 (gives _ _ (VVec _ (map enc_of_term ?ts))) =>
  is_evar ts;
  first [ let x := open_constr:(_ : term) in unify ts [x]; cbn [map]; gives_tac
        | let x := open_constr:(_ : term) in let y := open_constr:(_ : term) in unify ts [x; y]; cbn [map]; gives_tac ]
  : kernel_specs.
Lemma comparisons_spec : forall refuse fuel,
  (forall a b t u M n, below n M -> gives M a (enc_of_term t) -> gives M b (enc_of_term u) -> term_fits t -> term_fits u ->
     pure (kernel refuse fuel (here "compare" 0) [a; b]) M n (yields (VOrder (tcmp t u))) only_allocation) /\
  (forall a b ts us M n, below n M -> gives M a (V_terms ts) -> gives M b (V_terms us) -> every term_fits ts -> every term_fits us ->
     fits_size (List.length ts) -> fits_size (List.length us) ->
     pure (kernel refuse fuel (here "compare_lists" 0) [a; b]) M n (yields (VOrder (lcmp ts us))) only_allocation).
Proof.
  intros refuse fuel. induction fuel as [|fuel [IHc IHl]]; [split; intros; exact I|]. split.
  - intros a b t u M n B A1 A2 Ht Hu. enter. repeat bind. known_bounds.
    destruct t as [i | w s v | d ts | o w s ts | D i x | D x y | Fm bits | o Ty ts];
      destruct u as [i' | w' s' v' | d' us | o' w' s' us | D' i' x' | D' x' y' | Fm' bits' | o' Ty' us].
    all: known_bounds; repeat match goal with
         | o : op |- _ => lazymatch goal with _ : fits_byte (op_number o) |- _ => fail | _ => pose proof (byte_op o) end
         | o : fop |- _ => lazymatch goal with _ : fits_byte (fop_number o) |- _ => fail | _ => pose proof (byte_fop o) end
         | Fm : fmt |- _ => lazymatch goal with _ : fits_byte (fmt_number Fm) |- _ => fail | _ => pose proof (byte_fmt Fm) end
         | s : bool |- _ => lazymatch goal with _ : fits_byte (sign_number s) |- _ => fail | _ => pose proof (byte_sign s) end
         end.
    all: shapes; numerals; run'.
    all: close_order.
  - intros a b ts us M n B A1 A2 Hts Hus Lts Lus. enter. repeat bind. known_bounds. numerals. go'.
    rewrite !length_map, <- Nat2Z.inj_min, (Z.mod_small (Z.of_nat (Nat.min _ _))) by lia.
    lazymatch goal with |- wp (repeat _ _ _ _) _ _ {| memory := (?x, Cell ?g (VInt (KU 64) _)) :: ?R; next := ?k |} =>
      eapply (wp_repeat (fun s => exists i k', (i <= Nat.min (List.length ts) (List.length us))%nat /\
        (forall j t u, (j < i)%nat -> nth_error ts j = Some t -> nth_error us j = Some u -> tcmp t u = Eq) /\ (k <= k')%nat /\
        s = {| memory := (x, Cell g (VInt (KU 64) (Z.of_nat i))) :: R; next := k' |}))
    end.
    + exists 0%nat; eexists. split; [lia|]. split; [intros; lia|]. split; [|reflexivity]. lia.
    + intros s (i & k' & Hi & Hp & Hk & ->).
      destruct (Nat.lt_ge_cases i (Nat.min (List.length ts) (List.length us))) as [Lt|Ge].
      * destruct (nth_error ts i) as [t|] eqn:Et; [|apply nth_error_None in Et; lia].
        destruct (nth_error us i) as [u|] eqn:Eu; [|apply nth_error_None in Eu; lia].
        assert (Nt : nth_error (map enc_of_term ts) i = Some (enc_of_term t)) by (rewrite nth_error_map, Et; reflexivity).
        assert (Nu : nth_error (map enc_of_term us) i = Some (enc_of_term u)) by (rewrite nth_error_map, Eu; reflexivity).
        pose proof (every_nth _ _ _ _ _ Hts Et). pose proof (every_nth _ _ _ _ _ Hus Eu).
        run'. all: orders_decided.
        all: first [ leave; cbv beta; erewrite lcmp_found by (eassumption || congruence); congruence
                   | exists (S i); eexists; split; [lia|]; split;
                       [eapply prefix_next; eassumption|];
                     split; [|rewrite Nat2Z.inj_succ; reflexivity]; lia ].
      * run'. leave. unfold yields. rewrite Nat2Z.inj_compare, (lcmp_sizes ts us); [reflexivity|].
        intros j t u J. apply Hp. lia.
Qed.
End Order.

Section Terms.
Hypothesis describe_ok : describe_type_refines.
#[local] Hint Resolve describe_spec compare_types_spec : kernel_specs.

Lemma compare_spec : forall refuse fuel a b t u M n,
  below n M -> gives M a (enc_of_term t) -> gives M b (enc_of_term u) -> term_fits t -> term_fits u ->
  pure (kernel refuse fuel (here "compare" 0) [a; b]) M n (yields (VOrder (tcmp t u))) only_allocation.
Proof. intros refuse fuel. exact (proj1 (comparisons_spec describe_ok refuse fuel)). Qed.
Lemma compare_lists_spec : forall refuse fuel a b ts us M n,
  below n M -> gives M a (V_terms ts) -> gives M b (V_terms us) -> every term_fits ts -> every term_fits us ->
  fits_size (List.length ts) -> fits_size (List.length us) ->
  pure (kernel refuse fuel (here "compare_lists" 0) [a; b]) M n (yields (VOrder (lcmp ts us))) only_allocation.
Proof. intros refuse fuel. exact (proj2 (comparisons_spec describe_ok refuse fuel)). Qed.
#[local] Hint Resolve compare_spec compare_lists_spec : kernel_specs.

Theorem compare_refines_proof : compare_refines.
Proof. intros refuse fuel a b t u M n B A1 A2 T U. exact (compare_spec refuse fuel a b t u M n B A1 A2 T U). Qed.

(* FactorOrder: by degree, then by the factors. *)
Lemma factor_order_spec : forall refuse fuel k k' M n,
  below n M -> every term_fits k -> every term_fits k' -> fits_size (List.length k) -> fits_size (List.length k') ->
  pure (kernel refuse fuel (here "FactorOrder::operator()" 0)
          [RVal (VObj C_FactorOrder []); RVal (enc_factors k); RVal (enc_factors k')]) M n
    (yields (VBool (flt k k'))) only_allocation.
Proof.
  intros refuse fuel k k' M n B K K' L L'. unfold enc_factors in *. numerals. enter. run'.
  all: leave; unfold yields, flt; rewrite ?length_map in *; booleans.
Qed.
#[local] Hint Resolve factor_order_spec : kernel_specs.

(* The canonical forms of the comparisons, negation and selection. *)
Lemma negate_spec : forall refuse fuel x M n,
  below n M -> term_fits x ->
  pure (kernel refuse fuel (here "negate" 0) [RVal (enc_of_term x)]) M n (yields (enc_of_term (Normalize.negate x))) only_allocation.
Proof.
  intros refuse fuel x M n B X. enter. repeat bind.
  destruct x as [i | w s v | d cs | o w s ts | D i u | D u y | Fm b | o Ty fs]; try destruct ts as [|t1 [|t2 ts]];
    rewrite ?enc_term_prim; cbn [map]; known_bounds; shapes; numerals; run'.
  all: leave; unfold yields; cbn [Normalize.negate];
    first [ reflexivity | solve [booleans]
          | destruct o; cbn [op_number] in *; try lia; cbn [Normalize.negate]; repeat (rewrite enc_term_prim; cbn [map]); reflexivity ].
Qed.
#[local] Hint Resolve negate_spec : kernel_specs.

Lemma sign_number_injective : forall s s', sign_number s = sign_number s' -> s = s'.
Proof. intros [|] [|] H; cbn in H; congruence. Qed.
Lemma same_int_decided : forall b w s w' s', (b = true <-> w' = w /\ sign_number s' = sign_number s) -> same_int w s w' s' = b.
Proof.
  intros b w s w' s' D. unfold same_int. destruct b.
  - destruct (proj1 D eq_refl) as [-> Sg]. apply sign_number_injective in Sg. subst. rewrite Nat.eqb_refl. destruct s; reflexivity.
  - destruct (Nat.eqb_spec w' w) as [E|E]; [|reflexivity].
    destruct (Bool.eqb_spec s' s) as [F|F]; [|reflexivity].
    assert (false = true) by (apply D; subst; split; reflexivity). discriminate.
Qed.
Lemma term_eqb_decided : forall b x y, (b = true <-> x = y) -> term_eqb x y = b.
Proof.
  intros b x y D. destruct b; [apply NativeTermIdentity.term_eqb_exact, D; reflexivity|].
  destruct (term_eqb x y) eqn:E; [|reflexivity]. apply NativeTermIdentity.term_eqb_exact, D in E. discriminate.
Qed.
Lemma twrap_machine : forall w s z, (1 <= w)%nat -> twrap w s z = wrap w s z.
Proof. intros [|w] s z H; [lia | reflexivity]. Qed.

Lemma literal_value_spec : forall refuse fuel a b t w s M n,
  below n M -> gives M a (enc_of_term t) -> gives M b (V_int w s) -> term_fits t -> int_ty_ok w s = true -> fits_width w ->
  pure (kernel refuse fuel (here "literal_value" 0) [a; b]) M n
    (yields (VOpt (RInt (KI 128)) (option_map wide (lit_value w s t)))) only_allocation.
Proof.
  intros refuse fuel a b t w s M n B A1 A2 T S W. enter. repeat bind.
  destruct t; known_bounds; shapes; numerals; run'.
  all: leave; unfold yields; cbn [lit_value option_map]; try reflexivity;
    match goal with H : (_ = true <-> _ = _ /\ sign_number _ = sign_number _) |- _ => rewrite (same_int_decided _ _ _ _ _ H) end;
    subst; reflexivity.
Qed.
#[local] Hint Resolve literal_value_spec : kernel_specs.


(* A term that is not a literal, seen only as far as the test for a literal
   looks at it. *)
Definition literal_term (t : term) : bool := match t with Lit _ _ _ => true | _ => false end.
Lemma term_node : forall t, literal_term t = false ->
  exists i u, enc_of_term t = VObj C_Term [(F_node, VAlt i u)] /\ has_type (RClass C_Literal) u = false.
Proof. intros [] L; try discriminate L; do 2 eexists; split; reflexivity. Qed.
Ltac term_view x X :=
  let L := fresh "L" in let E := fresh "E" in let H := fresh "H" in
  destruct (literal_term x) eqn:L; [destruct x; try discriminate L; clear L | destruct (term_node x L) as (? & ? & E & H)].

Lemma int_bounds : forall w s, (1 <= w <= 64)%nat ->
  (-9223372036854775808 <= min_int w s <= 0 /\ 0 <= max_int w s <= 18446744073709551615)%Z.
Proof.
  intros w s Wr. unfold min_int, max_int.
  pose proof (Z.pow_le_mono_r 2 (Z.of_nat w) 64 ltac:(lia) ltac:(lia)).
  pose proof (Z.pow_le_mono_r 2 (Z.of_nat w - 1) 63 ltac:(lia) ltac:(lia)).
  pose proof (Z.pow_pos_nonneg 2 (Z.of_nat w - 1) ltac:(lia) ltac:(lia)).
  numerals. destruct s; lia.
Qed.

Ltac close_less :=
  leave; unfold yields;
  repeat match goal with E : enc_of_term _ = VObj _ _ |- _ => try rewrite <- E in *; clear E end;
  repeat match goal with L : literal_term ?x = false |- _ => destruct x; try discriminate L; clear L end;
  cbn [Normalize.less]; unfold Normalize.machine;
  repeat match goal with H : (?b = true <-> ?x = ?y) |- context [term_eqb ?x ?y] => rewrite (term_eqb_decided b x y H); clear H end;
  subst; rewrite ?twrap_machine in * by lia;
  repeat match goal with H : Nat.eqb ?w 0 = false |- context [Nat.eqb ?w 0] => rewrite H end;
  cbn [negb andb Nat.eqb]; booleans; repeat (rewrite enc_term_prim; cbn [map]); reflexivity.

Lemma less_spec : forall refuse fuel a w s x y M n,
  below n M -> gives M a (V_int w s) -> int_ty_ok w s = true -> fits_width w -> term_fits x -> term_fits y ->
  pure (kernel refuse fuel (here "less" 0) [a; RVal (enc_of_term x); RVal (enc_of_term y)]) M n
    (yields (enc_of_term (Normalize.less w s x y))) only_allocation.
Proof.
  intros refuse fuel a w s x y M n B A S W X Y. pose proof (tree_compares x y X Y) as TC.
  destruct (supported_cases w s S) as [[-> ->] | Wr];
    [| assert (Nat.eqb w 0 = false) by (apply Nat.eqb_neq; lia); assert (int_ok w = true) by (apply machine_ok; lia);
       pose proof (int_bounds w s Wr)];
    term_view x X; term_view y Y;
    repeat match goal with E : enc_of_term ?t = VObj _ _ |- context [enc_of_term ?t] => rewrite E in * end;
    known_bounds; shapes; numerals; enter; repeat bind; run'.
  all: close_less.
Qed.
#[local] Hint Resolve less_spec : kernel_specs.


(* Two literals of a machine type: the exact result of the operation, which
   overflows 128 bits only far outside the type. *)
Lemma fits_exact : forall w s z, (1 <= w <= 64)%nat ->
  ~ (-170141183460469231731687303715884105728 <= z <= 170141183460469231731687303715884105727)%Z -> tin_rangeb w s z = false.
Proof.
  intros w s z Wr K. destruct (tin_rangeb w s z) eqn:T; [|reflexivity].
  exfalso. apply K. apply tin_rangeb_iff in T. destruct w as [|w]; [lia|]. cbn [tin_range] in T.
  unfold Semantics.in_range, min_int, max_int in T.
  pose proof (Z.pow_le_mono_r 2 (Z.of_nat (S w)) 64 ltac:(lia) ltac:(lia)).
  pose proof (Z.pow_le_mono_r 2 (Z.of_nat (S w) - 1) 64 ltac:(lia) ltac:(lia)).
  pose proof (Z.pow_pos_nonneg 2 (Z.of_nat (S w) - 1) ltac:(lia) ltac:(lia)). numerals. destruct s; lia.
Qed.

Lemma representability_spec : forall refuse fuel a b o w s x y M n,
  below n M -> gives M a (VEnum E_PrimOp (Z.of_nat (op_number o))) -> gives M b (V_int w s) ->
  int_ty_ok w s = true -> fits_width w -> term_fits x -> term_fits y -> In o [AddFits; SubFits; MulFits] ->
  pure (kernel refuse fuel (here "representability" 0) [a; b; RVal (VVec (RClass C_Term) [enc_of_term x; enc_of_term y])]) M n
    (yields (enc_of_term (if Nat.eqb w 0 then Prim o w s [x; y] else Normalize.fits w s o x y))) only_allocation.
Proof.
  intros refuse fuel a b o w s x y M n B A1 A2 S W X Y O.
  cbn [In] in O; destruct O as [<- | [<- | [<- | []]]]; cbn [op_number] in *;
  (destruct (supported_cases w s S) as [[-> ->] | Wr];
    [ numerals; enter; repeat bind; run'
    | assert (Nat.eqb w 0 = false) by (apply Nat.eqb_neq; lia); assert (int_ok w = true) by (apply machine_ok; lia);
      destruct (lit_value w s x) as [vx|] eqn:Lx; destruct (lit_value w s y) as [vy|] eqn:Ly;
      numerals; enter; repeat bind; run' ]).
  all: leave; unfold yields; unfold Normalize.fits;
    repeat match goal with L : lit_value _ _ _ = _ |- _ => rewrite L; clear L end;
    cbn [op_eqb negb andb]; unfold tlt; rewrite ?representable_machine in * by lia;
    repeat match goal with D : ?c = true |- context [?c] => rewrite D | D : ?c = false |- context [?c] => rewrite D end;
    try (erewrite fits_exact by (first [eassumption | lia]));
    cbn [Nat.eqb negb andb b2z]; repeat (rewrite enc_term_prim; cbn [map]); reflexivity.
Qed.
#[local] Hint Resolve representability_spec : kernel_specs.



Lemma representable_twrap : forall w s c, (1 <= w <= 64)%nat -> representable w (sign_number s) (twrap w s c) = true.
Proof. intros w s c Wr. rewrite representable_machine by exact Wr. apply tin_rangeb_iff, twrap_in_range. Qed.
(* A literal converted to @Z is a value of @Z, except the least value of 128 bits. *)
Lemma converted_unbounded : forall w s v, int_ty_ok w s = true -> fits_wide v -> Lit w s v <> Lit 0 true (-170141183460469231731687303715884105728) ->
  (-170141183460469231731687303715884105727 <= twrap w s v <= 170141183460469231731687303715884105727)%Z.
Proof.
  intros w s v H V N. destruct (supported_cases w s H) as [[-> ->]|R].
  - cbn [twrap]. unfold fits_wide in V. numerals. assert (v <> -170141183460469231731687303715884105728)%Z by congruence. lia.
  - pose proof (tin_range_wide w s v H V) as T. pose proof (twrap_in_range w s v) as T'. destruct w as [|w]; [lia|].
    cbn [tin_range] in T'. unfold Semantics.in_range, min_int, max_int in T'.
    pose proof (Z.pow_le_mono_r 2 (Z.of_nat (S w)) 64 ltac:(lia) ltac:(lia)).
    pose proof (Z.pow_le_mono_r 2 (Z.of_nat (S w) - 1) 64 ltac:(lia) ltac:(lia)).
    pose proof (Z.pow_pos_nonneg 2 (Z.of_nat (S w) - 1) ltac:(lia) ltac:(lia)). numerals. destruct s; lia.
Qed.

Lemma conversion_spec : forall refuse fuel a w s x M n,
  below n M -> gives M a (V_int w s) -> int_ty_ok w s = true -> fits_width w -> term_fits x ->
  (w = 0%nat -> x <> Lit 0 true (-170141183460469231731687303715884105728)) ->
  pure (kernel refuse fuel (here "conversion" 0) [a; RVal (enc_of_term x)]) M n
    (yields (enc_of_term (Normalize.convert w s x))) only_allocation.
Proof.
  intros refuse fuel a w s x M n B A S W X N.
  destruct (supported_cases w s S) as [[-> ->] | Wr];
    [| assert (Nat.eqb w 0 = false) by (apply Nat.eqb_neq; lia); assert (int_ok w = true) by (apply machine_ok; lia)];
    term_view x X;
    repeat match goal with E : enc_of_term ?t = VObj _ _ |- context [enc_of_term ?t] => rewrite E in * end;
    known_bounds; shapes; numerals; enter; repeat bind; run'.
  all: leave; unfold yields;
    repeat match goal with E : enc_of_term _ = VObj _ _ |- _ => try rewrite <- E in *; clear E end;
    repeat match goal with L : literal_term ?x = false |- _ => destruct x; try discriminate L; clear L end;
    cbn [Normalize.convert]; subst; rewrite ?wrapped_twrap in * by assumption;
    repeat match goal with D : int_ty_ok ?a ?b = _ |- context [int_ty_ok ?a ?b] => rewrite D end;
    first [ reflexivity | repeat (rewrite enc_term_prim; cbn [map]); reflexivity
          | exfalso; match goal with D : representable _ _ _ = false |- _ => rewrite representable_twrap in D by lia; discriminate end
          | exfalso; match goal with N : 0%nat = 0%nat -> Lit ?a ?b ?v <> _ |- _ =>
              pose proof (converted_unbounded a b v ltac:(assumption) ltac:(unfold fits_wide; power_numeral; lia) (N eq_refl)); cbn [twrap] in *; lia end ].
Qed.
#[local] Hint Resolve conversion_spec : kernel_specs.


Lemma rmul_snoc : forall w s acc l t, rmul w s acc (l ++ [t])%list = Prim MulWrap w s [rmul w s acc l; t].
Proof. intros w s acc l. revert acc. induction l as [|u l IH]; intros acc t; [reflexivity|]. cbn [app rmul]. apply IH. Qed.
Lemma firstn_snoc : forall (l : list term) j t, nth_error l j = Some t -> firstn (S j) l = (firstn j l ++ [t])%list.
Proof.
  induction l as [|u l IH]; intros j t H; [destruct j; discriminate|].
  destruct j as [|j]; cbn in H |- *; [congruence|]. f_equal. apply IH, H.
Qed.


Lemma render_factors_spec : forall refuse fuel a b w s k M n,
  below n M -> gives M a (V_int w s) -> gives M b (enc_factors k) -> k <> [] -> every term_fits k -> fits_size (List.length k) ->
  pure (kernel refuse fuel (here "render_factors" 0) [a; b]) M n (yields (enc_of_term (rfactors w s k))) only_allocation.
Proof.
  intros refuse fuel a b w s k M n B A1 A2 K Hk Lk. destruct k as [|f k']; [contradiction|]. unfold enc_factors in *.
  pose proof (every_nth _ _ _ _ _ Hk (eq_refl : nth_error (f :: k') 0 = Some f)) as Hf.
  cbn [map] in *. known_bounds. cbn [List.length] in *. numerals. enter. repeat bind. run'.
  all: lazymatch goal with |- wp (repeat _ _ _ _) _ _ {| memory := (?x, Cell 0 (VInt (KU 64) 1)) :: (?p, Cell 0 _) :: ?R; next := ?m |} =>
      eapply (wp_repeat (fun st => exists j g m', (j <= List.length k')%nat /\ (m <= m')%nat /\
        st = {| memory := (x, Cell 0 (VInt (KU 64) (Z.of_nat (S j)))) :: (p, Cell g (enc_of_term (rmul w s f (firstn j k')))) :: R;
                next := m' |}));
      [ exists 0%nat, 0%nat, m; split; [lia|]; split; reflexivity
      | intros st (j & g & m' & Hj & Hm & ->) ]
    end.
  all: destruct (Nat.lt_ge_cases j (List.length k')) as [Lt|Ge].
  all: [> destruct (nth_error k' j) as [t|] eqn:Et; [|apply nth_error_None in Et; lia];
          assert (Nt : nth_error (enc_of_term f :: map enc_of_term k') (S j) = Some (enc_of_term t))
            by (cbn [nth_error]; rewrite nth_error_map, Et; reflexivity);
          pose proof (every_nth _ _ _ _ _ Hk (Et : nth_error (f :: k') (S j) = Some t)) as Ht;
          remember (rmul w s f (firstn j k')) as acc eqn:Eacc; run'
       | remember (rmul w s f (firstn j k')) as acc eqn:Eacc; run'
       | destruct (nth_error k' j) as [t|] eqn:Et; [|apply nth_error_None in Et; lia];
          assert (Nt : nth_error (enc_of_term f :: map enc_of_term k') (S j) = Some (enc_of_term t))
            by (cbn [nth_error]; rewrite nth_error_map, Et; reflexivity);
          pose proof (every_nth _ _ _ _ _ Hk (Et : nth_error (f :: k') (S j) = Some t)) as Ht;
          remember (rmul w s f (firstn j k')) as acc eqn:Eacc; run'
       | remember (rmul w s f (firstn j k')) as acc eqn:Eacc; run' ].
  all: subst acc; first
    [ exists (S j); do 2 eexists; split; [lia|]; split;
      [| rewrite (firstn_snoc k' j t Et), rmul_snoc, enc_term_prim; cbn [map];
         rewrite ?(Z.mod_small (Z.of_nat (S j) + 1)) by lia; replace (Z.of_nat (S j) + 1)%Z with (Z.of_nat (S (S j))) by lia;
         reflexivity ]; lia
    | leave; unfold yields; replace j with (List.length k') by lia; rewrite firstn_all; reflexivity ].
Qed.
#[local] Hint Resolve render_factors_spec : kernel_specs.

End Terms.
#[export] Hint Resolve describe_spec compare_types_spec compare_spec compare_lists_spec factor_order_spec negate_spec
  literal_value_spec less_spec representability_spec conversion_spec render_factors_spec : kernel_specs.
