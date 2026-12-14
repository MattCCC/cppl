(* A source-level executable semantics of the pure scalar admission and
    range/bit-mask fragment in kernel/src/types.cpp. This deliberately does not model
   general C++, object lifetime, overload resolution, or Clang. A source
   certificate binds the supported syntax to the actual lines of a pinned
   translation unit and header. The remainder of the kernel is not proved. *)
From Stdlib Require Import ZArith List String Bool Lia.
From CppL Require Import Syntax Semantics NativeIntegerRefinement.
From CppL Require Bits.
Import ListNotations.
Open Scope Z_scope.

(* The restricted C++ fragment has a const IntType reference and optionally a
   Wide value. Width and enum reads are pure; enum values are represented by
   their underlying natural number. Calls below are acyclic. *)
Inductive bool_call := Width | Machine | Unbounded.
Inductive guard :=
| WidthGeOne | WidthLe64 | SignIs : bool -> guard | MathEq
| GCall : bool_call -> guard
| GNot : guard -> guard
| GAnd : guard -> guard -> guard
| GOr : guard -> guard -> guard
| GParen : guard -> guard.

Fixpoint eval_guard (w s : nat) (call : bool_call -> bool) (g : guard) : bool :=
  match g with
  | WidthGeOne => Nat.leb 1 w
  | WidthLe64 => Nat.leb w 64
  | SignIs true => Nat.eqb s 0
  | SignIs false => Nat.eqb s 1
  | MathEq => Nat.eqb w 0 && Nat.eqb s 0
  | GCall f => call f
  | GNot a => negb (eval_guard w s call a)
  | GAnd a b => if eval_guard w s call a then eval_guard w s call b else false
  | GOr a b => if eval_guard w s call a then true else eval_guard w s call b
  | GParen a => eval_guard w s call a
  end.

Definition width_expr := GAnd WidthGeOne WidthLe64.
Definition machine_expr := GAnd (GCall Width) (GParen (GOr (SignIs true) (SignIs false))).
Definition unbounded_expr := MathEq.
Definition supported_expr := GOr (GCall Machine) (GCall Unbounded).

Definition native_width w s := eval_guard w s (fun _ => false) width_expr.
Definition native_machine w s :=
  eval_guard w s (fun f => match f with Width => native_width w s | _ => false end) machine_expr.
Definition native_unbounded w s := eval_guard w s (fun _ => false) unbounded_expr.
Definition native_calls w s (f : bool_call) : bool :=
  match f with Width => native_width w s | Machine => native_machine w s
             | Unbounded => native_unbounded w s end.
Definition native_supported w s := eval_guard w s (native_calls w s) supported_expr.

Lemma sign_test_exact : forall s : nat,
  (Nat.eqb s 0 || Nat.eqb s 1) = Nat.leb s 1.
Proof. intros [|[|s]]; reflexivity. Qed.

Theorem native_width_contract : forall w s, native_width w s = int_ok w.
Proof.
  intros w s. reflexivity.
Qed.

Theorem native_machine_contract : forall w s, native_machine w s = machine w s.
Proof.
  intros w s. unfold native_machine, machine_expr, machine, sign_valid.
  cbn [eval_guard]. rewrite native_width_contract.
  destruct (int_ok w); [|reflexivity].
  change ((Nat.eqb s 0 || Nat.eqb s 1) = Nat.leb s 1).
  apply sign_test_exact.
Qed.

Theorem native_unbounded_contract : forall w s, native_unbounded w s = unbounded w s.
Proof. intros. reflexivity. Qed.

Theorem native_supported_contract : forall w s, native_supported w s = supported w s.
Proof.
  intros w s. unfold native_supported, supported_expr, supported.
  cbn [eval_guard native_calls]. rewrite native_machine_contract, native_unbounded_contract.
  destruct (machine w s); reflexivity.
Qed.

(* Statements in the signed Wide fragment are early-return conditionals and
   arithmetic expressions containing a shift of the positive literal 1.
   The semantics deliberately refuses shifts outside the admitted widths,
   rather than guessing what a C++ undefined operation would produce. *)
Inductive wide_expr := Zero | NegSignedShift | SignedShiftMinusOne | UnsignedShiftMinusOne.
Inductive wide_stmt := WReturn : wide_expr -> wide_stmt
                     | WIf : guard -> wide_expr -> wide_stmt -> wide_stmt.

Definition eval_wide (w : nat) (e : wide_expr) : option Z :=
  match e with
  | Zero => Some 0
  | NegSignedShift => if int_ok w then Some (- 2 ^ (Z.of_nat w - 1)) else None
  | SignedShiftMinusOne => if int_ok w then Some (2 ^ (Z.of_nat w - 1) - 1) else None
  | UnsignedShiftMinusOne => if int_ok w then Some (2 ^ Z.of_nat w - 1) else None
  end.

Fixpoint eval_wide_stmt w s (p : wide_stmt) : option Z :=
  match p with
  | WReturn e => eval_wide w e
  | WIf g e rest => if eval_guard w s (native_calls w s) g
                    then eval_wide w e else eval_wide_stmt w s rest
  end.

Definition min_program :=
  WIf (GOr (GNot (GCall Machine)) (SignIs false)) Zero (WReturn NegSignedShift).
Definition max_program :=
  WIf (GNot (GCall Machine)) Zero
    (WIf (SignIs true) SignedShiftMinusOne (WReturn UnsignedShiftMinusOne)).
Definition native_min w s := eval_wide_stmt w s min_program.
Definition native_max w s := eval_wide_stmt w s max_program.

(* The type check ensures the signed shift count and its value are safely
   inside 128-bit Wide. These are mathematical bounds for the fragment, not
   a theorem about the behavior of arbitrary shifts or all of types.cpp. *)
Lemma admitted_width_bounds : forall w,
  int_ok w = true -> 1 <= Z.of_nat w <= 64.
Proof.
  intros w H. unfold int_ok in H. apply andb_true_iff in H as [L U].
  apply Nat.leb_le in L. apply Nat.leb_le in U. lia.
Qed.

Lemma admitted_shift_fits : forall w,
  int_ok w = true ->
  0 <= Z.of_nat w - 1 /\ Z.of_nat w < 127 /\
  0 < 2 ^ (Z.of_nat w - 1) <= 2 ^ 64 /\
  0 < 2 ^ Z.of_nat w <= 2 ^ 64.
Proof.
  intros w H. pose proof (admitted_width_bounds w H) as B.
  assert (L : 0 <= Z.of_nat w - 1) by lia.
  assert (U : Z.of_nat w <= 64) by lia.
  assert (S : Z.of_nat w - 1 <= 64) by lia.
  split; [lia|]. split; [lia|]. split.
  - split; [apply Z.pow_pos_nonneg; lia|apply Z.pow_le_mono_r; lia].
  - split; [apply Z.pow_pos_nonneg; lia|apply Z.pow_le_mono_r; lia].
Qed.

Theorem native_min_contract : forall w s, native_min w s = Some (lower w s).
Proof.
  intros w s. unfold native_min, min_program.
  cbn [eval_wide_stmt eval_guard native_calls]. rewrite native_machine_contract.
  unfold lower. destruct (machine w s) eqn:M; [|reflexivity].
  unfold machine in M. apply andb_true_iff in M as [W V].
  destruct s as [|[|s]]; try discriminate V.
  - change ((if int_ok w then Some (- 2 ^ (Z.of_nat w - 1)) else None) =
      Some (min_int w true)). rewrite W. reflexivity.
  - reflexivity.
Qed.

Theorem native_max_contract : forall w s, native_max w s = Some (upper w s).
Proof.
  intros w s. unfold native_max, max_program.
  cbn [eval_wide_stmt eval_guard native_calls]. rewrite native_machine_contract.
  unfold upper. destruct (machine w s) eqn:M; [|reflexivity].
  unfold machine in M. apply andb_true_iff in M as [W V].
  destruct s as [|[|s]]; try discriminate V.
  - change ((if int_ok w then Some (2 ^ (Z.of_nat w - 1) - 1) else None) =
      Some (max_int w true)). rewrite W. reflexivity.
  - change ((if int_ok w then Some (2 ^ Z.of_nat w - 1) else None) =
      Some (max_int w false)). rewrite W. reflexivity.
Qed.

Inductive range_expr := RFalse | RBound | RMachineRange.
Inductive range_stmt := RReturn : range_expr -> range_stmt
                      | RIf : guard -> range_expr -> range_stmt -> range_stmt.
Definition eval_range w s (x : Z) (e : range_expr) : option bool :=
  match e with
  | RFalse => Some false
  | RBound => Some ((-(2 ^ 127 - 1) <=? x) && (x <=? 2 ^ 127 - 1))
  | RMachineRange => match native_min w s, native_max w s with
                     | Some lo, Some hi => Some ((lo <=? x) && (x <=? hi))
                     | _, _ => None end
  end.
Fixpoint eval_range_stmt w s x (p : range_stmt) : option bool :=
  match p with
  | RReturn e => eval_range w s x e
  | RIf g e rest => if eval_guard w s (native_calls w s) g
                    then eval_range w s x e else eval_range_stmt w s x rest
  end.
Definition range_program := RIf (GCall Unbounded) RBound
  (RIf (GNot (GCall Machine)) RFalse (RReturn RMachineRange)).
Definition native_representable w s x := eval_range_stmt w s x range_program.

Theorem native_representable_contract : forall w s x,
  native_representable w s x = Some (representable w s x).
Proof.
  intros w s x. unfold native_representable, range_program.
  cbn [eval_range_stmt eval_guard native_calls].
  rewrite native_unbounded_contract, native_machine_contract.
  unfold representable. destruct (unbounded w s); [reflexivity|].
  destruct (machine w s); [|reflexivity].
  cbn [eval_range]. rewrite native_min_contract, native_max_contract. reflexivity.
Qed.

Theorem native_representable_sound : forall w s x,
  native_representable w s x = Some true ->
  int_ty_ok w (signed s) = true /\ tin_range w (signed s) x.
Proof.
  intros w s x H. rewrite native_representable_contract in H.
  injection H as H. apply representable_core. exact H.
Qed.

Theorem native_admission_sound : forall w s,
  native_supported w s = true -> int_ty_ok w (signed s) = true.
Proof. intros w s H. rewrite native_supported_contract in H. apply supported_core. exact H. Qed.

(* The unsigned 128-bit cast is reduction modulo 2^128. The exact
   low-mask and right-shift operations used by wrap_into are interpreted
   with Coq's bitwise integer operations. The admissibility guard ensures
   that both shifts, the cast of the residue and the final signed subtraction
   fit the native types. *)
Definition unsigned128 (x : Z) := x mod 2 ^ 128.
Definition wrap_mask (w : nat) (x : Z) : Z :=
  Z.land (unsigned128 x) (Z.shiftl 1 (Z.of_nat w) - 1).

Lemma nested_pow2_mod : forall x k,
  0 <= k <= 128 -> (x mod 2 ^ 128) mod 2 ^ k = x mod 2 ^ k.
Proof.
  intros x k H. apply Z.bits_inj'. intros i Hi.
  rewrite !Bits.mod_pow2_testbit by lia.
  destruct (i <? k) eqn:E; cbn [andb]; [|reflexivity].
  apply Z.ltb_lt in E.
  assert (T : (i <? 128) = true) by (apply Z.ltb_lt; lia).
  rewrite T. reflexivity.
Qed.

Lemma wrap_mask_residue : forall w x,
  int_ok w = true -> wrap_mask w x = x mod 2 ^ Z.of_nat w.
Proof.
  intros w x H. pose proof (admitted_width_bounds w H) as B.
  unfold wrap_mask, unsigned128. rewrite Z.shiftl_mul_pow2 by lia.
  rewrite Z.mul_1_l.
  assert (O : 2 ^ Z.of_nat w - 1 = Z.ones (Z.of_nat w)).
  { rewrite Z.ones_equiv. lia. }
  rewrite O, Z.land_ones by lia. apply nested_pow2_mod. lia.
Qed.

Lemma shift_half : forall w,
  int_ok w = true -> Z.shiftr (2 ^ Z.of_nat w) 1 = 2 ^ (Z.of_nat w - 1).
Proof.
  intros w H. pose proof (admitted_width_bounds w H) as B.
  assert (W : (1 <= w)%nat) by lia.
  rewrite Z.shiftr_div_pow2 by lia.
  change ((2 ^ Z.of_nat w) / 2 = 2 ^ (Z.of_nat w - 1)).
  rewrite (pow_split w W) at 1. rewrite Z.mul_comm. apply Z.div_mul. lia.
Qed.

Definition native_wrap_bits (w s : nat) (x : Z) : Z :=
  let m := Z.shiftl 1 (Z.of_nat w) in
  let r := wrap_mask w x in
  if Nat.eqb s 0 && (Z.shiftr m 1 <=? r) then r - m else r.
Definition native_wrap w s x : option Z :=
  if native_unbounded w s then Some x
  else if native_machine w s then
    if int_ok w then Some (native_wrap_bits w s x) else None
  else Some 0.

Lemma native_wrap_bits_contract : forall w s x,
  int_ok w = true -> native_wrap_bits w s x = residue_read w (signed s) x.
Proof.
  intros w s x H. unfold native_wrap_bits, residue_read, signed. cbn zeta.
  rewrite wrap_mask_residue by exact H.
  rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.mul_1_l.
  rewrite shift_half by exact H. reflexivity.
Qed.

Theorem native_wrap_contract : forall w s x,
  native_wrap w s x = Some (wrapped w s x).
Proof.
  intros w s x. unfold native_wrap, wrapped.
  rewrite native_unbounded_contract, native_machine_contract.
  destruct (unbounded w s); [reflexivity|].
  destruct (machine w s) eqn:M; [|reflexivity].
  unfold machine in M. apply andb_true_iff in M as [W _].
  rewrite W, native_wrap_bits_contract by exact W. reflexivity.
Qed.

Theorem native_wrap_sound : forall w s x,
  native_supported w s = true -> native_wrap w s x = Some (twrap w (signed s) x).
Proof.
  intros w s x H. rewrite native_wrap_contract.
  rewrite native_supported_contract in H. rewrite wrapped_core by exact H. reflexivity.
Qed.

(* Bounds of the unsigned mask and both branches of the final signed reading.
   No unsigned-to-signed conversion here crosses the signed Wide maximum. *)
Theorem wrap_mask_fits : forall w x,
  int_ok w = true -> 0 <= wrap_mask w x < 2 ^ 64.
Proof.
  intros w x H. rewrite wrap_mask_residue by exact H.
  pose proof (admitted_shift_fits w H) as [_ [_ [_ [P B]]]].
  pose proof (Z.mod_pos_bound x (2 ^ Z.of_nat w) P). lia.
Qed.

Theorem wrap_casts_and_subtraction_fit : forall w x,
  int_ok w = true ->
  0 <= 2 ^ Z.of_nat w < 2 ^ 127 /\
  0 <= wrap_mask w x < 2 ^ 127 /\
  -(2 ^ 127) <= wrap_mask w x - 2 ^ Z.of_nat w < 2 ^ 127.
Proof.
  intros w x H.
  pose proof (admitted_shift_fits w H) as [_ [_ [_ [P B]]]].
  pose proof (wrap_mask_fits w x H) as R.
  assert (E : 2 ^ 64 < 2 ^ 127) by (apply Z.pow_lt_mono_r; lia).
  repeat split; lia.
Qed.

(* Fixed-width unsigned complement: all 128 bits are complemented, followed
   by unsigned addition of one. This is the unsigned arithmetic semantics
   of the exact expression ~bits + 1, not a signed negation of the native
   minimum. *)
Definition unsigned_complement128 (x : Z) := 2 ^ 128 - 1 - x.
(* Complement is exactly XOR with the all-ones 128-bit mask, not a
   hypothesis about the outcome of that bitwise operation. *)
Lemma complement128_bits : forall x,
  0 <= x < 2 ^ 128 -> unsigned_complement128 x = Z.lxor x (Z.ones 128).
Proof.
  intros x H.
  assert (O : Z.ones 128 = 2 ^ 128 - 1) by (rewrite Z.ones_equiv; lia).
  assert (P : 0 < 2 ^ 128) by (apply Z.pow_pos_nonneg; lia).
  assert (Hx : 0 <= x < modulus 128%nat) by (change (0 <= x < 2 ^ 128); exact H).
  assert (Hy : 0 <= Z.ones 128 < modulus 128%nat).
  { change (0 <= Z.ones 128 < 2 ^ 128). rewrite O. lia. }
  pose proof (Bits.lxor_sum 128%nat x (Z.ones 128) Hx Hy) as E.
  rewrite Z.land_ones in E by lia. rewrite Z.mod_small in E by exact H.
  rewrite E, O. unfold unsigned_complement128. lia.
Qed.

Definition native_magnitude (x : Z) : Z :=
  let bits := unsigned128 x in
  if x <? 0 then unsigned128 (unsigned_complement128 bits + 1) else bits.

Lemma negative_unsigned128 : forall x,
  - (2 ^ 127) <= x < 0 -> unsigned128 x = x + 2 ^ 128.
Proof.
  intros x H. unfold unsigned128. symmetry.
  assert (E : 2 ^ 128 = 2 * 2 ^ 127) by reflexivity.
  assert (P : 0 < 2 ^ 127) by (apply Z.pow_pos_nonneg; lia).
  apply (Z.mod_unique x (2 ^ 128) (-1)); [left; lia|lia].
Qed.

Theorem native_magnitude_contract : forall x,
  - (2 ^ 127) <= x < 2 ^ 127 -> native_magnitude x = magnitude_contract x.
Proof.
  intros x H. unfold native_magnitude, magnitude_contract. cbn zeta.
  assert (E : 2 ^ 128 = 2 * 2 ^ 127) by reflexivity.
  assert (P : 0 < 2 ^ 127) by (apply Z.pow_pos_nonneg; lia).
  destruct (x <? 0) eqn:T.
  - apply Z.ltb_lt in T. rewrite (negative_unsigned128 x) by lia.
    unfold unsigned128, unsigned_complement128.
    replace (2 ^ 128 - 1 - (x + 2 ^ 128) + 1) with (-x) by ring.
    apply Z.mod_small. lia.
  - apply Z.ltb_ge in T. unfold unsigned128. apply Z.mod_small. lia.
Qed.

Theorem native_magnitude_sound : forall x,
  - (2 ^ 127) <= x < 2 ^ 127 -> native_magnitude x = Z.abs x.
Proof.
  intros x H. rewrite native_magnitude_contract by exact H.
  apply magnitude_contract_abs.
Qed.

(* Exact source spelling of the admitted syntax. This is a renderer for a
   finite grammar, not a C++ parser. The source certificate verifies these
   expressions and statement bodies, not just their names or hashes. *)
Open Scope string_scope.
Definition call_text (f : bool_call) : string :=
  match f with Width => "is_supported_width(type)" | Machine => "is_machine(type)"
             | Unbounded => "is_unbounded(type)" end.
Fixpoint guard_text (g : guard) : string :=
  match g with
  | WidthGeOne => "type.width >= 1" | WidthLe64 => "type.width <= 64"
  | SignIs true => "type.signedness == Signedness::Signed"
  | SignIs false => "type.signedness == Signedness::Unsigned"
  | MathEq => "type == kMathInteger" | GCall f => call_text f
  | GNot a => "!" ++ guard_text a
  | GAnd a b => guard_text a ++ " && " ++ guard_text b
  | GOr a b => guard_text a ++ " || " ++ guard_text b
  | GParen a => "(" ++ guard_text a ++ ")"
  end.
Definition bool_body (g : guard) : list string := ["    return " ++ guard_text g ++ ";"].
Definition machine_body (g : guard) : list string :=
  match g with GAnd a b => ["    return " ++ guard_text a ++ " &&"; "           " ++ guard_text b ++ ";"]
             | _ => bool_body g end.
Definition wide_text (e : wide_expr) : string :=
  match e with Zero => "0" | NegSignedShift => "-(Wide{1} << (type.width - 1))"
  | SignedShiftMinusOne => "(Wide{1} << (type.width - 1)) - 1"
  | UnsignedShiftMinusOne => "(Wide{1} << type.width) - 1" end.
Fixpoint wide_body (p : wide_stmt) : list string :=
  match p with
  | WReturn e => ["    return " ++ wide_text e ++ ";"]
  | WIf g e rest => List.app ["    if (" ++ guard_text g ++ ") {";
                            "        return " ++ wide_text e ++ ";"; "    }"] (wide_body rest)
  end.
Definition range_text (e : range_expr) : string :=
  match e with RFalse => "false"
  | RBound => "value >= -kUnboundedMagnitude && value <= kUnboundedMagnitude"
  | RMachineRange => "value >= minimum_value(type) && value <= maximum_value(type)" end.
Fixpoint range_body (p : range_stmt) : list string :=
  match p with
  | RReturn e => ["    return " ++ range_text e ++ ";"]
  | RIf g e rest => List.app ["    if (" ++ guard_text g ++ ") {";
                            "        return " ++ range_text e ++ ";"; "    }"] (range_body rest)
  end.
Definition function_text (signature : string) (body : list string) : list string :=
  signature :: List.app body ["}"].

(* Offsets are zero-based, from the pinned source. All definitions relevant to
   this fragment's field types, enum tags and equality are also checked in the
   header. The host checks whole-file identities in addition to these slices. *)
Definition cpp_fragments : list (nat * list string) := [
 (10%nat, function_text "bool is_supported_width(const IntType& type) {" (bool_body width_expr));
 (14%nat, ["using Unsigned = WideUnsigned;"]);
 (17%nat, ["Unsigned magnitude(Wide value) {";
            "    const auto bits = static_cast<Unsigned>(value);";
            "    return value < 0 ? ~bits + 1 : bits;"; "}"]);
 (62%nat, function_text "bool is_machine(const IntType& type) {" (machine_body machine_expr));
 (67%nat, function_text "bool is_unbounded(const IntType& type) {" (bool_body unbounded_expr));
 (71%nat, function_text "bool is_supported(const IntType& type) {" (bool_body supported_expr));
 (75%nat, ["bool is_supported(const Type& type) {";
   "    std::size_t nodes = 0;";
   "    const auto valid = [&](auto&& self, const Type& current, unsigned depth) -> bool {";
   "        if (++nodes > 4096 || depth > 64)";
   "            return false;";
   "        if (current.is_integer())";
   "            return is_supported(current.integer_type());";
   "        if (current.is_float()) {";
   "            const FloatFormat format = std::get<FloatType>(current.node).format;";
   "            return format == FloatFormat::Binary32 || format == FloatFormat::Binary64;";
   "        }";
   "        if (current.is_indexed()) {";
   "            const auto& indexed = std::get<IndexedType>(current.node);";
   "            // A domain of no components admits no observation, and a malformed";
   "            // one carrying other than a single element type is not a type.";
   "            if (indexed.element.size() != 1 || indexed.extent <= 0)";
   "                return false;";
   "            return self(self, indexed.element[0], depth + 1);";
   "        }";
   "        const auto& value = std::get<ValueType>(current.node);";
   "        if (value.identity.empty() || value.identity.size() > 4096 || value.projections.size() > 256)";
   "            return false;";
   "        for (const auto& projection : value.projections)";
   "            if (!self(self, projection, depth + 1))";
   "                return false;";
   "        return true;";
   "    };";
   "    return valid(valid, type, 0);";
   "}"]);
 (105%nat, function_text "Wide minimum_value(const IntType& type) {" (wide_body min_program));
 (112%nat, function_text "Wide maximum_value(const IntType& type) {" (wide_body max_program));
 (122%nat, function_text "bool is_representable(const IntType& type, Wide value) {"
   (List.app ["    // The bound on the integers this core represents (SPEC.md CXXTYPE-014,";
              "    // KERNEL.md 3): past it a value is refused, never wrapped."] (range_body range_program)));
 (134%nat, ["Wide wrap_into(const IntType& type, Wide value) {";
   "    if (is_unbounded(type)) {"; "        return value;"; "    }";
   "    if (!is_machine(type)) {"; "        return 0;"; "    }";
   "    const auto modulus = static_cast<Unsigned>(Wide{1} << type.width);";
   "    const auto truncated = static_cast<Unsigned>(value) & (modulus - 1u);";
   "    if (type.signedness == Signedness::Signed && truncated >= (modulus >> 1)) {";
   "        return static_cast<Wide>(truncated) - static_cast<Wide>(modulus);";
   "    }"; "    return static_cast<Wide>(truncated);"; "}"])].
Definition header_fragments : list (nat * list string) := [
 (10%nat, ["enum class Signedness : std::uint8_t { Signed, Unsigned };"]);
 (21%nat, ["__extension__ using Wide = __int128;"; "__extension__ using WideUnsigned = unsigned __int128;"]);
 (38%nat, ["struct IntType {"; "    std::uint16_t width = 0;";
           "    Signedness signedness = Signedness::Signed;"; "";
           "    friend bool operator==(const IntType&, const IntType&) = default;"; "};"]);
 (48%nat, ["inline constexpr IntType kMathInteger{0, Signedness::Signed};"]);
 (54%nat, ["inline constexpr Wide kUnboundedMagnitude = static_cast<Wide>((WideUnsigned{1} << 127U) - 1U);"])].

Fixpoint prefix_matches (wanted actual : list string) : bool :=
  match wanted, actual with
  | [], _ => true
  | _ :: _, [] => false
  | w :: ws, a :: as_ => String.eqb w a && prefix_matches ws as_
  end.
Definition fragments_match (actual : list string) (fs : list (nat * list string)) : bool :=
  forallb (fun '(offset, wanted) => prefix_matches wanted (skipn offset actual)) fs.
Definition source_matches (cpp header : list string) : bool :=
  fragments_match cpp cpp_fragments && fragments_match header header_fragments.

Lemma prefix_matches_sound : forall wanted actual,
  prefix_matches wanted actual = true -> firstn (List.length wanted) actual = wanted.
Proof.
  induction wanted as [|w ws IH]; intros [|a as_] H; simpl in *; try discriminate; try reflexivity.
  apply andb_true_iff in H as [E R]. apply String.eqb_eq in E. subst a.
  f_equal. apply IH. exact R.
Qed.

Theorem fragments_match_sound : forall actual fs offset wanted,
  fragments_match actual fs = true -> In (offset, wanted) fs ->
  firstn (List.length wanted) (skipn offset actual) = wanted.
Proof.
  intros actual fs offset wanted H I. unfold fragments_match in H.
  rewrite forallb_forall in H. specialize (H (offset, wanted) I).
  apply prefix_matches_sound. exact H.
Qed.

Theorem source_matches_sound : forall cpp header,
  source_matches cpp header = true ->
  (forall offset wanted, In (offset, wanted) cpp_fragments ->
     firstn (List.length wanted) (skipn offset cpp) = wanted) /\
  (forall offset wanted, In (offset, wanted) header_fragments ->
     firstn (List.length wanted) (skipn offset header) = wanted).
Proof.
  intros cpp header H. unfold source_matches in H. apply andb_true_iff in H as [C D].
  split; intros; eapply fragments_match_sound; eauto.
Qed.
