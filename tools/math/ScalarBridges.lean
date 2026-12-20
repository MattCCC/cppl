import Mathlib

/- Additional checks of the scalar decoder against the pinned environment.
   No theorem in this file supplies proof evidence to C++L. -/
set_option autoImplicit false
namespace CPPLScalar

example (n a b : Nat) : Nat.ModEq n a b ↔ a % n = b % n := Iff.rfl
example (n : Nat) : Int.negSucc n = -((n : Int) + 1) := rfl
example (n : Nat) : n.Prime ↔ 2 ≤ n ∧ ∀ k : Nat, n ≤ k + 2 ∨ n % (k + 2) ≠ 0 := by
  rw [Nat.prime_def_lt']
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro k
    by_cases hk : n ≤ k + 2
    · exact Or.inl hk
    · exact Or.inr (fun hd => h.2 (k+2) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hd))
  · intro h
    refine ⟨h.1, ?_⟩
    intro m ge lt dv
    have := h.2 (m-2)
    rw [Nat.sub_add_cancel ge] at this
    exact this.elim (not_le_of_gt lt) (fun ne => ne (Nat.mod_eq_zero_of_dvd dv))

example (a b : Nat) : Nat.Coprime a b ↔
    ∀ k : Nat, a % (k + 2) ≠ 0 ∨ b % (k + 2) ≠ 0 := by
  change Nat.gcd a b = 1 ↔ _
  constructor
  · intro h k
    by_cases ha : a % (k + 2) = 0
    · right
      intro hb
      have hd := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha) (Nat.dvd_of_mod_eq_zero hb)
      rw [h] at hd
      have := Nat.le_of_dvd Nat.one_pos hd
      omega
    · exact Or.inl ha
  · intro h
    have single (d : Nat) (hd : 2 ≤ d) (ha : d ∣ a) (hb : d ∣ b) : False := by
      have hh := h (d-2)
      rw [Nat.sub_add_cancel hd] at hh
      exact hh.elim (fun ne => ne (Nat.mod_eq_zero_of_dvd ha))
        (fun ne => ne (Nat.mod_eq_zero_of_dvd hb))
    have ha := Nat.gcd_dvd_left a b
    have hb := Nat.gcd_dvd_right a b
    by_cases hz : Nat.gcd a b = 0
    · rw [hz] at ha hb
      exact (single 2 (by decide) (dvd_trans (dvd_zero 2) ha) (dvd_trans (dvd_zero 2) hb)).elim
    · have hlt : ¬2 ≤ Nat.gcd a b := fun ge => single _ ge ha hb
      omega

example (n : Nat) : @Odd Nat Nat.instSemiring n ↔ n % 2 ≠ 0 := by
  rw [Nat.odd_iff]
  omega
example (m n : Nat) : Associated m n ↔ m = n := by
  constructor
  · intro h
    exact Nat.dvd_antisymm h.dvd h.symm.dvd
  · rintro rfl
    exact Associated.refl _
example (n : Int) : Irreducible n ↔ Nat.Prime n.natAbs := by
  rw [irreducible_iff_prime, Int.prime_iff_natAbs_prime]
example (n : Nat) : Irreducible n ↔ Nat.Prime n := Nat.irreducible_iff_nat_prime _
example (n : Int) : @Prime Int (CommSemiring.toCommMonoidWithZero) n ↔ Nat.Prime n.natAbs :=
  Int.prime_iff_natAbs_prime
example (a b : Int) : IsRelPrime a b ↔ Nat.Coprime a.natAbs b.natAbs := by
  rw [← Int.isCoprime_iff_nat_coprime, isRelPrime_iff_isCoprime]
example (a b : Nat) : IsCoprime a b ↔ a = 1 ∨ b = 1 := Nat.isCoprime_iff
example (a b : Nat) : IsRelPrime a b ↔ Nat.Coprime a b := Nat.coprime_iff_isRelPrime.symm
example (a : Nat) : IsAddUnit a ↔ a = 0 := Nat.isAddUnit_iff
example (a b : Int) : Associated a b ↔ a.natAbs = b.natAbs := Int.associated_iff_natAbs
example (a b : Nat) : Nat.gcd a b = 1 ↔ Nat.Coprime a b := Nat.coprime_iff_gcd_eq_one.symm
example (a b g : Nat) : Nat.gcd a b = g ↔ g ∣ a ∧ g ∣ b ∧ ∀ d : Nat, d ∣ a → d ∣ b → d ∣ g :=
  Nat.gcd_eq_iff
example (a b l : Nat) : Nat.lcm a b = l ↔ a ∣ l ∧ b ∣ l ∧ ∀ d : Nat, a ∣ d → b ∣ d → l ∣ d :=
  Nat.lcm_eq_iff

example (a b : Int) : Int.gcd a b = Nat.gcd a.natAbs b.natAbs := rfl
example (a b : Int) : Int.lcm a b = Nat.lcm a.natAbs b.natAbs := rfl
example (a b c d : Nat) :
    Nat.gcd a b = Nat.gcd c d ↔ ∀ x : Nat, (x ∣ a ∧ x ∣ b) ↔ (x ∣ c ∧ x ∣ d) := by
  simp only [← Nat.dvd_gcd_iff]
  constructor
  · intro h
    simp [h]
  · intro h
    exact Nat.dvd_antisymm ((h _).mp (dvd_refl _)) ((h _).mpr (dvd_refl _))
example (a b c d : Nat) :
    Nat.lcm a b = Nat.lcm c d ↔ ∀ x : Nat, (a ∣ x ∧ b ∣ x) ↔ (c ∣ x ∧ d ∣ x) := by
  simp only [← Nat.lcm_dvd_iff]
  constructor
  · intro h
    simp [h]
  · intro h
    exact Nat.dvd_antisymm ((h _).mpr (dvd_refl _)) ((h _).mp (dvd_refl _))

example (a b : Nat) : a • b = a * b := nsmul_eq_mul a b
example (a b : Int) : a • b = a * b := zsmul_eq_mul b a
example (a : Nat) (b : Int) : a • b = (a : Int) * b := nsmul_eq_mul a b
example (a : Nat) : (Nat.cast a : Nat) = a := rfl
example (a : Int) : (Int.cast a : Int) = a := rfl
example (m a b : Int) : Int.ModEq m a b ↔ m ∣ b - a := Int.modEq_iff_dvd

example (n : Nat) : IsSquare n ↔ ∃ k : Nat, n = k * k := Iff.rfl
example (n : Int) : IsSquare n ↔ ∃ k : Int, n = k * k := Iff.rfl
example (n : Nat) : IsIdempotentElem n ↔ n * n = n := Iff.rfl
example (n : Int) : IsIdempotentElem n ↔ n * n = n := Iff.rfl
example (n : Nat) : IsRegular n ↔ n ≠ 0 := isRegular_iff_ne_zero
example (n : Nat) : IsLeftRegular n ↔ n ≠ 0 := by
  constructor
  · intro h eq
    subst n
    exact zero_ne_one (h (by simp))
  · intro h
    exact (isRegular_iff_ne_zero.mpr h).1
example (n : Nat) : IsRightRegular n ↔ n ≠ 0 := by
  constructor
  · intro h eq
    subst n
    exact zero_ne_one (h (by simp))
  · intro h
    exact (isRegular_iff_ne_zero.mpr h).2
example (n : Int) : IsRegular n ↔ n ≠ 0 := isRegular_iff_ne_zero
example (n : Int) : IsLeftRegular n ↔ n ≠ 0 := by
  constructor
  · intro h eq
    subst n
    exact zero_ne_one (h (by simp))
  · intro h
    exact (isRegular_iff_ne_zero.mpr h).1
example (n : Int) : IsRightRegular n ↔ n ≠ 0 := by
  constructor
  · intro h eq
    subst n
    exact zero_ne_one (h (by simp))
  · intro h
    exact (isRegular_iff_ne_zero.mpr h).2

-- Opening the leading offset witness leaves every other premise in place.
example (P : Nat → Prop) (H Q : Prop) :
    ((∃ n, P n) ∧ H → Q) ↔ (∀ n, P n ∧ H → Q) := by
  constructor
  · exact fun f n h => f ⟨⟨n, h.1⟩, h.2⟩
  · rintro f ⟨⟨n, hn⟩, h⟩
    exact f n ⟨hn, h⟩

end CPPLScalar
