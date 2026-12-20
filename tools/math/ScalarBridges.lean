import Mathlib

/- Additional checks of the scalar decoder against the pinned environment.
   No theorem in this file supplies proof evidence to C++L. -/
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

end CPPLScalar
