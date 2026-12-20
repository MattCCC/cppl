import Mathlib
set_option autoImplicit false
namespace CPPLMultisetDivisibility
variable (a b k : ℕ) (s : Multiset ℕ)

-- A zero divisor never requires an evaluation of remainder at zero.
example : a ∣ b ↔ (if a = 0 then b else b % a) = 0 := by
  by_cases h : a = 0 <;> simp [h, Nat.dvd_iff_mod_eq_zero]

example : a ∣ b ↔ ∀ d : ℕ, d ∣ a → d ∣ b :=
  ⟨fun h _ h' => dvd_trans h' h, fun h => h a dvd_rfl⟩
example : a ∣ b ↔ ∀ d : ℕ, b ∣ d → a ∣ d :=
  ⟨fun h _ h' => dvd_trans h h', fun h => h b dvd_rfl⟩
example : a = b ↔ ∀ d : ℕ, d ∣ a ↔ d ∣ b := by
  constructor
  · intro h d
    rw [h]
  · intro h
    exact Nat.dvd_antisymm ((h a).mp dvd_rfl) ((h b).mpr dvd_rfl)
example : a = b ↔ ∀ d : ℕ, a ∣ d ↔ b ∣ d := by
  constructor
  · intro h d
    rw [h]
  · intro h
    exact Nat.dvd_antisymm ((h b).mpr dvd_rfl) ((h a).mp dvd_rfl)

example : k ∣ s.gcd ↔ ∀ x, 0 < s.count x → k ∣ x := by
  simp only [Multiset.dvd_gcd, Multiset.count_pos]
example : s.lcm ∣ k ↔ ∀ x, 0 < s.count x → x ∣ k := by
  simp only [Multiset.lcm_dvd, Multiset.count_pos]
example : k ∣ GCDMonoid.gcd a b ↔ k ∣ a ∧ k ∣ b := dvd_gcd_iff k a b
example : GCDMonoid.lcm a b ∣ k ↔ a ∣ k ∧ b ∣ k := lcm_dvd_iff
example : normalize a = a := by simp
example : (0 : Multiset ℕ).gcd = 0 := by simp
example : (0 : Multiset ℕ).lcm = 1 := by simp
example : s.gcd = s.fold GCDMonoid.gcd 0 := rfl
example : s.lcm = s.fold GCDMonoid.lcm 1 := rfl

example (x : ℤ) (u : Multiset ℤ) : insert x u = x ::ₘ u := rfl
example (u v : Multiset ℤ) : u ∈ v.powerset ↔ u ≤ v := Multiset.mem_powerset
example (u v : Multiset ℤ) : u ∈ v.powersetCard k ↔ u ≤ v ∧ u.card = k :=
  Multiset.mem_powersetCard
end CPPLMultisetDivisibility
