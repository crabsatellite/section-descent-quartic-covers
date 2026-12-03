import Mathlib.NumberTheory.FLT.Four
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Ring

namespace SectionQuartic

/-- The primitive, denominator-cleared equation of the family. -/
theorem primitive_numerator_zero (m a b : ℕ) (hab : a.Coprime b) (hb : b ≠ 0)
    (hs : IsSquare ((a ^ 4 + b ^ 4) *
        (b ^ (2 * m + 4) + a ^ (2 * m) * (a ^ 4 + b ^ 4)))) : a = 0 := by
  let A := a ^ 4 + b ^ 4
  have h₀ : A.Coprime (b ^ 4) := Nat.coprime_add_self_left.mpr ((hab.pow_left 4).pow_right 4)
  have h₁ : A.Coprime b := Nat.Coprime.of_dvd_right (dvd_pow_self b (by decide : 4 ≠ 0)) h₀
  have h₂ : A.Coprime (b ^ (2 * m + 4) + a ^ (2 * m) * A) :=
    (Nat.coprime_add_mul_right_right _ _ _).mpr (h₁.pow_right _)
  obtain ⟨c, hc⟩ := hs
  obtain ⟨d, hd⟩ := exists_eq_pow_of_mul_eq_pow
    (show IsUnit (gcd A _) by rw [gcd_eq_nat_gcd, h₂.gcd_eq_one]; exact isUnit_one)
    (k := 2) (by simpa only [pow_two, A] using hc)
  by_contra ha
  exact not_fermat_42 (a := (a : ℤ)) (b := (b : ℤ)) (c := (d : ℤ))
    (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hd)

/-- Classify the actual rational affine points, with both signs and all m ≥ 1. -/
theorem affine_points (m : ℕ) (hm : 0 < m) (x y : ℚ) :
    y ^ 2 = (1 + x ^ (2 * m) * (x ^ 4 + 1)) * (x ^ 4 + 1) ↔
      x = 0 ∧ (y = 1 ∨ y = -1) := by
  constructor
  · intro he
    let a := x.num.natAbs
    let b := x.den
    have hb : (b : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
    have hn : (x.num : ℚ) = x * b := (div_eq_iff hb).mp x.num_div_den
    have ha₂ : (a : ℚ) ^ 2 = x ^ 2 * (b : ℚ) ^ 2 := by
      dsimp [a]; rw [Nat.cast_natAbs, Int.cast_abs, sq_abs, hn, mul_pow]
    have ha₄ : (a : ℚ) ^ 4 = x ^ 4 * (b : ℚ) ^ 4 := by
      linear_combination ((a : ℚ) ^ 2 + x ^ 2 * (b : ℚ) ^ 2) * ha₂
    have haₘ : (a : ℚ) ^ (2 * m) = x ^ (2 * m) * (b : ℚ) ^ (2 * m) := by
      simp only [pow_mul, ha₂, mul_pow]
    have hs : IsSquare ((a ^ 4 + b ^ 4) * (b ^ (2 * m + 4) + a ^ (2 * m) *
        (a ^ 4 + b ^ 4))) := by
      apply Rat.isSquare_natCast_iff.mp
      refine ⟨y * (b : ℚ) ^ (m + 4), ?_⟩
      push_cast
      rw [ha₄, haₘ]
      simp only [two_mul, pow_add] at he ⊢
      linear_combination -((b : ℚ) ^ m * b ^ m * b ^ 8) * he
    have ha := primitive_numerator_zero m a b x.reduced x.den_ne_zero hs
    have hn₀ : x.num = 0 := Int.natAbs_eq_zero.mp ha
    have hx : x = 0 := by rw [← x.num_div_den, hn₀]; simp
    subst x
    have hy : y ^ 2 = 1 := by simpa [Nat.ne_of_gt hm] using he
    exact ⟨rfl, by rcases sq_eq_one_iff.mp hy with h | h <;> tauto⟩
  · rintro ⟨rfl, rfl | rfl⟩ <;> simp [Nat.ne_of_gt hm]

end SectionQuartic

#print axioms SectionQuartic.primitive_numerator_zero
#print axioms SectionQuartic.affine_points
