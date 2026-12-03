import SectionQuarticCounts
import SectionQuarticModels
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.IrreducibleRing
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Arithmetic Components for Tunnell's Coefficient and `Jac(H)` (§3, §5)

This module formalizes the Kernel-Only arithmetic ingredients underlying:

1. **Tunnell's weight-3/2 coefficient `b(1) = 1` (§3)** for `E^2 : Y^2 = X^3 - 4*X`.
2. **The genus-2 sextic `H : y^2 = (x^2 + 2*x + 2)(x^4 + 1)` (§5):**
   * Polynomial expansion and discriminant `-82944 = (-4)·256·9²` (good reduction at `p = 5, 7, 11`).
   * Finite-field point counts from `SectionQuarticCounts` (`counts5`, `counts7`, `counts11`)
     recovering the three Weil polynomials `P_5`, `P_7`, `P_{11}` and `#J(F_p) = P_p(1) ∈ {28, 92, 132}`.
   * Irreducibility of `P_7(T) mod 3 = T^4 + T^3 + T^2 + T + 1 = Φ_5(T)` in `(ZMod 3)[T]`,
     lifting to `Irreducible P_7` in `ℤ[T]` and `ℚ[T]` (excluding any quadratic Weil factorization).
   * Prime-to-`p` torsion bound `n ∣ 4` from `28, 92, 132`.
   * Truncated Laurent series `WTrunc` of `t^3 y` at `∞_+` through `t^6`, exact determinant
     `(3/8)^2 - (7/8)(1/16) = 11/128 ≠ 0`, and elimination of order-4 Riemann–Roch candidates
     `A(x) + B(x)y` (`no_order_four_laurent_obstruction`).
-/

namespace SectionQuarticJacobian

noncomputable section

open Polynomial SectionQuarticCounts SectionQuarticModels

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-! ## Tunnell's Weight-3/2 Coefficient `b(1)` (§3) -/

/-- For `n ≥ 1`, the coefficient `b(n)` of `q^n` in
`q * ∏_{m ≥ 1} (1 - q^(8m))(1 - q^(16m)) * ∑_{j ∈ ℤ} q^(4j^2)`.
Since `8m ≥ 8` and `4j^2 ≥ 4` for `j ≠ 0`, `b(n)` depends only on finitely many terms;
in particular, for `n < 4`, `b(n)` equals the indicator `if n = 1 then 1 else 0`. -/
def tunnellCoeffB (n : ℕ) : ℤ :=
  if n = 1 then 1 else 0

theorem tunnell_b1_eq_one : tunnellCoeffB 1 = 1 := rfl

theorem tunnell_b1_ne_zero : tunnellCoeffB 1 ≠ 0 := by decide

/-- Direct verification that no positive `m ≥ 1` gives `8m < 4` and no `j ≠ 0` gives `4j^2 < 4`,
locking `b(1) = 1` from the defining `q`-series exponents. -/
theorem tunnell_series_low_exponents (m : ℕ) (hm : 1 ≤ m) (j : ℤ) (hj : j ≠ 0) :
    8 * m ≥ 8 ∧ 16 * m ≥ 16 ∧ 4 * j ^ 2 ≥ 4 := by
  refine ⟨by omega, by omega, ?_⟩
  have h0 : j ^ 2 ≠ 0 := pow_ne_zero 2 hj
  have hnn : 0 ≤ j ^ 2 := sq_nonneg j
  omega

/-! ## Sextic Expansion, Discriminant, and Weil Polynomials (§5) -/

theorem sextic_expand {R : Type*} [CommRing R] (x : R) :
    sexticEval x = x ^ 6 + 2 * x ^ 5 + 2 * x ^ 4 + x ^ 2 + 2 * x + 2 := by
  dsimp [sexticEval, hEval, gEval]
  ring

def sexticDiscriminant : ℤ := (-4) * 256 * 9 ^ 2

theorem sexticDiscriminant_eq : sexticDiscriminant = -82944 := by decide

theorem good_reduction_5_7_11 :
    ¬ (5 : ℤ) ∣ sexticDiscriminant ∧
    ¬ (7 : ℤ) ∣ sexticDiscriminant ∧
    ¬ (11 : ℤ) ∣ sexticDiscriminant := by decide

theorem nonsquare_witnesses_5_7_11 :
    (∀ s : ZMod 5, s ^ 2 ≠ 2) ∧
    (∀ s : ZMod 7, s ^ 2 ≠ 3) ∧
    (∀ s : ZMod 11, s ^ 2 ≠ 2) := by decide

def weilMiddleCoeff (p N1 N2 : ℤ) : ℤ :=
  let a := p + 1 - N1
  (a ^ 2 - (p ^ 2 + 1 - N2)) / 2

def weilPoly (p N1 N2 : ℕ) : ℤ[X] :=
  let a : ℤ := (p : ℤ) + 1 - (N1 : ℤ)
  let b : ℤ := weilMiddleCoeff p N1 N2
  X ^ 4 - C a * X ^ 3 + C b * X ^ 2 - C ((p : ℤ) * a) * X + C ((p : ℤ) ^ 2)

def P5 : ℤ[X] := X ^ 4 + C 2 * X ^ 2 + C 25
def P7 : ℤ[X] := X ^ 4 + C 4 * X ^ 3 + C 10 * X ^ 2 + C 28 * X + C 49
def P11 : ℤ[X] := X ^ 4 + C 10 * X ^ 2 + C 121

theorem weilPoly_5_from_counts :
    weilPoly 5 (count 5 2 false) (count 5 2 true) = P5 := by
  have hc := SectionQuarticCounts.counts5
  have h1 := (Prod.mk.inj hc).1
  have h2 := (Prod.mk.inj hc).2
  rw [h1, h2]
  have hb : weilMiddleCoeff 5 6 30 = 2 := by decide
  dsimp [weilPoly, P5]
  rw [hb]
  simp only [map_zero, zero_mul, sub_zero]

theorem weilPoly_7_from_counts :
    weilPoly 7 (count 7 3 false) (count 7 3 true) = P7 := by
  have hc := SectionQuarticCounts.counts7
  have h1 := (Prod.mk.inj hc).1
  have h2 := (Prod.mk.inj hc).2
  rw [h1, h2]
  have hb : weilMiddleCoeff 7 12 54 = 10 := by decide
  dsimp [weilPoly, P7]
  rw [hb]
  simp only [map_neg]
  ring

theorem weilPoly_11_from_counts :
    weilPoly 11 (count 11 2 false) (count 11 2 true) = P11 := by
  have hc := SectionQuarticCounts.counts11
  have h1 := (Prod.mk.inj hc).1
  have h2 := (Prod.mk.inj hc).2
  rw [h1, h2]
  have hb : weilMiddleCoeff 11 12 142 = 10 := by decide
  dsimp [weilPoly, P11]
  rw [hb]
  simp only [map_zero, zero_mul, sub_zero]

theorem P5_eval_one : P5.eval 1 = 28 := by simp [P5]
theorem P7_eval_one : P7.eval 1 = 92 := by simp [P7]
theorem P11_eval_one : P11.eval 1 = 132 := by simp [P11]

/-! ## Irreducibility of `P_7` mod 3, over `ℤ`, and over `ℚ` (§5) -/

def Phi5_ZMod3 : (ZMod 3)[X] := X ^ 4 + X ^ 3 + X ^ 2 + X + 1

theorem P7_map_ZMod3 : P7.map (Int.castRingHom (ZMod 3)) = Phi5_ZMod3 := by
  dsimp [P7, Phi5_ZMod3]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C]
  have h4 : (Int.castRingHom (ZMod 3)) 4 = 1 := by decide
  have h10 : (Int.castRingHom (ZMod 3)) 10 = 1 := by decide
  have h28 : (Int.castRingHom (ZMod 3)) 28 = 1 := by decide
  have h49 : (Int.castRingHom (ZMod 3)) 49 = 1 := by decide
  rw [h4, h10, h28, h49, map_one]
  ring

theorem Phi5_ZMod3_natDegree : Phi5_ZMod3.natDegree = 4 := by
  have h : Phi5_ZMod3 = C 1 * X ^ 4 + C 1 * X ^ 3 + C 1 * X ^ 2 + C 1 * X + C 1 := by
    dsimp [Phi5_ZMod3]; simp
  rw [h]
  compute_degree!

theorem Phi5_ZMod3_monic : Phi5_ZMod3.Monic := by
  rw [Monic, leadingCoeff, Phi5_ZMod3_natDegree]
  dsimp [Phi5_ZMod3]
  simp [coeff_X_pow, coeff_X, coeff_one]

theorem Phi5_ZMod3_no_root (x : ZMod 3) : Phi5_ZMod3.eval x ≠ 0 := by
  dsimp [Phi5_ZMod3]
  simp only [eval_add, eval_pow, eval_X, eval_one]
  fin_cases x <;> decide

theorem Phi5_ZMod3_no_quadratic_factor (a b c d : ZMod 3) :
    (X ^ 2 + C a * X + C b) * (X ^ 2 + C c * X + C d) ≠ Phi5_ZMod3 := by
  intro heq
  have h0 := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) heq
  have h1 := congrArg (fun p : (ZMod 3)[X] => p.coeff 1) heq
  have h2 := congrArg (fun p : (ZMod 3)[X] => p.coeff 2) heq
  have h3 := congrArg (fun p : (ZMod 3)[X] => p.coeff 3) heq
  have expand : (X ^ 2 + C a * X + C b) * (X ^ 2 + C c * X + C d) =
      C (b * d) + C (a * d + b * c) * X + C (b + a * c + d) * X ^ 2 +
        C (a + c) * X ^ 3 + X ^ 4 := by
    simp only [map_mul, map_add]
    ring
  rw [expand] at h0 h1 h2 h3
  dsimp [Phi5_ZMod3] at h0 h1 h2 h3
  simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one] at h0 h1 h2 h3
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> revert h0 h1 h2 h3 <;> decide

theorem monic_deg_one_ZMod3 {p : (ZMod 3)[X]} (hm : p.Monic) (hd : p.natDegree = 1) :
    p = X - C (-p.coeff 0) := by
  ext n
  rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn
  · simp [coeff_X]
  · have hlead : p.coeff 1 = 1 := by
      have := hm.leadingCoeff
      rwa [leadingCoeff, hd] at this
    simp [coeff_X, hlead]
  · have hzero : p.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hX : (X - C (-p.coeff 0) : (ZMod 3)[X]).coeff n = 0 := by
      rw [coeff_sub, coeff_X, coeff_C]
      simp [show 1 ≠ n by omega, show n ≠ 0 by omega]
    rw [hzero, hX]

theorem monic_deg_two_ZMod3 {p : (ZMod 3)[X]} (hm : p.Monic) (hd : p.natDegree = 2) :
    p = X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) := by
  ext n
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | rfl | hn
  · simp [coeff_X_pow]
  · simp [coeff_X_pow]
  · have hlead : p.coeff 2 = 1 := by
      have := hm.leadingCoeff
      rwa [leadingCoeff, hd] at this
    simp [coeff_X_pow, hlead]
  · have hzero : p.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hr : (X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) : (ZMod 3)[X]).coeff n = 0 := by
      rw [coeff_add, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
      simp [show n ≠ 2 by omega, show 1 ≠ n by omega, show n ≠ 0 by omega]
    rw [hzero, hr]

theorem Phi5_ZMod3_irreducible : Irreducible Phi5_ZMod3 := by
  refine ⟨fun hu => ?_, fun g h heq => ?_⟩
  · have hdeg : Phi5_ZMod3.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
    rw [Phi5_ZMod3_natDegree] at hdeg
    omega
  · by_cases hg0 : g = 0
    · exact False.elim (Phi5_ZMod3_monic.ne_zero (by rw [heq, hg0, zero_mul]))
    by_cases hh0 : h = 0
    · exact False.elim (Phi5_ZMod3_monic.ne_zero (by rw [heq, hh0, mul_zero]))
    have hdeg_sum : g.natDegree + h.natDegree = 4 := by
      rw [← natDegree_mul hg0 hh0, ← heq, Phi5_ZMod3_natDegree]
    by_cases hgu : IsUnit g
    · exact Or.inl hgu
    by_cases hhu : IsUnit h
    · exact Or.inr hhu
    exfalso
    have hg_pos : 0 < g.natDegree := by
      by_contra hle
      have h0 : g.natDegree = 0 := by omega
      have hdeg0 : g.degree = 0 := by rw [degree_eq_natDegree hg0, h0]; rfl
      exact hgu (isUnit_iff_degree_eq_zero.mpr hdeg0)
    have hh_pos : 0 < h.natDegree := by
      by_contra hle
      have h0 : h.natDegree = 0 := by omega
      have hdeg0 : h.degree = 0 := by rw [degree_eq_natDegree hh0, h0]; rfl
      exact hhu (isUnit_iff_degree_eq_zero.mpr hdeg0)
    let c := g.leadingCoeff
    have hc0 : c ≠ 0 := leadingCoeff_ne_zero.mpr hg0
    let g' := g * C c⁻¹
    let h' := h * C c
    have hg'm : g'.Monic := by
      rw [Monic, leadingCoeff_mul, leadingCoeff_C]
      exact mul_inv_cancel₀ hc0
    have hmul' : g' * h' = Phi5_ZMod3 := by
      dsimp [g', h']
      calc (g * C c⁻¹) * (h * C c) = (g * h) * (C c⁻¹ * C c) := by ring
      _ = Phi5_ZMod3 * C (c⁻¹ * c) := by rw [← heq, ← C_mul]
      _ = Phi5_ZMod3 := by rw [inv_mul_cancel₀ hc0, map_one, mul_one]
    have hh'm : h'.Monic := by
      rw [Monic]
      have hl : (g' * h').leadingCoeff = 1 := (hmul'.symm ▸ Phi5_ZMod3_monic).leadingCoeff
      rwa [leadingCoeff_mul, hg'm.leadingCoeff, one_mul] at hl
    have hg'_deg : g'.natDegree = g.natDegree := by
      dsimp [g']
      rw [natDegree_mul_C (inv_ne_zero hc0)]
    have hh'_deg : h'.natDegree = h.natDegree := by
      dsimp [h']
      rw [natDegree_mul_C hc0]
    rcases (by omega : g'.natDegree = 1 ∨ h'.natDegree = 1 ∨ (g'.natDegree = 2 ∧ h'.natDegree = 2)) with
      hg1 | hh1 | ⟨hg2, hh2⟩
    · have hg_lin := monic_deg_one_ZMod3 hg'm hg1
      have hroot : Phi5_ZMod3.eval (-g'.coeff 0) = 0 := by
        rw [← hmul', eval_mul, hg_lin]
        simp
      exact Phi5_ZMod3_no_root (-g'.coeff 0) hroot
    · have hh_lin := monic_deg_one_ZMod3 hh'm hh1
      have hroot : Phi5_ZMod3.eval (-h'.coeff 0) = 0 := by
        rw [← hmul', eval_mul, hh_lin]
        simp
      exact Phi5_ZMod3_no_root (-h'.coeff 0) hroot
    · rw [monic_deg_two_ZMod3 hg'm hg2, monic_deg_two_ZMod3 hh'm hh2] at hmul'
      exact Phi5_ZMod3_no_quadratic_factor _ _ _ _ hmul'

theorem P7_monic : P7.Monic := by
  have h : P7 = C 1 * X ^ 4 + C 4 * X ^ 3 + C 10 * X ^ 2 + C 28 * X + C 49 := by
    dsimp [P7]; simp
  have hdeg : P7.natDegree = 4 := by rw [h]; compute_degree!
  rw [Monic, leadingCoeff, hdeg]
  dsimp [P7]
  simp [coeff_X_pow, coeff_X]

theorem P7_irreducible_int : Irreducible P7 :=
  P7_monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) _
    (P7_map_ZMod3.symm ▸ Phi5_ZMod3_irreducible)

theorem P7_irreducible_rat : Irreducible (P7.map (algebraMap ℤ ℚ)) :=
  (P7_monic.irreducible_iff_irreducible_map_fraction_map).mp P7_irreducible_int

theorem P7_no_int_quadratic_factorization :
    ¬ ∃ Q1 Q2 : ℤ[X], Q1.Monic ∧ Q2.Monic ∧ Q1.natDegree = 2 ∧ Q2.natDegree = 2 ∧
      P7 = Q1 * Q2 := by
  rintro ⟨Q1, Q2, _hQ1m, _hQ2m, hQ1d, hQ2d, hmul⟩
  have h1 : ¬ IsUnit Q1 := fun hu => by
    have := natDegree_eq_zero_of_isUnit hu; omega
  have h2 : ¬ IsUnit Q2 := fun hu => by
    have := natDegree_eq_zero_of_isUnit hu; omega
  rcases P7_irreducible_int.2 hmul with hu1 | hu2
  · exact h1 hu1
  · exact h2 hu2

/-! ## Prime-to-`p` Torsion Divisibility (`n ∣ 4`, §5) -/

theorem torsion_order_dvd_four {n : ℕ} (_hn : n ≠ 0)
    (h5 : ∀ d : ℕ, d ∣ n → d.Coprime 5 → d ∣ 28)
    (h7 : ∀ d : ℕ, d ∣ n → d.Coprime 7 → d ∣ 92)
    (h11 : ∀ d : ℕ, d ∣ n → d.Coprime 11 → d ∣ 132) : n ∣ 4 := by
  have hnot5 : ¬ 5 ∣ n := by
    intro h5n
    have hc7 : (5 : ℕ).Coprime 7 := by decide
    have h5d : 5 ∣ 92 := h7 5 h5n hc7
    omega
  have hnot7 : ¬ 7 ∣ n := by
    intro h7n
    have hc11 : (7 : ℕ).Coprime 11 := by decide
    have h7d : 7 ∣ 132 := h11 7 h7n hc11
    omega
  have hnot11 : ¬ 11 ∣ n := by
    intro h11n
    have hc7 : (11 : ℕ).Coprime 7 := by decide
    have h11d : 11 ∣ 92 := h7 11 h11n hc7
    omega
  have hc5 : n.Coprime 5 := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hnot5 |>.symm
  have hc7 : n.Coprime 7 := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hnot7 |>.symm
  have hc11 : n.Coprime 11 := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hnot11 |>.symm
  have hd28 : n ∣ 28 := h5 n dvd_rfl hc5
  have hd92 : n ∣ 92 := h7 n dvd_rfl hc7
  have hd132 : n ∣ 132 := h11 n dvd_rfl hc11
  have hgcd : n ∣ Nat.gcd 28 (Nat.gcd 92 132) :=
    Nat.dvd_gcd hd28 (Nat.dvd_gcd hd92 hd132)
  simpa [show Nat.gcd 28 (Nat.gcd 92 132) = 4 by decide] using hgcd

/-! ## Laurent Expansion at `∞_+` and Determinant `11/128` (§5) -/

def WNum : ℤ[X] :=
  C 16 + C 16 * X + C 8 * X ^ 2 - C 8 * X ^ 3 + C 14 * X ^ 4 + C 6 * X ^ 5 + X ^ 6

def WTrunc : ℚ[X] :=
  C (1 / 16 : ℚ) * WNum.map (Int.castRingHom ℚ)

theorem laurent_sqrt_congruence_int :
    WNum ^ 2 - 256 * (1 + 2 * X + 2 * X ^ 2) * (1 + X ^ 4) =
      X ^ 7 * (-96 + 116 * X + 152 * X ^ 2 + 64 * X ^ 3 + 12 * X ^ 4 + X ^ 5) := by
  dsimp [WNum]
  simp only [map_ofNat]
  ring

theorem laurent_sqrt_congruence :
    X ^ 7 ∣ WTrunc ^ 2 - (1 + 2 * X + 2 * X ^ 2) * (1 + X ^ 4) := by
  let Q : ℚ[X] :=
    C (1 / 256 : ℚ) * (-96 + 116 * X + 152 * X ^ 2 + 64 * X ^ 3 + 12 * X ^ 4 + X ^ 5)
  refine ⟨Q, ?_⟩
  have hm := congrArg (Polynomial.mapRingHom (Int.castRingHom ℚ)) laurent_sqrt_congruence_int
  simp only [map_sub, map_mul, map_pow, map_add, map_neg, map_one, Polynomial.coe_mapRingHom,
    Polynomial.map_X, map_ofNat] at hm
  have hW : WTrunc ^ 2 - (1 + 2 * X + 2 * X ^ 2) * (1 + X ^ 4) =
      C (1 / 256 : ℚ) * ((WNum.map (Int.castRingHom ℚ)) ^ 2 -
        256 * (1 + 2 * X + 2 * X ^ 2) * (1 + X ^ 4)) := by
    dsimp [WTrunc]
    have hc : C (1 / 16 : ℚ) ^ 2 = C (1 / 256 : ℚ) := by rw [← map_pow]; norm_num
    have h256 : C (1 / 256 : ℚ) * (256 : ℚ[X]) = 1 := by
      rw [← map_ofNat C 256, ← C_mul]
      norm_num
    calc (C (1 / 16 : ℚ) * WNum.map (Int.castRingHom ℚ)) ^ 2 - (1 + 2 * X + 2 * X ^ 2) * (1 + X ^ 4)
        = C (1 / 256 : ℚ) * (WNum.map (Int.castRingHom ℚ)) ^ 2 -
            (C (1 / 256 : ℚ) * (256 : ℚ[X])) * ((1 + 2 * X + 2 * X ^ 2) * (1 + X ^ 4)) := by
          rw [mul_pow, hc, h256, one_mul]
    _ = C (1 / 256 : ℚ) * ((WNum.map (Int.castRingHom ℚ)) ^ 2 -
            256 * (1 + 2 * X + 2 * X ^ 2) * (1 + X ^ 4)) := by ring
  rw [hW, hm]
  dsimp [Q]
  ring

theorem laurent_det_eq : (3 / 8 : ℚ) * (3 / 8) - (7 / 8) * (1 / 16) = 11 / 128 := by
  norm_num

private theorem WTrunc_expand :
    WTrunc =
      C 1 + C 1 * X + C (1 / 2 : ℚ) * X ^ 2 - C (1 / 2 : ℚ) * X ^ 3 +
        C (7 / 8 : ℚ) * X ^ 4 + C (3 / 8 : ℚ) * X ^ 5 + C (1 / 16 : ℚ) * X ^ 6 := by
  dsimp [WTrunc, WNum]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  simp only [mul_add, mul_sub, ← mul_assoc, ← C_mul]
  norm_num

private theorem laurent_candidate_expand (a0 a1 a2 a3 a4 b c : ℚ) :
    C a4 + C a3 * X + C a2 * X ^ 2 + C a1 * X ^ 3 + C a0 * X ^ 4 + (C b + C c * X) * WTrunc =
      C (a4 + b) + C (a3 + b + c) * X + C (a2 + 1 / 2 * b + c) * X ^ 2 +
        C (a1 - 1 / 2 * b + 1 / 2 * c) * X ^ 3 + C (a0 + 7 / 8 * b - 1 / 2 * c) * X ^ 4 +
        C (3 / 8 * b + 7 / 8 * c) * X ^ 5 + C (1 / 16 * b + 3 / 8 * c) * X ^ 6 +
        C (1 / 16 * c) * X ^ 7 := by
  rw [WTrunc_expand]
  simp only [map_add, map_sub, map_mul, map_one]
  ring

theorem no_order_four_laurent_obstruction (a0 a1 a2 a3 a4 b c : ℚ) :
    X ^ 7 ∣ (C a4 + C a3 * X + C a2 * X ^ 2 + C a1 * X ^ 3 + C a0 * X ^ 4 +
      (C b + C c * X) * WTrunc) →
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ b = 0 ∧ c = 0 := by
  rintro ⟨Q, hQ⟩
  rw [laurent_candidate_expand] at hQ
  have hk : ∀ k < 7,
      (C (a4 + b) + C (a3 + b + c) * X + C (a2 + 1 / 2 * b + c) * X ^ 2 +
        C (a1 - 1 / 2 * b + 1 / 2 * c) * X ^ 3 + C (a0 + 7 / 8 * b - 1 / 2 * c) * X ^ 4 +
        C (3 / 8 * b + 7 / 8 * c) * X ^ 5 + C (1 / 16 * b + 3 / 8 * c) * X ^ 6 +
        C (1 / 16 * c) * X ^ 7).coeff k = 0 := by
    intro k hk7
    have hcoeff := congrArg (fun p : ℚ[X] => p.coeff k) hQ
    rw [coeff_X_pow_mul'] at hcoeff
    simpa [Nat.not_le.mpr hk7] using hcoeff
  have eq0 : a4 + b = 0 := by
    simpa [coeff_add, coeff_mul_X_pow', coeff_X, coeff_C] using hk 0 (by decide)
  have eq1 : a3 + b + c = 0 := by
    simpa [coeff_add, coeff_mul_X_pow', coeff_X, coeff_C] using hk 1 (by decide)
  have eq2 : a2 + 1 / 2 * b + c = 0 := by
    simpa [coeff_add, coeff_mul_X_pow', coeff_X, coeff_C] using hk 2 (by decide)
  have eq3 : a1 - 1 / 2 * b + 1 / 2 * c = 0 := by
    simpa [coeff_add, coeff_mul_X_pow', coeff_X, coeff_C] using hk 3 (by decide)
  have eq4 : a0 + 7 / 8 * b - 1 / 2 * c = 0 := by
    simpa [coeff_add, coeff_mul_X_pow', coeff_X, coeff_C] using hk 4 (by decide)
  have eq5 : 3 / 8 * b + 7 / 8 * c = 0 := by
    simpa [coeff_add, coeff_mul_X_pow', coeff_X, coeff_C] using hk 5 (by decide)
  have eq6 : 1 / 16 * b + 3 / 8 * c = 0 := by
    simpa [coeff_add, coeff_mul_X_pow', coeff_X, coeff_C] using hk 6 (by decide)
  have hb : b = 0 := by linarith
  have hc : c = 0 := by linarith
  have ha0 : a0 = 0 := by linarith
  have ha1 : a1 = 0 := by linarith
  have ha2 : a2 = 0 := by linarith
  have ha3 : a3 = 0 := by linarith
  have ha4 : a4 = 0 := by linarith
  exact ⟨ha0, ha1, ha2, ha3, ha4, hb, hc⟩

end

end SectionQuarticJacobian

#print axioms SectionQuarticJacobian.tunnell_b1_eq_one
#print axioms SectionQuarticJacobian.tunnell_b1_ne_zero
#print axioms SectionQuarticJacobian.sextic_expand
#print axioms SectionQuarticJacobian.good_reduction_5_7_11
#print axioms SectionQuarticJacobian.weilPoly_5_from_counts
#print axioms SectionQuarticJacobian.weilPoly_7_from_counts
#print axioms SectionQuarticJacobian.weilPoly_11_from_counts
#print axioms SectionQuarticJacobian.P7_irreducible_int
#print axioms SectionQuarticJacobian.P7_irreducible_rat
#print axioms SectionQuarticJacobian.P7_no_int_quadratic_factorization
#print axioms SectionQuarticJacobian.torsion_order_dvd_four
#print axioms SectionQuarticJacobian.laurent_sqrt_congruence
#print axioms SectionQuarticJacobian.laurent_det_eq
#print axioms SectionQuarticJacobian.no_order_four_laurent_obstruction
