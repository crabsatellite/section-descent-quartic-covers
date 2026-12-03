import SectionQuarticModels
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Data.Nat.Squarefree

/-!
# Local-Global Twist Sieve and Concrete Modified Adelic Collapse

This module formalizes Proposition 3.1 (Section 2) of the paper:

1. **Real place:** `D_d(ℝ) ≠ ∅` implies `0 < d` for both `C_m` (`m ≥ 0`) and `H`.
2. **Odd valuation at every prime `p` (including `p = 2` and `p = 3`):**
   if `d : ℤ` is squarefree and `p ∣ d`, then `D_d(ℚ_p) = ∅`.
3. **2-adic unit obstruction for `d = -1`:** `D_{-1}(ℚ_2) = ∅` directly from
   `x^4 + 1` mod 16 / mod 4, independently of `ℝ`.
4. **`p = 3` nonsquare-unit witness for `H`:** `x = 1, ε = 2` satisfies
   `2 * u^2 ≡ h(1) (mod 27)` and `2 * 1^2 = g(1)`, witnessing local solubility
   at a prime of bad reduction (`3 ∣ Res(h, g) = 9`).
5. **Global twist sieve:** over `ℤ_sqfree`, everywhere local solubility holds iff
   `d = 1`; over `ℚ^×`, everywhere local solubility holds iff `IsSquare q`.
6. **Concrete modified adelic space & Kernel-Only twist elimination:**
   for any real-component quotient `RComp`, the diagonal map `X(ℚ) → X(𝔸_ℚ)_•`
   is injective (already at `p = 2`), and every non-square twist `q ∈ ℚ^×` has
   empty modified adelic space `D_q(𝔸_ℚ)_• = ∅`.
-/

namespace SectionQuarticTwistSieve

noncomputable section

open SectionQuarticModels

abbrev PrimeNat := { p : ℕ // Nat.Prime p }

instance (p : PrimeNat) : Fact p.1.Prime := ⟨p.2⟩

private theorem padic_val_neg_one {p : ℕ} [Fact p.Prime] :
    (-1 : ℚ_[p]).valuation = 0 := by
  change ((-1 : ℤ) : ℚ_[p]).valuation = 0
  rw [Padic.valuation_intCast, padicValInt, Int.natAbs_neg, Int.natAbs_one,
    padicValNat_one_right, Nat.cast_zero]

private theorem zmod3_fourth_add_one_ne_zero : ∀ r : ZMod 3, r ^ 4 + 1 ≠ 0 := by decide

/-! ## Real-Place Positivity (§2) -/

theorem Dd_Cm_real_pos {m : ℕ} {d : ℝ} {Q : ProjCoverPoint ℝ}
    (hQ : OnCoverCm m d Q) : 0 < d := by
  cases Q with
  | affine x u v =>
    rcases hQ with ⟨_, hv⟩
    have hg : 0 < gEval x := gEval_pos_real x
    have hv2 : 0 ≤ v ^ 2 := sq_nonneg v
    by_contra hd
    have hle : d ≤ 0 := le_of_not_gt hd
    have hprod : d * v ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hv2
    linarith
  | inf U V =>
    rcases hQ with ⟨hU, _⟩
    have hU2 : 0 ≤ U ^ 2 := sq_nonneg U
    by_contra hd
    have hle : d ≤ 0 := le_of_not_gt hd
    have hprod : d * U ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hU2
    linarith

theorem Dd_H_real_pos {d : ℝ} {Q : ProjCoverPoint ℝ}
    (hQ : OnCoverH d Q) : 0 < d := by
  cases Q with
  | affine x u v =>
    rcases hQ with ⟨_, hv⟩
    have hg : 0 < gEval x := gEval_pos_real x
    have hv2 : 0 ≤ v ^ 2 := sq_nonneg v
    by_contra hd
    have hle : d ≤ 0 := le_of_not_gt hd
    have hprod : d * v ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hv2
    linarith
  | inf U V =>
    rcases hQ with ⟨hU, _⟩
    have hU2 : 0 ≤ U ^ 2 := sq_nonneg U
    by_contra hd
    have hle : d ≤ 0 := le_of_not_gt hd
    have hprod : d * U ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hU2
    linarith

/-! ## Odd `p`-adic Valuation Obstruction (§2) -/

theorem squarefree_int_padic_val_one {d : ℤ} (hd : Squarefree d) {p : ℕ} [hp : Fact p.Prime]
    (hpd : (p : ℤ) ∣ d) :
    (d : ℚ_[p]) ≠ 0 ∧ (d : ℚ_[p]).valuation = 1 := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have hp_ne1 : p ≠ 1 := hp.1.ne_one
  have hp2_not_dvd : ¬ (p : ℤ) ^ 2 ∣ d := by
    intro h2
    have hmul : (p : ℤ) * (p : ℤ) ∣ d := by simpa [sq] using h2
    have hunit : IsUnit (p : ℤ) := hd (p : ℤ) hmul
    rcases Int.isUnit_iff.mp hunit with hp1 | hpm1
    · exact hp_ne1 (by omega)
    · have : (2 : ℤ) ≤ p := by exact_mod_cast hp.1.two_le
      omega
  have hge1 : 1 ≤ padicValInt p d := by
    have := (padicValInt_dvd_iff_of_ne_one hp_ne1 1 d).mp (by simpa using hpd)
    exact this.resolve_left hd0
  have hlt2 : ¬ 2 ≤ padicValInt p d := by
    intro h2
    exact hp2_not_dvd ((padicValInt_dvd_iff_of_ne_one hp_ne1 2 d).mpr (Or.inr h2))
  have hval_int : padicValInt p d = 1 := by omega
  have hd_cast0 : (d : ℚ_[p]) ≠ 0 := by exact_mod_cast hd0
  refine ⟨hd_cast0, ?_⟩
  rw [Padic.valuation_intCast, hval_int]
  rfl

theorem padic_norm_lt_one_of_val_pos {p : ℕ} [hp : Fact p.Prime] {x : ℚ_[p]}
    (hx : x = 0 ∨ 0 < x.valuation) : ‖x‖ < 1 := by
  rcases hx with rfl | hpos
  · simp
  · rw [Padic.norm_eq_zpow_neg_valuation (by
      intro hx0; subst hx0; simp at hpos)]
    have h1p : (1 : ℝ) < p := by exact_mod_cast hp.1.one_lt
    rw [← zpow_zero (p : ℝ), zpow_lt_zpow_iff_right₀ h1p]
    omega

/-- At any prime `p`, if `x.valuation < 0` then `(x^4 + 1).valuation = 4 * x.valuation`. -/
theorem padic_val_gEval_of_neg {p : ℕ} [hp : Fact p.Prime] {x : ℚ_[p]} (hx : x.valuation < 0) :
    (gEval x).valuation = 4 * x.valuation := by
  have hx0 : x ≠ 0 := by
    intro h0; subst h0; simp at hx
  have hx40 : x ^ 4 ≠ 0 := pow_ne_zero 4 hx0
  have h1p : (1 : ℝ) < p := by exact_mod_cast hp.1.one_lt
  have hnorm_gt : 1 < ‖x ^ 4‖ := by
    rw [Padic.norm_eq_zpow_neg_valuation hx40, Padic.valuation_pow]
    rw [← zpow_zero (p : ℝ), zpow_lt_zpow_iff_right₀ h1p]
    omega
  have hg0 : gEval x ≠ 0 := by
    intro hg
    have hx4_eq : x ^ 4 = -1 := by
      dsimp [gEval] at hg
      linear_combination hg
    have : ‖x ^ 4‖ = 1 := by rw [hx4_eq, norm_neg, norm_one]
    linarith
  have hnorm_eq : ‖gEval x‖ = ‖x ^ 4‖ := by
    apply le_antisymm
    · dsimp [gEval]
      calc ‖x ^ 4 + 1‖ ≤ max ‖x ^ 4‖ ‖(1 : ℚ_[p])‖ := Padic.nonarchimedean _ _
      _ = ‖x ^ 4‖ := by rw [norm_one, max_eq_left (le_of_lt hnorm_gt)]
    · have hsub : x ^ 4 = gEval x + (-1) := by dsimp [gEval]; ring
      by_contra hlt
      have hlt' : ‖gEval x‖ < ‖x ^ 4‖ := lt_of_not_ge hlt
      have hle : ‖x ^ 4‖ ≤ max ‖gEval x‖ ‖(-1 : ℚ_[p])‖ := by
        rw [hsub]; exact Padic.nonarchimedean _ _
      rw [norm_neg, norm_one] at hle
      rcases le_max_iff.mp hle with h1 | h2 <;> linarith
  rw [Padic.norm_eq_zpow_neg_valuation hg0, Padic.norm_eq_zpow_neg_valuation hx40] at hnorm_eq
  have hinj := (zpow_right_strictMono₀ h1p).injective hnorm_eq
  rw [Padic.valuation_pow] at hinj
  push_cast at hinj
  linarith

/-- If `(d : ℚ_[p]).valuation = 1` and `d * w^2 = target` with `‖target‖ ≤ 1`,
then `‖w‖ ≤ 1` and `‖target‖ < 1`. -/
theorem padic_integral_target_norm_lt_one {p : ℕ} [hp : Fact p.Prime] {d w target : ℚ_[p]}
    (hd0 : d ≠ 0) (hdv : d.valuation = 1)
    (heq : d * w ^ 2 = target) (ht : ‖target‖ ≤ 1) :
    ‖w‖ ≤ 1 ∧ ‖target‖ < 1 := by
  have hw_le : ‖w‖ ≤ 1 := by
    rw [Padic.norm_le_one_iff_val_nonneg]
    by_contra hw_neg
    have hw_lt : w.valuation < 0 := lt_of_not_ge hw_neg
    have hw0 : w ≠ 0 := by intro h0; subst h0; simp at hw_lt
    have hw20 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw0
    have ht0 : target ≠ 0 := by rw [← heq]; exact mul_ne_zero hd0 hw20
    have ht_val : target.valuation = 1 + 2 * w.valuation := by
      rw [← heq, Padic.valuation_mul hd0 hw20, Padic.valuation_pow, hdv]
      ring
    have ht_nonneg : 0 ≤ target.valuation := (Padic.norm_le_one_iff_val_nonneg target).mp ht
    omega
  refine ⟨hw_le, ?_⟩
  by_cases hw0 : w = 0
  · rw [← heq, hw0]; simp
  · have hw20 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw0
    have ht_val : target.valuation = 1 + 2 * w.valuation := by
      rw [← heq, Padic.valuation_mul hd0 hw20, Padic.valuation_pow, hdv]
      ring
    have hw_nonneg : 0 ≤ w.valuation := (Padic.norm_le_one_iff_val_nonneg w).mp hw_le
    apply padic_norm_lt_one_of_val_pos
    right
    omega

/-- No `ℚ_p`-points on `D_d(C_m)` when squarefree `d` is divisible by `p`. -/
theorem Dd_Cm_padic_empty_of_prime_dvd_sqfree (m : ℕ) {d : ℤ} (hd : Squarefree d)
    {p : ℕ} [hp : Fact p.Prime] (hpd : (p : ℤ) ∣ d) (Q : ProjCoverPoint ℚ_[p]) :
    ¬ OnCoverCm m (d : ℚ_[p]) Q := by
  obtain ⟨hd0, hdv⟩ := squarefree_int_padic_val_one hd hpd
  cases Q with
  | inf U V =>
    rintro ⟨hU, _⟩
    have hU0 : U ≠ 0 := by
      intro h0; subst h0; simp at hU
    have hval : ((d : ℚ_[p]) * U ^ 2).valuation = 1 + 2 * U.valuation := by
      rw [Padic.valuation_mul hd0 (pow_ne_zero 2 hU0), Padic.valuation_pow, hdv]
      ring
    rw [hU, Padic.valuation_one] at hval
    omega
  | affine x u v =>
    rintro ⟨hu, hv⟩
    by_cases hx_int : ‖x‖ ≤ 1
    · have hgx : ‖gEval x‖ ≤ 1 := by
        dsimp [gEval]
        exact (Padic.nonarchimedean _ _).trans
          (max_le (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg x) hx_int) (by simp))
      have hxm : ‖x ^ (2 * m)‖ ≤ 1 := by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg x) hx_int
      have hfx : ‖fEval m x‖ ≤ 1 := by
        dsimp [fEval]
        exact (Padic.nonarchimedean _ _).trans (max_le (by simp) (by
          calc ‖x ^ (2 * m) * gEval x‖ = ‖x ^ (2 * m)‖ * ‖gEval x‖ := norm_mul _ _
          _ ≤ 1 * 1 := mul_le_mul hxm hgx (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1))
      have hf_lt : ‖fEval m x‖ < 1 := (padic_integral_target_norm_lt_one hd0 hdv hu hfx).2
      have hg_lt : ‖gEval x‖ < 1 := (padic_integral_target_norm_lt_one hd0 hdv hv hgx).2
      have h1 : (1 : ℝ) ≤ max ‖fEval m x‖ ‖-(x ^ (2 * m) * gEval x)‖ := by
        calc (1 : ℝ) = ‖(1 : ℚ_[p])‖ := by simp
        _ = ‖fEval m x + (-(x ^ (2 * m) * gEval x))‖ := by
          congr 1; linear_combination -(bezout_f_g m x)
        _ ≤ max ‖fEval m x‖ ‖-(x ^ (2 * m) * gEval x)‖ := Padic.nonarchimedean _ _
      have hneg_lt : ‖-(x ^ (2 * m) * gEval x)‖ < 1 := by
        rw [norm_neg, norm_mul]
        calc ‖x ^ (2 * m)‖ * ‖gEval x‖ ≤ 1 * ‖gEval x‖ :=
              mul_le_mul_of_nonneg_right hxm (norm_nonneg _)
        _ = ‖gEval x‖ := one_mul _
        _ < 1 := hg_lt
      rcases le_max_iff.mp h1 with hA | hB <;> linarith
    · have hx_neg : x.valuation < 0 := by
        by_contra hge
        exact hx_int ((Padic.norm_le_one_iff_val_nonneg x).mpr (le_of_not_gt hge))
      have hv0 : v ≠ 0 := by
        intro h0; subst h0
        have hg0 : gEval x = 0 := by simpa using hv.symm
        have hx4_norm : ‖x ^ 4‖ = 1 := by
          have : x ^ 4 = -1 := by dsimp [gEval] at hg0; linear_combination hg0
          rw [this, norm_neg, norm_one]
        have hx_norm : ‖x‖ ^ 4 = 1 := by rw [← norm_pow, hx4_norm]
        have hx_le : ‖x‖ ≤ 1 := by
          by_contra hxgt
          have : 1 < ‖x‖ ^ 4 := one_lt_pow₀ (lt_of_not_ge hxgt) (by decide)
          linarith
        exact hx_int hx_le
      have hval_lhs : ((d : ℚ_[p]) * v ^ 2).valuation = 1 + 2 * v.valuation := by
        rw [Padic.valuation_mul hd0 (pow_ne_zero 2 hv0), Padic.valuation_pow, hdv]
        ring
      have hval_rhs : (gEval x).valuation = 4 * x.valuation := padic_val_gEval_of_neg hx_neg
      rw [hv, hval_rhs] at hval_lhs
      omega

/-- No `ℚ_p`-points on `D_d(H)` when squarefree `d` is divisible by `p` (including `p = 3`). -/
theorem Dd_H_padic_empty_of_prime_dvd_sqfree {d : ℤ} (hd : Squarefree d)
    {p : ℕ} [hp : Fact p.Prime] (hpd : (p : ℤ) ∣ d) (Q : ProjCoverPoint ℚ_[p]) :
    ¬ OnCoverH (d : ℚ_[p]) Q := by
  obtain ⟨hd0, hdv⟩ := squarefree_int_padic_val_one hd hpd
  cases Q with
  | inf U V =>
    rintro ⟨hU, _⟩
    have hU0 : U ≠ 0 := by intro h0; subst h0; simp at hU
    have hval : ((d : ℚ_[p]) * U ^ 2).valuation = 1 + 2 * U.valuation := by
      rw [Padic.valuation_mul hd0 (pow_ne_zero 2 hU0), Padic.valuation_pow, hdv]
      ring
    rw [hU, Padic.valuation_one] at hval
    omega
  | affine x u v =>
    rintro ⟨hu, hv⟩
    by_cases hx_int : ‖x‖ ≤ 1
    · have hgx : ‖gEval x‖ ≤ 1 := by
        dsimp [gEval]
        exact (Padic.nonarchimedean _ _).trans
          (max_le (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg x) hx_int) (by simp))
      have h2_le : ‖(2 : ℚ_[p])‖ ≤ 1 := (Padic.norm_le_one_iff_val_nonneg (2 : ℚ_[p])).mpr (by simp)
      have h2x_le : ‖2 * x‖ ≤ 1 := by
        rw [norm_mul]
        calc ‖(2 : ℚ_[p])‖ * ‖x‖ ≤ 1 * 1 := mul_le_mul h2_le hx_int (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
      have hhx : ‖hEval x‖ ≤ 1 := by
        dsimp [hEval]
        have hx2 : ‖x ^ 2‖ ≤ 1 := by
          rw [norm_pow]; exact pow_le_one₀ (norm_nonneg x) hx_int
        exact (Padic.nonarchimedean _ _).trans
          (max_le ((Padic.nonarchimedean _ _).trans (max_le hx2 h2x_le)) h2_le)
      have hh_lt : ‖hEval x‖ < 1 := (padic_integral_target_norm_lt_one hd0 hdv hu hhx).2
      have hg_lt : ‖gEval x‖ < 1 := (padic_integral_target_norm_lt_one hd0 hdv hv hgx).2
      by_cases hp3 : p = 3
      · subst hp3
        let x0 : ℤ_[3] := ⟨x, hx_int⟩
        have hg_zint : ‖(x0 ^ 4 + 1 : ℤ_[3])‖ < 1 := by
          change ‖((x0 ^ 4 + 1 : ℤ_[3]) : ℚ_[3])‖ < 1
          push_cast
          simpa [gEval, x0] using hg_lt
        have hg_mem : (x0 ^ 4 + 1 : ℤ_[3]) ∈ RingHom.ker (PadicInt.toZMod : ℤ_[3] →+* ZMod 3) := by
          rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
          exact hg_zint
        have hmod : (PadicInt.toZMod x0) ^ 4 + 1 = 0 := by
          have := RingHom.mem_ker.mp hg_mem
          simpa using this
        exact zmod3_fourth_add_one_ne_zero (PadicInt.toZMod x0) hmod
      · have h3_val : (3 : ℚ_[p]).valuation = 0 := by
          rw [Padic.valuation_ofNat]
          exact_mod_cast padicValNat.eq_zero_of_not_dvd (fun h => by
            exact hp3 ((Nat.prime_dvd_prime_iff_eq hp.1 (by decide : Nat.Prime 3)).mp h))
        have h3_norm : ‖(3 : ℚ_[p])‖ = 1 := by
          rw [Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast (by norm_num : (3 : ℕ) ≠ 0)), h3_val]
          simp
        have hq : ‖x ^ 2 - 2 * x + 2‖ ≤ 1 := by
          have hx2 : ‖x ^ 2‖ ≤ 1 := by
            rw [norm_pow]; exact pow_le_one₀ (norm_nonneg x) hx_int
          have hneg2x : ‖-(2 * x)‖ ≤ 1 := by rwa [norm_neg]
          calc ‖x ^ 2 - 2 * x + 2‖ = ‖(x ^ 2 + -(2 * x)) + 2‖ := by ring_nf
          _ ≤ max ‖x ^ 2 + -(2 * x)‖ ‖(2 : ℚ_[p])‖ := Padic.nonarchimedean _ _
          _ ≤ max (max ‖x ^ 2‖ ‖-(2 * x)‖) 1 := max_le_max (Padic.nonarchimedean _ _) h2_le
          _ ≤ 1 := max_le (max_le hx2 hneg2x) (le_refl 1)
        have hprod_lt : ‖(x ^ 2 - 2 * x + 2) * hEval x‖ < 1 := by
          rw [norm_mul]
          calc ‖x ^ 2 - 2 * x + 2‖ * ‖hEval x‖ ≤ 1 * ‖hEval x‖ :=
                mul_le_mul_of_nonneg_right hq (norm_nonneg _)
          _ = ‖hEval x‖ := one_mul _
          _ < 1 := hh_lt
        have h3_le : (1 : ℝ) ≤ max ‖(x ^ 2 - 2 * x + 2) * hEval x‖ ‖-gEval x‖ := by
          calc (1 : ℝ) = ‖(3 : ℚ_[p])‖ := h3_norm.symm
          _ = ‖(x ^ 2 - 2 * x + 2) * hEval x + (-gEval x)‖ := by
            congr 1; linear_combination -(bezout_h_g x)
          _ ≤ max ‖(x ^ 2 - 2 * x + 2) * hEval x‖ ‖-gEval x‖ := Padic.nonarchimedean _ _
        rw [norm_neg] at h3_le
        rcases le_max_iff.mp h3_le with hA | hB <;> linarith
    · have hx_neg : x.valuation < 0 := by
        by_contra hge
        exact hx_int ((Padic.norm_le_one_iff_val_nonneg x).mpr (le_of_not_gt hge))
      have hv0 : v ≠ 0 := by
        intro h0; subst h0
        have hg0 : gEval x = 0 := by simpa using hv.symm
        have hx4_norm : ‖x ^ 4‖ = 1 := by
          have : x ^ 4 = -1 := by dsimp [gEval] at hg0; linear_combination hg0
          rw [this, norm_neg, norm_one]
        have hx_norm : ‖x‖ ^ 4 = 1 := by rw [← norm_pow, hx4_norm]
        have hx_le : ‖x‖ ≤ 1 := by
          by_contra hxgt
          have : 1 < ‖x‖ ^ 4 := one_lt_pow₀ (lt_of_not_ge hxgt) (by decide)
          linarith
        exact hx_int hx_le
      have hval_lhs : ((d : ℚ_[p]) * v ^ 2).valuation = 1 + 2 * v.valuation := by
        rw [Padic.valuation_mul hd0 (pow_ne_zero 2 hv0), Padic.valuation_pow, hdv]
        ring
      have hval_rhs : (gEval x).valuation = 4 * x.valuation := padic_val_gEval_of_neg hx_neg
      rw [hv, hval_rhs] at hval_lhs
      omega

/-! ## 2-adic Unit Check for `d = -1` and `p = 3` Bad-Reduction Witness (§2) -/

theorem even_fourth_pow_add_one_mod16 (k : ZMod 16) : (2 * k) ^ 4 + 1 = 1 := by
  decide +revert

theorem odd_fourth_pow_add_one_mod4 (k : ZMod 4) : (2 * k + 1) ^ 4 + 1 = 2 := by
  decide +revert

/-- Even over `ℚ_2` alone (without `ℝ`), `d = -1` has no local point on `D_{-1}(C_m)` or `D_{-1}(H)`. -/
theorem neg_one_sq_plus_one_not_zero_mod8 (v : ZMod 8) : v ^ 2 + 1 ≠ 0 := by
  decide +revert

theorem padic_neg_one_gEval_impossible {x v : ℚ_[2]} (hv : (-1 : ℚ_[2]) * v ^ 2 = gEval x) :
    False := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases hx_int : ‖x‖ ≤ 1
  · have hgx : ‖gEval x‖ ≤ 1 := by
      dsimp [gEval]
      exact (Padic.nonarchimedean _ _).trans
        (max_le (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg x) hx_int) (by simp))
    have hv_int : ‖v‖ ≤ 1 := by
      rw [Padic.norm_le_one_iff_val_nonneg]
      by_contra hneg
      have hv_lt : v.valuation < 0 := lt_of_not_ge hneg
      have hv0 : v ≠ 0 := by intro h0; subst h0; simp at hv_lt
      have hv20 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv0
      have hneg1 : (-1 : ℚ_[2]) ≠ 0 := by norm_num
      have hg_val : (gEval x).valuation = 2 * v.valuation := by
        rw [← hv, Padic.valuation_mul hneg1 hv20, Padic.valuation_pow, padic_val_neg_one]
        ring
      have hg_nonneg : 0 ≤ (gEval x).valuation := (Padic.norm_le_one_iff_val_nonneg _).mp hgx
      omega
    let x0 : ℤ_[2] := ⟨x, hx_int⟩
    let v0 : ℤ_[2] := ⟨v, hv_int⟩
    have hv_zint : (-1 : ℤ_[2]) * v0 ^ 2 = x0 ^ 4 + 1 := by
      apply PadicInt.ext
      push_cast
      simpa [x0, v0, gEval] using hv
    have hmod8 : (-1 : ZMod 8) * (PadicInt.toZModPow 3 v0) ^ 2 = (PadicInt.toZModPow 3 x0) ^ 4 + 1 := by
      have := congrArg (PadicInt.toZModPow 3) hv_zint
      simpa using this
    have hnone : ∀ a b : ZMod 8, (-1 : ZMod 8) * b ^ 2 ≠ a ^ 4 + 1 := by decide
    exact hnone (PadicInt.toZModPow 3 x0) (PadicInt.toZModPow 3 v0) hmod8
  · have hx_neg : x.valuation < 0 := by
      by_contra hge
      exact hx_int ((Padic.norm_le_one_iff_val_nonneg x).mpr (le_of_not_gt hge))
    have hx_inv_lt : ‖x⁻¹‖ < 1 := by
      apply padic_norm_lt_one_of_val_pos
      right
      rw [Padic.valuation_inv]
      omega
    have hx0 : x ≠ 0 := by intro h0; subst h0; simp at hx_neg
    have hv0 : v ≠ 0 := by
      intro h0; subst h0
      have hg0 : gEval x = 0 := by simpa using hv.symm
      have hx4_norm : ‖x ^ 4‖ = 1 := by
        have : x ^ 4 = -1 := by dsimp [gEval] at hg0; linear_combination hg0
        rw [this, norm_neg, norm_one]
      have : ‖x‖ ≤ 1 := by
        by_contra hgt
        have : 1 < ‖x‖ ^ 4 := one_lt_pow₀ (lt_of_not_ge hgt) (by decide)
        rw [← norm_pow] at this
        linarith
      exact hx_int this
    have hval_lhs : ((-1 : ℚ_[2]) * v ^ 2).valuation = 2 * v.valuation := by
      rw [Padic.valuation_mul (by norm_num) (pow_ne_zero 2 hv0), Padic.valuation_pow, padic_val_neg_one]
      ring
    have hval_rhs : (gEval x).valuation = 4 * x.valuation := padic_val_gEval_of_neg hx_neg
    rw [hv, hval_rhs] at hval_lhs
    let t : ℚ_[2] := x⁻¹
    let V : ℚ_[2] := t ^ 2 * v
    have hV_eq : (-1 : ℚ_[2]) * V ^ 2 = 1 + t ^ 4 := by
      dsimp [V, t]
      calc (-1 : ℚ_[2]) * ((x⁻¹) ^ 2 * v) ^ 2 = (x⁻¹) ^ 4 * ((-1 : ℚ_[2]) * v ^ 2) := by ring
      _ = (x⁻¹) ^ 4 * (x ^ 4 + 1) := by rw [hv, gEval]
      _ = 1 + (x⁻¹) ^ 4 := by field_simp [hx0]
    have hV_int : ‖V‖ ≤ 1 := by
      rw [Padic.norm_le_one_iff_val_nonneg]
      dsimp [V, t]
      rw [Padic.valuation_mul (pow_ne_zero 2 (inv_ne_zero hx0)) hv0, Padic.valuation_pow,
          Padic.valuation_inv]
      omega
    let t0 : ℤ_[2] := ⟨t, le_of_lt hx_inv_lt⟩
    let V0 : ℤ_[2] := ⟨V, hV_int⟩
    have hV_zint : (-1 : ℤ_[2]) * V0 ^ 2 = 1 + t0 ^ 4 := by
      apply PadicInt.ext
      push_cast
      simpa [t0, V0] using hV_eq
    have hmod8 : (-1 : ZMod 8) * (PadicInt.toZModPow 3 V0) ^ 2 = 1 + (PadicInt.toZModPow 3 t0) ^ 4 := by
      have := congrArg (PadicInt.toZModPow 3) hV_zint
      simpa using this
    have h8 : ‖t0 ^ 4‖ ≤ (2 : ℝ) ^ (-4 : ℤ) := by
      have ht_lt : ‖t‖ < (2 : ℝ) ^ (0 : ℤ) := by simpa [t] using hx_inv_lt
      have ht_le : ‖t‖ ≤ (2 : ℝ) ^ ((0 : ℤ) - 1) :=
        (Padic.norm_lt_pow_iff_norm_le_pow_sub_one t 0).mp ht_lt
      have ht_le' : ‖t‖ ≤ (2 : ℝ) ^ (-1 : ℤ) := by simpa using ht_le
      have hpow_norm : ‖t0 ^ 4‖ = ‖t‖ ^ 4 := by
        change ‖(t0 : ℚ_[2]) ^ 4‖ = ‖t‖ ^ 4
        rw [norm_pow]
      calc ‖t0 ^ 4‖ = ‖t‖ ^ 4 := hpow_norm
      _ ≤ ((2 : ℝ) ^ (-1 : ℤ)) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) ht_le' 4
      _ = (2 : ℝ) ^ (-4 : ℤ) := by norm_num
    have ht0_mod8 : PadicInt.toZModPow 3 t0 ^ 4 = 0 := by
      have hmem : t0 ^ 4 ∈ RingHom.ker (PadicInt.toZModPow 3 : ℤ_[2] →+* ZMod (2 ^ 3)) := by
        rw [PadicInt.ker_toZModPow 3, ← PadicInt.norm_le_pow_iff_mem_span_pow]
        exact h8.trans (by norm_num)
      simpa using RingHom.mem_ker.mp hmem
    rw [ht0_mod8, add_zero] at hmod8
    have hnone : ∀ b : ZMod 8, (-1 : ZMod 8) * b ^ 2 ≠ 1 := by decide
    exact hnone (PadicInt.toZModPow 3 V0) hmod8

theorem Dd_Cm_2adic_neg_one_empty (m : ℕ) (Q : ProjCoverPoint ℚ_[2]) :
    ¬ OnCoverCm m (-1 : ℚ_[2]) Q := by
  cases Q with
  | affine x u v =>
    rintro ⟨_, hv⟩
    exact padic_neg_one_gEval_impossible hv
  | inf U V =>
    rintro ⟨hU, _⟩
    have hU_int : ‖U‖ ≤ 1 := by
      rw [Padic.norm_le_one_iff_val_nonneg]
      by_contra hneg
      have hU_lt : U.valuation < 0 := lt_of_not_ge hneg
      have hU0 : U ≠ 0 := by intro h0; subst h0; simp at hU_lt
      have hval : ((-1 : ℚ_[2]) * U ^ 2).valuation = 2 * U.valuation := by
        rw [Padic.valuation_mul (by norm_num) (pow_ne_zero 2 hU0), Padic.valuation_pow, padic_val_neg_one]
        ring
      rw [hU, Padic.valuation_one] at hval
      omega
    let U0 : ℤ_[2] := ⟨U, hU_int⟩
    have hU_zint : (-1 : ℤ_[2]) * U0 ^ 2 = 1 := by
      apply PadicInt.ext
      push_cast
      simpa [U0] using hU
    have hmod8 : (-1 : ZMod 8) * (PadicInt.toZModPow 3 U0) ^ 2 = 1 := by
      have := congrArg (PadicInt.toZModPow 3) hU_zint
      simpa using this
    have hnone : ∀ b : ZMod 8, (-1 : ZMod 8) * b ^ 2 ≠ 1 := by decide
    exact hnone (PadicInt.toZModPow 3 U0) hmod8

theorem Dd_H_2adic_neg_one_empty (Q : ProjCoverPoint ℚ_[2]) :
    ¬ OnCoverH (-1 : ℚ_[2]) Q := by
  cases Q with
  | affine x u v =>
    rintro ⟨_, hv⟩
    exact padic_neg_one_gEval_impossible hv
  | inf U V =>
    rintro ⟨hU, _⟩
    exact Dd_Cm_2adic_neg_one_empty 1 (.inf U U) ⟨hU, hU⟩

/-- At the bad-reduction prime `p = 3` of `H`, the nonsquare unit `ε = 2` is locally soluble
(`x = 1`, `g(1) = 2 = 2·1²`, `h(1) = 5 ≡ 2·4² (mod 27)`). -/
theorem H_mod9_nonsquare_unit_witness :
    (hEval (1 : ZMod 27) = 2 * 4 ^ 2 ∧ gEval (1 : ZMod 27) = 2 * 1 ^ 2) ∧
      ∀ s : ZMod 3, s ^ 2 ≠ 2 := by
  decide

/-! ## Global Twist Sieve over `ℤ_sqfree` and `ℚ^×` (§2) -/

theorem squarefree_eq_one_or_neg_one_of_no_prime_dvd {d : ℤ} (hd : Squarefree d)
    (hno : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ d) : d = 1 ∨ d = -1 := by
  have hd0 : d ≠ 0 := hd.ne_zero
  by_contra hne
  have habs : 1 < d.natAbs := by omega
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : d.natAbs ≠ 1)
  have hpd : (p : ℤ) ∣ d := Int.natCast_dvd.mpr hp_dvd
  exact hno p hp_prime hpd

theorem Cm_global_twist_sieve (m : ℕ) {d : ℤ} (hd : Squarefree d) :
    ((∃ Q : ProjCoverPoint ℝ, OnCoverCm m (d : ℝ) Q) ∧
      ∀ (p : ℕ) [Fact p.Prime], ∃ Q : ProjCoverPoint ℚ_[p], OnCoverCm m (d : ℚ_[p]) Q) ↔
      d = 1 := by
  constructor
  · rintro ⟨⟨Qr, hQr⟩, hp_all⟩
    have hd_pos : 0 < d := by
      have hreal : (0 : ℝ) < d := Dd_Cm_real_pos hQr
      exact_mod_cast hreal
    have hno : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ d := by
      intro p hp_prime hpd
      have : Fact p.Prime := ⟨hp_prime⟩
      obtain ⟨Qp, hQp⟩ := hp_all p
      exact Dd_Cm_padic_empty_of_prime_dvd_sqfree m hd hpd Qp hQp
    rcases squarefree_eq_one_or_neg_one_of_no_prime_dvd hd hno with rfl | rfl
    · rfl
    · omega
  · rintro rfl
    refine ⟨⟨.inf 1 1, by simp [OnCoverCm]⟩, fun p _ => ⟨.inf 1 1, by simp [OnCoverCm]⟩⟩

theorem H_global_twist_sieve {d : ℤ} (hd : Squarefree d) :
    ((∃ Q : ProjCoverPoint ℝ, OnCoverH (d : ℝ) Q) ∧
      ∀ (p : ℕ) [Fact p.Prime], ∃ Q : ProjCoverPoint ℚ_[p], OnCoverH (d : ℚ_[p]) Q) ↔
      d = 1 := by
  constructor
  · rintro ⟨⟨Qr, hQr⟩, hp_all⟩
    have hd_pos : 0 < d := by
      have hreal : (0 : ℝ) < d := Dd_H_real_pos hQr
      exact_mod_cast hreal
    have hno : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ d := by
      intro p hp_prime hpd
      have : Fact p.Prime := ⟨hp_prime⟩
      obtain ⟨Qp, hQp⟩ := hp_all p
      exact Dd_H_padic_empty_of_prime_dvd_sqfree hd hpd Qp hQp
    rcases squarefree_eq_one_or_neg_one_of_no_prime_dvd hd hno with rfl | rfl
    · rfl
    · omega
  · rintro rfl
    refine ⟨⟨.inf 1 1, by simp [OnCoverH]⟩, fun p _ => ⟨.inf 1 1, by simp [OnCoverH]⟩⟩

/-- Every `q ∈ ℚ^×` factors as `d * c^2` with `d : ℤ` squarefree and `c ∈ ℚ^×`. -/
theorem rat_eq_squarefree_mul_sq {q : ℚ} (hq : q ≠ 0) :
    ∃ (d : ℤ) (c : ℚ), Squarefree d ∧ c ≠ 0 ∧ q = (d : ℚ) * c ^ 2 := by
  let N : ℕ := q.num.natAbs * q.den
  obtain ⟨k, s, hk, hs⟩ := exists_sq_mul_squarefree N
  have hk_ne : k ≠ 0 := by
    intro hk0; subst hk0
    have hN0 : N = 0 := by simpa using hk.symm
    rcases mul_eq_zero.mp hN0 with hnum | hden
    · exact hq (by rw [← q.num_div_den, Int.natAbs_eq_zero.mp hnum]; simp)
    · exact q.den_ne_zero hden
  have hden0 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  let c : ℚ := (k : ℚ) / (q.den : ℚ)
  have hc0 : c ≠ 0 := div_ne_zero (by exact_mod_cast hk_ne) hden0
  have h_abs : (s : ℚ) * c ^ 2 = |q| := by
    have hN_eq : (N : ℚ) = (k : ℚ) ^ 2 * (s : ℚ) := by exact_mod_cast hk.symm
    have hq_abs : |q| = (q.num.natAbs : ℚ) / (q.den : ℚ) := by
      conv_lhs => rw [← q.num_div_den]
      rw [abs_div, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast,
        abs_of_pos (by exact_mod_cast q.pos : (0 : ℚ) < q.den)]
    rw [hq_abs]
    dsimp [c]
    have hN_def : (N : ℚ) = (q.num.natAbs : ℚ) * (q.den : ℚ) := by
      dsimp [N]; push_cast; ring
    rw [hN_def] at hN_eq
    field_simp [hden0]
    linear_combination -hN_eq
  rcases lt_or_gt_of_ne hq with hlt | hgt
  · have hsq_neg : Squarefree (-(s : ℤ)) := by
      intro u hu
      apply (Int.squarefree_natCast.mpr hs) u
      rcases hu with ⟨t, ht⟩
      exact ⟨-t, by linear_combination -ht⟩
    refine ⟨-(s : ℤ), c, hsq_neg, hc0, ?_⟩
    have habs : |q| = -q := abs_of_neg hlt
    push_cast
    linarith [h_abs, habs]
  · refine ⟨(s : ℤ), c, Int.squarefree_natCast.mpr hs, hc0, ?_⟩
    have habs : |q| = q := abs_of_pos hgt
    push_cast
    linarith [h_abs, habs]

theorem Cm_twist_everywhere_locally_solvable_iff_isSquare (m : ℕ) {q : ℚ} (hq : q ≠ 0) :
    ((∃ Q : ProjCoverPoint ℝ, OnCoverCm m (q : ℝ) Q) ∧
      ∀ p : PrimeNat, ∃ Q : ProjCoverPoint ℚ_[p.1], OnCoverCm m (q : ℚ_[p.1]) Q) ↔
      IsSquare q := by
  constructor
  · rintro ⟨⟨Qr, hQr⟩, hp_all⟩
    obtain ⟨d, c, hd_sq, hc0, hq_eq⟩ := rat_eq_squarefree_mul_sq hq
    have hc_inv_r : (c⁻¹ : ℝ) ≠ 0 := inv_ne_zero (by exact_mod_cast hc0)
    have hQr' : OnCoverCm m (d : ℝ) (rescaleCover (c⁻¹ : ℝ) Qr) := by
      have hcast : (q : ℝ) * (c⁻¹ : ℝ) ^ 2 = (d : ℝ) := by
        have hqR : (q : ℝ) = (d : ℝ) * (c : ℝ) ^ 2 := by exact_mod_cast hq_eq
        rw [hqR]
        field_simp [show (c : ℝ) ≠ 0 by exact_mod_cast hc0]
      rw [← hcast]
      exact rescaleCover_Cm m hc_inv_r hQr
    have hp' : ∀ (p : ℕ) [Fact p.Prime], ∃ Q : ProjCoverPoint ℚ_[p], OnCoverCm m (d : ℚ_[p]) Q := by
      intro p hp_inst
      obtain ⟨Qp, hQp⟩ := hp_all ⟨p, hp_inst.1⟩
      have hc_inv_p : (c⁻¹ : ℚ_[p]) ≠ 0 := inv_ne_zero (by exact_mod_cast hc0)
      refine ⟨rescaleCover (c⁻¹ : ℚ_[p]) Qp, ?_⟩
      have hcast : (q : ℚ_[p]) * (c⁻¹ : ℚ_[p]) ^ 2 = (d : ℚ_[p]) := by
        have hqp : (q : ℚ_[p]) = (d : ℚ_[p]) * (c : ℚ_[p]) ^ 2 := by exact_mod_cast hq_eq
        rw [hqp]
        field_simp [show (c : ℚ_[p]) ≠ 0 by exact_mod_cast hc0]
      rw [← hcast]
      exact rescaleCover_Cm m hc_inv_p hQp
    have hd1 : d = 1 := (Cm_global_twist_sieve m hd_sq).mp ⟨⟨_, hQr'⟩, hp'⟩
    subst hd1
    refine ⟨c, ?_⟩
    rw [hq_eq]
    ring
  · rintro ⟨c, rfl⟩
    have hc : c ≠ 0 := fun h => hq (by rw [h, mul_zero])
    refine ⟨⟨.inf (c : ℝ)⁻¹ (c : ℝ)⁻¹, ?_⟩, fun p => ⟨.inf (c : ℚ_[p.1])⁻¹ (c : ℚ_[p.1])⁻¹, ?_⟩⟩
    · have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast hc
      simp only [OnCoverCm, ← sq, Rat.cast_pow]
      constructor <;> field_simp [hc0]
    · have hc0 : (c : ℚ_[p.1]) ≠ 0 := by exact_mod_cast hc
      simp only [OnCoverCm, ← sq, Rat.cast_pow]
      constructor <;> field_simp [hc0]

theorem H_twist_everywhere_locally_solvable_iff_isSquare {q : ℚ} (hq : q ≠ 0) :
    ((∃ Q : ProjCoverPoint ℝ, OnCoverH (q : ℝ) Q) ∧
      ∀ p : PrimeNat, ∃ Q : ProjCoverPoint ℚ_[p.1], OnCoverH (q : ℚ_[p.1]) Q) ↔
      IsSquare q := by
  constructor
  · rintro ⟨⟨Qr, hQr⟩, hp_all⟩
    obtain ⟨d, c, hd_sq, hc0, hq_eq⟩ := rat_eq_squarefree_mul_sq hq
    have hc_inv_r : (c⁻¹ : ℝ) ≠ 0 := inv_ne_zero (by exact_mod_cast hc0)
    have hQr' : OnCoverH (d : ℝ) (rescaleCover (c⁻¹ : ℝ) Qr) := by
      have hcast : (q : ℝ) * (c⁻¹ : ℝ) ^ 2 = (d : ℝ) := by
        have hqR : (q : ℝ) = (d : ℝ) * (c : ℝ) ^ 2 := by exact_mod_cast hq_eq
        rw [hqR]
        field_simp [show (c : ℝ) ≠ 0 by exact_mod_cast hc0]
      rw [← hcast]
      exact rescaleCover_H hc_inv_r hQr
    have hp' : ∀ (p : ℕ) [Fact p.Prime], ∃ Q : ProjCoverPoint ℚ_[p], OnCoverH (d : ℚ_[p]) Q := by
      intro p hp_inst
      obtain ⟨Qp, hQp⟩ := hp_all ⟨p, hp_inst.1⟩
      have hc_inv_p : (c⁻¹ : ℚ_[p]) ≠ 0 := inv_ne_zero (by exact_mod_cast hc0)
      refine ⟨rescaleCover (c⁻¹ : ℚ_[p]) Qp, ?_⟩
      have hcast : (q : ℚ_[p]) * (c⁻¹ : ℚ_[p]) ^ 2 = (d : ℚ_[p]) := by
        have hqp : (q : ℚ_[p]) = (d : ℚ_[p]) * (c : ℚ_[p]) ^ 2 := by exact_mod_cast hq_eq
        rw [hqp]
        field_simp [show (c : ℚ_[p]) ≠ 0 by exact_mod_cast hc0]
      rw [← hcast]
      exact rescaleCover_H hc_inv_p hQp
    have hd1 : d = 1 := (H_global_twist_sieve hd_sq).mp ⟨⟨_, hQr'⟩, hp'⟩
    subst hd1
    refine ⟨c, ?_⟩
    rw [hq_eq]
    ring
  · rintro ⟨c, rfl⟩
    have hc : c ≠ 0 := fun h => hq (by rw [h, mul_zero])
    refine ⟨⟨.inf (c : ℝ)⁻¹ (c : ℝ)⁻¹, ?_⟩, fun p => ⟨.inf (c : ℚ_[p.1])⁻¹ (c : ℚ_[p.1])⁻¹, ?_⟩⟩
    · have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast hc
      simp only [OnCoverH, ← sq, Rat.cast_pow]
      constructor <;> field_simp [hc0]
    · have hc0 : (c : ℚ_[p.1]) ≠ 0 := by exact_mod_cast hc
      simp only [OnCoverH, ← sq, Rat.cast_pow]
      constructor <;> field_simp [hc0]

/-! ## Concrete Modified Adelic Spaces and Kernel-Only Twist Elimination (§2, §4) -/

def mapProjHyperPoint {K L : Type*} (f : K → L) : ProjHyperPoint K → ProjHyperPoint L
  | .affine x y => .affine (f x) (f y)
  | .inf b => .inf b

def mapProjCoverPoint {K L : Type*} (f : K → L) : ProjCoverPoint K → ProjCoverPoint L
  | .affine x u v => .affine (f x) (f u) (f v)
  | .inf U V => .inf (f U) (f V)

theorem mapProjHyperPoint_injective {K L : Type*} {f : K → L} (hf : Function.Injective f) :
    Function.Injective (mapProjHyperPoint f) := by
  intro a b hab
  cases a <;> cases b <;> simp [mapProjHyperPoint] at hab
  · exact congrArg₂ ProjHyperPoint.affine (hf hab.1) (hf hab.2)
  · exact congrArg ProjHyperPoint.inf hab

theorem mapProjHyperPoint_OnCurveCm {K L : Type*} [Ring K] [Ring L]
    (f : K →+* L) (m : ℕ) {P : ProjHyperPoint K} (hP : OnCurveCm m P) :
    OnCurveCm m (mapProjHyperPoint f P) := by
  cases P with
  | affine x y =>
    have := congrArg f hP
    simpa [mapProjHyperPoint, OnCurveCm, fEval, gEval] using this
  | inf _ => trivial

theorem mapProjHyperPoint_OnCurveH {K L : Type*} [Ring K] [Ring L]
    (f : K →+* L) {P : ProjHyperPoint K} (hP : OnCurveH P) :
    OnCurveH (mapProjHyperPoint f P) := by
  cases P with
  | affine x y =>
    have := congrArg f hP
    simpa [mapProjHyperPoint, OnCurveH, hEval, gEval, map_ofNat] using this
  | inf _ => trivial

theorem mapProjCoverPoint_OnCoverCm {K L : Type*} [Ring K] [Ring L]
    (f : K →+* L) (m : ℕ) (q : K) {Q : ProjCoverPoint K} (hQ : OnCoverCm m q Q) :
    OnCoverCm m (f q) (mapProjCoverPoint f Q) := by
  cases Q with
  | affine x u v =>
    rcases hQ with ⟨hu, hv⟩
    constructor
    · have := congrArg f hu
      simpa [mapProjCoverPoint, OnCoverCm, fEval, gEval] using this
    · have := congrArg f hv
      simpa [mapProjCoverPoint, OnCoverCm, gEval] using this
  | inf U V =>
    rcases hQ with ⟨hU, hV⟩
    exact ⟨by simpa [mapProjCoverPoint, OnCoverCm] using congrArg f hU,
      by simpa [mapProjCoverPoint, OnCoverCm] using congrArg f hV⟩

theorem mapProjCoverPoint_OnCoverH {K L : Type*} [Ring K] [Ring L]
    (f : K →+* L) (q : K) {Q : ProjCoverPoint K} (hQ : OnCoverH q Q) :
    OnCoverH (f q) (mapProjCoverPoint f Q) := by
  cases Q with
  | affine x u v =>
    rcases hQ with ⟨hu, hv⟩
    constructor
    · have := congrArg f hu
      simpa [mapProjCoverPoint, OnCoverH, hEval, gEval, map_ofNat] using this
    · have := congrArg f hv
      simpa [mapProjCoverPoint, OnCoverH, gEval] using this
  | inf U V =>
    rcases hQ with ⟨hU, hV⟩
    exact ⟨by simpa [mapProjCoverPoint, OnCoverH] using congrArg f hU,
      by simpa [mapProjCoverPoint, OnCoverH] using congrArg f hV⟩

def ModifiedAdelicCm (m : ℕ) (RComp : Type*) : Type _ :=
  (∀ p : PrimeNat, { P : ProjHyperPoint ℚ_[p.1] // OnCurveCm m P }) × RComp

def ModifiedAdelicH (RComp : Type*) : Type _ :=
  (∀ p : PrimeNat, { P : ProjHyperPoint ℚ_[p.1] // OnCurveH P }) × RComp

def ModifiedAdelicCoverCm (m : ℕ) (q : ℚ) (RComp : Type*) : Type _ :=
  (∀ p : PrimeNat, { Q : ProjCoverPoint ℚ_[p.1] // OnCoverCm m (q : ℚ_[p.1]) Q }) × RComp

def ModifiedAdelicCoverH (q : ℚ) (RComp : Type*) : Type _ :=
  (∀ p : PrimeNat, { Q : ProjCoverPoint ℚ_[p.1] // OnCoverH (q : ℚ_[p.1]) Q }) × RComp

def diagAdelicCm (m : ℕ) {RComp : Type*}
    (rComp : { P : ProjHyperPoint ℝ // OnCurveCm m P } → RComp)
    (P : { P : ProjHyperPoint ℚ // OnCurveCm m P }) : ModifiedAdelicCm m RComp :=
  (fun p => ⟨mapProjHyperPoint (Rat.castHom ℚ_[p.1]) P.1,
    mapProjHyperPoint_OnCurveCm (Rat.castHom ℚ_[p.1]) m P.2⟩,
   rComp ⟨mapProjHyperPoint (Rat.castHom ℝ) P.1,
    mapProjHyperPoint_OnCurveCm (Rat.castHom ℝ) m P.2⟩)

def diagAdelicH {RComp : Type*}
    (rComp : { P : ProjHyperPoint ℝ // OnCurveH P } → RComp)
    (P : { P : ProjHyperPoint ℚ // OnCurveH P }) : ModifiedAdelicH RComp :=
  (fun p => ⟨mapProjHyperPoint (Rat.castHom ℚ_[p.1]) P.1,
    mapProjHyperPoint_OnCurveH (Rat.castHom ℚ_[p.1]) P.2⟩,
   rComp ⟨mapProjHyperPoint (Rat.castHom ℝ) P.1,
    mapProjHyperPoint_OnCurveH (Rat.castHom ℝ) P.2⟩)

theorem diagAdelicCm_injective (m : ℕ) {RComp : Type*}
    (rComp : { P : ProjHyperPoint ℝ // OnCurveCm m P } → RComp) :
    Function.Injective (diagAdelicCm m rComp) := by
  intro P1 P2 h
  have hp2 := congrFun (congrArg Prod.fst h) ⟨2, Nat.prime_two⟩
  have hval := congrArg Subtype.val hp2
  exact Subtype.ext (mapProjHyperPoint_injective (Rat.cast_injective (α := ℚ_[2])) hval)

theorem diagAdelicH_injective {RComp : Type*}
    (rComp : { P : ProjHyperPoint ℝ // OnCurveH P } → RComp) :
    Function.Injective (diagAdelicH rComp) := by
  intro P1 P2 h
  have hp2 := congrFun (congrArg Prod.fst h) ⟨2, Nat.prime_two⟩
  have hval := congrArg Subtype.val hp2
  exact Subtype.ext (mapProjHyperPoint_injective (Rat.cast_injective (α := ℚ_[2])) hval)

/-- Concrete Kernel-Only adelic twist elimination on `C_m`: any non-square twist
`q ∈ ℚ^×` has empty modified adelic space `D_q(𝔸_ℚ)_• = ∅`. -/
theorem CoverAdelicCm_empty_of_not_isSquare (m : ℕ) {q : ℚ} (hq : q ≠ 0) (hns : ¬ IsSquare q)
    {RComp : Type*}
    (realNonempty : RComp → ∃ Qr : ProjCoverPoint ℝ, OnCoverCm m (q : ℝ) Qr) :
    IsEmpty (ModifiedAdelicCoverCm m q RComp) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨Qr, hQr⟩ := realNonempty x.2
  have hsq : IsSquare q := (Cm_twist_everywhere_locally_solvable_iff_isSquare m hq).mp
    ⟨⟨Qr, hQr⟩, fun p => ⟨(x.1 p).1, (x.1 p).2⟩⟩
  exact hns hsq

/-- Concrete Kernel-Only adelic twist elimination on `H`: any non-square twist
`q ∈ ℚ^×` has empty modified adelic space `D_q(𝔸_ℚ)_• = ∅`. -/
theorem CoverAdelicH_empty_of_not_isSquare {q : ℚ} (hq : q ≠ 0) (hns : ¬ IsSquare q)
    {RComp : Type*}
    (realNonempty : RComp → ∃ Qr : ProjCoverPoint ℝ, OnCoverH (q : ℝ) Qr) :
    IsEmpty (ModifiedAdelicCoverH q RComp) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨Qr, hQr⟩ := realNonempty x.2
  have hsq : IsSquare q := (H_twist_everywhere_locally_solvable_iff_isSquare hq).mp
    ⟨⟨Qr, hQr⟩, fun p => ⟨(x.1 p).1, (x.1 p).2⟩⟩
  exact hns hsq

end

end SectionQuarticTwistSieve

#print axioms SectionQuarticTwistSieve.Dd_Cm_real_pos
#print axioms SectionQuarticTwistSieve.Dd_H_real_pos
#print axioms SectionQuarticTwistSieve.Dd_Cm_padic_empty_of_prime_dvd_sqfree
#print axioms SectionQuarticTwistSieve.Dd_H_padic_empty_of_prime_dvd_sqfree
#print axioms SectionQuarticTwistSieve.Dd_Cm_2adic_neg_one_empty
#print axioms SectionQuarticTwistSieve.Dd_H_2adic_neg_one_empty
#print axioms SectionQuarticTwistSieve.H_mod9_nonsquare_unit_witness
#print axioms SectionQuarticTwistSieve.Cm_global_twist_sieve
#print axioms SectionQuarticTwistSieve.H_global_twist_sieve
#print axioms SectionQuarticTwistSieve.Cm_twist_everywhere_locally_solvable_iff_isSquare
#print axioms SectionQuarticTwistSieve.H_twist_everywhere_locally_solvable_iff_isSquare
#print axioms SectionQuarticTwistSieve.diagAdelicCm_injective
#print axioms SectionQuarticTwistSieve.diagAdelicH_injective
#print axioms SectionQuarticTwistSieve.CoverAdelicCm_empty_of_not_isSquare
#print axioms SectionQuarticTwistSieve.CoverAdelicH_empty_of_not_isSquare
