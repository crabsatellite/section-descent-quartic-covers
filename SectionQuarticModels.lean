import SectionQuartic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Concrete Models, Double Covers, Points at Infinity, and Rational Points

This module formalizes the geometric setup and unconditional rational-point
classifications of Sections 1, 3, and 6 for:

* `g(x) = x^4 + 1`
* `f_m(x) = 1 + x^(2*m) * g(x)` for `m ≥ 1` (`C_m : y^2 = f_m(x) * g(x)`)
* `h(x) = x^2 + 2*x + 2` (`H : y^2 = h(x) * g(x)`)
* `B : v^2 = g(x)` and its isomorphic elliptic model `E : Y^2 = X^3 - 4*X`
* Explicit factorized double covers `D_d : d*u^2 = F(x), d*v^2 = g(x)` with
  two-chart projective completion, deck involution `(u, v) ↦ (-u, -v)`
  (fixed-point-free everywhere, including `∞_±`), Kummer rescaling, and
  explicit fiber lifting.
* Complete Kernel-Only rational-point classifications `Cm_rational_points`,
  `H_rational_points`, `B_rational_points`, `E_rational_points`,
  `D1_Cm_rational_points`, `D1_H_rational_points`, and the genus-3 Prym
  identification of Section 6.
-/

namespace SectionQuarticModels

/-! ## Polynomials and Bézout Identities (§1) -/

def gEval {R : Type*} [Ring R] (x : R) : R := x ^ 4 + 1

def fEval {R : Type*} [Ring R] (m : ℕ) (x : R) : R := 1 + x ^ (2 * m) * gEval x

def hEval {R : Type*} [Ring R] (x : R) : R := x ^ 2 + 2 * x + 2

def sexticEval {R : Type*} [Ring R] (x : R) : R := hEval x * gEval x

theorem bezout_f_g {R : Type*} [CommRing R] (m : ℕ) (x : R) :
    fEval m x - x ^ (2 * m) * gEval x = 1 := by
  dsimp [fEval]
  ring

theorem bezout_h_g {R : Type*} [CommRing R] (x : R) :
    (x ^ 2 - 2 * x + 2) * hEval x - gEval x = 3 := by
  dsimp [hEval, gEval]
  ring

theorem hom_bezout_h_g_b (a b : ℤ) :
    (a ^ 2 - 2 * a * b + 2 * b ^ 2) * (a ^ 2 + 2 * a * b + 2 * b ^ 2) - (a ^ 4 + b ^ 4) =
      3 * b ^ 4 := by
  ring

theorem hom_bezout_h_g_a (a b : ℤ) :
    4 * (a ^ 4 + b ^ 4) - (a ^ 2 - 2 * a * b + 2 * b ^ 2) * (a ^ 2 + 2 * a * b + 2 * b ^ 2) =
      3 * a ^ 4 := by
  ring

theorem gEval_pos_real (x : ℝ) : 0 < gEval x := by
  dsimp [gEval]
  positivity

theorem fEval_pos_real (m : ℕ) (x : ℝ) : 0 < fEval m x := by
  dsimp [fEval, gEval]
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have h1 : 0 ≤ x ^ (2 * m) := by
    rw [pow_mul]
    exact pow_nonneg hx2 m
  nlinarith [sq_nonneg (x ^ 2)]

theorem hEval_pos_real (x : ℝ) : 0 < hEval x := by
  dsimp [hEval]
  nlinarith [sq_nonneg (x + 1)]

private theorem normSq_pow (z : ℂ) (n : ℕ) : Complex.normSq (z ^ n) = (Complex.normSq z) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, Complex.normSq_mul, ih, pow_succ]

/-- `f_m(z)` has no multiple complex root for `m ≥ 1` (`§1`). -/
theorem fPoly_no_multiple_complex_root (m : ℕ) (hm : 0 < m) (z : ℂ) :
    ¬ (fEval m z = 0 ∧
      2 * z ^ (2 * m - 1) * ((m : ℂ) + ((m + 2 : ℕ) : ℂ) * z ^ 4) = 0) := by
  rintro ⟨hf, hdf⟩
  have hz0 : z ≠ 0 := by
    rintro rfl
    have hpow : (0 : ℂ) ^ (2 * m) = 0 := zero_pow (by omega)
    simp [fEval, hpow] at hf
  have hzpow0 : z ^ (2 * m - 1) ≠ 0 := pow_ne_zero _ hz0
  have hfac : (m : ℂ) + ((m + 2 : ℕ) : ℂ) * z ^ 4 = 0 := by
    rcases mul_eq_zero.mp hdf with h2 | hrest
    · exfalso
      have h2ne : (2 : ℂ) ≠ 0 := by norm_num
      rcases mul_eq_zero.mp h2 with h2' | hzpow
      · exact h2ne h2'
      · exact hzpow0 hzpow
    · exact hrest
  have hm2_ne : ((m + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
  have hz4 : z ^ 4 = -(m : ℂ) / ((m + 2 : ℕ) : ℂ) := by
    apply eq_div_of_mul_eq hm2_ne
    linear_combination hfac
  have hz2m : 2 * z ^ (2 * m) = -((m + 2 : ℕ) : ℂ) := by
    have hf' : 1 + z ^ (2 * m) * (z ^ 4 + 1) = 0 := by simpa [fEval, gEval] using hf
    have hsum : z ^ 4 + 1 = 2 / ((m + 2 : ℕ) : ℂ) := by
      rw [hz4]
      field_simp [hm2_ne]
      push_cast
      ring
    rw [hsum] at hf'
    have hf2 : ((m + 2 : ℕ) : ℂ) + 2 * z ^ (2 * m) = 0 := by
      have hmul := congrArg (· * ((m + 2 : ℕ) : ℂ)) hf'
      have hsimp : (1 + z ^ (2 * m) * (2 / ((m + 2 : ℕ) : ℂ))) * ((m + 2 : ℕ) : ℂ) =
          ((m + 2 : ℕ) : ℂ) + 2 * z ^ (2 * m) := by
        field_simp [hm2_ne]
      rw [hsimp, zero_mul] at hmul
      exact hmul
    linear_combination hf2
  have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + 2)
  have hnsq4 : (Complex.normSq z) ^ 4 = ((m : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ 2 := by
    rw [← normSq_pow, hz4, Complex.normSq_div, Complex.normSq_neg]
    have h1 : Complex.normSq (m : ℂ) = (m : ℝ) ^ 2 := by
      rw [show (m : ℂ) = ((m : ℝ) : ℂ) from rfl, Complex.normSq_ofReal, sq]
    have h2 : Complex.normSq ((m + 2 : ℕ) : ℂ) = ((m + 2 : ℕ) : ℝ) ^ 2 := by
      rw [show ((m + 2 : ℕ) : ℂ) = (((m + 2 : ℕ) : ℝ) : ℂ) from rfl, Complex.normSq_ofReal, sq]
    rw [h1, h2, div_pow]
  have hnsq_lt : Complex.normSq z < 1 := by
    have hlt4 : (Complex.normSq z) ^ 4 < 1 ^ 4 := by
      rw [hnsq4, one_pow]
      have hratio : (m : ℝ) / ((m + 2 : ℕ) : ℝ) < 1 := by
        rw [div_lt_one hm2_pos]
        exact_mod_cast (by omega : m < m + 2)
      have hnonneg : 0 ≤ (m : ℝ) / ((m + 2 : ℕ) : ℝ) := by positivity
      nlinarith
    by_contra hge
    have hge' : 1 ≤ Complex.normSq z := le_of_not_gt hge
    have hpow4 : (1 : ℝ) ^ 4 ≤ (Complex.normSq z) ^ 4 := pow_le_pow_left₀ (by norm_num) hge' 4
    linarith
  have hnsq2m_le : (Complex.normSq z) ^ (2 * m) ≤ 1 :=
    pow_le_one₀ (Complex.normSq_nonneg z) (le_of_lt hnsq_lt)
  have hnsq2m_eq : 4 * (Complex.normSq z) ^ (2 * m) = ((m + 2 : ℕ) : ℝ) ^ 2 := by
    have h1 : Complex.normSq (2 * z ^ (2 * m)) = 4 * (Complex.normSq z) ^ (2 * m) := by
      rw [Complex.normSq_mul, normSq_pow]
      have : Complex.normSq (2 : ℂ) = 4 := by norm_num [Complex.normSq]
      rw [this]
    have h2 : Complex.normSq (-((m + 2 : ℕ) : ℂ)) = ((m + 2 : ℕ) : ℝ) ^ 2 := by
      rw [Complex.normSq_neg, show ((m + 2 : ℕ) : ℂ) = (((m + 2 : ℕ) : ℝ) : ℂ) from rfl,
        Complex.normSq_ofReal, sq]
    rw [hz2m, h2] at h1
    exact h1.symm
  have hgt4 : (4 : ℝ) < ((m + 2 : ℕ) : ℝ) ^ 2 := by
    have : (2 : ℝ) < ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 < m + 2)
    nlinarith
  linarith

/-! ## Smooth Projective Hyperelliptic Curves (Two-Chart Model, §1) -/

/-- Points on a smooth projective even-degree hyperelliptic curve `y^2 = F(x)`:
`affine x y` on the `x`-chart, and `inf true` (`∞_+`) / `inf false` (`∞_-`)
on the `t = 1/x` chart where `t^(deg/2) * y = ±1` at `t = 0`. -/
inductive ProjHyperPoint (K : Type*)
  | affine (x y : K)
  | inf (posSheet : Bool)
  deriving DecidableEq

def signVal {R : Type*} [Ring R] (b : Bool) : R := if b then 1 else -1

@[simp] theorem signVal_true {R : Type*} [Ring R] : signVal (R := R) true = 1 := rfl
@[simp] theorem signVal_false {R : Type*} [Ring R] : signVal (R := R) false = -1 := rfl

@[simp] theorem signVal_sq {R : Type*} [Ring R] (b : Bool) : (signVal (R := R) b) ^ 2 = 1 := by
  cases b <;> simp

def OnCurveCm {K : Type*} [Ring K] (m : ℕ) : ProjHyperPoint K → Prop
  | .affine x y => y ^ 2 = fEval m x * gEval x
  | .inf _ => True

def OnCurveH {K : Type*} [Ring K] : ProjHyperPoint K → Prop
  | .affine x y => y ^ 2 = hEval x * gEval x
  | .inf _ => True

def OnCurveB {K : Type*} [Ring K] : ProjHyperPoint K → Prop
  | .affine x v => v ^ 2 = gEval x
  | .inf _ => True

theorem infinity_chart_Cm {K : Type*} [Field K] (m : ℕ) {x y : K} (hx : x ≠ 0) :
    y ^ 2 = fEval m x * gEval x ↔
      ((x⁻¹) ^ (m + 4) * y) ^ 2 =
        ((x⁻¹) ^ (2 * m + 4) + 1 + (x⁻¹) ^ 4) * (1 + (x⁻¹) ^ 4) := by
  dsimp [fEval, gEval]
  have hx4 : x ^ 4 ≠ 0 := pow_ne_zero 4 hx
  have hx2m : x ^ (2 * m) ≠ 0 := pow_ne_zero (2 * m) hx
  have hpow_lhs : ((x⁻¹) ^ (m + 4) * y) ^ 2 = (x ^ (2 * m + 8))⁻¹ * y ^ 2 := by
    rw [mul_pow, ← pow_mul, inv_pow]
    congr 1
    rw [show (m + 4) * 2 = 2 * m + 8 by omega]
  have hpow_rhs :
      ((x⁻¹) ^ (2 * m + 4) + 1 + (x⁻¹) ^ 4) * (1 + (x⁻¹) ^ 4) =
        (x ^ (2 * m + 8))⁻¹ * ((1 + x ^ (2 * m) * (x ^ 4 + 1)) * (x ^ 4 + 1)) := by
    have h1 : (x⁻¹) ^ (2 * m + 4) = (x ^ (2 * m))⁻¹ * (x ^ 4)⁻¹ := by
      rw [inv_pow, pow_add, mul_inv]
    have h2 : (x⁻¹) ^ 4 = (x ^ 4)⁻¹ := inv_pow x 4
    have h3 : (x ^ (2 * m + 8))⁻¹ = (x ^ (2 * m))⁻¹ * (x ^ 4)⁻¹ * (x ^ 4)⁻¹ := by
      have : x ^ (2 * m + 8) = x ^ (2 * m) * x ^ 4 * x ^ 4 := by
        rw [← pow_add, ← pow_add]
      rw [this, mul_inv, mul_inv]
    rw [h1, h2, h3]
    field_simp [hx2m, hx4]
    ring
  rw [hpow_lhs, hpow_rhs]
  have hxpow : (x ^ (2 * m + 8))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hx)
  exact ⟨fun hy => by rw [hy], fun hw => mul_left_cancel₀ hxpow hw⟩

theorem infinity_chart_H {K : Type*} [Field K] {x y : K} (hx : x ≠ 0) :
    y ^ 2 = hEval x * gEval x ↔
      ((x⁻¹) ^ 3 * y) ^ 2 = (1 + 2 * x⁻¹ + 2 * (x⁻¹) ^ 2) * (1 + (x⁻¹) ^ 4) := by
  dsimp [hEval, gEval]
  have h1 : ((x⁻¹) ^ 3 * y) ^ 2 = (x ^ 6)⁻¹ * y ^ 2 := by
    rw [mul_pow, ← pow_mul, inv_pow]
  have h2 :
      (1 + 2 * x⁻¹ + 2 * (x⁻¹) ^ 2) * (1 + (x⁻¹) ^ 4) =
        (x ^ 6)⁻¹ * ((x ^ 2 + 2 * x + 2) * (x ^ 4 + 1)) := by
    rw [inv_pow, inv_pow]
    field_simp [hx]
  rw [h1, h2]
  have hx6 : (x ^ 6)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 6 hx)
  exact ⟨fun hy => by rw [hy], fun hw => mul_left_cancel₀ hx6 hw⟩

/-! ## Explicit Factorized Double Covers `D_d` (§1) -/

/-- Points on the smooth projective model of `D_d : d*u^2 = F(x), d*v^2 = g(x)`,
with `inf U V` representing the chart at `t = 1/x = 0` (`d*U^2 = 1`, `d*V^2 = 1`). -/
inductive ProjCoverPoint (K : Type*)
  | affine (x u v : K)
  | inf (U V : K)
  deriving DecidableEq

def OnCoverCm {K : Type*} [Ring K] (m : ℕ) (d : K) : ProjCoverPoint K → Prop
  | .affine x u v => d * u ^ 2 = fEval m x ∧ d * v ^ 2 = gEval x
  | .inf U V => d * U ^ 2 = 1 ∧ d * V ^ 2 = 1

def OnCoverH {K : Type*} [Ring K] (d : K) : ProjCoverPoint K → Prop
  | .affine x u v => d * u ^ 2 = hEval x ∧ d * v ^ 2 = gEval x
  | .inf U V => d * U ^ 2 = 1 ∧ d * V ^ 2 = 1

def piCover {K : Type*} [Ring K] [DecidableEq K] (d : K) :
    ProjCoverPoint K → ProjHyperPoint K
  | .affine x u v => .affine x (d * u * v)
  | .inf U V => .inf (decide (d * U * V = 1))

def deckInv {K : Type*} [Ring K] : ProjCoverPoint K → ProjCoverPoint K
  | .affine x u v => .affine x (-u) (-v)
  | .inf U V => .inf (-U) (-V)

def coverToB {K : Type*} [Ring K] [DecidableEq K] :
    ProjCoverPoint K → ProjHyperPoint K
  | .affine x _ v => .affine x v
  | .inf _ V => .inf (decide (V = 1))

theorem piCover_maps_Cm {K : Type*} [CommRing K] [DecidableEq K]
    (m : ℕ) (d : K) {Q : ProjCoverPoint K} (hQ : OnCoverCm m d Q) :
    OnCurveCm m (piCover d Q) := by
  cases Q with
  | affine x u v =>
    rcases hQ with ⟨hu, hv⟩
    dsimp [piCover, OnCurveCm]
    calc
      (d * u * v) ^ 2 = (d * u ^ 2) * (d * v ^ 2) := by ring
      _ = fEval m x * gEval x := by rw [hu, hv]
  | inf U V =>
    trivial

theorem piCover_maps_H {K : Type*} [CommRing K] [DecidableEq K]
    (d : K) {Q : ProjCoverPoint K} (hQ : OnCoverH d Q) :
    OnCurveH (piCover d Q) := by
  cases Q with
  | affine x u v =>
    rcases hQ with ⟨hu, hv⟩
    dsimp [piCover, OnCurveH]
    calc
      (d * u * v) ^ 2 = (d * u ^ 2) * (d * v ^ 2) := by ring
      _ = hEval x * gEval x := by rw [hu, hv]
  | inf U V =>
    trivial

theorem coverToB_Cm_one {K : Type*} [Ring K] [DecidableEq K] (m : ℕ)
    {Q : ProjCoverPoint K} (hQ : OnCoverCm m 1 Q) :
    OnCurveB (coverToB Q) := by
  cases Q with
  | affine x u v => simpa [coverToB, OnCurveB, OnCoverCm] using hQ.2
  | inf U V => trivial

theorem coverToB_H_one {K : Type*} [Ring K] [DecidableEq K]
    {Q : ProjCoverPoint K} (hQ : OnCoverH 1 Q) :
    OnCurveB (coverToB Q) := by
  cases Q with
  | affine x u v => simpa [coverToB, OnCurveB, OnCoverH] using hQ.2
  | inf U V => trivial

theorem deckInv_involutive {K : Type*} [Ring K] (Q : ProjCoverPoint K) :
    deckInv (deckInv Q) = Q := by
  cases Q <;> simp [deckInv]

theorem deckInv_onCover_Cm {K : Type*} [Ring K] (m : ℕ) (d : K) {Q : ProjCoverPoint K}
    (hQ : OnCoverCm m d Q) : OnCoverCm m d (deckInv Q) := by
  cases Q with
  | affine x u v => simpa [OnCoverCm, deckInv] using hQ
  | inf U V => simpa [OnCoverCm, deckInv] using hQ

theorem deckInv_onCover_H {K : Type*} [Ring K] (d : K) {Q : ProjCoverPoint K}
    (hQ : OnCoverH d Q) : OnCoverH d (deckInv Q) := by
  cases Q with
  | affine x u v => simpa [OnCoverH, deckInv] using hQ
  | inf U V => simpa [OnCoverH, deckInv] using hQ

theorem piCover_deckInv {K : Type*} [Ring K] [DecidableEq K] (d : K) (Q : ProjCoverPoint K) :
    piCover d (deckInv Q) = piCover d Q := by
  cases Q <;> simp [piCover, deckInv]

theorem deckInv_fixed_point_free_Cm {K : Type*} [Field K] [CharZero K]
    (m : ℕ) {d : K} (_hd : d ≠ 0) {Q : ProjCoverPoint K} (hQ : OnCoverCm m d Q) :
    deckInv Q ≠ Q := by
  cases Q with
  | affine x u v =>
    intro hfix
    have huv : -u = u ∧ -v = v := by simpa [deckInv] using hfix
    have hu0 : u = 0 := by
      have : (2 : K) * u = 0 := by linear_combination -huv.1
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    have hv0 : v = 0 := by
      have : (2 : K) * v = 0 := by linear_combination -huv.2
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    rcases hQ with ⟨hfu, hgv⟩
    have hf0 : fEval m x = 0 := by rw [← hfu, hu0]; ring
    have hg0 : gEval x = 0 := by rw [← hgv, hv0]; ring
    have hbez := bezout_f_g m x
    rw [hf0, hg0] at hbez
    norm_num at hbez
  | inf U V =>
    intro hfix
    have huv : -U = U ∧ -V = V := by simpa [deckInv] using hfix
    have hU0 : U = 0 := by
      have : (2 : K) * U = 0 := by linear_combination -huv.1
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    have h1 : (1 : K) = 0 := by
      have h := hQ.1
      rw [hU0] at h
      simpa using h.symm
    exact one_ne_zero h1

theorem deckInv_fixed_point_free_H {K : Type*} [Field K] [CharZero K]
    {d : K} (_hd : d ≠ 0) {Q : ProjCoverPoint K} (hQ : OnCoverH d Q) :
    deckInv Q ≠ Q := by
  cases Q with
  | affine x u v =>
    intro hfix
    have huv : -u = u ∧ -v = v := by simpa [deckInv] using hfix
    have hu0 : u = 0 := by
      have : (2 : K) * u = 0 := by linear_combination -huv.1
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    have hv0 : v = 0 := by
      have : (2 : K) * v = 0 := by linear_combination -huv.2
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    rcases hQ with ⟨hhu, hgv⟩
    have hh0 : hEval x = 0 := by rw [← hhu, hu0]; ring
    have hg0 : gEval x = 0 := by rw [← hgv, hv0]; ring
    have hbez := bezout_h_g x
    rw [hh0, hg0] at hbez
    have h3 : (3 : K) = 0 := by linear_combination -hbez
    exact (by norm_num : (3 : K) ≠ 0) h3
  | inf U V =>
    intro hfix
    have huv : -U = U ∧ -V = V := by simpa [deckInv] using hfix
    have hU0 : U = 0 := by
      have : (2 : K) * U = 0 := by linear_combination -huv.1
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    have h1 : (1 : K) = 0 := by
      have h := hQ.1
      rw [hU0] at h
      simpa using h.symm
    exact one_ne_zero h1

/-- Kummer square-class rescaling `(x, u, v) ↦ (x, u / c, v / c)`. -/
def rescaleCover {K : Type*} [Div K] (c : K) : ProjCoverPoint K → ProjCoverPoint K
  | .affine x u v => .affine x (u / c) (v / c)
  | .inf U V => .inf (U / c) (V / c)

theorem rescaleCover_Cm {K : Type*} [Field K] (m : ℕ) {d c : K} (hc : c ≠ 0)
    {Q : ProjCoverPoint K} :
    OnCoverCm m d Q → OnCoverCm m (d * c ^ 2) (rescaleCover c Q) := by
  cases Q with
  | affine x u v =>
    rintro ⟨hu, hv⟩
    dsimp [OnCoverCm, rescaleCover]
    constructor
    · calc
        d * c ^ 2 * (u / c) ^ 2 = d * u ^ 2 := by field_simp [hc]
        _ = fEval m x := hu
    · calc
        d * c ^ 2 * (v / c) ^ 2 = d * v ^ 2 := by field_simp [hc]
        _ = gEval x := hv
  | inf U V =>
    rintro ⟨hU, hV⟩
    dsimp [OnCoverCm, rescaleCover]
    constructor
    · calc
        d * c ^ 2 * (U / c) ^ 2 = d * U ^ 2 := by field_simp [hc]
        _ = 1 := hU
    · calc
        d * c ^ 2 * (V / c) ^ 2 = d * V ^ 2 := by field_simp [hc]
        _ = 1 := hV

theorem rescaleCover_H {K : Type*} [Field K] {d c : K} (hc : c ≠ 0)
    {Q : ProjCoverPoint K} :
    OnCoverH d Q → OnCoverH (d * c ^ 2) (rescaleCover c Q) := by
  cases Q with
  | affine x u v =>
    rintro ⟨hu, hv⟩
    dsimp [OnCoverH, rescaleCover]
    constructor
    · calc
        d * c ^ 2 * (u / c) ^ 2 = d * u ^ 2 := by field_simp [hc]
        _ = hEval x := hu
    · calc
        d * c ^ 2 * (v / c) ^ 2 = d * v ^ 2 := by field_simp [hc]
        _ = gEval x := hv
  | inf U V =>
    rintro ⟨hU, hV⟩
    dsimp [OnCoverH, rescaleCover]
    constructor
    · calc
        d * c ^ 2 * (U / c) ^ 2 = d * U ^ 2 := by field_simp [hc]
        _ = 1 := hU
    · calc
        d * c ^ 2 * (V / c) ^ 2 = d * V ^ 2 := by field_simp [hc]
        _ = 1 := hV

theorem piCover_rescale {K : Type*} [Field K] [DecidableEq K] {d c : K} (hc : c ≠ 0)
    (Q : ProjCoverPoint K) :
    piCover (d * c ^ 2) (rescaleCover c Q) = piCover d Q := by
  cases Q with
  | affine x u v =>
    dsimp [piCover, rescaleCover]
    congr 1
    field_simp [hc]
  | inf U V =>
    dsimp [piCover, rescaleCover]
    congr 1
    have hmul : d * c ^ 2 * (U / c) * (V / c) = d * U * V := by field_simp [hc]
    rw [hmul]

/-- Every point on `C_m(K)` lifts to some twist `D_d(K)` (`d ∈ K^×`), handling
finite branch points (`f_m(x)=0` or `g(x)=0`) and `∞_±`. -/
theorem fiber_lift_Cm {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (m : ℕ) (P : ProjHyperPoint K) :
    OnCurveCm m P ↔ ∃ d : K, d ≠ 0 ∧ ∃ Q : ProjCoverPoint K, OnCoverCm m d Q ∧ piCover d Q = P := by
  constructor
  · intro hP
    cases P with
    | inf b =>
      refine ⟨1, one_ne_zero, .inf 1 (signVal b), ⟨by simp, by simp⟩, ?_⟩
      cases b <;> simp [piCover]
      norm_num
    | affine x y =>
      dsimp [OnCurveCm] at hP
      by_cases hg : gEval x = 0
      · have hf : fEval m x = 1 := by
          have := bezout_f_g m x
          rw [hg, mul_zero, sub_zero] at this
          exact this
        have hy0 : y = 0 := sq_eq_zero_iff.mp (by rw [hP, hg, mul_zero])
        refine ⟨1, one_ne_zero, .affine x 1 0, ?_, ?_⟩
        · simp [OnCoverCm, hf, hg]
        · simp [piCover, hy0]
      · refine ⟨gEval x, hg, .affine x (y / gEval x) 1, ?_, ?_⟩
        · constructor
          · field_simp [hg]
            rw [mul_comm, ← hP]
          · simp
        · dsimp [piCover]
          congr 1
          field_simp [hg]
  · rintro ⟨d, _, Q, hQ, rfl⟩
    exact piCover_maps_Cm m d hQ

/-- Every point on `H(K)` lifts to some twist `D_d(K)` (`d ∈ K^×`). -/
theorem fiber_lift_H {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (P : ProjHyperPoint K) :
    OnCurveH P ↔ ∃ d : K, d ≠ 0 ∧ ∃ Q : ProjCoverPoint K, OnCoverH d Q ∧ piCover d Q = P := by
  constructor
  · intro hP
    cases P with
    | inf b =>
      refine ⟨1, one_ne_zero, .inf 1 (signVal b), ⟨by simp, by simp⟩, ?_⟩
      cases b <;> simp [piCover]
      norm_num
    | affine x y =>
      dsimp [OnCurveH] at hP
      by_cases hg : gEval x = 0
      · have hh : hEval x ≠ 0 := by
          intro hh0
          have hbez := bezout_h_g x
          rw [hh0, hg, mul_zero, sub_zero] at hbez
          have h3 : (3 : K) = 0 := by linear_combination -hbez
          exact (by norm_num : (3 : K) ≠ 0) h3
        have hy0 : y = 0 := sq_eq_zero_iff.mp (by rw [hP, hg, mul_zero])
        refine ⟨hEval x, hh, .affine x 1 0, ?_, ?_⟩
        · simp [OnCoverH, hg]
        · simp [piCover, hy0]
      · refine ⟨gEval x, hg, .affine x (y / gEval x) 1, ?_, ?_⟩
        · constructor
          · field_simp [hg]
            rw [mul_comm, ← hP]
          · simp
        · dsimp [piCover]
          congr 1
          field_simp [hg]
  · rintro ⟨d, _, Q, hQ, rfl⟩
    exact piCover_maps_H d hQ

/-! ## Birational Isomorphism `B ↔ E : Y^2 = X^3 - 4*X` (§3) -/

inductive ProjEllipticE (K : Type*)
  | infO
  | affine (X Y : K)
  deriving DecidableEq

def OnEllipticE {K : Type*} [Ring K] : ProjEllipticE K → Prop
  | .infO => True
  | .affine X Y => Y ^ 2 = X ^ 3 - 4 * X

def B_to_E_coords {K : Type*} [Field K] (x v : K) : K × K :=
  (2 * (v + 1) / x ^ 2, 4 * (v + 1) / x ^ 3)

def E_to_B_coords {K : Type*} [Field K] (X Y : K) : K × K :=
  (2 * X / Y, 2 * X ^ 3 / Y ^ 2 - 1)

theorem B_to_E_sound {K : Type*} [Field K] {x v : K} (hx : x ≠ 0)
    (hv : v ^ 2 = gEval x) :
    let (X, Y) := B_to_E_coords x v
    Y ^ 2 = X ^ 3 - 4 * X := by
  dsimp [B_to_E_coords]
  have hv' : v ^ 2 = x ^ 4 + 1 := by simpa [gEval] using hv
  have h1 : (4 * (v + 1) / x ^ 3) ^ 2 = 16 * (v + 1) ^ 2 / x ^ 6 := by
    field_simp [hx]; ring
  have h2 : (2 * (v + 1) / x ^ 2) ^ 3 - 4 * (2 * (v + 1) / x ^ 2) =
      8 * (v + 1) * ((v + 1) ^ 2 - x ^ 4) / x ^ 6 := by
    field_simp [hx]; ring
  rw [h1, h2]
  have hsub : (v + 1) ^ 2 - x ^ 4 = 2 * (v + 1) := by linear_combination hv'
  rw [hsub]
  ring

theorem E_to_B_sound {K : Type*} [Field K] {X Y : K} (hY : Y ≠ 0)
    (hE : Y ^ 2 = X ^ 3 - 4 * X) :
    let (x, v) := E_to_B_coords X Y
    v ^ 2 = gEval x := by
  dsimp [E_to_B_coords, gEval]
  have hnum : (2 * X ^ 3 - Y ^ 2) ^ 2 - (16 * X ^ 4 + Y ^ 4) =
      4 * X ^ 3 * (X ^ 3 - 4 * X - Y ^ 2) := by ring
  have hzero : (2 * X ^ 3 - Y ^ 2) ^ 2 = 16 * X ^ 4 + Y ^ 4 := by
    have h4 : X ^ 3 - 4 * X - Y ^ 2 = 0 := by linear_combination -hE
    linear_combination hnum + 4 * X ^ 3 * h4
  field_simp [hY]
  linear_combination hzero

theorem E_to_B_to_E_coords {K : Type*} [Field K] [CharZero K] {X Y : K} (hX : X ≠ 0) (hY : Y ≠ 0)
    (_hE : Y ^ 2 = X ^ 3 - 4 * X) :
    let (x, v) := E_to_B_coords X Y
    B_to_E_coords x v = (X, Y) := by
  dsimp [E_to_B_coords, B_to_E_coords]
  ext <;> dsimp
  · field_simp [hX, hY]; ring
  · field_simp [hX, hY]; ring

theorem B_to_E_to_B_coords {K : Type*} [Field K] [CharZero K] {x v : K} (hx : x ≠ 0) (hv1 : v + 1 ≠ 0)
    (_hv : v ^ 2 = gEval x) :
    let (X, Y) := B_to_E_coords x v
    E_to_B_coords X Y = (x, v) := by
  dsimp [B_to_E_coords, E_to_B_coords]
  have h4 : (4 : K) * (v + 1) ≠ 0 := mul_ne_zero (by norm_num) hv1
  ext <;> dsimp
  · field_simp [hx, h4]; ring
  · field_simp [hx, h4]
    ring

/-- Total birational isomorphism `B(K) → E(K)` extending `(x, v) ↦ (2(v+1)/x^2, 4(v+1)/x^3)`. -/
def totalBToE {K : Type*} [Field K] [DecidableEq K] : ProjHyperPoint K → ProjEllipticE K
  | .affine x v =>
    if x = 0 then (if v = 1 then .infO else .affine 0 0)
    else if v = -1 then .infO
    else
      let (X, Y) := B_to_E_coords x v
      .affine X Y
  | .inf true => .affine 2 0
  | .inf false => .affine (-2) 0

theorem totalBToE_maps {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {P : ProjHyperPoint K} (hP : OnCurveB P) : OnEllipticE (totalBToE P) := by
  cases P with
  | inf b => cases b <;> simp [totalBToE, OnEllipticE] <;> norm_num
  | affine x v =>
    dsimp [totalBToE]
    by_cases hx : x = 0
    · by_cases hv : v = 1 <;> simp [hx, hv, OnEllipticE]
    · by_cases hv1 : v = -1
      · simp [hx, hv1, OnEllipticE]
      · simp only [hx, hv1, ↓reduceIte, OnEllipticE]
        exact B_to_E_sound hx hP

theorem totalBToE_nonconstant_rat :
    ∃ P1 P2 : ProjHyperPoint ℚ, OnCurveB P1 ∧ OnCurveB P2 ∧ totalBToE P1 ≠ totalBToE P2 := by
  refine ⟨.affine 0 1, .affine 0 (-1), by simp [OnCurveB, gEval], by simp [OnCurveB, gEval], ?_⟩
  simp [totalBToE]
  norm_num

/-! ## Tier 1: Complete Kernel-Only Rational-Point Classifications (§3) -/

theorem B_affine_points (x v : ℚ) :
    v ^ 2 = gEval x ↔ x = 0 ∧ (v = 1 ∨ v = -1) := by
  constructor
  · intro hv
    let a := x.num.natAbs
    let b := x.den
    have hb : (b : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
    have hn : (x.num : ℚ) = x * b := (div_eq_iff hb).mp x.num_div_den
    have ha₂ : (a : ℚ) ^ 2 = x ^ 2 * (b : ℚ) ^ 2 := by
      dsimp [a]; rw [Nat.cast_natAbs, Int.cast_abs, sq_abs, hn, mul_pow]
    have ha₄ : (a : ℚ) ^ 4 = x ^ 4 * (b : ℚ) ^ 4 := by
      linear_combination ((a : ℚ) ^ 2 + x ^ 2 * (b : ℚ) ^ 2) * ha₂
    have hs : IsSquare (a ^ 4 + b ^ 4) := by
      apply Rat.isSquare_natCast_iff.mp
      refine ⟨v * (b : ℚ) ^ 2, ?_⟩
      push_cast
      rw [ha₄]
      dsimp [gEval] at hv
      linear_combination -((b : ℚ) ^ 4) * hv
    obtain ⟨d, hd⟩ := hs
    have ha0 : a = 0 := by
      by_contra ha
      have hd' : a ^ 4 + b ^ 4 = d ^ 2 := by linear_combination hd
      exact not_fermat_42 (a := (a : ℤ)) (b := (b : ℤ)) (c := (d : ℤ))
        (by exact_mod_cast ha) (by exact_mod_cast x.den_ne_zero)
        (by exact_mod_cast hd')
    have hn0 : x.num = 0 := Int.natAbs_eq_zero.mp ha0
    have hx : x = 0 := by rw [← x.num_div_den, hn0]; simp
    subst x
    have hv1 : v ^ 2 = 1 := by simpa [gEval] using hv
    exact ⟨rfl, sq_eq_one_iff.mp hv1⟩
  · rintro ⟨rfl, rfl | rfl⟩ <;> simp [gEval]

theorem B_rational_points (P : ProjHyperPoint ℚ) :
    OnCurveB P ↔ P = .affine 0 1 ∨ P = .affine 0 (-1) ∨ P = .inf true ∨ P = .inf false := by
  cases P with
  | affine x v =>
    simp only [OnCurveB, B_affine_points]
    constructor
    · rintro ⟨rfl, rfl | rfl⟩ <;> simp
    · rintro (h | h | h | h) <;> cases h <;> simp
  | inf b =>
    cases b <;> simp [OnCurveB]

theorem E_rational_points (P : ProjEllipticE ℚ) :
    OnEllipticE P ↔
      P = .infO ∨ P = .affine 0 0 ∨ P = .affine 2 0 ∨ P = .affine (-2) 0 := by
  cases P with
  | infO => simp [OnEllipticE]
  | affine X Y =>
    simp only [OnEllipticE]
    constructor
    · intro hE
      by_cases hY : Y = 0
      · subst hY
        have hfac : X * (X - 2) * (X + 2) = 0 := by linear_combination -hE
        rcases mul_eq_zero.mp hfac with h1 | h2
        · rcases mul_eq_zero.mp h1 with rfl | hX2
          · exact Or.inr (Or.inl rfl)
          · have hX : X = 2 := by linarith
            exact Or.inr (Or.inr (Or.inl (by subst hX; rfl)))
        · have hX : X = -2 := by linarith
          exact Or.inr (Or.inr (Or.inr (by subst hX; rfl)))
      · exfalso
        have hv := E_to_B_sound hY hE
        dsimp only at hv
        obtain ⟨hx0, _⟩ := (B_affine_points _ _).mp hv
        have hX0 : X = 0 := by
          have h2X : 2 * X = 0 := (div_eq_zero_iff.mp hx0).resolve_right hY
          linarith
        subst hX0
        have hY0 : Y ^ 2 = 0 := by simpa using hE
        exact hY (sq_eq_zero_iff.mp hY0)
    · rintro (h | h | h | h) <;> cases h <;> norm_num

/-- Coprime denominator-cleared proof that `h(a/b) * g(a/b)` is never a rational square. -/
theorem H_primitive_impossible (a b : ℤ) (hb : 0 < b) (hab : a.natAbs.Coprime b.natAbs) :
    ¬ IsSquare ((a ^ 2 + 2 * a * b + 2 * b ^ 2) * (a ^ 4 + b ^ 4)) := by
  rintro ⟨w, hw⟩
  let P : ℕ := (a ^ 2 + 2 * a * b + 2 * b ^ 2).natAbs
  let Q : ℕ := (a ^ 4 + b ^ 4).natAbs
  have hP_pos_int : 0 < a ^ 2 + 2 * a * b + 2 * b ^ 2 := by nlinarith [sq_nonneg (a + b)]
  have hQ_pos_int : 0 < a ^ 4 + b ^ 4 := by
    have ha4 : 0 ≤ a ^ 4 := by
      have : a ^ 4 = (a ^ 2) ^ 2 := by ring
      rw [this]; exact sq_nonneg _
    have hb4 : 0 < b ^ 4 := pow_pos hb 4
    linarith
  have hP_cast : (P : ℤ) = a ^ 2 + 2 * a * b + 2 * b ^ 2 := Int.natAbs_of_nonneg hP_pos_int.le
  have hQ_cast : (Q : ℤ) = a ^ 4 + b ^ 4 := Int.natAbs_of_nonneg hQ_pos_int.le
  have hcop : P.Coprime Q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hpP : (p : ℤ) ∣ (P : ℤ) := Int.natCast_dvd_natCast.mpr (hp_dvd.trans (Nat.gcd_dvd_left P Q))
    have hpQ : (p : ℤ) ∣ (Q : ℤ) := Int.natCast_dvd_natCast.mpr (hp_dvd.trans (Nat.gcd_dvd_right P Q))
    rw [hP_cast] at hpP
    rw [hQ_cast] at hpQ
    have hp3b : (p : ℤ) ∣ 3 * b ^ 4 := by
      rw [← hom_bezout_h_g_b a b]
      exact dvd_sub (dvd_mul_of_dvd_right hpP _) hpQ
    have hp3a : (p : ℤ) ∣ 3 * a ^ 4 := by
      rw [← hom_bezout_h_g_a a b]
      exact dvd_sub (dvd_mul_of_dvd_right hpQ 4) (dvd_mul_of_dvd_right hpP _)
    have hp_nat_3a : p ∣ 3 * a.natAbs ^ 4 := by
      have ha4eq : (a.natAbs : ℤ) ^ 4 = a ^ 4 := by
        calc (a.natAbs : ℤ) ^ 4 = ((a.natAbs : ℤ) ^ 2) ^ 2 := by ring
        _ = (a ^ 2) ^ 2 := by rw [Int.natAbs_sq]
        _ = a ^ 4 := by ring
      have hdiv : (p : ℤ) ∣ ((3 * a.natAbs ^ 4 : ℕ) : ℤ) := by
        rw [Int.natCast_mul, Int.natCast_pow, ha4eq]
        exact hp3a
      exact Int.natCast_dvd_natCast.mp hdiv
    have hp_nat_3b : p ∣ 3 * b.natAbs ^ 4 := by
      have hb4eq : (b.natAbs : ℤ) ^ 4 = b ^ 4 := by
        calc (b.natAbs : ℤ) ^ 4 = ((b.natAbs : ℤ) ^ 2) ^ 2 := by ring
        _ = (b ^ 2) ^ 2 := by rw [Int.natAbs_sq]
        _ = b ^ 4 := by ring
      have hdiv : (p : ℤ) ∣ ((3 * b.natAbs ^ 4 : ℕ) : ℤ) := by
        rw [Int.natCast_mul, Int.natCast_pow, hb4eq]
        exact hp3b
      exact Int.natCast_dvd_natCast.mp hdiv
    have hp_eq3 : p = 3 := by
      by_contra hp3
      have hpc : p.Coprime 3 := hp_prime.coprime_iff_not_dvd.mpr (fun h => by
        have h' := (Nat.prime_dvd_prime_iff_eq hp_prime (by decide : Nat.Prime 3)).mp h
        exact hp3 h')
      have hpa : p ∣ a.natAbs := hp_prime.dvd_of_dvd_pow (hpc.dvd_of_dvd_mul_left hp_nat_3a)
      have hpb : p ∣ b.natAbs := hp_prime.dvd_of_dvd_pow (hpc.dvd_of_dvd_mul_left hp_nat_3b)
      have h1 : p ∣ 1 := hab.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb
      exact hp_prime.not_dvd_one h1
    subst hp_eq3
    have hmod : ((a : ZMod 3) ^ 4 + (b : ZMod 3) ^ 4) = 0 := by
      have : ((3 : ℕ) : ℤ) ∣ a ^ 4 + b ^ 4 := hpQ
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 4 + b ^ 4) 3).mpr this
    have hab3 : (a : ZMod 3) = 0 ∧ (b : ZMod 3) = 0 := by
      have ha_cases : ∀ x y : ZMod 3, x ^ 4 + y ^ 4 = 0 → x = 0 ∧ y = 0 := by decide
      exact ha_cases _ _ hmod
    have h3a : (3 : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp hab3.1
    have h3b : (3 : ℤ) ∣ b := (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).mp hab3.2
    have h3a' : 3 ∣ a.natAbs := Int.natCast_dvd.mp h3a
    have h3b' : 3 ∣ b.natAbs := Int.natCast_dvd.mp h3b
    have h31 : 3 ∣ 1 := hab.gcd_eq_one ▸ Nat.dvd_gcd h3a' h3b'
    omega
  have hQP_sq : IsSquare (Q * P) := by
    refine ⟨w.natAbs, ?_⟩
    have hz : ((Q * P : ℕ) : ℤ) = ((w.natAbs * w.natAbs : ℕ) : ℤ) := by
      rw [Int.natCast_mul, Int.natCast_mul, ← sq, Int.natAbs_sq, hQ_cast, hP_cast]
      linarith [hw]
    exact Int.ofNat.inj hz
  obtain ⟨c, hc⟩ := hQP_sq
  obtain ⟨d, hd⟩ := exists_eq_pow_of_mul_eq_pow
    (show IsUnit (gcd Q P) by rw [gcd_eq_nat_gcd, hcop.symm.gcd_eq_one]; exact isUnit_one)
    (k := 2) (by simpa only [pow_two] using hc)
  have hQ_sq : (Q : ℤ) = (d : ℤ) ^ 2 := by
    exact_mod_cast hd
  rw [hQ_cast] at hQ_sq
  have ha0 : a = 0 := by
    by_contra ha
    exact not_fermat_42 (a := a) (b := b) (c := (d : ℤ))
      ha (ne_of_gt hb) hQ_sq
  subst ha0
  have h2b6 : (w : ℚ) ^ 2 = 2 * ((b : ℚ) ^ 3) ^ 2 := by
    have : (w : ℤ) ^ 2 = 2 * (b ^ 3) ^ 2 := by linear_combination -hw
    exact_mod_cast this
  have hq : IsSquare (2 : ℚ) := by
    refine ⟨(w : ℚ) / (b : ℚ) ^ 3, ?_⟩
    have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hb)
    field_simp [hbQ]
    linarith [h2b6]
  rcases hq with ⟨q, hq⟩
  have hq2 : q ^ 2 = 2 := by linear_combination -hq
  have hqint : (q.num : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 := by
    have hq' := q.num_div_den
    have hd0 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have hqmul : (q.num : ℚ) = q * q.den := (div_eq_iff hd0).mp hq'
    calc (q.num : ℚ) ^ 2 = (q * q.den) ^ 2 := by rw [hqmul]
    _ = q ^ 2 * (q.den : ℚ) ^ 2 := by ring
    _ = 2 * (q.den : ℚ) ^ 2 := by rw [hq2]
  have hqintZ : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
    have hsq : (q.num.natAbs : ℤ) ^ 2 = q.num ^ 2 := Int.natAbs_sq q.num
    have hz : ((q.num.natAbs : ℤ) ^ 2) = 2 * (q.den : ℤ) ^ 2 := by
      rw [hsq]
      exact_mod_cast hqint
    exact_mod_cast hz
  have h2n : 2 ∣ q.num.natAbs := Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨q.den ^ 2, hqintZ⟩
  have hden : q.den = 1 := by
    have h2n' := h2n
    obtain ⟨k, hk⟩ := h2n'
    have h2d : 2 ∣ q.den := by
      apply Nat.Prime.dvd_of_dvd_pow Nat.prime_two
      refine ⟨k ^ 2, ?_⟩
      have h4 : 2 * q.den ^ 2 = 4 * k ^ 2 := by rw [← hqintZ, hk]; ring
      have hz : (q.den ^ 2 : ℤ) = (2 * k ^ 2 : ℤ) := by
        have h4z : (2 : ℤ) * (q.den ^ 2 : ℕ) = 4 * (k ^ 2 : ℕ) := by exact_mod_cast h4
        linarith
      exact_mod_cast hz
    have h21 : 2 ∣ 1 := q.reduced.gcd_eq_one ▸ Nat.dvd_gcd h2n h2d
    omega
  have hq_int : (q.num : ℤ) ^ 2 = 2 := by
    have hq_eq : q = q.num := by rw [← q.num_div_den, hden]; simp
    rw [hq_eq] at hq2
    exact_mod_cast hq2
  have hmod3 : ((q.num : ZMod 3) ^ 2) = 2 := by
    have := congrArg (Int.castRingHom (ZMod 3)) hq_int
    simpa using this
  have hno : ∀ r : ZMod 3, r ^ 2 ≠ 2 := by decide
  exact hno (q.num : ZMod 3) hmod3

theorem H_affine_points_empty (x y : ℚ) : y ^ 2 ≠ hEval x * gEval x := by
  intro he
  let a : ℤ := x.num
  let b : ℤ := x.den
  have hb_pos : 0 < b := by
    change 0 < (x.den : ℤ)
    exact_mod_cast x.pos
  have hb_ne : (b : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hb_pos)
  have hn : (a : ℚ) = x * b := (div_eq_iff hb_ne).mp x.num_div_den
  have h_sq : IsSquare ((a ^ 2 + 2 * a * b + 2 * b ^ 2) * (a ^ 4 + b ^ 4)) := by
    rw [← Rat.isSquare_intCast_iff]
    refine ⟨y * (b : ℚ) ^ 3, ?_⟩
    push_cast
    rw [hn]
    dsimp [hEval, gEval] at he
    linear_combination -((b : ℚ) ^ 6) * he
  exact H_primitive_impossible a b hb_pos x.reduced h_sq

/-- Tier 1 rational-point classification for `C_m(ℚ)` (`m ≥ 1`). -/
def CmRatPointsList : Finset (ProjHyperPoint ℚ) :=
  {.affine 0 1, .affine 0 (-1), .inf true, .inf false}

theorem CmRatPointsList_card : CmRatPointsList.card = 4 := by decide

theorem Cm_rational_points (m : ℕ) (hm : 0 < m) (P : ProjHyperPoint ℚ) :
    OnCurveCm m P ↔ P ∈ CmRatPointsList := by
  cases P with
  | affine x y =>
    simp only [OnCurveCm, CmRatPointsList, Finset.mem_insert, Finset.mem_singleton,
      ProjHyperPoint.affine.injEq, reduceCtorEq, or_false]
    have h := SectionQuartic.affine_points m hm x y
    dsimp [fEval, gEval]
    rw [h]
    tauto
  | inf b =>
    cases b <;> simp [OnCurveCm, CmRatPointsList]

/-- Tier 1 rational-point classification for `H(ℚ)`. -/
def HRatPointsList : Finset (ProjHyperPoint ℚ) :=
  {.inf true, .inf false}

theorem HRatPointsList_card : HRatPointsList.card = 2 := by decide

theorem H_rational_points (P : ProjHyperPoint ℚ) :
    OnCurveH P ↔ P ∈ HRatPointsList := by
  cases P with
  | affine x y =>
    simp only [OnCurveH, HRatPointsList, Finset.mem_insert, Finset.mem_singleton,
      reduceCtorEq, or_self, iff_false]
    exact H_affine_points_empty x y
  | inf b =>
    cases b <;> simp [OnCurveH, HRatPointsList]

/-- Complete rational-point classification for `D_1(C_m)(ℚ)` (`m ≥ 1`). -/
def D1CmRatPointsList : Finset (ProjCoverPoint ℚ) :=
  {.affine 0 1 1, .affine 0 1 (-1), .affine 0 (-1) 1, .affine 0 (-1) (-1),
   .inf 1 1, .inf 1 (-1), .inf (-1) 1, .inf (-1) (-1)}

theorem D1CmRatPointsList_card : D1CmRatPointsList.card = 8 := by decide

theorem D1_Cm_rational_points (m : ℕ) (hm : 0 < m) (Q : ProjCoverPoint ℚ) :
    OnCoverCm m 1 Q ↔ Q ∈ D1CmRatPointsList := by
  cases Q with
  | affine x u v =>
    simp only [OnCoverCm, one_mul, D1CmRatPointsList, Finset.mem_insert, Finset.mem_singleton,
      ProjCoverPoint.affine.injEq, reduceCtorEq, or_false]
    constructor
    · rintro ⟨hu, hv⟩
      obtain ⟨rfl, hv_cases⟩ := (B_affine_points x v).mp hv
      have hu1 : u ^ 2 = 1 := by simpa [fEval, gEval, Nat.ne_of_gt hm] using hu
      rcases sq_eq_one_iff.mp hu1 with rfl | rfl <;> rcases hv_cases with rfl | rfl <;> simp
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
        simp [fEval, gEval, Nat.ne_of_gt hm]
  | inf U V =>
    simp only [OnCoverCm, one_mul, D1CmRatPointsList, Finset.mem_insert, Finset.mem_singleton,
      reduceCtorEq, ProjCoverPoint.inf.injEq, false_or]
    constructor
    · rintro ⟨hU, hV⟩
      rcases sq_eq_one_iff.mp hU with rfl | rfl <;> rcases sq_eq_one_iff.mp hV with rfl | rfl <;> simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- Complete rational-point classification for `D_1(H)(ℚ)`. -/
def D1HRatPointsList : Finset (ProjCoverPoint ℚ) :=
  {.inf 1 1, .inf 1 (-1), .inf (-1) 1, .inf (-1) (-1)}

theorem D1HRatPointsList_card : D1HRatPointsList.card = 4 := by decide

theorem D1_H_rational_points (Q : ProjCoverPoint ℚ) :
    OnCoverH 1 Q ↔ Q ∈ D1HRatPointsList := by
  cases Q with
  | affine x u v =>
    simp only [OnCoverH, one_mul, D1HRatPointsList, Finset.mem_insert, Finset.mem_singleton,
      reduceCtorEq, or_self, iff_false]
    rintro ⟨hu, hv⟩
    apply H_affine_points_empty x (u * v)
    rw [mul_pow, hu, hv]
  | inf U V =>
    simp only [OnCoverH, one_mul, D1HRatPointsList, Finset.mem_insert, Finset.mem_singleton,
      ProjCoverPoint.inf.injEq]
    constructor
    · rintro ⟨hU, hV⟩
      rcases sq_eq_one_iff.mp hU with rfl | rfl <;> rcases sq_eq_one_iff.mp hV with rfl | rfl <;> simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-! ## Genus-3 Prym Model Identification (§6) -/

/-- Exact polynomial match to line 20843 of van Bommel–Maistret–Shi–Sutherland `hyp_prym_output.txt.gz`. -/
theorem prym_sextic_octic_identity (a : ℚ) :
    4 * (2 * a + 5 * a ^ 2 + 2 * a ^ 3 - 3 * a ^ 4 - 2 * a ^ 5 + 5 * a ^ 6 - 2 * a ^ 7) +
      (1 + a ^ 4) ^ 2 =
      (a ^ 2 - 2 * a - 1) ^ 4 + 16 * a ^ 4 := by
  ring

/-- Explicit rational cover isomorphism from `w^2 = (a^2-2a-1)^4 + 16a^4` to `D_1(H)`. -/
theorem prym_to_D1_H {a w : ℚ} (ha : a ≠ 0) :
    let x := (a ^ 2 - 2 * a - 1) / (2 * a)
    let u := a - x - 1
    let v := w / (4 * a ^ 2)
    u ^ 2 = hEval x ∧
      (w ^ 2 = (a ^ 2 - 2 * a - 1) ^ 4 + 16 * a ^ 4 ↔ v ^ 2 = gEval x) := by
  dsimp [hEval, gEval]
  constructor
  · field_simp [ha]
    ring
  · have h4a2 : 4 * a ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 ha)
    have hrel :
        ((a ^ 2 - 2 * a - 1) / (2 * a)) ^ 4 + 1 =
          ((a ^ 2 - 2 * a - 1) ^ 4 + 16 * a ^ 4) / (16 * a ^ 4) := by
      field_simp [ha]
      ring
    rw [hrel]
    have hv2 : (w / (4 * a ^ 2)) ^ 2 = w ^ 2 / (16 * a ^ 4) := by ring
    rw [hv2]
    have h16 : (16 * a ^ 4 : ℚ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 4 ha)
    constructor
    · intro hw
      rw [hw]
    · intro hv
      exact ((div_left_inj' h16).mp hv.symm).symm

theorem prym_involution {a w : ℚ} (ha : a ≠ 0)
    (hw : w ^ 2 = (a ^ 2 - 2 * a - 1) ^ 4 + 16 * a ^ 4) :
    (w / a ^ 4) ^ 2 = ((-1 / a) ^ 2 - 2 * (-1 / a) - 1) ^ 4 + 16 * (-1 / a) ^ 4 := by
  field_simp [ha]
  linear_combination hw

end SectionQuarticModels

#print axioms SectionQuarticModels.bezout_f_g
#print axioms SectionQuarticModels.fPoly_no_multiple_complex_root
#print axioms SectionQuarticModels.infinity_chart_Cm
#print axioms SectionQuarticModels.infinity_chart_H
#print axioms SectionQuarticModels.piCover_maps_Cm
#print axioms SectionQuarticModels.piCover_maps_H
#print axioms SectionQuarticModels.deckInv_fixed_point_free_Cm
#print axioms SectionQuarticModels.deckInv_fixed_point_free_H
#print axioms SectionQuarticModels.fiber_lift_Cm
#print axioms SectionQuarticModels.fiber_lift_H
#print axioms SectionQuarticModels.B_rational_points
#print axioms SectionQuarticModels.E_rational_points
#print axioms SectionQuarticModels.Cm_rational_points
#print axioms SectionQuarticModels.H_rational_points
#print axioms SectionQuarticModels.D1_Cm_rational_points
#print axioms SectionQuarticModels.D1_H_rational_points
#print axioms SectionQuarticModels.prym_sextic_octic_identity
#print axioms SectionQuarticModels.prym_to_D1_H
