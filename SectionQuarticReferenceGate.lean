import SectionQuarticReferenceStatements

/-!
# Reference-Gated Theorems (`SectionQuarticReferenceGate`)

This module instantiates the seven Reference Gate axioms against the interfaces of
`SectionQuarticReferenceStatements` and derives the three conditional tiers cleanly:

1. **Tier 2 (Finite descent — Published + 2017 Errata ONLY, ZERO preprint gates)**:
   - `E2_analytic_rank_zero_sha_finite_refGated`
   - `D1_Cm_descent_eq_rational_refGated`, `D1_H_descent_eq_rational_refGated`
   - `Cm_finite_descent_fcov_refGated`, `Cm_finite_descent_fsol_refGated`
   - `H_finite_descent_fcov_refGated`, `H_finite_descent_fsol_refGated`
2. **Tier 2b (Selmer sections — Published + 2017 Errata ONLY, ZERO preprint gates)**:
   - `Cm_selmer_sections_bijective_refGated`
   - `H_selmer_sections_bijective_refGated`
3. **Tier 3 (All continuous global sections — adds ONLY Atlas #45 Theorem 1.1)**:
   - `atlas45_global_criterion_over_Q_refGated` (proves Atlas #45 Prop 8.1 + Thm 8.2 over `ℚ`)
   - `Cm_all_sections_bijective_refGated`
   - `H_all_sections_bijective_refGated`
-/

namespace SectionQuarticReferenceGate

open SectionQuarticTwistSieve
open SectionQuarticJacobian
open SectionQuarticReferenceStatements

/-! ## Reference Gate Axiom Declarations (Isolated Interfaces) -/

/-- `RG-POONEN-STOLL-HYPERELLIPTIC-DOUBLE-COVER` (`published`, Poonen 2017). -/
axiom rg_poonen_stoll_double_cover_setup : SmoothCurveEtaleSetup

private noncomputable abbrev S : SmoothCurveEtaleSetup := rg_poonen_stoll_double_cover_setup

/-- `RG-TUNNELL-1983-THM-EVEN` (`published`, Tunnell 1983). -/
axiom rg_tunnell_1983_even : Tunnell1983EvenStatement S

/-- `RG-GZK-MODULARITY-ANALYTIC-RANK-ZERO` (`published`, Gross–Zagier / Kolyvagin / BCDT). -/
axiom rg_gzk_modularity_rank0 : GZKModularityRankZeroStatement S

/-- `RG-STOLL-2007-THM-8-6-ERRATA-2017` (`published-with-errata`, Stoll 2007 Thm 8.6 + 2017 Errata). -/
axiom rg_stoll_2007_thm_8_6_errata_2017 : Stoll2007Thm86Errata2017Statement S

/-- `RG-STOLL-2007-PROP-5-17-ERRATA-2017` (`published-with-errata`, Stoll 2007 Prop 5.17 + 2017 Errata). -/
axiom rg_stoll_2007_prop_5_17_errata_2017 : Stoll2007Prop517Errata2017Statement S

/-- `RG-HARARI-STIX-2012-STIX-2015-SELMER` (`published`, Harari–Stix 2012 / Stix 2015). -/
axiom rg_harari_stix_2012_stix_2015_selmer : HarariStixSelmerStatement S

/-- `RG-ATLAS45-2026-PADIC-SECTION-THM-1-1` (`preprint-unrefereed`, Atlas #45 Thm 1.1). -/
axiom rg_atlas45_2026_padic_section_thm_1_1 : Atlas45PadicSectionStatement S

/-! ## Tier 2: Finite Descent & `D_1 → E` (Published + Errata ONLY, ZERO Preprint Gates) -/

/--
Theorem 1.1 / Prop 3.3 ingredient: `L(E, 1) > 0`, `E(ℚ)` finite, and `Sha(E/ℚ)_div = 0` for
`E = E_2 : Y^2 = X^3 - 4X`, proved from Kernel-Only `tunnell_b1_ne_zero` plus `RG-TUNNELL-1983-THM-EVEN`
and `RG-GZK-MODULARITY-ANALYTIC-RANK-ZERO`.
-/
theorem E2_analytic_rank_zero_sha_finite_refGated :
    0 < S.LAtOne S.eElliptic ∧ Finite (S.ellPtQ S.eElliptic) ∧ S.ShaDivZero S.eElliptic := by
  have hL : 0 < S.LAtOne S.eElliptic := by
    have ht : 0 < S.LAtOne (S.congruentEvenCurve 1) :=
      rg_tunnell_1983_even 1 (by decide) (by decide) squarefree_one tunnell_b1_ne_zero
    rwa [S.congruentEvenCurve_one] at ht
  rcases rg_gzk_modularity_rank0 S.eElliptic hL with ⟨hfin, hsha⟩
  exact ⟨hL, hfin, hsha⟩

private theorem fab_eq_fcov_fsol_of_fab_eq_range
    (C : S.CurveObj) (hfab : S.fab C = Set.range (S.adelicDiag C)) :
    S.fcov C = Set.range (S.adelicDiag C) ∧ S.fsol C = Set.range (S.adelicDiag C) := by
  rcases rg_stoll_2007_thm_8_6_errata_2017 with ⟨h1, _h2, h3, h4, h5, _h6⟩
  have hsub_fcov : Set.range (S.adelicDiag C) ⊆ S.fcov C := (h1 C).trans (h3 C)
  have hsub_fsol : Set.range (S.adelicDiag C) ⊆ S.fsol C := hsub_fcov.trans (h4 C)
  have hsup_fsol : S.fsol C ⊆ Set.range (S.adelicDiag C) := hfab ▸ h5 C
  have hsup_fcov : S.fcov C ⊆ Set.range (S.adelicDiag C) := (h4 C).trans hsup_fsol
  exact ⟨Set.Subset.antisymm hsup_fcov hsub_fcov, Set.Subset.antisymm hsup_fsol hsub_fsol⟩

/--
Finite abelian, finite covariant, and finite solvable descent on the trivial double cover `D_1 → C_m`
equal `δ(D_1(ℚ))` for every `m ≥ 1`.
-/
theorem D1_Cm_descent_eq_rational_refGated (m : ℕ) (hm : 1 ≤ m) :
    S.fab (S.dCoverCm m hm 1) = Set.range (S.adelicDiag (S.dCoverCm m hm 1)) ∧
    S.fcov (S.dCoverCm m hm 1) = Set.range (S.adelicDiag (S.dCoverCm m hm 1)) ∧
    S.fsol (S.dCoverCm m hm 1) = Set.range (S.adelicDiag (S.dCoverCm m hm 1)) := by
  rcases E2_analytic_rank_zero_sha_finite_refGated with ⟨_hL, hfin, hsha⟩
  rcases rg_stoll_2007_thm_8_6_errata_2017 with ⟨_h1, _h2, _h3, _h4, _h5, h6⟩
  have hfab := h6 (S.dCoverCm m hm 1) S.eElliptic (S.d1Cm_to_E m hm) hfin hsha
  rcases fab_eq_fcov_fsol_of_fab_eq_range (S.dCoverCm m hm 1) hfab with ⟨hfcov, hfsol⟩
  exact ⟨hfab, hfcov, hfsol⟩

/--
Finite abelian, finite covariant, and finite solvable descent on `D_1 → H` equal `δ(D_1(ℚ))`.
-/
theorem D1_H_descent_eq_rational_refGated :
    S.fab (S.dCoverH 1) = Set.range (S.adelicDiag (S.dCoverH 1)) ∧
    S.fcov (S.dCoverH 1) = Set.range (S.adelicDiag (S.dCoverH 1)) ∧
    S.fsol (S.dCoverH 1) = Set.range (S.adelicDiag (S.dCoverH 1)) := by
  rcases E2_analytic_rank_zero_sha_finite_refGated with ⟨_hL, hfin, hsha⟩
  rcases rg_stoll_2007_thm_8_6_errata_2017 with ⟨_h1, _h2, _h3, _h4, _h5, h6⟩
  have hfab := h6 (S.dCoverH 1) S.eElliptic S.d1H_to_E hfin hsha
  rcases fab_eq_fcov_fsol_of_fab_eq_range (S.dCoverH 1) hfab with ⟨hfcov, hfsol⟩
  exact ⟨hfab, hfcov, hfsol⟩

/--
**Theorem 1.1 (`f-sol` on `C_m`)**: `C_m(𝔸_ℚ)_•^{f-sol} = δ(C_m(ℚ))` for every `m ≥ 1`.
Combines Kernel-Only twist sieve `CoverAdelicCm_empty_of_not_isSquare` with `D_1 → E` descent.
-/
theorem Cm_finite_descent_fsol_refGated (m : ℕ) (hm : 1 ≤ m) :
    S.fsol (S.cmCurve m hm) = Set.range (S.adelicDiag (S.cmCurve m hm)) := by
  apply Set.Subset.antisymm
  · intro P hP
    rcases rg_stoll_2007_prop_5_17_errata_2017 with ⟨_hc, hs, _hhc, _hhs⟩
    rcases hs m hm P hP with ⟨q, hq0, hqsq, Q, hQsol, hQmap⟩
    have hsq : IsSquare q := by
      by_contra hnsq
      exact (CoverAdelicCm_empty_of_not_isSquare m hq0 hnsq
        (S.coverCmRealWitness m q)).false (S.coverCmAdelicEquiv m hm q Q)
    obtain rfl : q = 1 := hqsq hsq
    have hD1sol : S.fsol (S.dCoverCm m hm 1) = Set.range (S.adelicDiag (S.dCoverCm m hm 1)) :=
      (D1_Cm_descent_eq_rational_refGated m hm).2.2
    have hQdiag : Q ∈ Set.range (S.adelicDiag (S.dCoverCm m hm 1)) := hD1sol ▸ hQsol
    rcases hQdiag with ⟨Q₀, rfl⟩
    refine ⟨S.mapCoverCmRat m hm Q₀, ?_⟩
    rw [← S.mapAdelicCoverCm_diag m hm Q₀, hQmap]
  · rcases rg_stoll_2007_thm_8_6_errata_2017 with ⟨h1, _h2, h3, h4, _h5, _h6⟩
    exact (h1 (S.cmCurve m hm)).trans ((h3 (S.cmCurve m hm)).trans (h4 (S.cmCurve m hm)))

/--
**Theorem 1.1 (`f-cov` on `C_m`)**: `C_m(𝔸_ℚ)_•^{f-cov} = δ(C_m(ℚ))` for every `m ≥ 1`.
-/
theorem Cm_finite_descent_fcov_refGated (m : ℕ) (hm : 1 ≤ m) :
    S.fcov (S.cmCurve m hm) = Set.range (S.adelicDiag (S.cmCurve m hm)) := by
  apply Set.Subset.antisymm
  · have hfsol := Cm_finite_descent_fsol_refGated m hm
    rcases rg_stoll_2007_thm_8_6_errata_2017 with ⟨_h1, _h2, _h3, h4, _h5, _h6⟩
    exact hfsol ▸ h4 (S.cmCurve m hm)
  · rcases rg_stoll_2007_thm_8_6_errata_2017 with ⟨h1, _h2, h3, _h4, _h5, _h6⟩
    exact (h1 (S.cmCurve m hm)).trans (h3 (S.cmCurve m hm))

/--
**Theorem 1.1 (`f-sol` on `H`)**: `H(𝔸_ℚ)_•^{f-sol} = δ(H(ℚ))`.
Combines Kernel-Only twist sieve `CoverAdelicH_empty_of_not_isSquare` with `D_1 → E` descent.
-/
theorem H_finite_descent_fsol_refGated :
    S.fsol S.hCurve = Set.range (S.adelicDiag S.hCurve) := by
  apply Set.Subset.antisymm
  · intro P hP
    rcases rg_stoll_2007_prop_5_17_errata_2017 with ⟨_hc, _hs, _hhc, hhs⟩
    rcases hhs P hP with ⟨q, hq0, hqsq, Q, hQsol, hQmap⟩
    have hsq : IsSquare q := by
      by_contra hnsq
      exact (CoverAdelicH_empty_of_not_isSquare hq0 hnsq
        (S.coverHRealWitness q)).false (S.coverHAdelicEquiv q Q)
    obtain rfl : q = 1 := hqsq hsq
    have hD1sol : S.fsol (S.dCoverH 1) = Set.range (S.adelicDiag (S.dCoverH 1)) :=
      D1_H_descent_eq_rational_refGated.2.2
    have hQdiag : Q ∈ Set.range (S.adelicDiag (S.dCoverH 1)) := hD1sol ▸ hQsol
    rcases hQdiag with ⟨Q₀, rfl⟩
    refine ⟨S.mapCoverHRat Q₀, ?_⟩
    rw [← S.mapAdelicCoverH_diag Q₀, hQmap]
  · rcases rg_stoll_2007_thm_8_6_errata_2017 with ⟨h1, _h2, h3, h4, _h5, _h6⟩
    exact (h1 S.hCurve).trans ((h3 S.hCurve).trans (h4 S.hCurve))

/--
**Theorem 1.1 (`f-cov` on `H`)**: `H(𝔸_ℚ)_•^{f-cov} = δ(H(ℚ))`.
-/
theorem H_finite_descent_fcov_refGated :
    S.fcov S.hCurve = Set.range (S.adelicDiag S.hCurve) := by
  apply Set.Subset.antisymm
  · have hfsol := H_finite_descent_fsol_refGated
    rcases rg_stoll_2007_thm_8_6_errata_2017 with ⟨_h1, _h2, _h3, h4, _h5, _h6⟩
    exact hfsol ▸ h4 S.hCurve
  · rcases rg_stoll_2007_thm_8_6_errata_2017 with ⟨h1, _h2, h3, _h4, _h5, _h6⟩
    exact (h1 S.hCurve).trans (h3 S.hCurve)

/-! ## Tier 2b: Selmer Sections (Published + Errata ONLY, ZERO Preprint Gates) -/

/--
**Theorem 1.1 (`Sec_Sel(C_m/ℚ)`)**: The Selmer-section map `C_m(ℚ) → Sec_Sel(C_m/ℚ)` is
bijective for every `m ≥ 1`, using ONLY published + 2017 errata gates.
-/
theorem Cm_selmer_sections_bijective_refGated (m : ℕ) (hm : 1 ≤ m) :
    Function.Bijective (S.selmerPointSec (S.cmCurve m hm)) := by
  have hg : 2 ≤ S.genus (S.cmCurve m hm) := by
    rw [S.genus_cm m hm]
    omega
  exact rg_harari_stix_2012_stix_2015_selmer (S.cmCurve m hm) hg
    (Cm_finite_descent_fcov_refGated m hm)

/--
**Theorem 1.1 (`Sec_Sel(H/ℚ)`)**: The Selmer-section map `H(ℚ) → Sec_Sel(H/ℚ)` is bijective,
using ONLY published + 2017 errata gates.
-/
theorem H_selmer_sections_bijective_refGated :
    Function.Bijective (S.selmerPointSec S.hCurve) := by
  have hg : 2 ≤ S.genus S.hCurve := by
    rw [S.genus_h]
  exact rg_harari_stix_2012_stix_2015_selmer S.hCurve hg H_finite_descent_fcov_refGated

/-! ## Tier 3: Continuous Global Sections (Adds ONLY Atlas #45 Theorem 1.1 Preprint Gate) -/

/--
**Atlas #45 Proposition 8.1 & Theorem 8.2 proved over `ℚ` inside Lean**:
Given a smooth curve `C / ℚ` of genus `≥ 2` satisfying `C(𝔸_ℚ)_•^{f-cov} = δ(C(ℚ))`,
`RG-ATLAS45-2026-PADIC-SECTION-THM-1-1` implies that every global section is Selmer (Prop 8.1) and
therefore `κ_C : C(ℚ) → Sec(C/ℚ)` is bijective (Thm 8.2).
-/
theorem atlas45_global_criterion_over_Q_refGated
    (C : S.CurveObj) (hg : 2 ≤ S.genus C)
    (hfcov : S.fcov C = Set.range (S.adelicDiag C)) :
    (∀ s : S.sec C, ∃ s' : S.selmerSec C, S.selmerIncl C s' = s) ∧
    Function.Bijective (S.pointSec C) := by
  have hsel : Function.Bijective (S.selmerPointSec C) :=
    rg_harari_stix_2012_stix_2015_selmer C hg hfcov
  have hAllSelmer : ∀ s : S.sec C, ∃ s' : S.selmerSec C, S.selmerIncl C s' = s := by
    intro s
    rw [S.selmer_char_via_local C s]
    intro p
    exact (rg_atlas45_2026_padic_section_thm_1_1 C hg p).2 (S.resSecQp C p s)
  refine ⟨hAllSelmer, ?_, ?_⟩
  · intro P₁ P₂ hP
    apply hsel.1
    apply S.selmerIncl_injective C
    rw [S.selmerIncl_pointSec C P₁, S.selmerIncl_pointSec C P₂, hP]
  · intro s
    rcases hAllSelmer s with ⟨s', rfl⟩
    rcases hsel.2 s' with ⟨P, rfl⟩
    exact ⟨P, (S.selmerIncl_pointSec C P).symm⟩

/--
**Theorem 1.3 (`Sec(C_m/ℚ)`)**: Every continuous section of `C_m/ℚ` is geometric
(`Sec(C_m/ℚ) ≃ C_m(ℚ)`) for all `m ≥ 1`, conditional on Atlas #45 Theorem 1.1.
-/
theorem Cm_all_sections_bijective_refGated (m : ℕ) (hm : 1 ≤ m) :
    Function.Bijective (S.pointSec (S.cmCurve m hm)) := by
  have hg : 2 ≤ S.genus (S.cmCurve m hm) := by
    rw [S.genus_cm m hm]
    omega
  exact (atlas45_global_criterion_over_Q_refGated (S.cmCurve m hm) hg
    (Cm_finite_descent_fcov_refGated m hm)).2

/--
**Theorem 1.3 (`Sec(H/ℚ)`)**: Every continuous section of `H/ℚ` is geometric
(`Sec(H/ℚ) ≃ H(ℚ)`), conditional on Atlas #45 Theorem 1.1.
-/
theorem H_all_sections_bijective_refGated :
    Function.Bijective (S.pointSec S.hCurve) := by
  have hg : 2 ≤ S.genus S.hCurve := by
    rw [S.genus_h]
  exact (atlas45_global_criterion_over_Q_refGated S.hCurve hg
    H_finite_descent_fcov_refGated).2

end SectionQuarticReferenceGate

/-! ## Strict Per-Tier Axiom Audits (Verified by Kernel-Check Script) -/

#print axioms SectionQuarticReferenceGate.E2_analytic_rank_zero_sha_finite_refGated
#print axioms SectionQuarticReferenceGate.D1_Cm_descent_eq_rational_refGated
#print axioms SectionQuarticReferenceGate.D1_H_descent_eq_rational_refGated
#print axioms SectionQuarticReferenceGate.Cm_finite_descent_fsol_refGated
#print axioms SectionQuarticReferenceGate.Cm_finite_descent_fcov_refGated
#print axioms SectionQuarticReferenceGate.H_finite_descent_fsol_refGated
#print axioms SectionQuarticReferenceGate.H_finite_descent_fcov_refGated

#print axioms SectionQuarticReferenceGate.Cm_selmer_sections_bijective_refGated
#print axioms SectionQuarticReferenceGate.H_selmer_sections_bijective_refGated

#print axioms SectionQuarticReferenceGate.atlas45_global_criterion_over_Q_refGated
#print axioms SectionQuarticReferenceGate.Cm_all_sections_bijective_refGated
#print axioms SectionQuarticReferenceGate.H_all_sections_bijective_refGated
