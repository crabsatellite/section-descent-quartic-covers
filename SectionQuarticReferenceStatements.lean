import SectionQuarticModels
import SectionQuarticTwistSieve
import SectionQuarticJacobian
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Reference Gate Statement Interfaces (Zero `axiom` Declarations)

This module defines ONLY `structure` and `def ... : Prop` interfaces for the seven external
Reference Gates cited by the paper. It declares **zero** `axiom`s, **zero** `sorry`s, and is
compiled cleanly by both kernel-only and reference-gated builds.

The seven Reference Gates classify strictly into three epistemic tiers:
1. Published (`RG-POONEN-STOLL-HYPERELLIPTIC-DOUBLE-COVER`, `RG-TUNNELL-1983-THM-EVEN`,
   `RG-GZK-MODULARITY-ANALYTIC-RANK-ZERO`, `RG-HARARI-STIX-2012-STIX-2015-SELMER`)
2. Published with Errata (`RG-STOLL-2007-THM-8-6-ERRATA-2017`, `RG-STOLL-2007-PROP-5-17-ERRATA-2017`)
3. Unrefereed Preprint (`RG-ATLAS45-2026-PADIC-SECTION-THM-1-1`, Atlas #45 Theorem 1.1)
-/

namespace SectionQuarticReferenceStatements

open SectionQuarticModels
open SectionQuarticTwistSieve
open SectionQuarticJacobian

/--
**Reference Gate `RG-POONEN-STOLL-HYPERELLIPTIC-DOUBLE-COVER`** (`published`, Poonen 2017):
Typed interface packaging the smooth projective curves `C_m`, `H`, `D_d`, `E`, their genera,
rational points (`≃` the concrete projective models in `SectionQuarticModels`), modified adelic
spaces (`≃` the concrete product spaces in `SectionQuarticTwistSieve`), finite descent subsets,
étale double-cover projections, and continuous/Selmer/p-adic section maps.
-/
structure SmoothCurveEtaleSetup : Type 1 where
  CurveObj : Type
  EllipticObj : Type
  cmCurve : (m : ℕ) → 1 ≤ m → CurveObj
  hCurve : CurveObj
  dCoverCm : (m : ℕ) → 1 ≤ m → ℚ → CurveObj
  dCoverH : ℚ → CurveObj
  eElliptic : EllipticObj
  congruentEvenCurve : ℕ → EllipticObj
  congruentEvenCurve_one : congruentEvenCurve 1 = eElliptic
  genus : CurveObj → ℕ
  genus_cm : ∀ (m : ℕ) (hm : 1 ≤ m), genus (cmCurve m hm) = m + 3
  genus_h : genus hCurve = 2
  genus_dCoverCm : ∀ (m : ℕ) (hm : 1 ≤ m) {d : ℚ}, d ≠ 0 → genus (dCoverCm m hm d) = 2 * m + 5
  genus_dCoverH : ∀ {d : ℚ}, d ≠ 0 → genus (dCoverH d) = 3
  ratPt : CurveObj → Type
  cmRatPtEquiv : ∀ (m : ℕ) (hm : 1 ≤ m),
    ratPt (cmCurve m hm) ≃ { P : ProjHyperPoint ℚ // OnCurveCm m P }
  hRatPtEquiv : ratPt hCurve ≃ { P : ProjHyperPoint ℚ // OnCurveH P }
  d1CmRatPtEquiv : ∀ (m : ℕ) (hm : 1 ≤ m),
    ratPt (dCoverCm m hm 1) ≃ { P : ProjCoverPoint ℚ // OnCoverCm m 1 P }
  d1HRatPtEquiv : ratPt (dCoverH 1) ≃ { P : ProjCoverPoint ℚ // OnCoverH 1 P }
  mapCoverCmRat : ∀ (m : ℕ) (hm : 1 ≤ m), ratPt (dCoverCm m hm 1) → ratPt (cmCurve m hm)
  mapCoverHRat : ratPt (dCoverH 1) → ratPt hCurve
  ellPtQ : EllipticObj → Type
  eRatPtEquiv : ellPtQ eElliptic ≃ { P : ProjEllipticE ℚ // OnEllipticE P }
  LAtOne : EllipticObj → ℝ
  ShaDivZero : EllipticObj → Prop
  NonConstToEll : CurveObj → EllipticObj → Prop
  d1Cm_to_E : ∀ (m : ℕ) (hm : 1 ≤ m), NonConstToEll (dCoverCm m hm 1) eElliptic
  d1H_to_E : NonConstToEll (dCoverH 1) eElliptic
  adelicPt : CurveObj → Type
  adelicDiag : ∀ C : CurveObj, ratPt C → adelicPt C
  cmRComp : ℕ → Type
  hRComp : Type
  cmRMap : ∀ m : ℕ, { P : ProjHyperPoint ℝ // OnCurveCm m P } → cmRComp m
  hRMap : { P : ProjHyperPoint ℝ // OnCurveH P } → hRComp
  coverCmRComp : ℕ → ℚ → Type
  coverHRComp : ℚ → Type
  coverCmRealWitness : ∀ (m : ℕ) (q : ℚ),
    coverCmRComp m q → ∃ Qr : ProjCoverPoint ℝ, OnCoverCm m (q : ℝ) Qr
  coverHRealWitness : ∀ q : ℚ,
    coverHRComp q → ∃ Qr : ProjCoverPoint ℝ, OnCoverH (q : ℝ) Qr
  cmAdelicEquiv : ∀ (m : ℕ) (hm : 1 ≤ m),
    adelicPt (cmCurve m hm) ≃ ModifiedAdelicCm m (cmRComp m)
  hAdelicEquiv : adelicPt hCurve ≃ ModifiedAdelicH hRComp
  coverCmAdelicEquiv : ∀ (m : ℕ) (hm : 1 ≤ m) (q : ℚ),
    adelicPt (dCoverCm m hm q) ≃ ModifiedAdelicCoverCm m q (coverCmRComp m q)
  coverHAdelicEquiv : ∀ q : ℚ,
    adelicPt (dCoverH q) ≃ ModifiedAdelicCoverH q (coverHRComp q)
  cmDiag_compat : ∀ (m : ℕ) (hm : 1 ≤ m) (P : ratPt (cmCurve m hm)),
    cmAdelicEquiv m hm (adelicDiag (cmCurve m hm) P) =
      diagAdelicCm m (cmRMap m) (cmRatPtEquiv m hm P)
  hDiag_compat : ∀ (P : ratPt hCurve),
    hAdelicEquiv (adelicDiag hCurve P) = diagAdelicH hRMap (hRatPtEquiv P)
  mapAdelicCoverCm : ∀ (m : ℕ) (hm : 1 ≤ m) (q : ℚ),
    adelicPt (dCoverCm m hm q) → adelicPt (cmCurve m hm)
  mapAdelicCoverH : ∀ q : ℚ, adelicPt (dCoverH q) → adelicPt hCurve
  mapAdelicCoverCm_diag : ∀ (m : ℕ) (hm : 1 ≤ m) (Q : ratPt (dCoverCm m hm 1)),
    mapAdelicCoverCm m hm 1 (adelicDiag (dCoverCm m hm 1) Q) =
      adelicDiag (cmCurve m hm) (mapCoverCmRat m hm Q)
  mapAdelicCoverH_diag : ∀ (Q : ratPt (dCoverH 1)),
    mapAdelicCoverH 1 (adelicDiag (dCoverH 1) Q) =
      adelicDiag hCurve (mapCoverHRat Q)
  fab : ∀ C : CurveObj, Set (adelicPt C)
  fcov : ∀ C : CurveObj, Set (adelicPt C)
  fsol : ∀ C : CurveObj, Set (adelicPt C)
  br : ∀ C : CurveObj, Set (adelicPt C)
  etBr : ∀ C : CurveObj, Set (adelicPt C)
  sec : CurveObj → Type
  selmerSec : CurveObj → Type
  localSecQp : CurveObj → PrimeNat → Type
  ratPtQp : CurveObj → PrimeNat → Type
  pointSec : ∀ C : CurveObj, ratPt C → sec C
  selmerIncl : ∀ C : CurveObj, selmerSec C → sec C
  selmerIncl_injective : ∀ C : CurveObj, Function.Injective (selmerIncl C)
  selmerPointSec : ∀ C : CurveObj, ratPt C → selmerSec C
  selmerIncl_pointSec : ∀ (C : CurveObj) (P : ratPt C),
    selmerIncl C (selmerPointSec C P) = pointSec C P
  resSecQp : ∀ (C : CurveObj) (p : PrimeNat), sec C → localSecQp C p
  localPointSecQp : ∀ (C : CurveObj) (p : PrimeNat), ratPtQp C p → localSecQp C p
  selmer_char_via_local : ∀ (C : CurveObj) (s : sec C),
    (∃ s' : selmerSec C, selmerIncl C s' = s) ↔
      ∀ p : PrimeNat, resSecQp C p s ∈ Set.range (localPointSecQp C p)

/--
**Reference Gate `RG-TUNNELL-1983-THM-EVEN`** (`published`, Tunnell 1983 Theorem, even-`2d` half):
For any odd squarefree positive integer `d`, if the representation-number difference
`tunnellCoeffB d` is nonzero, then `L(E_{2d}, 1) > 0`. Applied at `d = 1` to `E_2 = E : Y^2 = X^3 - 4X`.
-/
def Tunnell1983EvenStatement (S : SmoothCurveEtaleSetup) : Prop :=
  ∀ d : ℕ, 0 < d → Odd d → Squarefree d →
    tunnellCoeffB d ≠ 0 → 0 < S.LAtOne (S.congruentEvenCurve d)

/--
**Reference Gate `RG-GZK-MODULARITY-ANALYTIC-RANK-ZERO`** (`published`, Gross–Zagier 1986 +
Kolyvagin 1988/1990 + Breuil–Conrad–Diamond–Taylor 2001):
Any elliptic curve `E / ℚ` with `L(E, 1) > 0` has finite Mordell–Weil group `E(ℚ)` and trivial
divisible Tate–Shafarevich group (`ShaDivZero E`).
-/
def GZKModularityRankZeroStatement (S : SmoothCurveEtaleSetup) : Prop :=
  ∀ E : S.EllipticObj, 0 < S.LAtOne E → Finite (S.ellPtQ E) ∧ S.ShaDivZero E

/--
**Reference Gate `RG-STOLL-2007-THM-8-6-ERRATA-2017`** (`published-with-errata`, Stoll 2007 Thm 8.6
as corrected by the 2017 Errata):
1. Standard finite-descent / Brauer–Manin inclusion chain for smooth projective curves over `ℚ`.
2. If a smooth projective curve `C / ℚ` admits a nonconstant `ℚ`-morphism to an elliptic curve `E`
   with `Finite (ellPtQ E)` and `ShaDivZero E`, then `C(𝔸_ℚ)_•^{f-ab} = δ(C(ℚ))`.
-/
def Stoll2007Thm86Errata2017Statement (S : SmoothCurveEtaleSetup) : Prop :=
  (∀ C : S.CurveObj, Set.range (S.adelicDiag C) ⊆ S.etBr C) ∧
  (∀ C : S.CurveObj, S.etBr C ⊆ S.br C) ∧
  (∀ C : S.CurveObj, S.etBr C ⊆ S.fcov C) ∧
  (∀ C : S.CurveObj, S.fcov C ⊆ S.fsol C) ∧
  (∀ C : S.CurveObj, S.fsol C ⊆ S.fab C) ∧
  (∀ (C : S.CurveObj) (E : S.EllipticObj),
    S.NonConstToEll C E → Finite (S.ellPtQ E) → S.ShaDivZero E →
    S.fab C = Set.range (S.adelicDiag C))

/--
**Reference Gate `RG-STOLL-2007-PROP-5-17-ERRATA-2017`** (`published-with-errata`, Stoll 2007 Prop 5.17
as corrected by the 2017 Errata):
Finite-covariant and finite-solvable descent on `C_m` and `H` factors through the quadratic twists
`(D_q, π_q)` of the fixed étale double cover `D_1 → X`, indexed by nonzero rational representatives
`q : ℚ` normalized so that `IsSquare q → q = 1`.
-/
def Stoll2007Prop517Errata2017Statement (S : SmoothCurveEtaleSetup) : Prop :=
  (∀ (m : ℕ) (hm : 1 ≤ m) (P : S.adelicPt (S.cmCurve m hm)),
    P ∈ S.fcov (S.cmCurve m hm) →
      ∃ q : ℚ, q ≠ 0 ∧ (IsSquare q → q = 1) ∧
        P ∈ S.mapAdelicCoverCm m hm q '' S.fcov (S.dCoverCm m hm q)) ∧
  (∀ (m : ℕ) (hm : 1 ≤ m) (P : S.adelicPt (S.cmCurve m hm)),
    P ∈ S.fsol (S.cmCurve m hm) →
      ∃ q : ℚ, q ≠ 0 ∧ (IsSquare q → q = 1) ∧
        P ∈ S.mapAdelicCoverCm m hm q '' S.fsol (S.dCoverCm m hm q)) ∧
  (∀ P : S.adelicPt S.hCurve,
    P ∈ S.fcov S.hCurve →
      ∃ q : ℚ, q ≠ 0 ∧ (IsSquare q → q = 1) ∧
        P ∈ S.mapAdelicCoverH q '' S.fcov (S.dCoverH q)) ∧
  (∀ P : S.adelicPt S.hCurve,
    P ∈ S.fsol S.hCurve →
      ∃ q : ℚ, q ≠ 0 ∧ (IsSquare q → q = 1) ∧
        P ∈ S.mapAdelicCoverH q '' S.fsol (S.dCoverH q))

/--
**Reference Gate `RG-HARARI-STIX-2012-STIX-2015-SELMER`** (`published`, Harari–Stix 2012 Thm 2.1
and Remark 2.2(1), together with Stix 2015 Cor 5):
For a smooth projective curve `C / ℚ` of genus `≥ 2`, if `C(𝔸_ℚ)_•^{f-cov} = δ(C(ℚ))`, then the
point-to-Selmer-section map `C(ℚ) → Sec_Sel(C/ℚ)` for the full étale fundamental group is bijective.
-/
def HarariStixSelmerStatement (S : SmoothCurveEtaleSetup) : Prop :=
  ∀ C : S.CurveObj, 2 ≤ S.genus C → S.fcov C = Set.range (S.adelicDiag C) →
    Function.Bijective (S.selmerPointSec C)

/--
**Reference Gate `RG-ATLAS45-2026-PADIC-SECTION-THM-1-1`** (`preprint-unrefereed`, Atlas #45 /
`OpenAI2026PadicSection` Theorem 1.1):
For every smooth projective curve `C / ℚ` of genus `≥ 2` and every finite prime `p`, the local
`p`-adic section map `C(ℚ_p) → Sec(C_{ℚ_p})` is bijective.
This is the ONLY unrefereed preprint gate in the entire repository; it is strictly quarantined to
Tier 3 (`Cm_all_sections_bijective_refGated`, `H_all_sections_bijective_refGated`, and the general
`atlas45_global_criterion_over_Q_refGated`).
-/
def Atlas45PadicSectionStatement (S : SmoothCurveEtaleSetup) : Prop :=
  ∀ C : S.CurveObj, 2 ≤ S.genus C →
    ∀ p : PrimeNat, Function.Bijective (S.localPointSecQp C p)

end SectionQuarticReferenceStatements
