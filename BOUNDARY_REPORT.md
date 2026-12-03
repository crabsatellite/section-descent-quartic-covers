# Boundary Report: Kernel-Only Core vs. Reference-Gated Tiers

This document records the exact boundary between kernel-proved mathematics, published external literature (with errata explicitly accounted for), and the single unrefereed preprint gate.

## 1. Zero-Axiom & Kernel-Only Core (Unconditional)

All results in this tier depend on **no external axioms** whatsoever (`[]` for `SectionQuarticCounts`; at most `[propext, Classical.choice, Quot.sound]` for the remaining modules):

* **`SectionQuarticCounts.lean`**: Zero-axiom finite-field point counts `(6, 30)`, `(12, 54)`, `(12, 142)` on $H$ over $\mathbb{F}_p, \mathbb{F}_{p^2}$ for $p \in \{5, 7, 11\}$.
* **`SectionQuartic.lean`**: Affine primitive divisibility identity and complete affine rational point classification on $y^2 = (1 + x^{2m}(x^4 + 1))(x^4 + 1)$.
* **`SectionQuarticModels.lean`**:
  * Bézout coprimality `bezout_f_g`, squarefreeness of $f_m$ over $\mathbb{C}$ (`fPoly_no_multiple_complex_root`), and infinity-chart identities (`infinity_chart_Cm`, `infinity_chart_H`).
  * Coordinate projections $\pi_d$ on the models of $D_d$ and $X$, fixed-point-free involution in characteristic $\neq 2$ for $d\neq 0$, twist rescaling (`rescaleCover_*`), and fiber-lift equivalence (`fiber_lift_Cm`, `fiber_lift_H`).
  * Complete rational point sets of the coordinate models: $C_m(\mathbb{Q}) = \{(0,1),(0,-1),\infty_+,\infty_-\}$, $H(\mathbb{Q}) = \{\infty_+,\infty_-\}$, $\#D_1(C_m)(\mathbb{Q})=8$, $\#D_1(H)(\mathbb{Q})=4$, $B(\mathbb{Q}) = \{(0,1),(0,-1),\infty_+,\infty_-\}$, and $E(\mathbb{Q}) = \{O,(0,0),(2,0),(-2,0)\}$. Lean verifies the coordinate map from $B$ to $E$ and its nonconstancy on those points.
  * Concrete genus-$3$ Prym double-cover identity (`prym_sextic_octic_identity`, `prym_to_D1_H`, `prym_involution`).
* **`SectionQuarticTwistSieve.lean`** (**Proposition 3.1**):
  * Real obstruction eliminating $d < 0$ (`Dd_Cm_real_pos`, `Dd_H_real_pos`).
  * Odd-prime $p$-adic obstruction for primes dividing the squarefree part of $d$ (`Dd_Cm_padic_empty_of_prime_dvd_sqfree`, `Dd_H_padic_empty_of_prime_dvd_sqfree`).
  * $2$-adic obstruction for $d = -1$ (`Dd_Cm_2adic_neg_one_empty`, `Dd_H_2adic_neg_one_empty`) and mod-$9$ unit non-square witness (`H_mod9_nonsquare_unit_witness`).
  * Complete twist sieve characterizing everywhere locally solvable twists $D_q$ by `IsSquare q`, plus modified adelic models `ModifiedAdelic*` and proof that `¬ IsSquare q → IsEmpty (ModifiedAdelicCover* q)` (`CoverAdelicCm_empty_of_not_isSquare`, `CoverAdelicH_empty_of_not_isSquare`).
* **`SectionQuarticJacobian.lean`** (arithmetic ingredients for **Theorem 1.2** and **Lemma 4.1(c)**):
  * The indicator model `tunnellCoeffB` takes the value $1$ at $1$ and has a separate low-exponent check. The manuscript evaluates the actual $q$-series coefficient.
  * Frobenius characteristic polynomials `P5`, `P7`, `P11` from zero-axiom point counts (`weilPoly_*_from_counts`).
  * Mod-$3$ cyclotomic irreducibility of $P_7 \equiv \Phi_5 \pmod 3$ and irreducibility over $\mathbb{Z}$ and $\mathbb{Q}$ (`P7_irreducible_rat`). The manuscript uses Frobenius and reduction of Jacobians to deduce $\mathbb{Q}$-simplicity and positive rank.
  * Torsion order bound $\gcd(28, 92, 132) = 4$ (`torsion_order_dvd_four`), degree-7 Laurent square-root congruence (`laurent_sqrt_congruence`), and nonvanishing determinant `11/128` excluding order-$4$ torsion pairs (`no_order_four_laurent_obstruction`).
* **`SectionQuarticReferenceStatements.lean`**: Declares **zero** `axiom`s; contains only `SmoothCurveEtaleSetup : Type 1` and the 6 `Prop` interface definitions.

## 2. Reference Gate Inventory & Epistemic Tiers

All seven external assumptions are declared in `SectionQuarticReferenceGate.lean`. The axiom `rg_poonen_stoll_double_cover_setup` supplies an abstract interface, including point-set and adelic equivalences, the nonconstant map to $E$, and characterization of Selmer sections by finite local sections. Poonen and Stoll supply background for the geometric and descent constructions. The paper proves the actual smooth and étale models and uses the real section theorem.

| Gate ID | Classification | `bib_key` | Source SHA-256 & Size |
| :--- | :--- | :--- | :--- |
| `RG-POONEN-STOLL-HYPERELLIPTIC-DOUBLE-COVER` | Abstract setup with published background | `Poonen2017` | `42e92ce4...` (`2396833` B) |
| `RG-TUNNELL-1983-THM-EVEN` | Published | `Tunnell1983` | `739a6f24...` (`3089159` B) |
| `RG-GZK-MODULARITY-ANALYTIC-RANK-ZERO` | Published | `GrossZagier1986`, `Kolyvagin1989`, `BumpFriedbergHoffstein1990` | Combined consequence documented in Bump–Friedberg–Hoffstein §0, `d50ad2f1...` (`4760247` B); Kolyvagin's underlying finiteness result, `3b94b94d...` (`1214372` B) |
| `RG-STOLL-2007-THM-8-6-ERRATA-2017` | Published + 2017 Errata | `Stoll2007` | `e132164c...` (`1223952` B) + `db2d0272...` (`178263` B) |
| `RG-STOLL-2007-PROP-5-17-ERRATA-2017` | Published + 2017 Errata | `Stoll2007` | same Stoll 2007 + 2017 Errata pair |
| `RG-HARARI-STIX-2012-STIX-2015-SELMER` | Published | `HarariStix2012`, `Stix2015` | `0a1cfac4...` (`624132` B) + `30e54368...` (`290643` B) |
| `RG-ATLAS45-2026-PADIC-SECTION-THM-1-1` | **Unrefereed Preprint** | `OpenAI2026PadicSection` | `f3c8d6f7...` (`491950` B, 24 pp.) |

## 3. Strict Per-Endpoint Axiom Matrix (`SectionQuarticReferenceGate`)

| Tier | Endpoint | Published + Errata Gates Used | `RG-HARARI-STIX...` | `RG-ATLAS45...` (Preprint) |
| :--- | :--- | :--- | :--- | :--- |
| **Tier 2** | `E2_analytic_rank_zero_sha_finite_refGated` | `Setup`, `Tunnell1983`, `GZK` | **Absent** | **Absent** |
| **Tier 2** | `D1_Cm_descent_eq_rational_refGated`, `D1_H_descent_eq_rational_refGated` | `Setup`, `Tunnell1983`, `GZK`, `StollThm8.6Errata` | **Absent** | **Absent** |
| **Tier 2** | `Cm_finite_descent_fsol_refGated`, `Cm_finite_descent_fcov_refGated`, `H_finite_descent_fsol_refGated`, `H_finite_descent_fcov_refGated` | `Setup`, `Tunnell1983`, `GZK`, `StollThm8.6Errata`, `StollProp5.17Errata` | **Absent** | **Absent** |
| **Tier 2b** | `Cm_selmer_sections_bijective_refGated`, `H_selmer_sections_bijective_refGated` | `Setup`, `Tunnell1983`, `GZK`, `StollThm8.6Errata`, `StollProp5.17Errata` | **Present** | **Absent** |
| **Tier 3** | `atlas45_global_criterion_over_Q_refGated` | `Setup` | **Present** | **Present** |
| **Tier 3** | `Cm_all_sections_bijective_refGated`, `H_all_sections_bijective_refGated` | `Setup`, `Tunnell1983`, `GZK`, `StollThm8.6Errata`, `StollProp5.17Errata` | **Present** | **Present** |

The endpoint named `E2_analytic_rank_zero_sha_finite_refGated` proves finiteness of the modeled elliptic point type and the abstract predicate `ShaDivZero`. Finiteness of the actual Tate–Shafarevich group is given in the manuscript.

### Preprint Quarantine Notice (`RG-ATLAS45-2026-PADIC-SECTION-THM-1-1`)

`OpenAI2026PadicSection` (October 6, 2026) is an unrefereed preprint (`openai/math @ 3344da59991ed94f9ba711217b29c1d760badfa6`). Only `atlas45_global_criterion_over_Q_refGated`, `Cm_all_sections_bijective_refGated`, and `H_all_sections_bijective_refGated` (Tier 3) depend on it. With the finite-cover equality as a premise, the general endpoint proves that each modeled global section is Selmer and that the modeled point-section map is bijective, using the setup, the Selmer gate, and the preprint's Theorem 1.1. This corresponds to the implication of Theorem 8.2 over $\mathbb{Q}$. The actual localization-image equality of Proposition 8.1 lies outside the formal model. The Selmer endpoint concerns the full étale fundamental group in the manuscript.
