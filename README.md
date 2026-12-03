# Finite Descent and Global Sections on Hyperelliptic Curves with Quartic Double Covers

Lean 4.34.1 formalization, local twist sieve, Jacobian arithmetic verification, and Paper Infrastructure attestation bundle for the paper:

> **Finite Descent and Global Sections on Hyperelliptic Curves with Quartic Double Covers** (`paper.tex`, `Finite-Descent-and-Global-Sections-on-Quartic-Double-Covers.pdf`)

## Overview & Theorem Correspondence

We formalize the arithmetic of the infinite genus-$m+3$ hyperelliptic family
$$C_m : y^2 = (1 + x^{2m}(x^4 + 1))(x^4 + 1) \quad (m \ge 1),$$
together with the genus-$2$ sextic companion
$$H : y^2 = (x^2 + 2x + 2)(x^4 + 1) = x^6 + 2x^5 + 2x^4 + x^2 + 2x + 2,$$
their étale double covers $D_d$ and auxiliary quotient curves $B : v^2 = x^4 + 1$ and $E : Y^2 = X^3 - 4X$.

| Paper Result | Verification Tier | Lean Module(s) & Key Endpoints |
| :--- | :--- | :--- |
| Point counts mod 5, 7, 11 | **Zero-Axiom Kernel** (`[]`) | `SectionQuarticCounts`: `counts5`, `counts7`, `counts11` |
| Rational points on $C_m, H, D_1, B, E$, smooth models, deck involution, Prym $g=3$ identity | **Kernel-Only** (`[propext, Classical.choice, Quot.sound]`) | `SectionQuartic` (`affine_points`), `SectionQuarticModels` (`Cm_rational_points`, `H_rational_points`, `D1_Cm_rational_points`, `D1_H_rational_points`, `B_rational_points`, `E_rational_points`, `prym_to_D1_H`) |
| Proposition 3.1: everywhere locally solvable twists $D_q$ reduce to $\mathrm{IsSquare}(q)$ and empty non-square adelic spaces | **Kernel-Only** (`[propext, Classical.choice, Quot.sound]`) | `SectionQuarticTwistSieve` (`Cm_twist_everywhere_locally_solvable_iff_isSquare`, `H_twist_everywhere_locally_solvable_iff_isSquare`, `CoverAdelicCm_empty_of_not_isSquare`, `CoverAdelicH_empty_of_not_isSquare`) |
| Theorem 1.2 arithmetic ingredients & $b(1)=1\neq 0$ | **Kernel-Only** (`[propext, Classical.choice, Quot.sound]`) | `SectionQuarticJacobian` (`tunnell_b1_ne_zero`, `P7_irreducible_rat`, `P7_no_int_quadratic_factorization`, `torsion_order_dvd_four`, `laurent_sqrt_congruence`, `laurent_det_eq`, `no_order_four_laurent_obstruction`) |
| Theorem 1.1: Finite / solvable descent equalities $X(\mathbb{A}_{\mathbb{Q}})_\bullet^{\mathrm{f\text{-}cov}} = X(\mathbb{A}_{\mathbb{Q}})_\bullet^{\mathrm{f\text{-}sol}} = \delta(X(\mathbb{Q}))$ | **Reference-Gated (Published + 2017 Errata ONLY)** | `SectionQuarticReferenceGate` (`E2_analytic_rank_zero_sha_finite_refGated`, `D1_Cm_descent_eq_rational_refGated`, `D1_H_descent_eq_rational_refGated`, `Cm_finite_descent_fsol_refGated`, `Cm_finite_descent_fcov_refGated`, `H_finite_descent_fsol_refGated`, `H_finite_descent_fcov_refGated`) |
| Theorem 1.1: $\operatorname{Sec}_{\mathrm{Sel}}(X/\mathbb{Q}) \simeq X(\mathbb{Q})$ | **Reference-Gated (Published + 2017 Errata ONLY)** | `SectionQuarticReferenceGate` (`Cm_selmer_sections_bijective_refGated`, `H_selmer_sections_bijective_refGated`) |
| Theorem 1.3: All continuous sections $\operatorname{Sec}(X/\mathbb{Q}) \simeq X(\mathbb{Q})$ (including Atlas #45 Prop 8.1 & Thm 8.2 over $\mathbb{Q}$ proved inside Lean) | **Reference-Gated (+ Unrefereed Preprint Gate)** | `SectionQuarticReferenceGate` (`atlas45_global_criterion_over_Q_refGated`, `Cm_all_sections_bijective_refGated`, `H_all_sections_bijective_refGated`) |

## Epistemic Boundary & Unrefereed Preprint Quarantine

* **Zero preprint dependence for rational points, twist sieves, Jacobian simplicity/rank, finite descent, and Selmer sections.**
  None of `SectionQuartic*` (Kernel-Only) nor the Theorem 1.1 descent / Selmer endpoints (`Cm_finite_descent_*`, `H_finite_descent_*`, `Cm_selmer_sections_bijective_refGated`, `H_selmer_sections_bijective_refGated`) depend on any unrefereed preprint.
* **Stoll 2007 + 2017 Errata.** Finite-descent external dependencies explicitly incorporate Stoll's 2017 errata (`RG-STOLL-2007-THM-8-6-ERRATA-2017`, `RG-STOLL-2007-PROP-5-17-ERRATA-2017`).
* **Unrefereed Preprint Isolation.** Gate `RG-ATLAS45-2026-PADIC-SECTION-THM-1-1` (`OpenAI2026PadicSection`, October 6, 2026 preprint) is an unrefereed preprint; it is strictly quarantined to Tier 3 (`atlas45_global_criterion_over_Q_refGated`, `Cm_all_sections_bijective_refGated`, `H_all_sections_bijective_refGated`).

## Replay & Verification

Toolchain and dependency pins are fixed in `lean-toolchain` (`leanprover/lean4:v4.34.1`) and `lake-manifest.json` (`mathlib` commit `d13f23b723b8a846827a245b89c10fc7d3f11612`), built under `--trust=0` and replayed with `leanchecker --fresh -v`.

Verification receipts are managed by Paper Infrastructure (cited via SSRN Scholarly Paper 7237460, DOI `10.2139/ssrn.7237460`):

* Read-only validation of an existing receipt:
  `verify_verification_receipt(project_root, policy_relpath)`
* Leased execution or validated reuse across the three policies:
  1. `section-quartic-counts-policy.json` (`counts-zero-axiom`)
  2. `section-quartic-kernel-policy.json` (`kernel-only`, 49 endpoints)
  3. `section-quartic-refgated-policy.json` (`reference-gated`, 7 gates across Tiers 2, 2b, 3)

Quick local Lean build:

```bash
lake build
python -B section-quartic-check.py
```

See [`VERIFICATION_POLICY.md`](VERIFICATION_POLICY.md) and [`BOUNDARY_REPORT.md`](BOUNDARY_REPORT.md) for the exact trust contract and per-theorem axiom matrix.
