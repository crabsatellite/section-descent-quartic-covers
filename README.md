<!-- AUTOGEN:research-state START -->
## Current research status / 当前研究状态

Generated from the strategy registry. This block is authoritative for current
state; dated project notes and receipts below retain their historical scope.

- `section-descent-quartic-covers`: current research stage **working-paper**; formalization progress **partial**; public edition **not-public**; SSRN **not-recorded** (—).

See `RESEARCH_STATUS.json` for identifiers and next actions. Do not edit this block.
<!-- AUTOGEN:research-state END -->

# Finite Descent and Global Sections on Hyperelliptic Curves with Quartic Double Covers

Preprint and Lean 4 formalization by Alex Chengyu Li studying finite descent obstructions, Selmer sections, and continuous global Galois sections on an infinite hyperelliptic family $C_m$ ($m \ge 1$) of genus $m + 3$ and a $\mathbb{Q}$-simple, positive-rank genus-$2$ companion $H$:

$$
C_m : y^2 = \bigl(1 + x^{2m}(x^4 + 1)\bigr)(x^4 + 1) \qquad (m \ge 1),
$$

$$
H : y^2 = (x^2 + 2x + 2)(x^4 + 1) = x^6 + 2x^5 + 2x^4 + x^2 + 2x + 2.
$$

Extending the double-cover strategy of Flynn (2000), Poonen (2017), and Stoll (2007, 2015, with 2017 errata) beyond individual curves, we prove two arithmetic results. First, a uniform local sieve over $\mathbb{R}$ and all finite primes $p$ eliminates every nontrivial twist $d \neq 1$ simultaneously for all $m \ge 1$, pinning down the four-point finite-descent locus $C_m(\mathbb{A}_{\mathbb{Q}})_\bullet^{\mathrm{f\text{-}cov}} = C_m(\mathbb{A}_{\mathbb{Q}})_\bullet^{\mathrm{f\text{-}sol}} = \delta(C_m(\mathbb{Q}))$ through the single untwisted cover $D_1$ mapping onto $B : v^2 = x^4 + 1 \cong E : Y^2 = X^3 - 4X$. Second, the same mechanism determines the two-point finite-descent locus $\delta(H(\mathbb{Q}))$ on $H$ even though $\operatorname{Jac}(H)$ is $\mathbb{Q}$-simple of positive Mordell–Weil rank, demonstrating that passing to an unramified cover cannot be replaced by searching directly for a rank-zero abelian quotient.

[Read the paper (PDF)](Finite-Descent-and-Global-Sections-on-Quartic-Double-Covers.pdf) · [LaTeX source](paper.tex) · [Verification policy](VERIFICATION_POLICY.md) · [Boundary report](BOUNDARY_REPORT.md)

## Paper and Theorem Summary

We separate every claim explicitly by its upstream inputs:

- **Rational points (`Theorem 1.1(a)`, unconditional):** $C_m(\mathbb{Q}) = \{(0,1),(0,-1),\infty_+,\infty_-\}$ ($m \ge 1$) and $H(\mathbb{Q}) = \{\infty_+,\infty_-\}$, proved via classical Fermat infinite descent and the uniform local twist sieve (`Proposition 3.1`).
- **Finite descent (`Theorem 1.1(b)`, published + 2017 errata):** $X(\mathbb{A}_{\mathbb{Q}})_\bullet^{\mathrm{f\text{-}cov}} = X(\mathbb{A}_{\mathbb{Q}})_\bullet^{\mathrm{f\text{-}sol}} = \delta(X(\mathbb{Q}))$ for $X = C_m$ ($m \ge 1$) and $X = H$, via Tunnell (1983), Gross–Zagier–Kolyvagin, and Stoll (2007, incorporating his 2017 errata).
- **Selmer sections (`Theorem 1.1(c)`, published + 2017 errata):** $\kappa_X : X(\mathbb{Q}) \xrightarrow{\sim} \operatorname{Sec}_{\mathrm{Sel}}(X/\mathbb{Q})$ is bijective, combining part (b) with Harari–Stix (2012), the real section theorem, and Stix's finite-support theorem (2015).
- **$\mathbb{Q}$-simplicity and positive rank of $\operatorname{Jac}(H)$ (`Theorem 1.2`, unconditional):** Finite-field point counts over $\mathbb{F}_p, \mathbb{F}_{p^2}$ ($p = 5, 7, 11$), mod-$3$ irreducibility of $P_7(T)$, and a degree-$4$ $t$-adic Laurent expansion show $\operatorname{Jac}(H)$ is $\mathbb{Q}$-simple with $\operatorname{rank}\operatorname{Jac}(H)(\mathbb{Q}) \ge 1$, so every $\mathbb{Q}$-morphism $H \to A$ to an abelian variety with $A(\mathbb{Q})$ finite is constant.
- **All continuous global sections (`Theorem 1.3`, conditional on local $p$-adic preprint):** Assuming Theorem 1.1 of OpenAI's October 6, 2026 preprint *The $p$-adic section conjecture*, every continuous global section on $C_m$ ($m \ge 1$) or $H$ is Selmer and arises from a unique point in $X(\mathbb{Q})$.
- **Prior curve records:** Up to $x \mapsto -x$, $H$ appears in Bruin–Stoll (2008) (`AllCurves.m` line 128058; `Solvable.m` line 43516 `Inf`), and $D_1 \to H$ together with $E : Y^2 = X^3 - 4X$ appears in van Bommel–Maistret–Shi–Sutherland (2026) (`hyp_prym_output.txt.gz` lines 20842–20843).

## Lean 4 Formalization & Theorem Correspondence

The Lean 4 formalization targets **Lean `v4.34.1`** and **Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`**, built under `--trust=0` and replayed with `leanchecker --fresh -v`:

| Paper Result | Verification Tier | Lean Module(s) & Key Endpoints |
| :--- | :--- | :--- |
| Point counts mod 5, 7, 11 | **Zero-Axiom Kernel** (`[]`) | `SectionQuarticCounts`: `counts5`, `counts7`, `counts11` |
| Coordinate models and rational points on $C_m, H, D_1, B, E$, fixed-point-free involution, Prym $g=3$ identity | **Kernel-Only** (`[propext, Classical.choice, Quot.sound]`) | `SectionQuartic` (`affine_points`), `SectionQuarticModels` (`Cm_rational_points`, `H_rational_points`, `D1_Cm_rational_points`, `D1_H_rational_points`, `B_rational_points`, `E_rational_points`, `prym_to_D1_H`) |
| `Proposition 3.1`: everywhere locally solvable twists $D_q$ reduce to $\mathrm{IsSquare}(q)$ and empty non-square adelic spaces | **Kernel-Only** (`[propext, Classical.choice, Quot.sound]`) | `SectionQuarticTwistSieve` (`Cm_twist_everywhere_locally_solvable_iff_isSquare`, `H_twist_everywhere_locally_solvable_iff_isSquare`, `CoverAdelicCm_empty_of_not_isSquare`, `CoverAdelicH_empty_of_not_isSquare`) |
| `Theorem 1.2` arithmetic ingredients and Tunnell coefficient indicator model at $1$ | **Kernel-Only** (`[propext, Classical.choice, Quot.sound]`) | `SectionQuarticJacobian` (`tunnell_b1_ne_zero`, `P7_irreducible_rat`, `P7_no_int_quadratic_factorization`, `torsion_order_dvd_four`, `laurent_sqrt_congruence`, `laurent_det_eq`, `no_order_four_laurent_obstruction`) |
| `Theorem 1.1(b)`: Finite / solvable descent equalities $X(\mathbb{A}_{\mathbb{Q}})_\bullet^{\mathrm{f\text{-}cov}} = X(\mathbb{A}_{\mathbb{Q}})_\bullet^{\mathrm{f\text{-}sol}} = \delta(X(\mathbb{Q}))$ | **Reference-Gated (Published + 2017 Errata ONLY)** | `SectionQuarticReferenceGate` (`E2_analytic_rank_zero_sha_finite_refGated`, `D1_Cm_descent_eq_rational_refGated`, `D1_H_descent_eq_rational_refGated`, `Cm_finite_descent_fsol_refGated`, `Cm_finite_descent_fcov_refGated`, `H_finite_descent_fsol_refGated`, `H_finite_descent_fcov_refGated`) |
| `Theorem 1.1(c)`: $\operatorname{Sec}_{\mathrm{Sel}}(X/\mathbb{Q}) \simeq X(\mathbb{Q})$ | **Reference-Gated (Published + 2017 Errata ONLY)** | `SectionQuarticReferenceGate` (`Cm_selmer_sections_bijective_refGated`, `H_selmer_sections_bijective_refGated`) |
| `Theorem 1.3`: Modeled continuous-section bijection, corresponding to the implication of the preprint's Thm. 8.2 over $\mathbb{Q}$ | **Reference-Gated (+ Unrefereed Preprint Gate)** | `SectionQuarticReferenceGate` (`atlas45_global_criterion_over_Q_refGated`, `Cm_all_sections_bijective_refGated`, `H_all_sections_bijective_refGated`) |

The reference-gated endpoints use the axiomatically supplied `SmoothCurveEtaleSetup` for the abstract curves, morphisms, descent spaces, and section maps. The paper gives the scheme-theoretic construction, computes the actual $b(1)$, and deduces finiteness of the actual $\Sha(E/\mathbb Q)$. In Lean, the analogous elliptic endpoint returns finiteness of the modeled elliptic points and the predicate `ShaDivZero`. The localization-image equality in the preprint's Prop. 8.1 lies outside the formal interface.

## Epistemic Boundary & Unrefereed Preprint Quarantine

* **Zero preprint dependence for rational points, twist sieves, Jacobian simplicity/rank, finite descent, and Selmer sections.**
  None of `SectionQuartic*` (Kernel-Only) nor the Theorem 1.1 descent / Selmer endpoints (`Cm_finite_descent_*`, `H_finite_descent_*`, `Cm_selmer_sections_bijective_refGated`, `H_selmer_sections_bijective_refGated`) depend on any unrefereed preprint.
* **Stoll 2007 + 2017 Errata.** Finite-descent external dependencies explicitly incorporate Stoll's 2017 errata (`RG-STOLL-2007-THM-8-6-ERRATA-2017`, `RG-STOLL-2007-PROP-5-17-ERRATA-2017`).
* **Unrefereed Preprint Isolation.** Gate `RG-ATLAS45-2026-PADIC-SECTION-THM-1-1` (`OpenAI2026PadicSection`, October 6, 2026 preprint) is an unrefereed preprint; it is strictly quarantined to Tier 3 (`atlas45_global_criterion_over_Q_refGated`, `Cm_all_sections_bijective_refGated`, `H_all_sections_bijective_refGated`).

## Replay & Verification

Toolchain and dependency pins are fixed in [`lean-toolchain`](lean-toolchain) (`leanprover/lean4:v4.34.1`) and [`lake-manifest.json`](lake-manifest.json) (`mathlib` commit `d13f23b723b8a846827a245b89c10fc7d3f11612`), built under `--trust=0` and replayed with `leanchecker --fresh -v`.

Verification receipts follow the Proof Engine Infrastructure verification-receipt protocol (cited as SSRN Scholarly Paper 7237460, DOI `10.2139/ssrn.7237460`) across three policies:

1. [`section-quartic-counts-policy.json`](section-quartic-counts-policy.json) (`counts-zero-axiom`, 3 endpoints, `[]`)
2. [`section-quartic-kernel-policy.json`](section-quartic-kernel-policy.json) (`kernel-only`, 49 endpoints)
3. [`section-quartic-refgated-policy.json`](section-quartic-refgated-policy.json) (`reference-gated`, 7 gates across Tiers 2, 2b, 3)

Quick local build and arithmetic cross-check:

```bash
lake build
python -B section-quartic-check.py
```

See [`VERIFICATION_POLICY.md`](VERIFICATION_POLICY.md) and [`BOUNDARY_REPORT.md`](BOUNDARY_REPORT.md) for the exact trust contract and per-theorem axiom matrix.

## License and Citation

* **Lean formalization and verification scripts:** [MIT License](LICENSE).
* **Manuscript (`paper.tex`, `Finite-Descent-and-Global-Sections-on-Quartic-Double-Covers.pdf`):** Creative Commons Attribution 4.0 International (CC BY 4.0).
* **Citation metadata:** See [`CITATION.cff`](CITATION.cff).

Alex Chengyu Li. *Finite Descent and Global Sections on Hyperelliptic Curves with Quartic Double Covers*. December 2026.
