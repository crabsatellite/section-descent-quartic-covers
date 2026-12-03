# Verification Policy & Trust Contract

This repository adheres to Paper Infrastructure verification-receipt discipline (cited as SSRN Scholarly Paper 7237460, DOI `10.2139/ssrn.7237460`).

## Toolchain & Binary Locks

The fresh-kernel verifier `section-quartic-kernel-check.py` refuses to proceed unless every binary and dependency revision matches these pinned cryptographic identities:

* **Lean toolchain**: `leanprover/lean4:v4.34.1`
* **`lean.exe` SHA-256**: `fcc4a10077d5fdd575592cea5f2981c91cbd77c490c80bc74407908e57e8b87b`
* **`leanchecker.exe` SHA-256**: `1f18d5f13e24519bc7e21217500b45be36bc6bfde70229556c857e6ad066811f`
* **`mathlib` revision**: `d13f23b723b8a846827a245b89c10fc7d3f11612` (plus exact revisions of all 8 supporting packages in `lake-manifest.json`)
* **Compiler trust level**: `weakLeanArgs = ["--trust=0"]` and fresh replay via `leanchecker --fresh -v` into an isolated temporary build directory.

## Three Verification Policies

| Policy File | `receipt_id` | Trust Mode | Scope | Allowed Axioms |
| :--- | :--- | :--- | :--- | :--- |
| `section-quartic-counts-policy.json` | `section-quartic-counts` | `kernel-only` | `SectionQuarticCounts` (`counts5`, `counts7`, `counts11`) | `[]` (strictly zero axioms) |
| `section-quartic-kernel-policy.json` | `section-quartic-kernel` | `kernel-only` | 49 endpoints across `SectionQuartic`, `SectionQuarticModels`, `SectionQuarticTwistSieve`, `SectionQuarticJacobian`, plus Python rational/Laurent cross-check and zero-axiom check on `SectionQuarticReferenceStatements.lean` | `["propext", "Classical.choice", "Quot.sound"]` |
| `section-quartic-refgated-policy.json` | `section-quartic-reference-gated` | `deterministic-command` | All 7 active Reference Gates and strict per-tier axiom verification on all 12 endpoints in `SectionQuarticReferenceGate` | Exact per-tier sets enforced in `TIER_EXPECTED_AXIOMS` |

## Execution Lease & Receipt Protocol

1. Receipts bind `git HEAD`, the exact input file SHA-256 inventory (`input_globs`), command `argv`, required/forbidden output tokens, toolchain SHA-256s, and the local HMAC-SHA-256 signer key.
2. Signed receipt JSON files and `.lock` leases are gitignored (`section-quartic-*-receipt.json*`) so local receipt generation leaves `git status --short` clean.
3. Read-only inspection validates receipts with `verify_verification_receipt` without executing external processes.
4. Generating or refreshing a receipt uses `run_or_reuse_verification`, which acquires an exclusive `.lock` lease checked by `section-quartic-kernel-check.py` (`lease["pid"] == os.getppid()` and `lease["receipt_id"] == policy["receipt_id"]`).
5. Every file in `section-quartic-reference-gates.json` and `section-quartic-reference-gate-evidence.json` locks `SectionQuarticReferenceStatements.lean` by exact SHA-256 (`66ab23a06f524c0c3ba379a552d8f411f8379bb7699da7cfe840636e56e2c64e`).
