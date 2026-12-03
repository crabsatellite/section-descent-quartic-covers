"""Replay quartic-double-cover Lean endpoints from source and run `leanchecker --fresh`."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


PROJECT = Path(__file__).resolve().parent
TOOLCHAIN_DIR = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.34.1"
LEAN_EXE_SHA256 = "fcc4a10077d5fdd575592cea5f2981c91cbd77c490c80bc74407908e57e8b87b"
LEANCHECKER_EXE_SHA256 = "1f18d5f13e24519bc7e21217500b45be36bc6bfde70229556c857e6ad066811f"
MATHLIB_REVISION = "d13f23b723b8a846827a245b89c10fc7d3f11612"

COUNTS_MODULES = ("SectionQuarticCounts",)
COUNTS_CHECK_ROOTS = ("SectionQuarticCounts",)

KERNEL_ONLY_MODULES = (
    "SectionQuarticCounts",
    "SectionQuartic",
    "SectionQuarticModels",
    "SectionQuarticTwistSieve",
    "SectionQuarticJacobian",
    "SectionQuarticReferenceStatements",
)
KERNEL_ONLY_CHECK_ROOTS = (
    "SectionQuartic",
    "SectionQuarticModels",
    "SectionQuarticTwistSieve",
    "SectionQuarticJacobian",
    "SectionQuarticReferenceStatements",
)

REFGATED_MODULES = KERNEL_ONLY_MODULES + ("SectionQuarticReferenceGate",)
REFGATED_CHECK_ROOTS = ("SectionQuarticReferenceGate",)

STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

AX_SETUP = "SectionQuarticReferenceGate.rg_poonen_stoll_double_cover_setup"
AX_TUNNELL = "SectionQuarticReferenceGate.rg_tunnell_1983_even"
AX_GZK = "SectionQuarticReferenceGate.rg_gzk_modularity_rank0"
AX_STOLL_8_6 = "SectionQuarticReferenceGate.rg_stoll_2007_thm_8_6_errata_2017"
AX_STOLL_5_17 = "SectionQuarticReferenceGate.rg_stoll_2007_prop_5_17_errata_2017"
AX_SELMER = "SectionQuarticReferenceGate.rg_harari_stix_2012_stix_2015_selmer"
AX_ATLAS45 = "SectionQuarticReferenceGate.rg_atlas45_2026_padic_section_thm_1_1"

TIER_EXPECTED_AXIOMS = {
    "SectionQuarticReferenceGate.E2_analytic_rank_zero_sha_finite_refGated": STANDARD_AXIOMS | {
        AX_SETUP, AX_TUNNELL, AX_GZK
    },
    "SectionQuarticReferenceGate.D1_Cm_descent_eq_rational_refGated": STANDARD_AXIOMS | {
        AX_SETUP, AX_TUNNELL, AX_GZK, AX_STOLL_8_6
    },
    "SectionQuarticReferenceGate.D1_H_descent_eq_rational_refGated": STANDARD_AXIOMS | {
        AX_SETUP, AX_TUNNELL, AX_GZK, AX_STOLL_8_6
    },
    "SectionQuarticReferenceGate.Cm_finite_descent_fsol_refGated": STANDARD_AXIOMS | {
        AX_SETUP, AX_TUNNELL, AX_GZK, AX_STOLL_8_6, AX_STOLL_5_17
    },
    "SectionQuarticReferenceGate.Cm_finite_descent_fcov_refGated": STANDARD_AXIOMS | {
        AX_SETUP, AX_TUNNELL, AX_GZK, AX_STOLL_8_6, AX_STOLL_5_17
    },
    "SectionQuarticReferenceGate.H_finite_descent_fsol_refGated": STANDARD_AXIOMS | {
        AX_SETUP, AX_TUNNELL, AX_GZK, AX_STOLL_8_6, AX_STOLL_5_17
    },
    "SectionQuarticReferenceGate.H_finite_descent_fcov_refGated": STANDARD_AXIOMS | {
        AX_SETUP, AX_TUNNELL, AX_GZK, AX_STOLL_8_6, AX_STOLL_5_17
    },
    "SectionQuarticReferenceGate.Cm_selmer_sections_bijective_refGated": STANDARD_AXIOMS | {
        AX_SETUP, AX_TUNNELL, AX_GZK, AX_STOLL_8_6, AX_STOLL_5_17, AX_SELMER
    },
    "SectionQuarticReferenceGate.H_selmer_sections_bijective_refGated": STANDARD_AXIOMS | {
        AX_SETUP, AX_TUNNELL, AX_GZK, AX_STOLL_8_6, AX_STOLL_5_17, AX_SELMER
    },
    "SectionQuarticReferenceGate.atlas45_global_criterion_over_Q_refGated": STANDARD_AXIOMS | {
        AX_SETUP, AX_SELMER, AX_ATLAS45
    },
    "SectionQuarticReferenceGate.Cm_all_sections_bijective_refGated": STANDARD_AXIOMS | {
        AX_SETUP, AX_TUNNELL, AX_GZK, AX_STOLL_8_6, AX_STOLL_5_17, AX_SELMER, AX_ATLAS45
    },
    "SectionQuarticReferenceGate.H_all_sections_bijective_refGated": STANDARD_AXIOMS | {
        AX_SETUP, AX_TUNNELL, AX_GZK, AX_STOLL_8_6, AX_STOLL_5_17, AX_SELMER, AX_ATLAS45
    },
}

EXPECTED_GATE_DECLS = {
    "RG-POONEN-STOLL-HYPERELLIPTIC-DOUBLE-COVER": AX_SETUP,
    "RG-TUNNELL-1983-THM-EVEN": AX_TUNNELL,
    "RG-GZK-MODULARITY-ANALYTIC-RANK-ZERO": AX_GZK,
    "RG-STOLL-2007-THM-8-6-ERRATA-2017": AX_STOLL_8_6,
    "RG-STOLL-2007-PROP-5-17-ERRATA-2017": AX_STOLL_5_17,
    "RG-HARARI-STIX-2012-STIX-2015-SELMER": AX_SELMER,
    "RG-ATLAS45-2026-PADIC-SECTION-THM-1-1": AX_ATLAS45,
}


def sha256_file(path: Path) -> str:
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def require_sha256(path: Path, expected: str) -> None:
    if sha256_file(path) != expected:
        raise RuntimeError(f"SHA-256 mismatch for {path}")


def git_head(repository: Path) -> str:
    return subprocess.check_output(
        ["git", "-C", str(repository), "rev-parse", "HEAD"], text=True
    ).strip()


def verify_environment(build_dir: Path) -> tuple[Path, Path, dict[str, str]]:
    lean_bin = TOOLCHAIN_DIR / "bin"
    lean = lean_bin / "lean.exe"
    checker = lean_bin / "leanchecker.exe"
    require_sha256(lean, LEAN_EXE_SHA256)
    require_sha256(checker, LEANCHECKER_EXE_SHA256)

    manifest_path = PROJECT / "lake-manifest.json"
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    packages_dir = PROJECT / manifest.get("packagesDir", ".lake/packages")
    cache_rel = Path(".lake", "build", "lib", "lean")

    mathlib_seen = False
    search_paths = [build_dir]
    for package in manifest["packages"]:
        name = package["name"]
        rev = package["rev"]
        directory = packages_dir / name
        if git_head(directory) != rev:
            raise RuntimeError(f"dependency checkout revision changed for {name}")
        if name == "mathlib":
            if rev != MATHLIB_REVISION:
                raise RuntimeError(f"mathlib revision {rev} != expected {MATHLIB_REVISION}")
            mathlib_seen = True
        if (directory / cache_rel).is_dir():
            search_paths.append(directory / cache_rel)
    if not mathlib_seen:
        raise RuntimeError("mathlib entry missing from lake-manifest.json")

    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(map(str, search_paths))
    env["LEAN_SYSROOT"] = str(TOOLCHAIN_DIR)
    env["PATH"] = f"{lean_bin}{os.pathsep}{env.get('PATH', '')}"
    return lean, checker, env


def check_lease(policy_filename: str) -> dict:
    policy = json.loads((PROJECT / policy_filename).read_text(encoding="utf-8"))
    receipt_path = PROJECT / policy["receipt_path"]
    lease_path = receipt_path.with_suffix(receipt_path.suffix + ".lock")
    lease = json.loads(lease_path.read_text(encoding="utf-8"))
    if lease["pid"] != os.getppid() or lease["receipt_id"] != policy["receipt_id"]:
        raise RuntimeError("Paper Infrastructure execution lease does not match this verifier")
    return policy


def compile_and_collect_axioms(
    lean: Path, env: dict[str, str], build_dir: Path, modules: tuple[str, ...]
) -> dict[str, set[str]]:
    outputs = []
    for module in modules:
        output = build_dir / f"{module}.olean"
        result = subprocess.run(
            [str(lean), "--trust=0", f"--root={PROJECT}", "-o", str(output), f"{module}.lean"],
            cwd=PROJECT,
            env=env,
            check=True,
            text=True,
            encoding="utf-8",
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            timeout=300,
        )
        print(result.stdout, end="", flush=True)
        outputs.append(result.stdout)

    combined = "\n".join(outputs).replace("\r\n", "\n")
    audited: dict[str, set[str]] = {}
    for name, axioms in re.findall(
        r"^'([^']+)' depends on axioms: \[([^\]]+)\]", combined, re.M
    ):
        audited[name] = {axiom.strip() for axiom in axioms.split(",") if axiom.strip()}
    for name in re.findall(r"^'([^']+)' does not depend on any axioms$", combined, re.M):
        audited[name] = set()
    return audited


def run_fresh_checker(checker: Path, env: dict[str, str], roots: tuple[str, ...]) -> None:
    for root in roots:
        subprocess.run(
            [str(checker), "--fresh", "-v", root],
            cwd=PROJECT,
            env=env,
            check=True,
            timeout=600,
        )


def verify_counts_zero_axiom() -> None:
    policy = check_lease("section-quartic-counts-policy.json")
    contract = policy["kernel_contract"]
    allowed_axioms = set(contract["allowed_axioms"])

    with tempfile.TemporaryDirectory(prefix="secquartic_counts_") as tmp:
        build_dir = Path(tmp)
        lean, checker, env = verify_environment(build_dir)
        audited = compile_and_collect_axioms(lean, env, build_dir, COUNTS_MODULES)
        for endpoint in contract["endpoint_declarations"]:
            if endpoint not in audited or not (audited[endpoint] <= allowed_axioms):
                raise RuntimeError(
                    f"unexpected axiom inventory for {endpoint}: {audited.get(endpoint)}"
                )
            print(f"audited={endpoint}", flush=True)
        run_fresh_checker(checker, env, COUNTS_CHECK_ROOTS)
        print("section_quartic_counts_fresh_replay=passed", flush=True)


def verify_kernel_only() -> None:
    policy = check_lease("section-quartic-kernel-policy.json")
    contract = policy["kernel_contract"]
    allowed_axioms = set(contract["allowed_axioms"])

    stmt_text = (PROJECT / "SectionQuarticReferenceStatements.lean").read_text(encoding="utf-8")
    if re.search(r"^\s*axiom\b", stmt_text, re.M):
        raise RuntimeError("SectionQuarticReferenceStatements.lean must declare zero axioms")

    subprocess.run(
        [sys.executable, "-B", "section-quartic-check.py"],
        cwd=PROJECT,
        check=True,
        timeout=120,
    )
    print("section_quartic_python_crosscheck=passed", flush=True)

    with tempfile.TemporaryDirectory(prefix="secquartic_kernel_") as tmp:
        build_dir = Path(tmp)
        lean, checker, env = verify_environment(build_dir)
        audited = compile_and_collect_axioms(lean, env, build_dir, KERNEL_ONLY_MODULES)
        for endpoint in contract["endpoint_declarations"]:
            if endpoint not in audited or not (audited[endpoint] <= allowed_axioms):
                raise RuntimeError(
                    f"unexpected axiom inventory for {endpoint}: {audited.get(endpoint)}"
                )
            print(f"audited={endpoint}", flush=True)
        run_fresh_checker(checker, env, KERNEL_ONLY_CHECK_ROOTS)
        print("section_quartic_kernel_fresh_replay=passed", flush=True)


def verify_reference_gate_metadata() -> None:
    gates_doc = json.loads(
        (PROJECT / "section-quartic-reference-gates.json").read_text(encoding="utf-8")
    )
    ev_doc = json.loads(
        (PROJECT / "section-quartic-reference-gate-evidence.json").read_text(encoding="utf-8")
    )

    for gate_id, expected_decl in EXPECTED_GATE_DECLS.items():
        gate = next((g for g in gates_doc["gates"] if g["id"] == gate_id), None)
        if gate is None or gate.get("status") != "active":
            raise RuntimeError(f"active reference gate {gate_id} missing")

        receipt = next((r for r in ev_doc["receipts"] if r["gate_id"] == gate_id), None)
        if receipt is None or receipt.get("review", {}).get("status") != "verified":
            raise RuntimeError(f"verified evidence receipt for {gate_id} missing")

        stmt_path = PROJECT / gate["statement_file"]
        actual_sha = sha256_file(stmt_path)
        if actual_sha != gate["statement_sha256"]:
            raise RuntimeError(f"statement_sha256 mismatch in gates json for {gate_id}")
        if actual_sha != receipt["formalization"]["statement_sha256"]:
            raise RuntimeError(f"statement_sha256 mismatch in evidence json for {gate_id}")
        if gate.get("lean_declaration") != expected_decl:
            raise RuntimeError(f"unexpected lean_declaration for {gate_id}")

        if gate_id == "RG-ATLAS45-2026-PADIC-SECTION-THM-1-1":
            if gate.get("evidence_class") != "preprint-unrefereed":
                raise RuntimeError("Atlas #45 gate must have evidence_class=preprint-unrefereed")
            if not gate.get("unverified_preprint_scope") or not receipt.get("unverified_preprint_scope"):
                raise RuntimeError("Atlas #45 gate and receipt must disclose unverified_preprint_scope")

        print(f"reference_gate_verified={gate_id}", flush=True)


def verify_reference_gated() -> None:
    check_lease("section-quartic-refgated-policy.json")
    verify_reference_gate_metadata()

    with tempfile.TemporaryDirectory(prefix="secquartic_refgated_") as tmp:
        build_dir = Path(tmp)
        lean, checker, env = verify_environment(build_dir)
        audited = compile_and_collect_axioms(lean, env, build_dir, REFGATED_MODULES)
        for endpoint, expected in TIER_EXPECTED_AXIOMS.items():
            actual = audited.get(endpoint)
            if actual != expected:
                raise RuntimeError(
                    f"strict tier axiom mismatch for {endpoint}: got {actual}, expected {expected}"
                )
            print(f"audited={endpoint}", flush=True)
        run_fresh_checker(checker, env, REFGATED_CHECK_ROOTS)
        print("section_quartic_refgated_fresh_replay=passed", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--mode",
        choices=("counts-zero-axiom", "kernel-only", "reference-gated"),
        default="kernel-only",
        help="Verification slice to compile and replay.",
    )
    args = parser.parse_args()
    if args.mode == "counts-zero-axiom":
        verify_counts_zero_axiom()
    elif args.mode == "kernel-only":
        verify_kernel_only()
    else:
        verify_reference_gated()


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as exc:
        if exc.stdout:
            print(exc.stdout, file=sys.stderr, end="")
        raise
