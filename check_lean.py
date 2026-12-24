"""Rebuild the twenty cap-set comparisons from source using only Lean 4.36.0."""
from pathlib import Path
import argparse
import os
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
MODULE = "CapSet4aRecord"
TARGETS = (
    "all_eight_layouts_valid",
    "balanced_hole_count_identity",
    "below_rejected_tir2026_4a_v2_trial",
    "beats_don2026_4a_v1",
    "beats_d3lefts_pr1122",
    "beats_lu_arxiv_v2",
    "beats_merged_tir2026",
    "gamma_strictly_below_log3_z",
    "final_rate_margin_positive",
    "markov_tilt_valid",
    "target_log_grid",
    "three_log_grid",
    "both_integer_slacks",
)


EXTRA_TARGETS = ('MomentTangent.monomial_tangent', 'MomentTangent.weighted_tangent', 'MomentTangent.negative_coefficient_control', 'TripleCrown.unpack_low', 'TripleCrown.corrected_generic', 'TripleCrown.reachable_failure_table', 'TripleCrown.discount_extraction_counterexample')


def expected_reports():
    reports = []
    for name in TARGETS:
        suffix = ("depends on axioms: [propext, Quot.sound]"
                  if name == "balanced_hole_count_identity"
                  else "does not depend on any axioms")
        reports.append(f"'{MODULE}.{name}' {suffix}")
    for name in EXTRA_TARGETS:
        suffix = ("depends on axioms: [propext, Classical.choice, Quot.sound]"
                  if name in ("MomentTangent.monomial_tangent", "MomentTangent.weighted_tangent")
                  else "depends on axioms: [propext, Quot.sound]"
                  if name in ("TripleCrown.unpack_low", "TripleCrown.corrected_generic")
                  else "does not depend on any axioms")
        reports.append(f"'{name}' {suffix}")
    return reports


def check_reports(output):
    lines = [line.strip() for line in output.splitlines() if line.strip()]
    if lines != expected_reports():
        raise ValueError("Unexpected, missing or duplicate Lean reports:\n" + output)


def controls():
    rows = expected_reports()
    check_reports("\n".join(rows))
    for tag, invalid in {
        "empty": [],
        "missing": rows[:-1],
        "duplicate": rows + rows[:1],
        "replacement": [rows[1]] + rows[1:],
        "extra dependency": [rows[0].split("' ")[0] + "' depends on axioms: [sorryAx]"] + rows[1:],
        "dependency drift": [x.replace("Quot.sound", "Classical.choice") for x in rows],
    }.items():
        try:
            check_reports("\n".join(invalid))
        except ValueError:
            continue
        raise RuntimeError(f"Control {tag} was accepted")
    print("PASS six malformed report controls")


def statement_controls(work, env, lean, driver):
    """Show that matching axiom reports alone would accept these changes."""
    baseline = (work / (MODULE + ".lean")).read_text(encoding="utf8")
    contracts = (work / "StatementChecks.lean").read_text(encoding="utf8")
    mutations = [
        ("L_LO_NUM + G_CERT_NUM > 36 * LNZ_HI_NUM := by\n  decide",
         "True := by\n  trivial", "final_rate_margin_positive", "type mismatch"),
        ("< high * d * v)", "≤ high * d * v)", "gridTest", "rfl"),
    ]
    for number, (old, new, name, diagnostic) in enumerate(mutations):
        if baseline.count(old) != 1:
            raise ValueError("Update the mutation for " + name)
        changed = f"Changed{number}"
        (work / f"{changed}.lean").write_text(baseline.replace(old, new), encoding="utf8")
        subprocess.run([*lean, "-o", changed + ".olean", changed + ".lean"],
                       check=True, cwd=work, env=env)
        def with_import(text):
            return text.replace("import " + MODULE + "\n", "import " + changed + "\n", 1)
        (work / "Reports.lean").write_text(with_import(driver), encoding="utf8")
        check_reports(subprocess.check_output([*lean, "Reports.lean"], cwd=work,
                                              env=env, encoding="utf8"))
        (work / "Reject.lean").write_text(with_import(contracts), encoding="utf8")
        result = subprocess.run([*lean, "Reject.lean"], cwd=work, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf8")
        if (not result.returncode or name not in result.stdout
                or diagnostic not in result.stdout.lower()):
            raise RuntimeError(f"Expected a statement mismatch for {name}\n" + result.stdout)
        print(f"PASS {name} corruption preserves all axiom reports but fails its statement test")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean 4.36.0 executable")
    args = parser.parse_args()
    controls()
    folder = ROOT / "lean"
    if (folder / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.36.0":
        raise ValueError("Unexpected toolchain pin")
    version = subprocess.check_output([args.lean, "--version"], cwd=folder, encoding="utf8")
    if not re.search(r"version 4\.36\.0[ ,]", version):
        raise RuntimeError(version)
    print(version.strip(), flush=True)
    for src in (folder / (MODULE + ".lean"), folder / "VerifyAxioms.lean", folder / "StatementChecks.lean", folder / "MomentTangent.lean", folder / "DiscountErratum.lean"):
        if re.search(r"(?m)^[ \t]*(sorry|admit|axiom|native_decide)\b", src.read_text(encoding="utf8")):
            raise ValueError(f"Forbidden command in {src.name}")
    driver = (folder / "VerifyAxioms.lean").read_text(encoding="utf8")
    lines = [line.strip() for line in driver.splitlines() if line.strip()]
    expected = [f"import {MODULE}", "import MomentTangent", "import DiscountErratum"] + [f"#print axioms {MODULE}.{n}" for n in TARGETS] + [f"#print axioms {n}" for n in EXTRA_TARGETS]
    if lines != expected:
        raise ValueError("VerifyAxioms.lean must query the twenty named targets in order")
    # Keep the toolchain pin in the temporary directory for elan. No old oleans are copied.
    with tempfile.TemporaryDirectory(dir=folder) as tmp:
        work = Path(tmp)
        for name in (MODULE + ".lean", "VerifyAxioms.lean", "StatementChecks.lean", "MomentTangent.lean", "DiscountErratum.lean", "lean-toolchain"):
            (work / name).write_bytes((folder / name).read_bytes())
        env = dict(os.environ, LEAN_PATH=str(work), LEAN_NUM_THREADS="1")
        lean = [args.lean, "-j1", "-DwarningAsError=true"]
        for module in ("MomentTangent", "DiscountErratum"):
            subprocess.run([*lean, "-o", module + ".olean", module + ".lean"], check=True, cwd=work, env=env)
        subprocess.run([*lean, "-o", MODULE + ".olean", MODULE + ".lean"],
                       check=True, cwd=work, env=env)
        out = subprocess.check_output([*lean, "VerifyAxioms.lean"],
                                      cwd=work, env=env, encoding="utf8")
        check_reports(out)
        print(out, end="")
        subprocess.run([*lean, "StatementChecks.lean"], check=True, cwd=work, env=env)
        statement_controls(work, env, lean, driver)
        # Exercise the real error path as well as the output parser.
        bad = "MissingComparison"
        (work / "Negative.lean").write_text(f"import {MODULE}\n#print axioms {MODULE}.{bad}\n",
                                          encoding="utf8")
        proc = subprocess.run([*lean, "Negative.lean"], cwd=work, env=env,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf8")
        if proc.returncode == 0 or bad not in proc.stdout or "unknown" not in proc.stdout.lower():
            raise RuntimeError("Expected a missing declaration diagnostic\n" + proc.stdout)
    print("PASS twenty declaration reports and a rejected missing declaration")


if __name__ == "__main__":
    main()
