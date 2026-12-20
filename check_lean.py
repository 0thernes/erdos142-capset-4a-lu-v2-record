"""Rebuild the nine cap-set comparisons from source using only Lean 4.36.0."""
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
    "beats_d3lefts_pr1122",
    "beats_lu_arxiv_v2",
    "beats_merged_tir2026",
    "packet_gain_beats_d3lefts",
    "gamma_strictly_below_log3_z",
    "final_rate_margin_positive",
    "markov_tilt_valid",
)


def expected_reports():
    reports = []
    for name in TARGETS:
        suffix = ("depends on axioms: [propext, Quot.sound]"
                  if name == "balanced_hole_count_identity"
                  else "does not depend on any axioms")
        reports.append(f"'{MODULE}.{name}' {suffix}")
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
    for src in (folder / (MODULE + ".lean"), folder / "VerifyAxioms.lean"):
        if re.search(r"(?m)^[ \t]*(sorry|admit|axiom|native_decide)\b", src.read_text(encoding="utf8")):
            raise ValueError(f"Forbidden command in {src.name}")
    driver = (folder / "VerifyAxioms.lean").read_text(encoding="utf8")
    lines = [line.strip() for line in driver.splitlines() if line.strip()]
    expected = [f"import {MODULE}"] + [f"#print axioms {MODULE}.{n}" for n in TARGETS]
    if lines != expected:
        raise ValueError("VerifyAxioms.lean must query the nine named targets in order")
    # Keep the toolchain pin in the temporary directory for elan. No old oleans are copied.
    with tempfile.TemporaryDirectory(dir=folder) as tmp:
        work = Path(tmp)
        for name in (MODULE + ".lean", "VerifyAxioms.lean", "lean-toolchain"):
            (work / name).write_bytes((folder / name).read_bytes())
        env = dict(os.environ, LEAN_PATH=str(work), LEAN_NUM_THREADS="1")
        lean = [args.lean, "-j1", "-DwarningAsError=true"]
        subprocess.run([*lean, "-o", MODULE + ".olean", MODULE + ".lean"],
                       check=True, cwd=work, env=env)
        out = subprocess.check_output([*lean, "VerifyAxioms.lean"],
                                      cwd=work, env=env, encoding="utf8")
        check_reports(out)
        print(out, end="")
        # Exercise the real error path as well as the output parser.
        bad = "MissingComparison"
        (work / "Negative.lean").write_text(f"import {MODULE}\n#print axioms {MODULE}.{bad}\n",
                                          encoding="utf8")
        proc = subprocess.run([*lean, "Negative.lean"], cwd=work, env=env,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf8")
        if proc.returncode == 0 or bad not in proc.stdout or "unknown" not in proc.stdout.lower():
            raise RuntimeError("Expected a missing declaration diagnostic\n" + proc.stdout)
    print("PASS nine declaration reports and a rejected missing declaration")


if __name__ == "__main__":
    main()
