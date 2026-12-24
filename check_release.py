"""Validate the version and contents of the cap-set verification package."""
import hashlib
from pathlib import Path
import re
import subprocess
import tomllib

ROOT = Path(__file__).resolve().parent
MANIFEST = "CHECKSUMS.sha256"
REQUIRED = {
    ".gitattributes", ".github/workflows/ci.yml", ".gitignore",
    "CITATION.cff", "LICENSE", "README.md", "VERSION",
    "check_inputs.py", "check_lean.py", "check_release.py",
    "lean/CapSet4aRecord.lean", "lean/StatementChecks.lean",
    "lean/VerifyAxioms.lean", "lean/lake-manifest.json", "lean/lakefile.toml",
    "lean/lean-toolchain", "paper/Margins.pdf", "paper/Margins.tex",
    "tables.json", "verify_4a_record.py", "test_discount_minimum.py", "ERRATUM.md",
    "lean/MomentTangent.lean", "lean/DiscountErratum.lean",
}

# Supplemental candidate is inventoried explicitly; no open-ended glob.
REQUIRED.update({
    'research/variance-4a/evidence/FINAL_REDTEAM.md',
    'research/variance-4a/4a-review.pdf',
    'research/variance-4a/4a-review.tex',
    'research/variance-4a/BinaryFlags.lean',
    'research/variance-4a/NUMERICAL_BINDING.md',
    'research/variance-4a/README.md',
    'research/variance-4a/SOURCE_ASSEMBLY.md',
    'research/variance-4a/binary_flags.py',
    'research/variance-4a/compare_discounts.py',
    'research/variance-4a/direct_histogram_controls.py',
    'research/variance-4a/discount_fresh.cpp',
    'research/variance-4a/endpoint_replay/cubic_salvage.py',
    'research/variance-4a/endpoint_replay/extended_variance_grid.py',
    'research/variance-4a/endpoint_replay/verify_grouped_variance.py',
    'research/variance-4a/evidence/BinaryFlags.log',
    'research/variance-4a/evidence/dependency_replay.json',
    'research/variance-4a/evidence/direct_histogram_controls.json',
    'research/variance-4a/evidence/discount_compare.json',
    'research/variance-4a/evidence/discount_fresh.log',
    'research/variance-4a/evidence/endpoint.log',
    'research/variance-4a/evidence/joint_tilt.json',
    'research/variance-4a/evidence/physical-recovery.md',
    'research/variance-4a/evidence/pivot-retention.md',
    'research/variance-4a/evidence/regenerated_profiles.log',
    'research/variance-4a/evidence/replay.json',
    'research/variance-4a/evidence/source-aligned-bridge.md',
    'research/variance-4a/evidence/variance-tower.md',
    'research/variance-4a/expected_endpoint.json',
    'research/variance-4a/expected_profiles.csv',
    'research/variance-4a/extra_edges.json',
    'research/variance-4a/joint_tilt.py',
    'research/variance-4a/lean/CapacityGrowth.lean',
    'research/variance-4a/lean/ConditionalTilt.lean',
    'research/variance-4a/lean/ConservativeTransfer.lean',
    'research/variance-4a/lean/FiniteProjection.lean',
    'research/variance-4a/lean/GuardClosure.lean',
    'research/variance-4a/lean/LocalMomentClosure.lean',
    'research/variance-4a/lean/MarginalCoupling.lean',
    'research/variance-4a/lean/MomentTower.lean',
    'research/variance-4a/lean/OuterAssembly.lean',
    'research/variance-4a/lean/PinnedCapTransfer.lean',
    'research/variance-4a/lean/PivotClosure.lean',
    'research/variance-4a/lean/ScoreClosure.lean',
    'research/variance-4a/lean/TagDependencies.lean',
    'research/variance-4a/lean/TaggedMass.lean',
    'research/variance-4a/lean/TowerVariance.lean',
    'research/variance-4a/replay.py',
    'research/variance-4a/row_minimum_profiles.cpp',
    'research/variance-4a/whole_layout_dependencies.py',
})


def inventory(lines):
    hashes = {}
    for line in lines:
        row = re.fullmatch(r"([a-f0-9]{64})  (.+)", line)
        if not row or row[2] not in REQUIRED or row[2] in hashes:
            raise ValueError("Invalid or duplicate inventory row " + line)
        hashes[row[2]] = row[1]
    if set(hashes) != REQUIRED:
        raise ValueError("Missing inventory entries " + str(sorted(REQUIRED - hashes.keys())))
    return hashes


def version_fields(version, citation, package):
    # The release uses exactly one top-level version field with a quoted string.
    declared = [v for v in citation.splitlines() if v.startswith("version:")]
    if (not re.fullmatch(r"\d+\.\d+\.\d+", version)
            or declared != [f'version: "{version}"']
            or package["version"] != version):
        raise ValueError("VERSION, CITATION.cff and Lake disagree")


def main():
    rows = (ROOT / MANIFEST).read_text(encoding="utf8").splitlines()
    for name, expected in inventory(rows).items():
        file = ROOT / name
        if file.is_symlink() or not file.resolve().is_relative_to(ROOT):
            raise ValueError("Unexpected link " + name)
        if hashlib.sha256(file.read_bytes()).hexdigest() != expected:
            raise ValueError("Digest mismatch " + name)
    if (ROOT / ".git").exists():
        paths = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT)
        if set(paths.decode().rstrip("\0").split("\0")) != REQUIRED | {MANIFEST}:
            raise ValueError("Inventory differs from the Git index")
    version = (ROOT / "VERSION").read_text(encoding="utf8").strip()
    citation = (ROOT / "CITATION.cff").read_text(encoding="utf8")
    with (ROOT / "lean" / "lakefile.toml").open("rb") as source:
        package = tomllib.load(source)
    version_fields(version, citation, package)

    for bad in [rows[:-1], rows + [rows[0]], [rows[0][:66] + "../README.md"] + rows[1:]]:
        try:
            inventory(bad)
        except ValueError:
            continue
        raise RuntimeError("Invalid inventory accepted")
    try:
        version_fields(version, citation, {"version": version + ".1"})
    except ValueError:
        pass
    else:
        raise RuntimeError("Inconsistent Lake version accepted")
    print(f"PASS {version}, {len(REQUIRED)} file hashes and four negative controls")


if __name__ == "__main__":
    main()
