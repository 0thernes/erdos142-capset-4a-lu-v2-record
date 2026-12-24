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
