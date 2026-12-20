"""Check that the Lean numerals used in the comparisons agree with the rate test."""
from fractions import Fraction as F
from pathlib import Path
import argparse
import importlib.util
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("rate", ROOT / "verify_4a_record.py")
rate = importlib.util.module_from_spec(spec)
spec.loader.exec_module(rate)
SCALE = 10**18


def log_interval(x):
    """Bound log(x) for 1 < x <= 3 by positive terms and a geometric tail."""
    if not 1 < x <= 3:
        raise ValueError("Log argument outside the positive-term interval")
    u = (F(x) - 1) / (x + 1)
    lo = 2 * sum(u**i / i for i in range(1, 151, 2))
    hi = lo + 2 * u**151 / (151 * (1 - u*u))
    a, b = lo * SCALE // 1, hi * SCALE // 1
    if a != b:
        raise ArithmeticError("Log enclosure crosses a grid point")
    return a, a + 1


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def values():
    z, th = rate.TARGET_Z, rate.theta
    ell, margin, _ = rate.verify_rates(z, rate.CERTIFIED_G)
    low, high = log_interval(z)
    three = log_interval(F(3))[1]
    g = rate.CERTIFIED_G * SCALE
    require(g.denominator == 1, "Packet gain is off grid")
    ell_low = ell * SCALE // 1
    slack = ell_low + int(g) - 36 * high
    quotient = low * th.denominator - three * th.numerator
    require(margin > 0 and slack > 0 and quotient > 0, "Nonpositive margin")
    print("integer rate slack", slack)
    print("integer exponent slack", quotient)
    return dict(SCALE=SCALE, Z_TARGET_NUM=z.numerator, Z_TARGET_DEN=z.denominator,
                THETA_NUM=th.numerator, THETA_DEN=th.denominator, G_CERT_NUM=int(g),
                L_LO_NUM=ell_low, LNZ_LO_NUM=low, LNZ_HI_NUM=high, LN3_HI_NUM=three)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()
    data = values()
    src = ROOT / "lean"
    with tempfile.TemporaryDirectory(dir=src) as tmp:
        folder = Path(tmp)
        # Check definitional equalities in the same namespace after compiling the
        # original source. No build directory or network dependency is required.
        body = (src / "CapSet4aRecord.lean").read_text(encoding="utf8")
        body += "\n" + "".join(
            f"example : CapSet4aRecord.{k} = {v} := by decide\n"
            for k, v in data.items())
        test = folder / "RateInputs.lean"
        test.write_text(body, encoding="utf8")
        cmd = [args.lean, "-j1", "-DwarningAsError=true", "--root=.", str(test.relative_to(src))]
        subprocess.run(cmd, cwd=src, check=True)
        test.write_text(body + f"example : CapSet4aRecord.L_LO_NUM = {data['L_LO_NUM'] + 1} := by decide\n",
                        encoding="utf8")
        r = subprocess.run(cmd, cwd=src, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           encoding="utf8")
        require(r.returncode != 0 and "decide" in r.stdout and "false" in r.stdout.lower()
                and str(data["L_LO_NUM"] + 1) in r.stdout, "Wrong negative-control diagnostic\n" + r.stdout)
    print("PASS ten rate inputs and a one-unit perturbation")


if __name__ == "__main__":
    main()
