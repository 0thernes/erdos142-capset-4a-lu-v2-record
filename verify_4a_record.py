#!/usr/bin/env python3
"""
Finite rate test at the trial base 2.2304314751 for ternary cap sets.

This calculation depends on the construction in ZeHua Lu (arXiv:2611.30110v2).
It checks numerical conditions, not the applicability of all substitutions.
Floating-point summaries are for display. See paper/Margins.pdf.
  1. Tighter certified exponent gamma = 200712935147 / 2^38 < log_3(2.2304314751)
     (Lu used 200710806717 / 2^38; quotient.tex requires only gamma < log_3 z).
  2. Selected Markov tilt t = 10471/10000 at packet width W = 205 (Lu used 1047/1000).
  3. Degree-79 convex tangent family P_80(y) = sum_{j=0}^{79} y^j/(j+1) on the
     denominator-1000 grid y in [0, 715/1000] (every anchor verified h - y*g > 0).
  4. Exact balanced-hole layout counts W(j, B) for all 8 mix lengths
     (57,2319), (85,2313), (107,2310), (141,2307), (182,2305), (250,2303), (639,2301), (4528,2300)
     plus locally selected positive mix widths j for the 23 extra mixed pairs.

Usage:
  python3 verify_4a_record.py                  # Fast check (~1s): tables/shapes/tags/rates using supplied G
  python3 verify_4a_record.py --full           # Full check (~48s): recomputes all 1,108,665 exact packet histograms
  python3 verify_4a_record.py --controls       # Fast check + 4 adversarial negative controls
  python3 verify_4a_record.py --full --controls

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
License: Apache-2.0
"""
from itertools import product, combinations
from collections import defaultdict, Counter
from fractions import Fraction as F
from decimal import Decimal, getcontext
from functools import cache
from math import comb, isqrt, prod
from operator import mul
from pathlib import Path
import argparse, hashlib, json, sys, time

if not __debug__:
    raise RuntimeError("Python assertions (-O disabled) are required for exact verification.")

getcontext().prec = 60

# The original arithmetic has many assertion-based invariants. Never skip them.
if not __debug__:
    raise RuntimeError("Do not use optimized Python: certificate assertions are required")

ROOT = Path(__file__).resolve().parent
TABLES_PATH = ROOT / "tables.json"
TABLES_SHA256 = "d16da24a2cca4162cc6371b3d47009007a584d21e3bf7f8b7e1f9d9999afee8f"

TARGET_Z_STR = "2.2304314751"
TARGET_Z = F(TARGET_Z_STR)

# Certified exact packet lower bound from full 1,108,665-histogram exact integer run
CERTIFIED_G_NUM = 1691898533916425
CERTIFIED_G_DEN = 10**18
CERTIFIED_G = F(CERTIFIED_G_NUM, CERTIFIED_G_DEN)

W = 205
x, y, p, u, v, r = map(F, [".05226572", ".04972570", ".51058035", ".16768633", ".33515325", "1.16062626"])
z_h = F(1, 4528)
theta = F(200712935147, 274877906944)  # 200712935147 / 2^38 < log_3(2.2304314751)
t_tilt = F(10471, 10000)

d_p = (1 - z_h) / (1 + r)
e_p = d_p * r
H_p = d_p * u + z_h * v
R_p = (e_p * (1 - p) + H_p * (1 - (1 - 2 * y) * p)) / ((1 - 2 * x) * p)
p1 = H_p * (1 - 2 * y) * (1 - p) / R_p
p2 = p1 * (1 - 2 * x) * (1 - p)
q = [(R_p * x + H_p * y + e_p), (1 - 2 * x) * R_p, R_p * x + H_p * y, d_p + H_p * (1 - 2 * y), z_h]
q = [v0 / (1 + H_p + R_p) for v0 in q]
assert min(q) > 0 and sum(q) == 1

U = 1 << 70
S = 10**20
K = 1 << 110


@cache
def step(row):
    return [tuple(sorted(a + (h != j) for j, a in enumerate(row))) for h in range(4)]


def discounts():
    prob = p2 / (p1 + p2)
    dbl = prob.numerator
    one = 9 * (prob.denominator - dbl)
    den = 27 * prob.denominator
    m = {((0, 0, 0),) * 3: 1}
    costs = [[0], [0]]
    for n in range(1, 15):
        f = defaultdict(int)
        for rows, cnt in m.items():
            g, h, l = rows
            a0 = cnt * one
            b0 = cnt * dbl
            for a, b, c in [(g, h, l), (h, l, g), (l, g, h)]:
                B = step(b)
                C = step(c)
                f[tuple(sorted((a, B[3], C[3])))] += a0
                for i in range(3):
                    Bi = B[i]
                    for j in range(3):
                        f[tuple(sorted((a, Bi, C[j])))] += b0
        m = f
        bins = [0] * (n + 1)
        for rows, cnt in m.items():
            bins[rows[0][0]] += cnt
        assert sum(bins) == den**n
        for j in (1, 2):
            cost = sum(F(count, den**n) * (1 - t_tilt ** (-9 * l)) ** j for l, count in enumerate(bins))
            costs[j - 1].append(int(U * cost))
    A, B = (p1 + p2).numerator, (p1 + p2).denominator
    out = []
    for c in costs:
        prev = c
        Q = [prev[0]]
        for _ in range(1, W + 1):
            prev = [(prev[i] * (B - A) + prev[min(i + 1, 14)] * A) // B for i in range(15)]
            Q.append(prev[0])
        out.append(Q)
    return out


def exactlog(i, j):
    a = F(i - j, i + j)
    assert abs(a) <= F(1, 3)
    v0 = 2 * sum(a**n / n for n in range(1, 80, 2))
    rem = 2 * abs(a) ** 81 / (81 * (1 - a * a))
    lower = (v0 - rem) * S
    ret = lower.numerator // lower.denominator
    assert (v0 + rem) * S < ret + 1
    return ret


@cache
def prefix(i):
    return exactlog(i, 4096)


def loglo(a, b):
    e = a.bit_length() - b.bit_length()
    if e < 0:
        a <<= -e
    else:
        b <<= e
    if a < b:
        e -= 1
        a *= 2
    m = a * 4096 // b
    assert 4096 <= m < 8192
    s = S * (4096 * a - m * b) // (4096 * a + m * b)
    return prefix(m) + e * (prefix(8192) + (e < 0)) + 2 * (s + s**3 // (3 * S**2) + s**5 // (5 * S**4))


@cache
def exponent(a):
    return int((t_tilt**a) * K)


@cache
def score(a, b):
    A = exponent(a)
    B = exponent(b)
    lo = 3 * K * K // (K + A + B + 2)
    hi = 3 * K * K // (K + A + B) + 1
    x0 = y0 = K
    assert theta.denominator == 1 << 38
    for bit in range(38):
        active = (theta.numerator >> bit) & 1
        x0 = isqrt(x0 * (lo if active else K))
        y0 = isqrt(y0 * (hi if active else K)) + 1
    l = x0 * U // K
    assert y0 * U <= (l + 2) * K
    d0 = K + A + B + 2
    return (l, l * A // d0, l * A * A // (d0 * d0), l * A * B // (d0 * d0))


@cache
def prob_bin(i, n):
    v0 = q[i] / sum(q[i:])
    a, b = v0.numerator, v0.denominator
    return [K * comb(n, j) * a**j * (b - a) ** (n - j) // b**n for j in range(n + 1)]


def channels(b, c, D, E):
    rows = [
        [comb(b, j) * v0 for j, v0 in enumerate(a)]
        for a in [[U] * (b + 1), D[: b + 1], E[: b + 1], [D[j] * D[b - j] // U for j in range(b + 1)]]
    ]
    for _ in range(c):
        rows = [[i + j for i, j in zip([0, 0] + row, row + [0, 0])] for row in rows]
    return rows


def compute_exact_packet_G():
    t0 = time.time()
    D, E = discounts()
    print(f"[packet] discounts computed in {time.time() - t0:.2f}s", flush=True)
    GRID = 1000
    MAX_I = 715
    contours = []
    for i in range(MAX_I + 1):
        yv = F(i, GRID)
        hv = sum(yv**j / (j + 1) for j in range(80))
        gv = sum(yv ** (j - 1) * j / (j + 1) for j in range(1, 80))
        assert hv - yv * gv > 0 and gv >= 0
        contours.append((int(S * (hv - yv * gv)), int(S * gv)))
    mass = base = earn = number = 0
    agenda = defaultdict(list)
    for b, c, f in product(range(20, 127), range(31), range(8)):
        l = b + 2 * c + 4 * f
        if b + c + f + 15 <= W:
            agenda[l].append((b, c, f))
    th_num, th_den = theta.numerator, theta.denominator
    for l in sorted(agenda):
        mu = -4 * W + 9 * l
        R_ = l + 4 * 118
        grid = [score((mu + 3 * i) // 2, (mu - 3 * i) // 2) for i in range(-R_, R_ + 1, 2)]
        seq = [list(v0) for v0 in zip(*grid)]
        tasks = []
        for b, c, f in agenda[l]:
            u_ = W - b - c - f
            jobs = {}
            for d in range(15, min(118, u_) + 1):
                a = u_ - d
                if a > 127:
                    continue
                prob0 = prob_bin(0, W)[a] * prob_bin(1, W - a)[b] // K
                prob1 = prob0 * prob_bin(2, W - a - b)[c] // K
                wt = prob1 * prob_bin(3, W - a - b - c)[d] // K
                if wt * K >= K * (K // 10**24):
                    jobs[d] = wt
            if jobs:
                tasks.append((b, c, f, jobs, channels(b, c, D, E)))
        for d in range(1, 119):
            seq = [[a + b for a, b in zip(w, w[4:])] for w in seq]
            if d < 15:
                continue
            for b, c, f, jobs, C_ in tasks:
                if d not in jobs:
                    continue
                wt = jobs[d]
                t0_ = b + 2 * c
                j0 = (len(seq[0]) + t0_) // 2
                assert 2 * j0 - (len(seq[0]) - 1) == t0_
                vals = [sum(map(mul, r0[j0 - t0_ : j0 + 1][::-1], h_)) for r0, h_ in zip(seq, C_)]
                m0, m1, m2, m3 = vals
                denom = U**2 * 2 ** (d + b + c)
                if m0 <= 0:
                    continue
                Z = m0 + 2 * U * 2 ** (d + b + c)
                assert 0 <= 2 * (m2 + m3) <= 2 * m1 + 200 * denom // U < Z
                ground = loglo(m0, denom)
                m23 = m2 + m3
                idx = min(MAX_I, (GRID * m23) // m1) if m1 > 0 else 0
                c_a = contours[idx]
                best_t = c_a[0] * m1 + c_a[1] * m23
                if idx < MAX_I:
                    c_b = contours[idx + 1]
                    v_b = c_b[0] * m1 + c_b[1] * m23
                    if v_b > best_t:
                        best_t = v_b
                below = (2 * best_t) // Z
                gain = max(below, loglo(Z, Z - 2 * m1)) * th_num // th_den
                mass += wt
                base += ground * wt
                earn += gain * wt
                number += 1
        score.cache_clear()
        if l % 40 == 0:
            print(f"[packet] level {l} count {number} ({time.time() - t0:.1f}s)", flush=True)
    assert 0 < mass <= K
    base += (K - mass) * 16 * W * exactlog(10000, 10471)
    G_exact = F(base + earn, W * K * S)
    assert number == 1108665
    assert G_exact >= CERTIFIED_G, f"G_exact={float(G_exact):.18f} < CERTIFIED_G"
    print(f"[packet] DONE in {time.time() - t0:.1f}s | histograms={number}")
    print(
        "[packet] scale 1e18 mass, base, extra, total:",
        *(int(10**18 * x0) for x0 in [F(mass, K), F(base, W * K * S), F(earn, W * K * S), G_exact]),
    )
    return G_exact, number


def verify_rates(z_target, G_cert, theta_override=None, expected_sha=TABLES_SHA256, jB_override=None):
    th = theta if theta_override is None else theta_override
    raw_bytes = TABLES_PATH.read_bytes()
    if hashlib.sha256(raw_bytes).hexdigest() != expected_sha:
        raise ValueError("tables.json SHA-256 mismatch")
    data = json.loads(raw_bytes)
    stars = data["stars"]

    def bits(n):
        return frozenset(i for i in range(n.bit_length()) if (n >> i) & 1)

    def edge(p_, d_):
        assert d_ not in bits(p_)
        return (bits(p_), bits(p_) | {d_})

    def row(e):
        return next(iter(e[1] - e[0]))

    def arrow(x_, y_):
        return len(x_[0]) == len(y_[0]) and y_[0] <= x_[1]

    def triples(H):
        t_ = {x_: [y_ for y_ in H if arrow(x_, y_)] for x_ in H}
        return ((x_, y_, z_) for x_ in H for y_ in t_[x_] for z_ in t_[y_] if arrow(z_, x_))

    def num(a):
        return Decimal(a.numerator) / Decimal(a.denominator)

    def base_log(x_):
        assert 1 <= x_ <= 2
        t_ = (x_ - 1) / (x_ + 1)
        return 2 * sum(t_**i / i for i in range(1, 75, 2))

    L2 = base_log(F(2))

    def log(x_):
        x_ = F(x_)
        k = 0
        while x_ >= 2:
            x_ /= 2
            k += 1
        while x_ < 1:
            x_ *= 2
            k -= 1
        q_ = F(int(x_ * 10**28), 10**28)
        y_ = base_log(q_) + k * L2 - abs(k) * F(1, 10**36)
        return F(y_ * 10**26 // 1, 10**26)

    def rt(x_, n):
        q_ = F(int((num(x_) ** (Decimal(1) / n)) * 10**22), 10**22)
        if q_**n > x_:
            q_ -= F(1, 10**22)
        assert q_ > 0 and q_**n <= x_ < (q_ + F(1, 10**22)) ** n
        return q_

    C = F("0.28878807")
    assert prod(1 - 2 ** (-F(i)) for i in range(1, 25)) * (1 - F(1, 2**24)) > C

    # Full Lu v2 table/layer transition, 2-cycle, 3-cycle, and two-high crossing audit
    def verify_table():
        raw_layers = data["layers"]
        L_layers = []
        tot = F(0)
        for t_idx, layer in enumerate(raw_layers):
            k_ = 6 + t_idx
            T_ = {}
            for P_, d_, index in layer:
                V_ = frozenset(range(t_idx)) | frozenset(i + t_idx for i in range(14) if (P_ >> i) & 1)
                x_ = t_idx + d_
                assert len(V_) == k_ and x_ not in V_ and V_ not in T_
                T_[V_] = x_
                gap = sum(i - j for j, i in enumerate(sorted(V_))) + len(set(range(x_ + 1)) - V_)
                assert gap == index
                tot += F(1, 2**gap)
            end = {A | {i} for A, i in T_.items()}
            assert len(end) == len(T_)
            run = {A: {B for B in T_ if A != B and B - A == {x_}} for A, x_ in T_.items()}
            assert all(A not in run[B] for A in T_ for B in run[A])
            assert all(A not in run[D] for A in T_ for B in run[A] for D in run[B])
            L_layers.append(T_)
        lo, hi = L_layers
        for P_, d_ in lo.items():
            assert P_ | {d_} not in hi
            for A, hole in hi.items():
                if P_ < A:
                    assert hole < next(iter(A - P_))
            for r_, s_ in combinations(sorted(set(range(15)) - P_), 2):
                for i_, j_ in [(r_, s_), (s_, r_), (r_, r_)]:
                    e1, e2 = r_ + s_ - i_, r_ + s_ - j_
                    assert (hi.get(P_ | {i_}), hi.get(P_ | {j_})) != (e1, e2)
        assert tot == F(95437, 65536)
        return C * tot / 4

    # Full physical shape classification check from Lu v2
    def verify_shapes():
        base_c = Counter()
        for h0 in [(0, 0, 0), (0, 0, 1), (0, 1, 2)]:
            for c0 in product("eg", repeat=6):
                it = iter(c0)
                t_ = [tuple("f" if i == j else next(it) for i in range(3)) for j in h0]
                if any("".join(sorted(q_)) not in {"eee", "fff", "ggg", "eef", "efg", "ffg"} for q_ in zip(*t_)):
                    continue
                S_ = [{i for i in range(3) if w[i] == "g"} for w in t_]
                A_ = set.intersection(*S_)
                S_ = [x_ - A_ for x_ in S_]
                if max(map(len, S_)) - min(map(len, S_)) >= 2:
                    continue
                if len({len(x_) for x_ in S_}) == 1:
                    if all(not x_ for x_ in S_):
                        base_c["constant"] += 1
                        continue
                    assert len(set(h0)) == 3 and all(len(x_) == 1 for x_ in S_) and set.union(*S_) == set(h0)
                    base_c["cycle"] += 1
                    continue
                low = {h0[i] for i in range(3) if not S_[i]}
                assert low
                z_ = [i for i in range(3) if S_[i]]
                assert all(len(S_[i]) == 1 for i in z_)
                if any(low & S_[i] for i in z_):
                    base_c["extension"] += 1
                    continue
                i_, j_ = z_
                assert S_[i_] == {h0[j_]} and S_[j_] == {h0[i_]} and h0[i_] != h0[j_]
                base_c["double-high"] += 1
        assert sum(base_c.values()) > 0

    # Same 23 extra edges as Lu v2, with locally optimized positive mix widths j (assembly.tex loss <= 2 for all j >= 1)
    extra_base = [
        (71, 4, 8, 61, 278), (99, 4, 10, 12, 488), (139, 6, 9, 17, 271), (21, 3, 85, 88, 278),
        (163, 4, 19, 67, 494), (277, 3, 31, 34, 278), (70, 4, 95, 138, 278), (116, 7, 14, 30, 874),
        (353, 2, 45, 47, 271), (232, 0, 25, 29, 461), (273, 2, 117, 119, 271), (338, 3, 42, 44, 271),
        (418, 0, 51, 52, 278), (44, 7, 94, 143, 1796), (225, 8, 27, 58, 1741), (300, 7, 38, 83, 1794),
        (17, 2, 152, 154, 271), (104, 1, 93, 103, 897), (340, 5, 39, 43, 271), (200, 1, 97, 112, 894),
        (304, 1, 118, 123, 494), (408, 6, 50, 56, 921), (48, 1, 153, 158, 494),
    ]
    arms = [[edge(p_ - (1 << d_) * side, d_) for d_ in ds] for side, p_, ds in stars]
    seq = {e: i for i, l in enumerate(arms) for e in l}
    assert len(arms) == 187 and len(seq) == 400
    colors = {e: (i, "o") for e, i in seq.items()}
    used = set()
    for p_, d_, u_, v_, _ in extra_base:
        f_ = edge(p_, d_)
        assert len(arms[u_]) == 1 and not ({u_, v_} & used) and f_ not in colors
        used.update([u_, v_])
        for e in arms[u_]:
            colors[e] = (u_, "e")
        for g_ in arms[v_]:
            colors[g_] = (u_, "g")
        colors[f_] = (u_, "f")
    assert not (used & {18, 16, 1}) and len(colors) == 423
    assert all(len(bits(p_)) <= 4 and p_ < 512 and d_ < 9 for p_, d_, _, _, _ in extra_base)
    closure = Counter()
    for tr in triples(colors):
        assert len({colors[a][0] for a in tr}) == 1
        pat = "".join(sorted(colors[a][1] for a in tr))
        if "f" not in pat:
            assert len({seq[a] for a in tr}) == 1
            continue
        closure[pat] += 1
        if pat == "efg":
            continue
        if pat == "fff":
            assert len(set(tr)) == 1
            continue
        side = [s for s in [0, 1] if len({a[s] for a in tr}) == 1]
        assert len(side) == 1
        order = sorted(tr, key=row, reverse=bool(side[0]))
        assert "".join(colors[y_][1] for y_ in order) == pat
        ds = list(map(row, order))
        assert (ds[0] == ds[1]) == (pat in ("eef", "ffg"))
        if pat == "eef":
            assert order[0] == order[1] and ds[1] != ds[2]
    assert closure == {"eef": 69, "eff": 69, "efg": 105, "fff": 23, "ffg": 105, "fgg": 183}

    # Verify R-meets and L-overlap checks verbatim from Lu v2
    assert [stars[i] for i in (1, 16, 18, 64, 69)] == [
        [0, 15, [4, 5]], [0, 135, [3]], [0, 147, [2]], [1, 157, [4, 3]], [1, 217, [7, 6]]
    ]
    for k_ in range(8, 25):
        P_ = set(range(k_ - 1)) | {k_ + 1}
        hits = []
        for i_, j_ in combinations(sorted(P_), 2):
            S_ = P_ - {i_, j_}
            v_ = sorted(S_)[k_ - 7] + 1
            Q_ = frozenset(r_ - v_ for r_ in S_ if 0 <= r_ - v_ < 9)
            x_, y_ = (Q_, Q_ | {i_ - v_}), (Q_, Q_ | {j_ - v_})
            if x_ in colors:
                assert y_ not in colors and colors[x_][1] == "o"
                assert i_ - v_ == stars[seq[x_]][2][0]
                if seq[x_] == 1:
                    assert j_ == k_ + 1 and i_ == k_ - 2
                hits.append((i_ - k_, j_ - k_, seq[x_]))
        assert hits == [(-4, -3, 18), (-3, -2, 16), (-2, 1, 1)]
    hits_L = set()
    for k_ in range(8, 18):
        P_ = set(range(k_ - 2)) | {k_ + 1, k_ + 4}
        for a_, b_ in combinations(sorted(set(range(k_ + 10)) - P_), 2):
            def read(i_, j_):
                A_ = P_ | {i_}
                e_ = sorted(A_)[k_ - 4] + 1
                S_ = frozenset(t_ - e_ for t_ in A_ if e_ <= t_ < e_ + 9)
                if not (e_ <= j_ < e_ + 9):
                    return None
                z_ = (S_, S_ | {j_ - e_})
                if z_ in colors:
                    assert colors[z_][1] == "o" and j_ - e_ == stars[seq[z_]][2][-1]
                    return seq[z_]
                return None
            s_ = read(a_, b_)
            if s_ is None:
                continue
            assert read(b_, a_) is None
            hits_L.add((a_ - k_, b_ - k_, s_))
    assert hits_L == {(-2, -1, 18), (-1, 0, 64), (0, 3, 69)}

    verify_shapes()
    cost = verify_table()

    # Check gamma < log_3(z_target) strictly!
    if not (log(z_target) + th * log(F(1, 3)) > 0):
        raise ValueError("theta >= log_3(z_target) violates quotient.tex hypothesis")

    tau = [0, 1, z_target]
    for j in range(3, 7):
        h_ = 2 ** (j - 1)
        x_ = tau[-1] / h_
        if j == 3:
            aa = x_**4 + 28 * x_**5 + 54 * x_**6 + 28 * x_**7 + x_**8
            bb = 8 * x_**5 + 40 * x_**6 + 24 * x_**7 + 8 * x_**8
            cc = 8 * x_**4 + 56 * x_**5 + 56 * x_**6 + 8 * x_**7
            dd = 14
        elif j == 4:
            aa, bb, cc, dd = 10 * x_**3, 6 * x_**5, 1, 6
        else:
            aa, bb, cc, dd = 6 * x_**3 + x_**4, x_**2 + 4 * x_**4, 4 * x_**2 + 4 * x_**3, 6
        tau.append(h_ * rt(aa + rt(bb * cc, 2), dd))

    def prob_e(e):
        B_ = e[0]
        count = 1
        for i in range(9):
            v0 = 2 ** len(B_ & set(range(i)))
            count *= 16 - v0 if i in B_ else v0
        return F(31 * count, 32 * 16**9 * 2 ** (row(e) + 1 - len(set(range(row(e))) & B_)))

    price = [tau[len(A)] * min(map(prob_e, A)) for A in arms]
    a_sum = sum(price)
    eta0 = a_sum * z_target / 3

    b_sum = a_sum
    extra_used = []
    for p_, d_, u_, v_, j0_ in extra_base:
        here = price[u_] + price[v_]
        pe = prob_e(edge(p_, d_))
        best_j = j0_
        best_term = here * (rt(j0_ * eta0 * cost * pe / here, j0_) - 1)
        for cand in range(max(2, j0_ - 25), j0_ + 26):
            term = here * (rt(cand * eta0 * cost * pe / here, cand) - 1)
            if term > best_term:
                best_j, best_term = cand, term
        extra_used.append((p_, d_, u_, v_, best_j))
        b_sum += best_term

    strict = z_target * b_sum / 3
    fee = C * z_target * 513 / (6 * 4096)

    jB = jB_override if jB_override is not None else {
        57: 2319, 85: 2313, 107: 2310, 141: 2307, 182: 2305, 250: 2303, 639: 2301, 4528: 2300
    }

    def layout_ratio(j, B):
        m_, h_ = divmod(j * (B - 1), B)
        if not (0 < h_ < B and m_ >= 1 and m_ + 1 <= j and j >= 41 and B >= 5):
            raise ValueError(f"invalid balanced layout (j={j}, B={B})")
        W_cnt = m_ ** (B - h_ - 1) * (m_ + 1) ** (h_ - 1) * ((B - h_) * (m_ + 1) + h_ * m_)
        lengths = [(j * (B - 1) + i) // B for i in range(B)]
        if sum(lengths) != j * (B - 1):
            raise ValueError("balanced layout sum mismatch")
        P_ = prod(lengths)
        if sum(P_ // n for n in lengths) != W_cnt:
            raise ValueError("balanced layout hole-count identity mismatch")
        return F(W_cnt, j ** (B - 1))

    xi = {j: strict * rt(strict * fee * layout_ratio(j, B), B - 1) for j, B in jB.items()}

    def mix(A, B_, j):
        return A * rt((strict if j == 37 else xi[j]) * B_ * j / A, j)

    o = 64 + mix(128, 8, 182)
    c_ = 12 + mix(44, 2, 250)
    n_ = 48 + 2 * mix(c_, 1, 639)
    m_ = mix(n_, 8 * z_target / 3 + mix(4 + 4 * z_target / 3, z_target / 3, 107), 141)
    t0_ = mix(22 + mix(30, 4, 85), 6 + mix(10, 2, 57), 37)

    def H_(pp, i, j_):
        return pp * log(i / pp) + (1 - pp) * log(j_ / (1 - pp))

    def K_(xx):
        return H_(2 * xx, F(1), F(1)) + xx * log(2) + (1 - 2 * xx) * H_(p, 10, 10)

    pi = [i / (1 + H_p + R_p) for i in (R_p, H_p, F(1))]
    BM = pi[0] * (1 - 2 * x) + pi[1] * (1 - 2 * y)
    assert pi[2] * ((1 - p) * e_p + H_p) == BM * p
    Lo = (1 - BM - pi[2]) * 5 + BM * (2 + p) + pi[2] * (e_p * (2 + p) + d_p * (1 - u) + z_h * (1 - v))
    Lt = pi[2] * 3 * z_h
    Lm = 5 - Lo - Lt
    L_val = (
        pi[0] * K_(x)
        + pi[1] * K_(y)
        + pi[2]
        * (
            d_p * log(1 + r)
            + e_p * log(1 + 1 / r)
            + z_h * log(xi[4528] / z_h)
            + e_p * H_(p, 5, 5)
            + d_p * H_(u, 2, 10)
            + z_h * H_(v, 1, 2)
        )
        + Lo * log(o)
        + Lm * log(m_)
        + Lt * log(t0_)
    )
    margin = L_val + G_cert + 36 * log(1 / z_target)
    return L_val, margin, extra_used


def run_controls(G_cert):
    print("[controls] Running 4 adversarial negative controls...")
    # Control 1: Next trial z = 2.2304314752 MUST yield negative margin
    _, m_fail, _ = verify_rates(F("2.2304314752"), G_cert)
    assert m_fail < 0, f"Control 1 failed: z=2.2304314752 gave margin {float(m_fail)}"
    print(f"  [PASS] Control 1: this certificate fails for z=2.2304314752 rejected (margin={float(m_fail):+.3e})")

    # Control 2: Invalid theta >= log_3(z) MUST raise ValueError
    try:
        verify_rates(TARGET_Z, G_cert, theta_override=F(2007129351470, 274877906944))
        raise AssertionError("Control 2 failed: invalid theta accepted")
    except ValueError as exc:
        if str(exc) != "theta >= log_3(z_target) violates quotient.tex hypothesis":
            raise
        print("  [PASS] Control 2: invalid gamma >= log_3(z) rejected")

    # Control 3: Tampered tables.json hash MUST raise ValueError
    try:
        verify_rates(TARGET_Z, G_cert, expected_sha="0" * 64)
        raise AssertionError("Control 3 failed: tampered SHA-256 accepted")
    except ValueError as exc:
        if str(exc) != "tables.json SHA-256 mismatch":
            raise
        print("  [PASS] Control 3: tampered tables.json SHA-256 rejected")

    # Control 4: Invalid balanced-layout parameter B=1 MUST raise ValueError
    bad_jB = {57: 1, 85: 2313, 107: 2310, 141: 2307, 182: 2305, 250: 2303, 639: 2301, 4528: 2300}
    try:
        verify_rates(TARGET_Z, G_cert, jB_override=bad_jB)
        raise AssertionError("Control 4 failed: invalid layout B=1 accepted")
    except ValueError as exc:
        if str(exc) != "invalid balanced layout (j=57, B=1)":
            raise
        print("  [PASS] Control 4: invalid balanced-layout parameter B=1 rejected")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--full", action="store_true", help="Recompute all 1,108,665 exact packet histograms (~48s)")
    ap.add_argument("--controls", action="store_true", help="Run 4 adversarial negative controls")
    args = ap.parse_args()

    if args.full:
        G_val, n_hist = compute_exact_packet_G()
    else:
        G_val = CERTIFIED_G
        n_hist = None
        print(f"[fast] Using certified G = {CERTIFIED_G_NUM}/10^18 (pass --full to recompute all 1,108,665 histograms)")

    L_val, margin, _ = verify_rates(TARGET_Z, G_val)
    assert margin > 0, f"Margin non-positive: {float(margin)}"
    print(f"[PASS] Positive rate test at z={TARGET_Z_STR} for the stated construction")
    print(f"       floor(10^18 L) = {L_val * 10**18 // 1}")
    print(f"       floor(10^18 margin) = {margin * 10**18 // 1}")
    print("       Decimal values below are for display only.")
    print(f"       L_val  = {float(L_val):.18f}")
    print(f"       G_val  = {float(G_val):.18f} (histograms recomputed={n_hist if n_hist is not None else 0})")
    print(f"       margin = {float(margin):+.12e} > 0")
    print(f"       beats d3lefts #1122 (2.23043147368) by +{float(TARGET_Z - F('2.23043147368')):.11f}")
    print(f"       beats Lu v2 (2.230431461)           by +{float(TARGET_Z - F('2.230431461')):.11f}")
    print(f"       beats Tir2026-4a (2.2297163408)     by +{float(TARGET_Z - F('2.2297163408')):.11f}")

    if args.controls:
        run_controls(G_val)


if __name__ == "__main__":
    main()
