#!/usr/bin/env python3
"""
Standalone Read-Only Exact & Outward-Rounded Interval Verifier (Python + mpmath.iv)
for the Two-Sided Grothendieck Constant Bound:

    1.438842579 <= K_G(3) <= 1.447581355
    (0.6908074 <= v_c^{Werner} <= 0.6950031)

Author: Ivan Besevic (Independent Researcher, ORCID: 0009-0004-4124-1465)
License: MIT

Performs zero search, zero optimization, and zero Frank-Wolfe iterations:
  1. Verifies SHA-256 checksums of all archived witness files in data/SHA256SUMS.
  2. Verifies the 91x321 lower-bound witness:
     - All 91 Alice + 321 Bob = 412 exact rational Pythagorean unit vectors on S^2.
     - Optimal classical witness a* achieving ||M^T a*||_1 = 229,997,168.
     - Exact Fraction computation of Q_3(M) = sum_{i,j} M_{ij} <u_i, v_j>.
     - Exact rational certification Q_3(M) / 229,997,168 >= 1438842579 / 10^9.
  3. Verifies the ico_2x7_m981 (m = 981, 3,920 facets, K = 8,024 atoms) upper-bound
     witness in 80-digit outward-rounded mpmath.iv interval arithmetic:
     - Exact 60-element icosahedral group I < SO(3) (with certified orthogonality) and
       I_h-invariance of all 981 antipodal vertex pairs and 3,920 facets.
     - Closed oriented 2-manifold, solid angle sum enclosing 4*pi, and exhaustive strict
       upper-endpoint supporting-plane convexity (sup(n_F . v - d_F) < 0 across all 40
       I_h facet orbits x 1,959 non-incident vertices, transferred to all 3,920 facets with
       certified interval perturbation bounds and ZERO float64 prefiltering).
     - Certified inradius eta, Minkowski mean-width hbar, Stokes+Jensen mean radius rbar,
       exact-volume third-moment variance bound Var(r_P), and higher-harmonic bound sigma.
     - Exact integer orbit accumulation of all K = 8,024 I_h-symmetrized local atoms.
     - Certified Frobenius residual eps_F and I_h-invariant PSD-splitting residual eps_psd
       using exact integer-scaled factors S_+, S_- and Krivine's universal Grothendieck bound.
     - Final outward-rounded certification K_G(3) <= 1.447581355.
"""

import argparse
import gzip
import hashlib
import json
import math
import os
import sys
import time
from collections import defaultdict
from fractions import Fraction

import mpmath as mp
import numpy as np


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def verify_sha256sums(data_dir):
    sums_path = os.path.join(data_dir, "SHA256SUMS")
    if not os.path.exists(sums_path):
        raise RuntimeError(f"Missing {sums_path}")
    count = 0
    with open(sums_path, "r", encoding="ascii") as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            expected, fname = line.split(None, 1)
            fpath = os.path.join(data_dir, fname)
            actual = sha256_file(fpath)
            if actual != expected:
                raise RuntimeError(
                    f"SHA-256 mismatch for {fname}: expected {expected}, got {actual}"
                )
            count += 1
    print(f"[SHA256] Verified {count} files in {sums_path}: PASS")


# --- Exact float64 helpers (for topology/orbit construction, NEVER trusted for bounds) ---

def dot3_f(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def sub3_f(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def cross3_f(a, b):
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def norm3_f(a):
    return math.sqrt(dot3_f(a, a))


def normalize3_f(a):
    n = norm3_f(a)
    return (a[0] / n, a[1] / n, a[2] / n)


def canonical_sign_f(v):
    eps = 1e-11
    if abs(v[2]) > eps:
        neg = v[2] < 0.0
    elif abs(v[1]) > eps:
        neg = v[1] < 0.0
    else:
        neg = v[0] < 0.0
    if neg:
        return ((-v[0], -v[1], -v[2]), -1)
    return (v, 1)


# --- Outward-rounded 80-digit mpmath.iv helpers ---

def dot3_iv(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def sub3_iv(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def cross3_iv(a, b):
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def norm3_iv(a):
    return mp.iv.sqrt(dot3_iv(a, a))


def normalize3_iv(a):
    n = norm3_iv(a)
    return (a[0] / n, a[1] / n, a[2] / n)


def mat3_mul_iv(A, B):
    return tuple(
        tuple(
            A[i][0] * B[0][j] + A[i][1] * B[1][j] + A[i][2] * B[2][j]
            for j in range(3)
        )
        for i in range(3)
    )


def mat3_vec_iv(A, v):
    return (
        A[0][0] * v[0] + A[0][1] * v[1] + A[0][2] * v[2],
        A[1][0] * v[0] + A[1][1] * v[1] + A[1][2] * v[2],
        A[2][0] * v[0] + A[2][1] * v[1] + A[2][2] * v[2],
    )


def iv_lo(x):
    return mp.mpf(x.a)


def iv_hi(x):
    return mp.mpf(x.b)


def iv_abs_hi(x):
    return max(abs(iv_lo(x)), abs(iv_hi(x)))


def norm3_hi_iv(v):
    """Outward-rounded upper bound on ||v||_2 safe even when components enclose 0."""
    a0 = mp.iv.mpf(iv_abs_hi(v[0]))
    a1 = mp.iv.mpf(iv_abs_hi(v[1]))
    a2 = mp.iv.mpf(iv_abs_hi(v[2]))
    return iv_hi(mp.iv.sqrt(a0 * a0 + a1 * a1 + a2 * a2))


def iv_mid_f(x):
    return float(mp.mpf(x.mid))


def atan_iv(x):
    """Outward-rounded atan([a, b]) for a >= 0, self-certified via mp.iv.tan monotonicity."""
    a, b = iv_lo(x), iv_hi(x)
    assert a >= 0
    eps = mp.mpf("1e-65")
    t_lo = max(mp.mpf(0), mp.atan(a) - eps)
    t_hi = mp.atan(b) + eps
    while t_lo > 0 and iv_hi(mp.iv.tan(mp.iv.mpf(t_lo))) > a:
        eps *= 10
        t_lo = max(mp.mpf(0), mp.atan(a) - eps)
    while iv_lo(mp.iv.tan(mp.iv.mpf(t_hi))) < b:
        eps *= 10
        t_hi = mp.atan(b) + eps
    assert t_lo == 0 or iv_hi(mp.iv.tan(mp.iv.mpf(t_lo))) <= a
    assert iv_lo(mp.iv.tan(mp.iv.mpf(t_hi))) >= b
    return mp.iv.mpf([t_lo, t_hi])


def acos_iv(x):
    """Outward-rounded acos([a, b]) on [-1, 1], self-certified via mp.iv.cos monotonicity."""
    a = max(iv_lo(x), mp.mpf(-1))
    b = min(iv_hi(x), mp.mpf(1))
    pi_hi = iv_hi(mp.iv.pi)
    eps = mp.mpf("1e-65")
    t_lo = mp.mpf(0) if b >= 1 else max(mp.mpf(0), mp.acos(b) - eps)
    t_hi = pi_hi if a <= -1 else min(pi_hi, mp.acos(a) + eps)
    while t_lo > 0 and iv_lo(mp.iv.cos(mp.iv.mpf(t_lo))) < b:
        eps *= 10
        t_lo = max(mp.mpf(0), mp.acos(b) - eps)
    while t_hi < pi_hi and iv_hi(mp.iv.cos(mp.iv.mpf(t_hi))) > a:
        eps *= 10
        t_hi = min(pi_hi, mp.acos(a) + eps)
    assert t_lo == 0 or iv_lo(mp.iv.cos(mp.iv.mpf(t_lo))) >= b
    assert t_hi >= pi_hi or iv_hi(mp.iv.cos(mp.iv.mpf(t_hi))) <= a
    return mp.iv.mpf([t_lo, t_hi])


def build_icosahedral_group_iv():
    s5 = mp.iv.sqrt(5)
    phi = (1 + s5) / 2
    inv_phi = (s5 - 1) / 2
    c = inv_phi / 2
    p = phi / 2
    h = mp.iv.mpf(1) / 2
    z = mp.iv.mpf(0)
    o = mp.iv.mpf(1)
    no = mp.iv.mpf(-1)

    g5 = ((c, -p, h), (p, h, c), (-h, c, p))
    g3 = ((z, o, z), (z, z, o), (o, z, z))
    g2 = ((o, z, z), (z, no, z), (z, z, no))
    gens = [g5, g3, g2]

    ident = ((o, z, z), (z, o, z), (z, z, o))

    def quant_mat(M):
        return tuple(round(iv_mid_f(M[i][j]) * 1_000_000) for i in range(3) for j in range(3))

    group_iv = [ident]
    seen = {quant_mat(ident)}
    head = 0
    while head < len(group_iv):
        cur = group_iv[head]
        head += 1
        for g in gens:
            nxt = mat3_mul_iv(cur, g)
            k = quant_mat(nxt)
            if k not in seen:
                seen.add(k)
                group_iv.append(nxt)
    assert len(group_iv) == 60, f"Expected 60 rotations, got {len(group_iv)}"

    group_f = [
        tuple(tuple(iv_mid_f(M[i][j]) for j in range(3)) for i in range(3))
        for M in group_iv
    ]
    return group_f, group_iv


def lawson_delaunay_flip(pts, facets):
    for _ in range(64):
        edge_to_faces = defaultdict(list)
        for fi, (a, b, c) in enumerate(facets):
            for u, v in ((a, b), (b, c), (c, a)):
                key = (u, v) if u < v else (v, u)
                edge_to_faces[key].append(fi)
        flipped = False
        touched = [False] * len(facets)
        for (u, v), flist in edge_to_faces.items():
            if len(flist) != 2:
                continue
            f1, f2 = flist
            if touched[f1] or touched[f2]:
                continue
            t1, t2 = facets[f1], facets[f2]
            w1 = [x for x in t1 if x != u and x != v][0]
            w2 = [x for x in t2 if x != u and x != v][0]
            n1 = normalize3_f(cross3_f(sub3_f(pts[t1[1]], pts[t1[0]]), sub3_f(pts[t1[2]], pts[t1[0]])))
            d1 = dot3_f(n1, pts[t1[0]])
            if dot3_f(n1, pts[w2]) > d1 + 1e-12:
                def make_out(a, b, c):
                    n = cross3_f(sub3_f(pts[b], pts[a]), sub3_f(pts[c], pts[a]))
                    return (a, b, c) if dot3_f(n, pts[a]) >= 0.0 else (a, c, b)
                facets[f1] = make_out(w1, w2, u)
                facets[f2] = make_out(w1, w2, v)
                touched[f1] = True
                touched[f2] = True
                flipped = True
        if not flipped:
            break


def build_geodesic_iv(schedule):
    s5 = mp.iv.sqrt(5)
    phi = (1 + s5) / 2
    z, o, no, np_ = mp.iv.mpf(0), mp.iv.mpf(1), mp.iv.mpf(-1), -phi
    raw_iv = [
        (z, o, phi), (z, no, phi), (z, o, np_), (z, no, np_),
        (o, phi, z), (no, phi, z), (o, np_, z), (no, np_, z),
        (phi, z, o), (np_, z, o), (phi, z, no), (np_, z, no),
    ]
    verts_iv = [normalize3_iv(v) for v in raw_iv]
    verts_f = [(iv_mid_f(v[0]), iv_mid_f(v[1]), iv_mid_f(v[2])) for v in verts_iv]

    faces = []
    for i in range(12):
        for j in range(i + 1, 12):
            if dot3_f(verts_f[i], verts_f[j]) > 0.4:
                for l in range(j + 1, 12):
                    if dot3_f(verts_f[i], verts_f[l]) > 0.4 and dot3_f(verts_f[j], verts_f[l]) > 0.4:
                        n = cross3_f(sub3_f(verts_f[j], verts_f[i]), sub3_f(verts_f[l], verts_f[i]))
                        faces.append((i, l, j) if dot3_f(n, verts_f[i]) < 0.0 else (i, j, l))
    assert len(faces) == 20

    tri_f = [(verts_f[a], verts_f[b], verts_f[c]) for a, b, c in faces]
    tri_iv = [(verts_iv[a], verts_iv[b], verts_iv[c]) for a, b, c in faces]

    for f in schedule:
        nxt_f = []
        nxt_iv = []
        for (af, bf, cf), (aiv, biv, civ) in zip(tri_f, tri_iv):
            grid_f = [[None] * (f + 1) for _ in range(f + 1)]
            grid_iv = [[None] * (f + 1) for _ in range(f + 1)]
            for i in range(f + 1):
                for j in range(f - i + 1):
                    k = f - i - j
                    grid_f[i][j] = normalize3_f((
                        i * af[0] + j * bf[0] + k * cf[0],
                        i * af[1] + j * bf[1] + k * cf[1],
                        i * af[2] + j * bf[2] + k * cf[2],
                    ))
                    ii, jj, kk = mp.iv.mpf(i), mp.iv.mpf(j), mp.iv.mpf(k)
                    grid_iv[i][j] = normalize3_iv((
                        ii * aiv[0] + jj * biv[0] + kk * civ[0],
                        ii * aiv[1] + jj * biv[1] + kk * civ[1],
                        ii * aiv[2] + jj * biv[2] + kk * civ[2],
                    ))
            for i in range(f):
                for j in range(f - i):
                    nxt_f.append((grid_f[i][j], grid_f[i + 1][j], grid_f[i][j + 1]))
                    nxt_iv.append((grid_iv[i][j], grid_iv[i + 1][j], grid_iv[i][j + 1]))
                    if i + j + 1 < f:
                        nxt_f.append((grid_f[i + 1][j], grid_f[i + 1][j + 1], grid_f[i][j + 1]))
                        nxt_iv.append((grid_iv[i + 1][j], grid_iv[i + 1][j + 1], grid_iv[i][j + 1]))
        tri_f, tri_iv = nxt_f, nxt_iv

    canon_f = []
    canon_iv = []
    seen = {}

    def quant_v(v):
        return (round(v[0] * 1_000_000_000.0), round(v[1] * 1_000_000_000.0), round(v[2] * 1_000_000_000.0))

    for tf, tiv in zip(tri_f, tri_iv):
        for c in range(3):
            cv, sgn = canonical_sign_f(tf[c])
            key = quant_v(cv)
            if key not in seen:
                found = None
                for idx, ex in enumerate(canon_f):
                    if dot3_f(ex, cv) > 1.0 - 1e-11:
                        found = idx
                        break
                if found is not None:
                    seen[key] = found
                else:
                    idx = len(canon_f)
                    seen[key] = idx
                    canon_f.append(cv)
                    if sgn < 0:
                        canon_iv.append((-tiv[c][0], -tiv[c][1], -tiv[c][2]))
                    else:
                        canon_iv.append(tiv[c])

    m = len(canon_f)
    full_f = list(canon_f) + [(-v[0], -v[1], -v[2]) for v in canon_f]

    def lookup_full(v):
        cv, sgn = canonical_sign_f(v)
        key = quant_v(cv)
        base = seen[key] if key in seen else max(range(m), key=lambda i: dot3_f(canon_f[i], cv))
        return base if sgn > 0 else base + m

    facets = []
    for a, b, c in tri_f:
        ia, ib, ic = lookup_full(a), lookup_full(b), lookup_full(c)
        n = cross3_f(sub3_f(full_f[ib], full_f[ia]), sub3_f(full_f[ic], full_f[ia]))
        facets.append((ia, ib, ic) if dot3_f(n, full_f[ia]) >= 0.0 else (ia, ic, ib))

    lawson_delaunay_flip(full_f, facets)
    return canon_f, canon_iv, full_f, facets


def exact_int_square_3limb(A_int):
    """
    Exact arbitrary-precision integer matrix square A_int @ A_int via 15-bit limbs:
      A = A0 + 2^15 A1 + 2^30 A2  (0 <= A0, A1 < 2^15, |A2| < 2^15).
    Every limb product has max magnitude <= 981 * (2^15)^2 ~ 1.05e12 << 2^53,
    so every float64 BLAS matmul is 100% bit-exact integer arithmetic.
    Returns exact int64 arrays (P0, P1, P2, P3, P4) such that
      A^2 = P0 + 2^15 P1 + 2^30 P2 + 2^45 P3 + 2^60 P4 identically in Z.
    """
    mask = (1 << 15) - 1
    A0 = (A_int & mask).astype(np.float64)
    A1 = ((A_int >> 15) & mask).astype(np.float64)
    A2 = (A_int >> 30).astype(np.float64)
    assert np.max(np.abs(A2)) < (1 << 14), "Limb overflow in exact_int_square_3limb"

    def exact_mm(X, Y):
        M = X @ Y
        assert np.max(np.abs(M)) < 1e15, "Float64 exactness guard tripped"
        return np.rint(M).astype(np.int64)

    P0 = exact_mm(A0, A0)
    P01 = exact_mm(A0, A1)
    P02 = exact_mm(A0, A2)
    P11 = exact_mm(A1, A1)
    P12 = exact_mm(A1, A2)
    P22 = exact_mm(A2, A2)
    P1 = P01 + P01.T
    P2 = P02 + P02.T + P11
    P3 = P12 + P12.T
    P4 = P22
    return (P0, P1, P2, P3, P4)


def limbs_to_int(limbs, i, j):
    P0, P1, P2, P3, P4 = limbs
    return (
        int(P0[i, j])
        + (int(P1[i, j]) << 15)
        + (int(P2[i, j]) << 30)
        + (int(P3[i, j]) << 45)
        + (int(P4[i, j]) << 60)
    )


def verify_lower_bound(data_dir):
    t0 = time.time()
    mat_path = os.path.join(data_dir, "kg3_lower_91x321_matrix.txt")
    vec_path = os.path.join(data_dir, "kg3_lower_91x321_vectors.json")

    with open(mat_path, "r", encoding="ascii") as f:
        n, m, lb = map(int, f.readline().split())
        mat = [list(map(int, line.split())) for line in f if line.strip()]
    assert n == 91 and m == 321 and lb == 229997168
    assert len(mat) == n and all(len(r) == m for r in mat)

    with open(vec_path, "r", encoding="ascii") as f:
        vdata = json.load(f)

    alice = vdata["alice_vectors"]
    bob = vdata["bob_vectors"]
    assert len(alice) == n and len(bob) == m

    # 1. Exact Pythagorean unit-sphere verification for all 412 vectors
    for idx, vec in enumerate(alice):
        x, y, z = vec["coords"]
        d = vec["den"]
        assert d > 0 and x * x + y * y + z * z == d * d, f"Alice vector {idx} failed unit check"
    for idx, vec in enumerate(bob):
        x, y, z = vec["coords"]
        d = vec["den"]
        assert d > 0 and x * x + y * y + z * z == d * d, f"Bob vector {idx} failed unit check"

    # 2. Verify classical optimal witness a* if present
    if "optimal_classical_alice_signs" in vdata:
        a_star = vdata["optimal_classical_alice_signs"]
        assert len(a_star) == n and all(s in (-1, 1) for s in a_star)
        col = [sum(a_star[i] * mat[i][j] for i in range(n)) for j in range(m)]
        l1_val = sum(abs(x) for x in col)
        assert l1_val == lb, f"Witness L1 mismatch: {l1_val} != {lb}"

    # 3. Exact rational Q_3(M) = sum_{i,j} M_{ij} <u_i, v_j> via Fraction
    v_by_den = defaultdict(list)
    for j, vr in enumerate(bob):
        v_by_den[vr["den"]].append((j, vr["coords"]))

    q_exact = Fraction(0, 1)
    for i in range(n):
        un, ud = alice[i]["coords"], alice[i]["den"]
        row = mat[i]
        row_sum = Fraction(0, 1)
        for vd, items in v_by_den.items():
            s0 = s1 = s2 = 0
            for j, vn in items:
                mij = row[j]
                if mij:
                    s0 += mij * vn[0]
                    s1 += mij * vn[1]
                    s2 += mij * vn[2]
            num = un[0] * s0 + un[1] * s1 + un[2] * s2
            if num:
                row_sum += Fraction(num, ud * vd)
        q_exact += row_sum

    if "exact_q3_numerator" in vdata and "exact_q3_denominator" in vdata:
        assert str(q_exact.numerator) == vdata["exact_q3_numerator"]
        assert str(q_exact.denominator) == vdata["exact_q3_denominator"]

    # 4. Exact rational inequalities
    assert q_exact.numerator * 10**9 >= 1438842579 * q_exact.denominator * lb
    assert q_exact.numerator * 10**6 >= 1438842 * q_exact.denominator * lb

    q_iv = mp.iv.mpf(q_exact.numerator) / mp.iv.mpf(q_exact.denominator)
    ratio_iv = q_iv / mp.iv.mpf(lb)
    vc_hi_iv = mp.iv.mpf(1) / ratio_iv
    assert iv_lo(ratio_iv) >= mp.mpf("1.438842579")

    print(
        f"[LOWER] Verified 412/412 exact Pythagorean vectors + exact Fraction Q_3(M) ({time.time() - t0:.2f}s)\n"
        f"        L_1(M)       = {lb} (exhaustively certified by verify_ibb.c)\n"
        f"        K_G(3) >=    = {mp.nstr(iv_lo(ratio_iv), 25)} >= 1.438842579\n"
        f"        v_c^Wer <=   = {mp.nstr(iv_hi(vc_hi_iv), 15)} <= 0.6950031"
    )
    return {
        "q3_lo": mp.nstr(iv_lo(q_iv), 30),
        "ratio_lo": mp.nstr(iv_lo(ratio_iv), 30),
        "vc_hi": mp.nstr(iv_hi(vc_hi_iv), 20),
    }


def verify_upper_bound(data_dir, write_summary=False):
    t0 = time.time()
    atoms_path = os.path.join(data_dir, "kg3_upper_m981_69200_atoms.txt.gz")

    # 1. Build exact 60-element chiral icosahedral group I and ico_2x7_m981 in 80-digit mpmath.iv
    group_f, group_iv = build_icosahedral_group_iv()
    canon_f, canon_iv, full_f, facets = build_geodesic_iv([2, 7])
    m = len(canon_f)
    assert m == 981 and len(facets) == 3920

    # Verify unit norm of every vertex in mpmath.iv
    tol_unit = mp.mpf("1e-70")
    v_max_hi = mp.mpf(0)
    for i, v in enumerate(canon_iv):
        n2 = dot3_iv(v, v)
        assert iv_lo(n2) <= 1 <= iv_hi(n2) and (iv_hi(n2) - iv_lo(n2)) < tol_unit, f"Vertex {i} norm error"
        v_max_hi = max(v_max_hi, iv_hi(mp.iv.sqrt(n2)))

    # Certify orthogonality ||G_g^T G_g - I_3||_F <= eps_R_hi for all 60 rotations G_g in I
    eps_R_hi = mp.mpf(0)
    for g in range(60):
        Giv = group_iv[g]
        err_sq = mp.iv.mpf(0)
        for r_idx in range(3):
            for c_idx in range(3):
                gtg = (
                    Giv[0][r_idx] * Giv[0][c_idx]
                    + Giv[1][r_idx] * Giv[1][c_idx]
                    + Giv[2][r_idx] * Giv[2][c_idx]
                )
                diff = gtg - (mp.iv.mpf(1) if r_idx == c_idx else mp.iv.mpf(0))
                ad = mp.iv.mpf(iv_abs_hi(diff))
                err_sq += ad * ad
        eps_R_hi = max(eps_R_hi, iv_hi(mp.iv.sqrt(err_sq)))
    assert eps_R_hi < mp.mpf("1e-60"), f"Group orthogonality error too large: {eps_R_hi}"

    # Compute signed permutation action of I on the 981 canonical antipodal pairs
    perm = [[0] * m for _ in range(60)]
    signs = [[1] * m for _ in range(60)]
    verts_np = np.array(canon_f, dtype=np.float64)
    for g in range(60):
        G_np = np.array(group_f[g], dtype=np.float64)
        imgs = verts_np @ G_np.T
        dots = imgs @ verts_np.T
        abs_dots = np.abs(dots)
        bj = np.argmax(abs_dots, axis=1)
        best_abs = abs_dots[np.arange(m), bj]
        assert np.all(best_abs > 1.0 - 1e-9), "Polyhedron not I-invariant"
        best_s = np.where(dots[np.arange(m), bj] >= 0.0, 1, -1)
        perm[g] = bj.tolist()
        signs[g] = best_s.tolist()
        assert len(set(perm[g])) == m, f"Permutation g={g} is not bijective on {m} antipodal pairs"

    # Exact 80-digit mpmath.iv verification of I_h invariance across all 60 x 981 pairs!
    tol_sym = mp.mpf("1e-60")
    eps_V_hi = mp.mpf(0)
    for g in range(60):
        Giv = group_iv[g]
        pg = perm[g]
        sg = signs[g]
        for i in range(m):
            img = mat3_vec_iv(Giv, canon_iv[i])
            j = pg[i]
            s = sg[i]
            exp = canon_iv[j] if s > 0 else (-canon_iv[j][0], -canon_iv[j][1], -canon_iv[j][2])
            diff_v = sub3_iv(img, exp)
            for c in range(3):
                assert max(abs(iv_lo(diff_v[c])), abs(iv_hi(diff_v[c]))) < tol_sym, (
                    f"I_h invariance failed at g={g}, i={i}, c={c}"
                )
            eps_V_hi = max(eps_V_hi, norm3_hi_iv(diff_v))
    assert eps_V_hi < tol_sym * 2, f"Vertex invariance norm error too large: {eps_V_hi}"

    # Vertex orbits under I
    vertex_orbit = [-1] * m
    orbit_reps = []
    for i in range(m):
        if vertex_orbit[i] == -1:
            oid = len(orbit_reps)
            orbit_reps.append(i)
            for g in range(60):
                vertex_orbit[perm[g][i]] = oid

    print(f"[UPPER 1/5] Built & verified ico_2x7_m981 (m={m}, facets={len(facets)}, "
          f"v_orbits={len(orbit_reps)}) in 80-digit mpmath.iv ({time.time() - t0:.2f}s)")

    # 2. Certify polyhedron topology, solid angle == 4*pi, convexity, eta, hbar, rbar, Var(r), sigma
    t1 = time.time()
    full_iv = list(canon_iv) + [(-v[0], -v[1], -v[2]) for v in canon_iv]

    dir_edges = {}
    for fi, (a, b, c) in enumerate(facets):
        for u, v in ((a, b), (b, c), (c, a)):
            assert (u, v) not in dir_edges, f"Duplicate directed edge ({u}, {v})"
            dir_edges[(u, v)] = fi
    for (u, v) in dir_edges:
        assert (v, u) in dir_edges, f"Missing twin edge ({v}, {u})"

    normals_iv = []
    d_iv_list = []
    n_max_hi = mp.mpf(0)
    total_omega = mp.iv.mpf(0)
    rbar_sum = mp.iv.mpf(0)
    det_sum = mp.iv.mpf(0)
    two = mp.iv.mpf(2)
    half = mp.iv.mpf(1) / 2

    for fi, (a, b, c) in enumerate(facets):
        va, vb, vc = full_iv[a], full_iv[b], full_iv[c]
        n = normalize3_iv(cross3_iv(sub3_iv(vb, va), sub3_iv(vc, va)))
        n_max_hi = max(n_max_hi, iv_hi(norm3_iv(n)))
        # For the 3 incident vertices (va, vb, vc), <n_F, va> = <n_F, vb> = <n_F, vc> = d_F holds
        # as an exact algebraic identity because (vb - va) . ((vb - va) x (vc - va)) === 0 and
        # (vc - va) . ((vb - va) x (vc - va)) === 0. We verify their interval enclosures overlap
        # and take their convex hull d_iv to conservatively enclose d_F.
        da, db, dc = dot3_iv(n, va), dot3_iv(n, vb), dot3_iv(n, vc)
        assert iv_lo(da) > 0 and iv_lo(db) > 0 and iv_lo(dc) > 0
        assert max(iv_lo(da), iv_lo(db), iv_lo(dc)) <= min(iv_hi(da), iv_hi(db), iv_hi(dc)), (
            f"Facet {fi} support-height enclosures failed to overlap"
        )
        d_iv = mp.iv.mpf([min(iv_lo(da), iv_lo(db), iv_lo(dc)), max(iv_hi(da), iv_hi(db), iv_hi(dc))])
        normals_iv.append(n)
        d_iv_list.append(d_iv)

        det = dot3_iv(va, cross3_iv(vb, vc))
        assert iv_lo(det) > 0
        det_sum += det
        denom = 1 + dot3_iv(va, vb) + dot3_iv(vb, vc) + dot3_iv(vc, va)
        assert iv_lo(denom) > 0
        omega = two * atan_iv(det / denom)
        total_omega += omega

        # Exact Stokes integral int_F u dS(u) = 0.5 * sum_edge arccos(P.Q) * (P x Q)/||P x Q||
        vec_int = [mp.iv.mpf(0), mp.iv.mpf(0), mp.iv.mpf(0)]
        for vp, vq in ((va, vb), (vb, vc), (vc, va)):
            dp = dot3_iv(vp, vq)
            dp_c = mp.iv.mpf([max(iv_lo(dp), mp.mpf(-1)), min(iv_hi(dp), mp.mpf(1))])
            theta = acos_iv(dp_c)
            edge_n = normalize3_iv(cross3_iv(vp, vq))
            coeff = half * theta
            for k in range(3):
                vec_int[k] += coeff * edge_n[k]
        n_dot_vec = dot3_iv(n, vec_int)
        assert iv_lo(n_dot_vec) > 0
        rbar_sum += (d_iv * (omega * omega)) / n_dot_vec

    pi_iv = mp.iv.pi
    four_pi = 4 * pi_iv
    eight_pi = 8 * pi_iv
    assert iv_lo(total_omega) <= iv_hi(four_pi) and iv_hi(total_omega) >= iv_lo(four_pi), (
        "Total solid angle failed to enclose 4*pi"
    )

    # Rigorous supporting-plane convexity across ALL 3,920 x 1,959 non-incident facet-vertex pairs
    # with ZERO float64 prefiltering and strict UPPER-endpoint certification (sup(n_F . v - d_F) < 0):
    #   (a) Partition all 3,920 facets into exact I_h orbits under Q = s * G_g (g in 0..59, s in {+1, -1})
    #       using the bijective vertex permutations perm_full certified above.
    #   (b) Certify ||n_F - s * G_g * n_{F0}||_2 <= eps_n_hi and |d_F - d_{F0}| <= eps_d_hi for all 3,920 facets.
    #   (c) Exhaustively check ALL (canonical facet rep F0, non-incident vertex v) pairs directly in
    #       80-digit outward-rounded mpmath.iv, requiring STRICT upper endpoint iv_hi(slack) < 0.
    #   (d) Combine max_rep_slack_hi with the exact algebraic transfer error bound for all 3,920 facets:
    #       <n_F, v> - d_F = (<n_0, v_0> - d_0) + <n_F - Q n_0, v> + <Q n_0, v - Q v_0>
    #                        + <(G_g^T G_g - I_3) n_0, v_0> + (d_0 - d_F) < 0.
    perm_full = []
    for g in range(60):
        pf = [0] * (2 * m)
        pg, sg = perm[g], signs[g]
        for i in range(m):
            j = pg[i]
            if sg[i] > 0:
                pf[i] = j
                pf[i + m] = j + m
            else:
                pf[i] = j + m
                pf[i + m] = j
        assert len(set(pf)) == 2 * m, f"Full vertex permutation g={g} is not bijective"
        perm_full.append(pf)

    facet_map = {tuple(sorted(f)): fi for fi, f in enumerate(facets)}
    assert len(facet_map) == len(facets), "Duplicate unordered facet triple"

    facet_orbit_src = [None] * len(facets)
    facet_reps = []
    for fi, (a, b, c) in enumerate(facets):
        if facet_orbit_src[fi] is not None:
            continue
        facet_reps.append(fi)
        for g in range(60):
            pf = perm_full[g]
            for s_sign, shift in ((1, 0), (-1, m)):
                ta = (pf[a] + shift) % (2 * m)
                tb = (pf[b] + shift) % (2 * m)
                tc = (pf[c] + shift) % (2 * m)
                key = tuple(sorted((ta, tb, tc)))
                assert key in facet_map, f"Polyhedron facets not I_h-invariant at facet {fi}, g={g}, s={s_sign}"
                fj = facet_map[key]
                if facet_orbit_src[fj] is None:
                    facet_orbit_src[fj] = (fi, g, s_sign)

    assert all(src is not None for src in facet_orbit_src), "Uncovered facet in I_h orbit partition"

    eps_n_hi = mp.mpf(0)
    eps_d_hi = mp.mpf(0)
    for fi, (rep_fi, g, s_sign) in enumerate(facet_orbit_src):
        a0, b0, c0 = facets[rep_fi]
        pf = perm_full[g]
        shift = 0 if s_sign > 0 else m
        assert tuple(sorted(facets[fi])) == tuple(sorted((
            (pf[a0] + shift) % (2 * m),
            (pf[b0] + shift) % (2 * m),
            (pf[c0] + shift) % (2 * m),
        ))), f"Facet orbit vertex-set mismatch at facet {fi}"
        rot_n = mat3_vec_iv(group_iv[g], normals_iv[rep_fi])
        if s_sign < 0:
            rot_n = (-rot_n[0], -rot_n[1], -rot_n[2])
        eps_n_hi = max(eps_n_hi, norm3_hi_iv(sub3_iv(normals_iv[fi], rot_n)))
        d_diff = d_iv_list[fi] - d_iv_list[rep_fi]
        eps_d_hi = max(eps_d_hi, iv_abs_hi(d_diff))
    assert eps_n_hi < mp.mpf("1e-50") and eps_d_hi < mp.mpf("1e-50"), (
        f"Facet I_h transfer error too large: eps_n={eps_n_hi}, eps_d={eps_d_hi}"
    )

    max_rep_slack_hi = mp.mpf("-1e9")
    checked_pairs = 0
    for rep_fi in facet_reps:
        a0, b0, c0 = facets[rep_fi]
        n0 = normals_iv[rep_fi]
        d0 = d_iv_list[rep_fi]
        for vi in range(2 * m):
            if vi == a0 or vi == b0 or vi == c0:
                continue  # Exact algebraic equality <n_F, v> == d_F for the 3 incident vertices
            slack = dot3_iv(n0, full_iv[vi]) - d0
            sh = iv_hi(slack)
            assert sh < 0, f"Strict upper-endpoint convexity failed at rep facet {rep_fi}, vertex {vi}: hi={sh}"
            if sh > max_rep_slack_hi:
                max_rep_slack_hi = sh
            checked_pairs += 1
    assert checked_pairs == len(facet_reps) * (2 * m - 3)

    transfer_err_iv = (
        mp.iv.mpf(eps_n_hi) * mp.iv.mpf(v_max_hi)
        + mp.iv.mpf(n_max_hi) * mp.iv.sqrt(1 + mp.iv.mpf(eps_R_hi)) * mp.iv.mpf(eps_V_hi)
        + mp.iv.mpf(eps_R_hi) * mp.iv.mpf(n_max_hi) * mp.iv.mpf(v_max_hi)
        + mp.iv.mpf(eps_d_hi)
    )
    transfer_err_hi = iv_hi(transfer_err_iv)
    global_max_slack_hi = iv_hi(mp.iv.mpf(max_rep_slack_hi) + transfer_err_iv)
    assert global_max_slack_hi < 0, (
        f"Global supporting-plane convexity failed across all 3,920 facets: hi={global_max_slack_hi}"
    )

    eta_lo = min(iv_lo(d) for d in d_iv_list)
    eta_hi = min(iv_hi(d) for d in d_iv_list)

    # Minkowski mean-width hbar(P) = (1 / 8*pi) * sum_e ||u - v|| * arccos(n1 . n2)
    mw_iv = mp.iv.mpf(0)
    num_edges = 0
    for (u, v), f1 in dir_edges.items():
        if u >= v:
            continue
        num_edges += 1
        f2 = dir_edges[(v, u)]
        length = norm3_iv(sub3_iv(full_iv[u], full_iv[v]))
        c_iv = dot3_iv(normals_iv[f1], normals_iv[f2])
        c_lo = max(iv_lo(c_iv), mp.mpf(-1))
        c_hi = min(iv_hi(c_iv), mp.mpf(1))
        if c_hi >= 1 and c_lo > mp.mpf("1") - mp.mpf("1e-60"):
            hi_ang = iv_hi(acos_iv(mp.iv.mpf(c_lo)))
            theta_iv = mp.iv.mpf([mp.mpf(0), hi_ang])
        else:
            theta_iv = acos_iv(mp.iv.mpf([c_lo, c_hi]))
        mw_iv += length * theta_iv
    assert num_edges == 5880

    hbar_iv = mw_iv / eight_pi
    hbar_lo = iv_lo(hbar_iv)
    rbar_iv = rbar_sum / four_pi
    rbar_lo = iv_lo(rbar_iv)
    r3_iv = det_sum / eight_pi

    # Exact-volume third-moment variance bound:
    #   Since r_P(u) in [eta_lo, 1], (1 - r)^2 (r - eta_lo) >= 0,
    #   so E[r^2] <= (E[r^3] + (1 + 2*eta_lo)*E[r] - eta_lo) / (2 + eta_lo).
    #   For x >= 1/2, g(x) = ((1 + 2*eta_lo)/(2 + eta_lo))*x - x^2 is strictly decreasing.
    assert rbar_lo >= mp.mpf("0.5")
    eta_pt = mp.iv.mpf(eta_lo)
    rbar_pt = mp.iv.mpf(rbar_lo)
    r3_hi_pt = mp.iv.mpf(iv_hi(r3_iv))
    var_pop_ub = iv_hi(((1 - eta_pt) ** 2) / 4)
    e_r2_ub = (r3_hi_pt + (1 + 2 * eta_pt) * rbar_pt - eta_pt) / (2 + eta_pt)
    var_vol_ub = max(mp.mpf(0), iv_hi(e_r2_ub - rbar_pt * rbar_pt))
    var_r_ub = min(var_vol_ub, var_pop_ub)

    one_minus_h2 = 1 - mp.iv.mpf(hbar_lo) ** 2
    sigma_ub = iv_hi(mp.iv.sqrt(mp.iv.mpf(var_r_ub) * mp.iv.mpf(max(mp.mpf(0), iv_hi(one_minus_h2)))))

    # Krivine's universal Grothendieck bound K_G <= pi / (2 * ln(1 + sqrt(2)))
    kg_krivine_iv = pi_iv / (2 * mp.iv.log(1 + mp.iv.sqrt(2)))
    kg_krivine_hi = iv_hi(kg_krivine_iv)

    print(
        f"[UPPER 2/5] Geometry certified ({time.time() - t1:.2f}s): "
        f"facet_orbits={len(facet_reps)}, max_slack_hi={mp.nstr(global_max_slack_hi, 10)} < 0 "
        f"(transfer_err<={mp.nstr(transfer_err_hi, 5)}), "
        f"eta >= {mp.nstr(eta_lo, 15)}, rbar >= {mp.nstr(rbar_lo, 15)}, "
        f"hbar >= {mp.nstr(hbar_lo, 15)}, sigma <= {mp.nstr(sigma_ub, 12)}"
    )

    # 3. Build exact I_h symmetric orbit space (d_orb = 8,242) and verify symmetry/zero-forced entries
    t2 = time.time()
    total_entries = m * m
    orbit_of = np.full(total_entries, -1, dtype=np.int32)
    sign_of = np.zeros(total_entries, dtype=np.int8)
    visited = np.zeros(total_entries, dtype=np.bool_)
    weight = []
    orbit_rep_ij = []

    for i in range(m):
        for j in range(m):
            idx = i * m + j
            if visited[idx]:
                continue
            members = {}
            zero_forced = False
            for g in range(60):
                gi = perm[g][i]
                gj = perm[g][j]
                gs = signs[g][i] * signs[g][j]
                k1 = gi * m + gj
                prev = members.get(k1)
                if prev is not None:
                    if prev != gs:
                        zero_forced = True
                else:
                    members[k1] = gs
                k2 = gj * m + gi
                prev2 = members.get(k2)
                if prev2 is not None:
                    if prev2 != gs:
                        zero_forced = True
                else:
                    members[k2] = gs
            for k in members:
                visited[k] = True
            if not zero_forced:
                oid = len(weight)
                weight.append(len(members))
                orbit_rep_ij.append((i, j))
                for k, s in members.items():
                    orbit_of[k] = oid
                    sign_of[k] = s

    d_orb = len(weight)
    assert d_orb == 8242, f"Expected d_orb=8242, got {d_orb}"

    # Verify exact symmetry + I_h invariance of (orbit_of, sign_of) and zero-forced Gram dots
    orb_2d = orbit_of.reshape((m, m))
    sgn_2d = sign_of.reshape((m, m))
    assert np.array_equal(orb_2d, orb_2d.T) and np.array_equal(sgn_2d, sgn_2d.T)
    for g in range(60):
        pg = np.array(perm[g], dtype=np.int32)
        sg = np.array(signs[g], dtype=np.int8)
        o_img = orb_2d[np.ix_(pg, pg)]
        s_img = sgn_2d[np.ix_(pg, pg)]
        assert np.array_equal(o_img, orb_2d)
        nz = orb_2d >= 0
        expected_s = (sg[:, None] * sg[None, :]) * sgn_2d
        assert np.array_equal(s_img[nz], expected_s[nz])

    zf_i, zf_j = np.where(orb_2d < 0)
    for i_z, j_z in zip(zf_i.tolist(), zf_j.tolist()):
        g_ij = dot3_iv(canon_iv[i_z], canon_iv[j_z])
        assert max(abs(iv_lo(g_ij)), abs(iv_hi(g_ij))) < tol_sym, f"Zero-forced ({i_z},{j_z}) nonzero!"

    print(f"[UPPER 3/5] Orbit space verified (d_orb={d_orb}, zero_forced={len(zf_i)}) ({time.time() - t2:.2f}s)")

    # 4. Load K = 8,024 exact rational atoms and accumulate exact integer orbit sums
    t3 = time.time()
    with gzip.open(atoms_path, "rt", encoding="ascii") as f:
        m_hdr, k_hdr, weight_den = map(int, f.readline().split())
        assert m_hdr == m and k_hdr == 8024 and weight_den == 10**15
        weights = np.empty(k_hdr, dtype=np.int64)
        A = np.empty((k_hdr, m), dtype=np.int8)
        B = np.empty((k_hdr, m), dtype=np.int8)
        for idx in range(k_hdr):
            parts = f.readline().split()
            wk = int(parts[0])
            assert wk > 0, f"Non-positive weight at atom {idx}"
            weights[idx] = wk
            astr, bstr = parts[1], parts[2]
            assert len(astr) == m and len(bstr) == m
            a_arr = np.frombuffer(astr.encode("ascii"), dtype=np.uint8)
            b_arr = np.frombuffer(bstr.encode("ascii"), dtype=np.uint8)
            assert np.all((a_arr == 43) | (a_arr == 45))
            assert np.all((b_arr == 43) | (b_arr == 45))
            A[idx] = np.where(a_arr == 43, 1, -1)
            B[idx] = np.where(b_arr == 43, 1, -1)

    assert int(np.sum(weights, dtype=object)) == weight_den, "Atom weights do not sum to 10^15!"

    # Exact integer matrix C = A^T diag(weights) B via 25-bit weight split (every float64 sum < 3e11 << 2^53!)
    split_shift = 25
    split_mask = (1 << split_shift) - 1
    w_lo = (weights & split_mask).astype(np.float64)
    w_hi = (weights >> split_shift).astype(np.float64)
    Af = A.astype(np.float64)
    Bf = B.astype(np.float64)
    C_lo = np.rint((Af * w_lo[:, None]).T @ Bf).astype(np.int64)
    C_hi = np.rint((Af * w_hi[:, None]).T @ Bf).astype(np.int64)
    # Cross-check exact bit-identity on 200 deterministic entries using pure Python arbitrary-precision int
    w_list = weights.tolist()
    for step in range(200):
        ii = (step * 37) % m
        jj = (step * 73 + 11) % m
        ai_col = A[:, ii].tolist()
        bj_col = B[:, jj].tolist()
        exact_val = sum(w_list[k] * ai_col[k] * bj_col[k] for k in range(k_hdr))
        split_val = int(C_lo[ii, jj]) + (int(C_hi[ii, jj]) << split_shift)
        assert exact_val == split_val, f"Exact integer split mismatch at ({ii},{jj})"

    # Accumulate exact Python int orbit sums total_num[r] = sum_{(i,j) in O_r} s_{ij} * C_{ij}
    total_lo = np.zeros(d_orb, dtype=np.int64)
    total_hi = np.zeros(d_orb, dtype=np.int64)
    valid_mask = orbit_of >= 0
    np.add.at(total_lo, orbit_of[valid_mask], sign_of[valid_mask].astype(np.int64) * C_lo.ravel()[valid_mask])
    np.add.at(total_hi, orbit_of[valid_mask], sign_of[valid_mask].astype(np.int64) * C_hi.ravel()[valid_mask])
    total_num = [int(total_lo[r]) + (int(total_hi[r]) << split_shift) for r in range(d_orb)]

    # Exact rational target visibility v* = 691999400420 / 10^12
    v_star_num = 691999400420
    v_star_den = 10**12
    v_star_iv = mp.iv.mpf(v_star_num) / mp.iv.mpf(v_star_den)

    # Exact 80-digit mpmath.iv orbit errors E_r = v* G_r - X_r and Frobenius norm ||E||_F
    e_orb_iv = []
    e_orb_f64 = np.empty(d_orb, dtype=np.float64)
    res_sq_iv = mp.iv.mpf(0)
    for r in range(d_orb):
        wr = weight[r]
        ir, jr = orbit_rep_ij[r]
        sr = int(sign_of[ir * m + jr])
        raw_dot = dot3_iv(canon_iv[ir], canon_iv[jr])
        g_r = raw_dot if sr > 0 else -raw_dot
        x_r = mp.iv.mpf(total_num[r]) / mp.iv.mpf(weight_den * wr)
        diff = v_star_iv * g_r - x_r
        e_orb_iv.append(diff)
        e_orb_f64[r] = iv_mid_f(diff)
        res_sq_iv += mp.iv.mpf(wr) * (diff * diff)

    sym_cushion = mp.iv.mpf(m * m) * (mp.iv.mpf([-mp.mpf("1e-55"), mp.mpf("1e-55")]) ** 2)
    res_sq_iv += sym_cushion
    res_frob_hi = iv_hi(mp.iv.sqrt(res_sq_iv))
    print(f"[UPPER 4/5] Accumulated {k_hdr} exact atoms; eps_F <= {mp.nstr(res_frob_hi, 15)} ({time.time() - t3:.2f}s)")

    # 5. Exact I_h-invariant PSD-splitting residual absorption: E = S_+^2 - S_-^2 + R
    t4 = time.time()
    E_f64 = np.zeros((m, m), dtype=np.float64)
    E_f64[orb_2d >= 0] = sgn_2d[orb_2d >= 0].astype(np.float64) * e_orb_f64[orb_2d[orb_2d >= 0]]
    eigs, Q_eig = np.linalg.eigh(E_f64)
    sp_f = (Q_eig * np.sqrt(np.maximum(eigs, 0.0))) @ Q_eig.T
    sm_f = (Q_eig * np.sqrt(np.maximum(-eigs, 0.0))) @ Q_eig.T

    # Quantize orbit representatives of S_+, S_- to EXACT integers divided by Q_SCALE = 2^22!
    # Because E = S_+^2 - S_-^2 + R holds for ANY symmetric I_h-invariant S_+, S_-,
    # using exact rational S_+ = Sp_int / Q_SCALE, S_- = Sm_int / Q_SCALE makes
    # S_+^2 and S_-^2 100% EXACT integer arithmetic (zero rounding error in the squaring!)
    q_bits = 40
    q_scale = 1 << q_bits
    q_scale_sq_iv = mp.iv.mpf(q_scale * q_scale)

    sp_orb_int = np.empty(d_orb, dtype=np.int64)
    sm_orb_int = np.empty(d_orb, dtype=np.int64)
    for r in range(d_orb):
        ir, jr = orbit_rep_ij[r]
        sr = int(sign_of[ir * m + jr])
        sp_orb_int[r] = int(round(sr * sp_f[ir, jr] * q_scale))
        sm_orb_int[r] = int(round(sr * sm_f[ir, jr] * q_scale))

    # Build full exact integer I_h-invariant symmetric matrices Sp_int, Sm_int
    Sp_int = np.zeros((m, m), dtype=np.int64)
    Sm_int = np.zeros((m, m), dtype=np.int64)
    Sp_int[orb_2d >= 0] = sgn_2d[orb_2d >= 0].astype(np.int64) * sp_orb_int[orb_2d[orb_2d >= 0]]
    Sm_int[orb_2d >= 0] = sgn_2d[orb_2d >= 0].astype(np.int64) * sm_orb_int[orb_2d[orb_2d >= 0]]
    assert np.array_equal(Sp_int, Sp_int.T) and np.array_equal(Sm_int, Sm_int.T)

    # Exact arbitrary-precision integer matrix squares Sp_int^2 and Sm_int^2 via 3-limb split
    Sp2_limbs = exact_int_square_3limb(Sp_int)
    Sm2_limbs = exact_int_square_3limb(Sm_int)

    # Cross-check exact integer squares on 100 deterministic entries via pure Python arbitrary-precision int
    for step in range(100):
        ii = (step * 53) % m
        jj = (step * 97 + 7) % m
        rp = Sp_int[ii].tolist()
        cp = Sp_int[:, jj].tolist()
        rm = Sm_int[ii].tolist()
        cm = Sm_int[:, jj].tolist()
        assert sum(rp[k] * cp[k] for k in range(m)) == limbs_to_int(Sp2_limbs, ii, jj)
        assert sum(rm[k] * cm[k] for k in range(m)) == limbs_to_int(Sm2_limbs, ii, jj)

    # Verify d_+ = max_i (S_+^2)_{ii} and d_- = max_i (S_-^2)_{ii} across ALL m rows
    d_plus_int = max(limbs_to_int(Sp2_limbs, i, i) for i in range(m))
    d_minus_int = max(limbs_to_int(Sm2_limbs, i, i) for i in range(m))
    d_plus_hi = iv_hi(mp.iv.mpf(d_plus_int) / q_scale_sq_iv)
    d_minus_hi = iv_hi(mp.iv.mpf(d_minus_int) / q_scale_sq_iv)

    # Because Sp_int and Sm_int are verified symmetric and I_h-invariant (S_g Sp_int S_g^T = Sp_int
    # with orthogonal signed-permutation matrices S_g), Sp_int^2 - Sm_int^2 is ALGEBRAICALLY
    # guaranteed I_h-invariant and zero on all zero-forced entries! We additionally verify
    # every zero-forced entry is identically 0 in exact integer arithmetic.
    for i_z, j_z in zip(zf_i.tolist(), zf_j.tolist()):
        assert limbs_to_int(Sp2_limbs, i_z, j_z) - limbs_to_int(Sm2_limbs, i_z, j_z) == 0

    # Certify ||R||_F = ||E - (S_+^2 - S_-^2)||_F in 80-digit mpmath.iv
    r_sq_iv = sym_cushion
    for r in range(d_orb):
        ir, jr = orbit_rep_ij[r]
        sr = int(sign_of[ir * m + jr])
        d2_ij = limbs_to_int(Sp2_limbs, ir, jr) - limbs_to_int(Sm2_limbs, ir, jr)
        s2_r_iv = mp.iv.mpf(sr * d2_ij) / q_scale_sq_iv
        rem_r = e_orb_iv[r] - s2_r_iv
        r_sq_iv += mp.iv.mpf(weight[r]) * (rem_r * rem_r)
    r_frob_hi = iv_hi(mp.iv.sqrt(r_sq_iv))

    res_psd_hi, res_eff_hi = compute_effective_residual_upper(
        res_frob_hi=res_frob_hi,
        kg_krivine_hi=kg_krivine_hi,
        d_plus_hi=d_plus_hi,
        d_minus_hi=d_minus_hi,
        r_frob_hi=r_frob_hi,
    )
    # Explicit sanity check: effective residual uses initial ||E||_F vs PSD bound, never ||R||_F alone
    assert res_eff_hi == res_psd_hi and res_eff_hi > r_frob_hi and res_eff_hi < res_frob_hi

    # Final outward-rounded CRA + Radial-Voronoi upper bound on K_G(3)
    v1_lo = iv_lo(v_star_iv / (1 + mp.iv.mpf(res_eff_hi)))
    vc_linear_lo = iv_lo(mp.iv.mpf(v1_lo) * mp.iv.mpf(eta_lo) * mp.iv.mpf(hbar_lo))
    kg3_linear_hi = iv_hi(mp.iv.mpf(1) / mp.iv.mpf(vc_linear_lo))

    rh_lo = iv_lo(mp.iv.mpf(rbar_lo) * mp.iv.mpf(hbar_lo))
    term1 = mp.iv.mpf(1) / (mp.iv.mpf(v1_lo) * mp.iv.mpf(rh_lo))
    term2 = (mp.iv.mpf(kg_krivine_hi) * mp.iv.mpf(sigma_ub)) / mp.iv.mpf(rh_lo)
    kg3_radial_hi = iv_hi(term1 + term2)
    kg3_best_hi = min(kg3_linear_hi, kg3_radial_hi)
    vc_werner_lo = iv_lo(mp.iv.mpf(1) / mp.iv.mpf(kg3_best_hi))

    assert kg3_best_hi <= mp.mpf("1.447581355"), f"Bound failed: {kg3_best_hi}"
    assert vc_werner_lo >= mp.mpf("0.690807"), f"Werner visibility bound failed: {vc_werner_lo}"

    print(
        f"[UPPER 5/5] PSD-splitting + Radial-Voronoi certified ({time.time() - t4:.2f}s; total {time.time() - t0:.2f}s)\n"
        f"        d_+ <=       = {mp.nstr(d_plus_hi, 15)}, d_- <= {mp.nstr(d_minus_hi, 15)}, ||R||_F <= {mp.nstr(r_frob_hi, 12)}\n"
        f"        eps_psd <=   = {mp.nstr(res_psd_hi, 15)} (vs eps_F <= {mp.nstr(res_frob_hi, 15)}, {float(res_frob_hi / res_psd_hi):.2f}x tighter)\n"
        f"        v1_local >=  = {mp.nstr(v1_lo, 22)}\n"
        f"        K_G(3) lin <=  {mp.nstr(kg3_linear_hi, 22)}\n"
        f"        K_G(3) rad <=  {mp.nstr(kg3_radial_hi, 22)} <= 1.447581355\n"
        f"        v_c^Wer >=   = {mp.nstr(vc_werner_lo, 15)} >= 0.690807"
    )

    summary = {
        "poly_name": "ico_2x7_m981",
        "m": m,
        "num_vertices": 2 * m,
        "num_facets": len(facets),
        "num_edges": num_edges,
        "d_orb": d_orb,
        "num_atoms": k_hdr,
        "weight_den": weight_den,
        "v_star_num": v_star_num,
        "v_star_den": v_star_den,
        "eta_lo": mp.nstr(eta_lo, 30),
        "rbar_lo": mp.nstr(rbar_lo, 30),
        "hbar_lo": mp.nstr(hbar_lo, 30),
        "e_r3_hi": mp.nstr(iv_hi(r3_iv), 30),
        "var_r_ub": mp.nstr(var_r_ub, 20),
        "sigma_ub": mp.nstr(sigma_ub, 20),
        "kg_krivine_hi": mp.nstr(kg_krivine_hi, 30),
        "res_frob_hi": mp.nstr(res_frob_hi, 20),
        "res_psd_hi": mp.nstr(res_psd_hi, 20),
        "res_eff_hi": mp.nstr(res_eff_hi, 20),
        "psd_d_plus_hi": mp.nstr(d_plus_hi, 20),
        "psd_d_minus_hi": mp.nstr(d_minus_hi, 20),
        "psd_rem_frob_hi": mp.nstr(r_frob_hi, 20),
        "v1_local_lo": mp.nstr(v1_lo, 30),
        "vc_linear_lo": mp.nstr(vc_linear_lo, 30),
        "vc_werner_lo": mp.nstr(vc_werner_lo, 30),
        "kg3_upper_linear_hi": mp.nstr(kg3_linear_hi, 30),
        "kg3_upper_radial_hi": mp.nstr(kg3_radial_hi, 30),
        "kg3_upper_hi": mp.nstr(kg3_best_hi, 30),
        "certified_upper_bound_le": "1.447581355",
    }

    summary_path = os.path.join(data_dir, "kg3_upper_m981_summary.json")
    if write_summary:
        with open(summary_path, "w", encoding="ascii") as f:
            json.dump(summary, f, indent=2)
            f.write("\n")
        print(f"[UPPER] Wrote {summary_path}")
    elif os.path.exists(summary_path):
        with open(summary_path, "r", encoding="ascii") as f:
            archived = json.load(f)
        assert archived["m"] == m and archived["d_orb"] == d_orb and archived["num_atoms"] == k_hdr
        assert mp.mpf(summary["kg3_upper_hi"]) <= mp.mpf("1.447581355")
        print(f"[UPPER] Cross-checked against {summary_path}: PASS")

    return summary


def compute_effective_residual_upper(res_frob_hi, kg_krivine_hi, d_plus_hi, d_minus_hi, r_frob_hi):
    """
    Rigorous outward-rounded upper bound on ||E||_{L_{m,m}}:
        min(||E||_F, K_G^{Krivine} * (d_+ + d_-) + ||R||_F).
    Strictly preserves the distinction between initial residual ||E||_F (res_frob_hi)
    and post-PSD remainder ||R||_F (r_frob_hi).
    """
    assert res_frob_hi >= 0 and d_plus_hi >= 0 and d_minus_hi >= 0 and r_frob_hi >= 0
    assert kg_krivine_hi >= mp.mpf("1")
    res_psd_hi = iv_hi(
        mp.iv.mpf(kg_krivine_hi) * (mp.iv.mpf(d_plus_hi) + mp.iv.mpf(d_minus_hi))
        + mp.iv.mpf(r_frob_hi)
    )
    assert res_psd_hi >= r_frob_hi, "PSD residual bound cannot be smaller than ||R||_F"
    res_eff_hi = min(res_frob_hi, res_psd_hi)
    assert res_eff_hi <= res_frob_hi and res_eff_hi <= res_psd_hi
    return res_psd_hi, res_eff_hi


def run_residual_selection_self_test():
    """Explicit non-regression test guarding against confusing res_frob_hi (||E||_F) with r_frob_hi (||R||_F)."""
    kg = mp.mpf("1.782214")
    # Case A: PSD bound improves over initial ||E||_F, but strictly dominates ||R||_F via K_G*(d_+ + d_-)
    psd_a, eff_a = compute_effective_residual_upper(
        res_frob_hi=mp.mpf("3.9e-3"),
        kg_krivine_hi=kg,
        d_plus_hi=mp.mpf("7e-5"),
        d_minus_hi=mp.mpf("7e-5"),
        r_frob_hi=mp.mpf("4.5e-12"),
    )
    assert eff_a == psd_a and eff_a > mp.mpf("2e-4") and eff_a < mp.mpf("3.9e-3")
    # Case B: Initial ||E||_F is smaller than PSD bound; must return res_frob_hi, NEVER r_frob_hi
    psd_b, eff_b = compute_effective_residual_upper(
        res_frob_hi=mp.mpf("1e-5"),
        kg_krivine_hi=kg,
        d_plus_hi=mp.mpf("7e-5"),
        d_minus_hi=mp.mpf("7e-5"),
        r_frob_hi=mp.mpf("4.5e-12"),
    )
    assert eff_b == mp.mpf("1e-5") and eff_b < psd_b and eff_b > mp.mpf("4.5e-12")
    print("[SELF-TEST] Residual selection non-regression (res_frob_hi vs r_frob_hi): PASS")


def main():
    parser = argparse.ArgumentParser(description="Standalone read-only verifier for K_G(3) two-sided bounds.")
    parser.add_argument("--data-dir", default="data", help="Directory containing archived witnesses")
    parser.add_argument("--skip-sha256", action="store_true", help="Skip SHA256SUMS check")
    parser.add_argument("--write-summary", action="store_true", help="Write data/kg3_upper_m981_summary.json")
    args = parser.parse_args()

    mp.mp.dps = 80
    mp.iv.dps = 80

    run_residual_selection_self_test()

    if not args.skip_sha256:
        verify_sha256sums(args.data_dir)

    verify_lower_bound(args.data_dir)
    verify_upper_bound(args.data_dir, write_summary=args.write_summary)
    print("\nALL_CHECKS_PASSED: 1.438842579 <= K_G(3) <= 1.447581355")


if __name__ == "__main__":
    main()
