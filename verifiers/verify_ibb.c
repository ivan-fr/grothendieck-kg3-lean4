/*
 * Standalone Read-Only Exact Integer Branch-and-Bound (IBB) Verifier
 * Certifies L_1(M) = max_{a in {+-1}^91} ||M^T a||_1 = 229,997,168
 * for the I_h-invariant 91 x 321 integer Bell matrix M.
 *
 * Author: Ivan Besevic (Independent Researcher, ORCID: 0009-0004-4124-1465)
 * License: MIT
 *
 * Pure C99 + POSIX threads, zero external dependencies, zero heuristic search:
 *   1. Loads data/kg3_lower_91x321_matrix.txt and verifies int64 overflow safety.
 *   2. Independently constructs the 60-element chiral icosahedral group I < SO(3)
 *      and verifies in EXACT int64 arithmetic that S_g M T_g^T = M for all 60 g in I.
 *   3. Verifies the 15-row I_h-invariant top orbit O_15 = {0..14} and enumerates all
 *      canonical (I x {+-1})-orbit representatives of {+-1}^15, verifying 100% coverage
 *      of all 2^15 = 32,768 sign assignments.
 *   4. Verifies a fixed bijection ROW_ORDER[91] and inductively proves every bottom
 *      suffix upper bound tails[91 - t] <= TAIL_BOUNDS[t] (t = 1..52) via exact DFS.
 *   5. Deterministically expands canonical roots to balanced work units and runs
 *      exhaustive int64 branch-and-bound on shard k/N (or all tasks if N=1) to prove
 *      that NO a in {+-1}^91 satisfies ||M^T a||_1 > 229,997,168.
 *   6. Verifies an explicit classical witness a* in {+-1}^91 achieving ||M^T a*||_1 = 229,997,168.
 *
 * Build:
 *   cc -std=c99 -O3 -Wall -Wextra -Werror -pthread verifiers/verify_ibb.c -lm -o verify_ibb
 *
 * Usage:
 *   ./verify_ibb --matrix data/kg3_lower_91x321_matrix.txt --shard 0/16 --threads 4
 */

#define _POSIX_C_SOURCE 200809L

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <inttypes.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
#include <stdatomic.h>
#include <time.h>

#define N_ROWS 91
#define N_COLS 321
#define TOP_K 15
#define TAIL_DEPTH 52
#define GROUP_SIZE 60

/* Verified explicit optimal Alice witness a* in {+-1}^91 achieving ||M^T a*||_1 = 229,997,168. */
static const char OPTIMAL_ALICE_WITNESS[N_ROWS + 1] =
    "----+--+-----------+---+-+----+----++------------+-----+--+--+--+-----------+--+-----------";

/* Verified bijection on {0..90} placing the 15-row I_h orbit {0..14} first. */
static const int ROW_ORDER[N_ROWS] = {
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14,
    76, 77, 78, 79, 80, 84, 89, 90, 73, 45, 47, 52, 56, 57, 58, 59, 68,
    24, 25, 37, 44, 18, 21, 23, 32, 46, 26, 66, 75, 72, 19, 55, 62, 61,
    51, 85, 54, 53, 74, 20, 33, 81, 30, 40, 38, 49, 22, 34, 50, 88, 65,
    69, 28, 87, 82, 43, 41, 27, 83, 70, 29, 67, 48, 35, 60, 16, 42, 31,
    17, 86, 71, 64, 63, 39, 36, 15
};

/* Claimed exact suffix upper bounds L_1(M_{bottom t}) for t = 0..52 (inductively proved below). */
static const int64_t CLAIMED_TAILS[TAIL_DEPTH + 1] = {
    0, 8965616, 12884092, 15469316, 18691923, 20602348, 22587215, 25007373,
    28129433, 30183937, 31379417, 35372727, 38694744, 41693084, 44973135, 46130220,
    50504212, 52937635, 54470499, 56727353, 59409159, 60512647, 64583837, 65874531,
    68298651, 70963212, 74847829, 77668191, 79269654, 81347960, 83713504, 86006015,
    90053809, 93442009, 97334203, 98266315, 98885173, 101274375, 104371184, 106293805,
    108187584, 111127678, 113451917, 115667530, 118703179, 122350240, 124855470, 130518565,
    132031634, 134054211, 135183927, 137974244, 139636890
};

static int64_t M_ORIG[N_ROWS][N_COLS];
static int64_t FLAT_MAT[N_ROWS * N_COLS];
static int64_t TAILS[N_ROWS + 1];
static int64_t TARGET_LB = 0;

static inline int64_t i64_abs(int64_t x) { return x < 0 ? -x : x; }

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

/* --- Geometry helpers (used ONLY to propose permutations, which are then verified in EXACT int64!) --- */

typedef struct { double x, y, z; } Vec3;
typedef struct { double a[3][3]; } Mat3;

static double vdot(Vec3 u, Vec3 v) { return u.x*v.x + u.y*v.y + u.z*v.z; }
static Vec3 vsub(Vec3 u, Vec3 v) { Vec3 r = {u.x-v.x, u.y-v.y, u.z-v.z}; return r; }
static Vec3 vcross(Vec3 u, Vec3 v) {
    Vec3 r = {u.y*v.z - u.z*v.y, u.z*v.x - u.x*v.z, u.x*v.y - u.y*v.x};
    return r;
}
static Vec3 vnorm(Vec3 u) {
    double n = sqrt(vdot(u, u));
    Vec3 r = {u.x/n, u.y/n, u.z/n};
    return r;
}
static Vec3 mvec(const Mat3 *m, Vec3 v) {
    Vec3 r = {
        m->a[0][0]*v.x + m->a[0][1]*v.y + m->a[0][2]*v.z,
        m->a[1][0]*v.x + m->a[1][1]*v.y + m->a[1][2]*v.z,
        m->a[2][0]*v.x + m->a[2][1]*v.y + m->a[2][2]*v.z
    };
    return r;
}
static Mat3 mmul(const Mat3 *a, const Mat3 *b) {
    Mat3 r;
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++)
            r.a[i][j] = a->a[i][0]*b->a[0][j] + a->a[i][1]*b->a[1][j] + a->a[i][2]*b->a[2][j];
    return r;
}

static int mat_close(const Mat3 *a, const Mat3 *b) {
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++)
            if (fabs(a->a[i][j] - b->a[i][j]) > 1e-6) return 0;
    return 1;
}

static void build_ico_group(Mat3 group[GROUP_SIZE]) {
    double s5 = sqrt(5.0);
    double phi = (1.0 + s5) * 0.5;
    double inv_phi = (s5 - 1.0) * 0.5;
    double c = inv_phi * 0.5, p = phi * 0.5, h = 0.5;
    Mat3 gens[3] = {
        {{{c, -p, h}, {p, h, c}, {-h, c, p}}},
        {{{0, 1, 0}, {0, 0, 1}, {1, 0, 0}}},
        {{{1, 0, 0}, {0, -1, 0}, {0, 0, -1}}}
    };
    Mat3 id = {{{1, 0, 0}, {0, 1, 0}, {0, 0, 1}}};
    group[0] = id;
    int cnt = 1;
    for (int head = 0; head < cnt; head++) {
        for (int gi = 0; gi < 3; gi++) {
            Mat3 nxt = mmul(&group[head], &gens[gi]);
            int seen = 0;
            for (int k = 0; k < cnt; k++) {
                if (mat_close(&group[k], &nxt)) { seen = 1; break; }
            }
            if (!seen) {
                if (cnt >= GROUP_SIZE) {
                    fprintf(stderr, "FATAL: icosahedral group exceeded 60 elements\n");
                    exit(1);
                }
                group[cnt++] = nxt;
            }
        }
    }
    if (cnt != GROUP_SIZE) {
        fprintf(stderr, "FATAL: icosahedral group size = %d != 60\n", cnt);
        exit(1);
    }
}

static Vec3 canonical_sign(Vec3 v) {
    const double eps = 1e-11;
    int neg = 0;
    if (fabs(v.z) > eps) neg = (v.z < 0.0);
    else if (fabs(v.y) > eps) neg = (v.y < 0.0);
    else neg = (v.x < 0.0);
    if (neg) { Vec3 r = {-v.x, -v.y, -v.z}; return r; }
    return v;
}

static void regular_ico_faces(Vec3 verts[12], int faces[20][3]) {
    double phi = (1.0 + sqrt(5.0)) * 0.5;
    double raw[12][3] = {
        {0, 1, phi}, {0, -1, phi}, {0, 1, -phi}, {0, -1, -phi},
        {1, phi, 0}, {-1, phi, 0}, {1, -phi, 0}, {-1, -phi, 0},
        {phi, 0, 1}, {-phi, 0, 1}, {phi, 0, -1}, {-phi, 0, -1}
    };
    for (int i = 0; i < 12; i++) {
        Vec3 v = {raw[i][0], raw[i][1], raw[i][2]};
        verts[i] = vnorm(v);
    }
    int nf = 0;
    for (int i = 0; i < 12; i++)
        for (int j = i + 1; j < 12; j++)
            if (vdot(verts[i], verts[j]) > 0.4)
                for (int l = j + 1; l < 12; l++)
                    if (vdot(verts[i], verts[l]) > 0.4 && vdot(verts[j], verts[l]) > 0.4) {
                        Vec3 n = vcross(vsub(verts[j], verts[i]), vsub(verts[l], verts[i]));
                        if (vdot(n, verts[i]) < 0.0) {
                            faces[nf][0] = i; faces[nf][1] = l; faces[nf][2] = j;
                        } else {
                            faces[nf][0] = i; faces[nf][1] = j; faces[nf][2] = l;
                        }
                        nf++;
                    }
    if (nf != 20) { fprintf(stderr, "FATAL: ico faces != 20\n"); exit(1); }
}

static int build_geodesic_2_levels(int levels, Vec3 *out, int max_out) {
    Vec3 iv[12];
    int faces[20][3];
    regular_ico_faces(iv, faces);

    int cap = 20;
    for (int l = 0; l < levels; l++) cap *= 4;
    Vec3 (*tri)[3] = (Vec3 (*)[3])malloc((size_t)cap * sizeof(*tri));
    Vec3 (*nxt)[3] = (Vec3 (*)[3])malloc((size_t)cap * sizeof(*nxt));
    int nt = 20;
    for (int f = 0; f < 20; f++) {
        tri[f][0] = iv[faces[f][0]];
        tri[f][1] = iv[faces[f][1]];
        tri[f][2] = iv[faces[f][2]];
    }
    for (int l = 0; l < levels; l++) {
        int nn = 0;
        for (int f = 0; f < nt; f++) {
            Vec3 a = tri[f][0], b = tri[f][1], c = tri[f][2];
            Vec3 grid[3][3];
            for (int i = 0; i <= 2; i++) {
                for (int j = 0; j <= 2 - i; j++) {
                    int k = 2 - i - j;
                    Vec3 p = {
                        i*a.x + j*b.x + k*c.x,
                        i*a.y + j*b.y + k*c.y,
                        i*a.z + j*b.z + k*c.z
                    };
                    grid[i][j] = vnorm(p);
                }
            }
            for (int i = 0; i < 2; i++) {
                for (int j = 0; j < 2 - i; j++) {
                    nxt[nn][0] = grid[i][j];
                    nxt[nn][1] = grid[i+1][j];
                    nxt[nn][2] = grid[i][j+1];
                    nn++;
                    if (i + j + 1 < 2) {
                        nxt[nn][0] = grid[i+1][j];
                        nxt[nn][1] = grid[i+1][j+1];
                        nxt[nn][2] = grid[i][j+1];
                        nn++;
                    }
                }
            }
        }
        memcpy(tri, nxt, (size_t)nn * sizeof(*tri));
        nt = nn;
    }

    int cnt = 0;
    for (int f = 0; f < nt; f++) {
        for (int c = 0; c < 3; c++) {
            Vec3 cv = canonical_sign(tri[f][c]);
            int found = 0;
            for (int i = 0; i < cnt; i++) {
                if (vdot(out[i], cv) > 1.0 - 1e-10) { found = 1; break; }
            }
            if (!found) {
                if (cnt >= max_out) { fprintf(stderr, "FATAL: geodesic overflow\n"); exit(1); }
                out[cnt++] = cv;
            }
        }
    }
    free(tri);
    free(nxt);
    return cnt;
}

static void build_m91_verts(const Mat3 group[GROUP_SIZE], Vec3 out[N_ROWS]) {
    Vec3 v81[128];
    int m81 = build_geodesic_2_levels(2, v81, 128);
    if (m81 != 81) { fprintf(stderr, "FATAL: expected 81 vertices, got %d\n", m81); exit(1); }

    int orb[128];
    for (int i = 0; i < m81; i++) orb[i] = -1;
    Vec3 seeds[16];
    int nseeds = 0;
    for (int i = 0; i < m81; i++) {
        if (orb[i] == -1) {
            int oid = nseeds;
            seeds[nseeds++] = v81[i];
            for (int g = 0; g < GROUP_SIZE; g++) {
                Vec3 img = mvec(&group[g], v81[i]);
                int bj = 0; double ba = -1.0;
                for (int j = 0; j < m81; j++) {
                    double d = fabs(vdot(img, v81[j]));
                    if (d > ba) { ba = d; bj = j; }
                }
                orb[bj] = oid;
            }
        }
    }
    Vec3 iv[12];
    int faces[20][3];
    regular_ico_faces(iv, faces);
    Vec3 a = iv[faces[0][0]], b = iv[faces[0][1]], c = iv[faces[0][2]];
    Vec3 dodec = {a.x+b.x+c.x, a.y+b.y+c.y, a.z+b.z+c.z};
    seeds[nseeds++] = vnorm(dodec);

    int cnt = 0;
    for (int s = 0; s < nseeds; s++) {
        for (int g = 0; g < GROUP_SIZE; g++) {
            Vec3 cv = canonical_sign(mvec(&group[g], seeds[s]));
            int found = 0;
            for (int i = 0; i < cnt; i++) {
                if (vdot(out[i], cv) > 1.0 - 1e-10) { found = 1; break; }
            }
            if (!found) {
                if (cnt >= N_ROWS) { fprintf(stderr, "FATAL: m91 overflow\n"); exit(1); }
                out[cnt++] = cv;
            }
        }
    }
    if (cnt != N_ROWS) { fprintf(stderr, "FATAL: expected 91 vertices, got %d\n", cnt); exit(1); }
}

static void compute_group_action(const Mat3 group[GROUP_SIZE], const Vec3 *verts, int m,
                                 int *perm, int8_t *signs) {
    for (int g = 0; g < GROUP_SIZE; g++) {
        for (int i = 0; i < m; i++) {
            Vec3 img = mvec(&group[g], verts[i]);
            int bj = 0; double ba = -1.0; int8_t bs = 1;
            for (int j = 0; j < m; j++) {
                double d = vdot(img, verts[j]);
                if (fabs(d) > ba) {
                    ba = fabs(d); bj = j; bs = (d >= 0.0) ? 1 : -1;
                }
            }
            if (ba < 1.0 - 1e-9) {
                fprintf(stderr, "FATAL: polyhedron not I-invariant (dot=%g)\n", ba);
                exit(1);
            }
            perm[g * m + i] = bj;
            signs[g * m + i] = bs;
        }
    }
}

/*
 * Exact integer check that (perm_a, signs_a) and (perm_b, signs_b) are valid
 * signed bijections satisfying S_g M T_g^T = M for all 60 g in I.
 */
static void verify_exact_matrix_symmetry(const int *pa, const int8_t *sa,
                                         const int *pb, const int8_t *sb) {
    for (int g = 0; g < GROUP_SIZE; g++) {
        int seen_a[N_ROWS] = {0};
        int seen_b[N_COLS] = {0};
        for (int i = 0; i < N_ROWS; i++) {
            int gi = pa[g * N_ROWS + i];
            int8_t si = sa[g * N_ROWS + i];
            if (gi < 0 || gi >= N_ROWS || seen_a[gi] || (si != 1 && si != -1)) {
                fprintf(stderr, "FATAL: invalid Alice signed permutation at g=%d\n", g);
                exit(1);
            }
            seen_a[gi] = 1;
        }
        for (int j = 0; j < N_COLS; j++) {
            int gj = pb[g * N_COLS + j];
            int8_t sj = sb[g * N_COLS + j];
            if (gj < 0 || gj >= N_COLS || seen_b[gj] || (sj != 1 && sj != -1)) {
                fprintf(stderr, "FATAL: invalid Bob signed permutation at g=%d\n", g);
                exit(1);
            }
            seen_b[gj] = 1;
        }
        for (int i = 0; i < N_ROWS; i++) {
            int gi = pa[g * N_ROWS + i];
            int64_t si = sa[g * N_ROWS + i];
            for (int j = 0; j < N_COLS; j++) {
                int gj = pb[g * N_COLS + j];
                int64_t sj = sb[g * N_COLS + j];
                if (M_ORIG[gi][gj] * si * sj != M_ORIG[i][j]) {
                    fprintf(stderr, "FATAL: exact I_h matrix symmetry violated at g=%d i=%d j=%d\n", g, i, j);
                    exit(1);
                }
            }
        }
    }
}

/*
 * Exact iterative DFS verifier: proves that NO completion of (start_depth, init_v)
 * in the n-row matrix `flat` achieves ||v||_1 > threshold.
 * Returns 1 if strictly verified (all leaves <= threshold), 0 if a counterexample > threshold is found.
 */
static int verify_subtree_le(int n, const int64_t *flat, const int64_t *tails,
                             int start_depth, const int64_t *init_v,
                             int64_t threshold, uint64_t *nodes_out,
                             int record_eq_witness, const int8_t *init_signs,
                             int8_t *eq_witness_out, int *found_eq_out) {
    int64_t v_stack[(N_ROWS + 1) * N_COLS];
    int64_t l1_stack[N_ROWS + 1];
    int depth_stack[N_ROWS + 1];
    int8_t sign_stack[(N_ROWS + 1) * N_ROWS];

    memcpy(v_stack, init_v, N_COLS * sizeof(int64_t));
    int64_t l0 = 0;
    for (int j = 0; j < N_COLS; j++) l0 += i64_abs(init_v[j]);
    l1_stack[0] = l0;
    depth_stack[0] = start_depth;
    if (record_eq_witness && init_signs) {
        memcpy(sign_stack, init_signs, (size_t)start_depth);
    }

    /* If recording an equality witness, use threshold - 1 only until we find one! No: keep exact pruning <= threshold unless record_eq_witness! */
    int64_t prune_thresh = record_eq_witness ? (threshold - 1) : threshold;

    int sp = 1;
    uint64_t nodes = 0;

    while (sp > 0) {
        sp--;
        nodes++;
        int k = depth_stack[sp];
        int64_t l1 = l1_stack[sp];
        if (l1 + tails[k] <= prune_thresh) continue;

        if (k == n) {
            if (l1 > threshold) {
                *nodes_out = nodes;
                return 0; /* Counterexample! */
            }
            if (record_eq_witness && l1 == threshold && eq_witness_out && !(*found_eq_out)) {
                memcpy(eq_witness_out, sign_stack + sp * N_ROWS, (size_t)n);
                *found_eq_out = 1;
                prune_thresh = threshold;
            }
            continue;
        }

        const int64_t *row = flat + k * N_COLS;
        int64_t *vm = v_stack + sp * N_COLS;
        int64_t *vp = v_stack + (sp + 1) * N_COLS;
        int64_t l1p = 0, l1m = 0;
        for (int j = 0; j < N_COLS; j++) {
            int64_t vj = vm[j], rj = row[j];
            int64_t p = vj + rj, m = vj - rj;
            vp[j] = p;
            vm[j] = m;
            l1p += i64_abs(p);
            l1m += i64_abs(m);
        }

        int nk = k + 1;
        int64_t tn = tails[nk];
        int km = (l1m + tn > prune_thresh);
        int kp = (l1p + tn > prune_thresh);

        if (nk == n) {
            nodes += 2;
            if (l1p > threshold || l1m > threshold) {
                *nodes_out = nodes;
                return 0;
            }
            if (record_eq_witness && eq_witness_out && !(*found_eq_out)) {
                if (l1p == threshold) {
                    memcpy(eq_witness_out, sign_stack + sp * N_ROWS, (size_t)k);
                    eq_witness_out[k] = 1;
                    *found_eq_out = 1;
                    prune_thresh = threshold;
                } else if (l1m == threshold) {
                    memcpy(eq_witness_out, sign_stack + sp * N_ROWS, (size_t)k);
                    eq_witness_out[k] = -1;
                    *found_eq_out = 1;
                    prune_thresh = threshold;
                }
            }
            continue;
        }

        if (km && kp) {
            if (record_eq_witness) {
                memcpy(sign_stack + (sp + 1) * N_ROWS, sign_stack + sp * N_ROWS, (size_t)k);
                sign_stack[sp * N_ROWS + k] = -1;
                sign_stack[(sp + 1) * N_ROWS + k] = 1;
            }
            l1_stack[sp] = l1m;
            l1_stack[sp + 1] = l1p;
            depth_stack[sp] = nk;
            depth_stack[sp + 1] = nk;
            sp += 2;
        } else if (km) {
            if (record_eq_witness) sign_stack[sp * N_ROWS + k] = -1;
            l1_stack[sp] = l1m;
            depth_stack[sp] = nk;
            sp += 1;
        } else if (kp) {
            memcpy(vm, vp, N_COLS * sizeof(int64_t));
            if (record_eq_witness) sign_stack[sp * N_ROWS + k] = 1;
            l1_stack[sp] = l1p;
            depth_stack[sp] = nk;
            sp += 1;
        }
    }

    *nodes_out = nodes;
    return 1;
}

/* Exact L_1 of a small block (<= 12 rows) by pure exact DFS (zero heuristics). */
static int64_t exact_small_block_l1(int n, const int64_t *flat) {
    if (n <= 0) return 0;
    int64_t sub_tails[16];
    sub_tails[n] = 0;
    int64_t row_l1[16];
    for (int i = 0; i < n; i++) {
        int64_t s = 0;
        for (int j = 0; j < N_COLS; j++) s += i64_abs(flat[i * N_COLS + j]);
        row_l1[i] = s;
    }
    sub_tails[n - 1] = row_l1[n - 1];
    /* Simple exact recursive DFS for small blocks */
    int64_t v_stack[16 * N_COLS];
    int64_t l1_stack[16];
    int depth_stack[16];
    for (int start = n - 2; start >= 0; start--) {
        int sn = n - start;
        const int64_t *sflat = flat + start * N_COLS;
        int64_t best = sub_tails[start + 1]; /* adding a row never decreases L_1 */
        memcpy(v_stack, sflat, N_COLS * sizeof(int64_t));
        l1_stack[0] = row_l1[start];
        depth_stack[0] = 1;
        int sp = 1;
        while (sp > 0) {
            sp--;
            int k = depth_stack[sp];
            int64_t l1 = l1_stack[sp];
            if (l1 + sub_tails[start + k] <= best) continue;
            if (k == sn) {
                if (l1 > best) best = l1;
                continue;
            }
            const int64_t *row = sflat + k * N_COLS;
            int64_t *vm = v_stack + sp * N_COLS;
            int64_t *vp = v_stack + (sp + 1) * N_COLS;
            int64_t l1p = 0, l1m = 0;
            for (int j = 0; j < N_COLS; j++) {
                int64_t vj = vm[j], rj = row[j];
                int64_t p = vj + rj, m = vj - rj;
                vp[j] = p; vm[j] = m;
                l1p += i64_abs(p); l1m += i64_abs(m);
            }
            int nk = k + 1;
            int64_t tn = sub_tails[start + nk];
            int km = (l1m + tn > best), kp = (l1p + tn > best);
            if (nk == sn) {
                if (l1p > best) best = l1p;
                if (l1m > best) best = l1m;
                continue;
            }
            if (km && kp) {
                l1_stack[sp] = l1m; l1_stack[sp + 1] = l1p;
                depth_stack[sp] = nk; depth_stack[sp + 1] = nk;
                sp += 2;
            } else if (km) {
                l1_stack[sp] = l1m; depth_stack[sp] = nk; sp += 1;
            } else if (kp) {
                memcpy(vm, vp, N_COLS * sizeof(int64_t));
                l1_stack[sp] = l1p; depth_stack[sp] = nk; sp += 1;
            }
        }
        sub_tails[start] = best;
    }
    return sub_tails[0];
}

typedef struct {
    int depth;
    int64_t v[N_COLS];
    int8_t signs[N_ROWS];
} Task;

typedef struct {
    const Task *tasks;
    int num_tasks;
    int shard_idx;
    int num_shards;
    int find_witness;
    atomic_int *next_task;
    atomic_int *failed;
    atomic_uint_fast64_t *total_nodes;
    pthread_mutex_t *wit_lock;
    int *found_eq;
    int8_t *eq_witness;
} WorkerArg;

static void *worker_fn(void *arg_v) {
    WorkerArg *arg = (WorkerArg *)arg_v;
    uint64_t loc_nodes = 0;
    for (;;) {
        int tid = atomic_fetch_add(arg->next_task, 1);
        if (tid >= arg->num_tasks) break;
        int shard_of = (int)(((uint32_t)tid + ((uint32_t)tid >> 4) + ((uint32_t)tid >> 8)) % (uint32_t)arg->num_shards);
        if (shard_of != arg->shard_idx) continue;

        uint64_t n = 0;
        int8_t local_eq[N_ROWS];
        int local_found = 0;
        int ok = verify_subtree_le(
            N_ROWS, FLAT_MAT, TAILS,
            arg->tasks[tid].depth, arg->tasks[tid].v,
            TARGET_LB, &n,
            arg->find_witness, arg->tasks[tid].signs,
            local_eq, &local_found
        );
        loc_nodes += n;
        if (local_found) {
            pthread_mutex_lock(arg->wit_lock);
            if (!(*arg->found_eq)) {
                memcpy(arg->eq_witness, local_eq, N_ROWS);
                *arg->found_eq = 1;
            }
            pthread_mutex_unlock(arg->wit_lock);
        }
        if (!ok) {
            atomic_store(arg->failed, 1);
            break;
        }
    }
    atomic_fetch_add(arg->total_nodes, loc_nodes);
    return NULL;
}

int main(int argc, char **argv) {
    const char *mat_path = "data/kg3_lower_91x321_matrix.txt";
    int shard_idx = 0, num_shards = 1;
    int n_threads = 4;
    int find_witness = 0;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--matrix") == 0 && i + 1 < argc) {
            mat_path = argv[++i];
        } else if (strcmp(argv[i], "--shard") == 0 && i + 1 < argc) {
            if (sscanf(argv[++i], "%d/%d", &shard_idx, &num_shards) != 2 ||
                num_shards < 1 || shard_idx < 0 || shard_idx >= num_shards) {
                fprintf(stderr, "Invalid --shard k/N argument\n");
                return 1;
            }
        } else if (strcmp(argv[i], "--threads") == 0 && i + 1 < argc) {
            n_threads = atoi(argv[++i]);
            if (n_threads < 1) n_threads = 1;
            if (n_threads > 64) n_threads = 64;
        } else if (strcmp(argv[i], "--find-witness") == 0) {
            find_witness = 1;
        } else {
            fprintf(stderr, "Usage: %s [--matrix PATH] [--shard k/N] [--threads T] [--find-witness]\n", argv[0]);
            return 1;
        }
    }

    double t0 = now_sec();
    FILE *fp = fopen(mat_path, "r");
    if (!fp) {
        fprintf(stderr, "FATAL: cannot open %s\n", mat_path);
        return 1;
    }
    int nr = 0, nc = 0;
    if (fscanf(fp, "%d %d %" SCNd64, &nr, &nc, &TARGET_LB) != 3) {
        fprintf(stderr, "FATAL: bad header in %s\n", mat_path);
        return 1;
    }
    if (nr != N_ROWS || nc != N_COLS) {
        fprintf(stderr, "FATAL: expected %dx%d matrix, got %dx%d\n", N_ROWS, N_COLS, nr, nc);
        return 1;
    }
    for (int i = 0; i < N_ROWS; i++) {
        for (int j = 0; j < N_COLS; j++) {
            if (fscanf(fp, "%" SCNd64, &M_ORIG[i][j]) != 1) {
                fprintf(stderr, "FATAL: truncated matrix at (%d,%d)\n", i, j);
                return 1;
            }
        }
    }
    fclose(fp);

    /* 1. Exact int64 overflow guard */
    __int128 max_col_sum = 0;
    for (int i = 0; i < N_ROWS; i++) {
        int64_t rmax = 0;
        for (int j = 0; j < N_COLS; j++) {
            int64_t a = i64_abs(M_ORIG[i][j]);
            if (a > rmax) rmax = a;
        }
        max_col_sum += rmax;
    }
    if (max_col_sum >= ((__int128)INT64_MAX) / 4) {
        fprintf(stderr, "FATAL: int64 overflow guard failed\n");
        return 1;
    }

    /* 1b. Verify explicit classical witness a* achieves L_1(M) >= TARGET_LB exactly */
    {
        int64_t col[N_COLS];
        memset(col, 0, sizeof(col));
        for (int i = 0; i < N_ROWS; i++) {
            int64_t s = (OPTIMAL_ALICE_WITNESS[i] == '+') ? 1 : -1;
            for (int j = 0; j < N_COLS; j++) col[j] += s * M_ORIG[i][j];
        }
        int64_t wit_val = 0;
        for (int j = 0; j < N_COLS; j++) wit_val += i64_abs(col[j]);
        if (wit_val != TARGET_LB) {
            fprintf(stderr, "FATAL: explicit classical witness gave %" PRId64 " != %" PRId64 "\n",
                    wit_val, TARGET_LB);
            return 1;
        }
    }

    /* 2. Exact bijection check on ROW_ORDER and top orbit {0..14} */
    int seen_row[N_ROWS] = {0};
    for (int i = 0; i < N_ROWS; i++) {
        int r = ROW_ORDER[i];
        if (r < 0 || r >= N_ROWS || seen_row[r]) {
            fprintf(stderr, "FATAL: ROW_ORDER is not a bijection\n");
            return 1;
        }
        seen_row[r] = 1;
        if (i < TOP_K && r != i) {
            fprintf(stderr, "FATAL: top %d rows must be {0..%d}\n", TOP_K, TOP_K - 1);
            return 1;
        }
        memcpy(FLAT_MAT + i * N_COLS, M_ORIG[r], N_COLS * sizeof(int64_t));
    }

    /* 3. Construct I (order 60) and verify EXACT int64 invariance S_g M T_g^T = M */
    Mat3 group[GROUP_SIZE];
    build_ico_group(group);
    Vec3 v91[N_ROWS], v321[N_COLS];
    build_m91_verts(group, v91);
    int m321 = build_geodesic_2_levels(3, v321, N_COLS);
    if (m321 != N_COLS) { fprintf(stderr, "FATAL: m321=%d != 321\n", m321); return 1; }

    int pa[GROUP_SIZE * N_ROWS], pb[GROUP_SIZE * N_COLS];
    int8_t sa[GROUP_SIZE * N_ROWS], sb[GROUP_SIZE * N_COLS];
    compute_group_action(group, v91, N_ROWS, pa, sa);
    compute_group_action(group, v321, N_COLS, pb, sb);
    verify_exact_matrix_symmetry(pa, sa, pb, sb);

    /* Verify O_15 = {0..14} is invariant under all 60 rotations and enumerate canonical roots */
    for (int g = 0; g < GROUP_SIZE; g++) {
        for (int i = 0; i < TOP_K; i++) {
            if (pa[g * N_ROWS + i] >= TOP_K) {
                fprintf(stderr, "FATAL: top orbit {0..14} not I-invariant\n");
                return 1;
            }
        }
    }
    const int total_masks = 1 << TOP_K;
    uint8_t covered[1 << TOP_K];
    memset(covered, 0, sizeof(covered));
    int8_t sym_roots[1024][TOP_K];
    int num_roots = 0;
    for (int mask = 0; mask < total_masks; mask++) {
        if (covered[mask]) continue;
        if (num_roots >= 1024) { fprintf(stderr, "FATAL: too many roots\n"); return 1; }
        for (int p = 0; p < TOP_K; p++)
            sym_roots[num_roots][p] = ((mask >> p) & 1) ? 1 : -1;
        for (int g = 0; g < GROUP_SIZE; g++) {
            int img_p = 0, img_n = 0;
            for (int p = 0; p < TOP_K; p++) {
                int dest = pa[g * N_ROWS + p];
                int8_t val = (int8_t)(sa[g * N_ROWS + p] * sym_roots[num_roots][p]);
                if (val > 0) img_p |= (1 << dest);
                else img_n |= (1 << dest);
            }
            covered[img_p] = 1;
            covered[img_n] = 1;
        }
        num_roots++;
    }
    for (int mask = 0; mask < total_masks; mask++) {
        if (!covered[mask]) {
            fprintf(stderr, "FATAL: mask %d not covered by canonical roots\n", mask);
            return 1;
        }
    }

    /* 4. Inductively verify ALL bottom 52 suffix bounds CLAIMED_TAILS[1..52] from scratch! */
    TAILS[N_ROWS] = 0;
    uint64_t tail_nodes = 0;
    for (int t = 1; t <= TAIL_DEPTH; t++) {
        int start = N_ROWS - t;
        const int64_t *sflat = FLAT_MAT + start * N_COLS;
        int64_t st[N_ROWS + 1];
        st[0] = 0;
        for (int k = 1; k <= t; k++) st[k] = TAILS[start + k];
        if (t == 1) {
            int64_t s = 0;
            for (int j = 0; j < N_COLS; j++) s += i64_abs(sflat[j]);
            if (s > CLAIMED_TAILS[1]) {
                fprintf(stderr, "FATAL: tail[1] check failed (%" PRId64 " > %" PRId64 ")\n", s, CLAIMED_TAILS[1]);
                return 1;
            }
        } else {
            uint64_t n = 0;
            /* Global sign symmetry: fixing first sign = +1 covers all of {+-1}^t identically! */
            int ok = verify_subtree_le(t, sflat, st, 1, sflat, CLAIMED_TAILS[t], &n, 0, NULL, NULL, NULL);
            tail_nodes += n;
            if (!ok) {
                fprintf(stderr, "FATAL: inductive suffix bound verification failed at t=%d!\n", t);
                return 1;
            }
        }
        TAILS[start] = CLAIMED_TAILS[t];
    }

    /* Certify valid upper bounds TAILS[0..N_ROWS-TAIL_DEPTH-1] via exact <=12-row blocks + triangle inequality */
    int exact_start = N_ROWS - TAIL_DEPTH;
    int64_t row_l1[N_ROWS];
    for (int i = 0; i < N_ROWS; i++) {
        int64_t s = 0;
        for (int j = 0; j < N_COLS; j++) s += i64_abs(FLAT_MAT[i * N_COLS + j]);
        row_l1[i] = s;
    }
    for (int k = exact_start - 1; k >= 0; k--) {
        int64_t best_ub = TAILS[k + 1] + row_l1[k];
        int max_c = exact_start - k;
        if (max_c > 12) max_c = 12;
        for (int c = 2; c <= max_c; c++) {
            int64_t blk = exact_small_block_l1(c, FLAT_MAT + k * N_COLS);
            int64_t cand = blk + TAILS[k + c];
            if (cand < best_ub) best_ub = cand;
        }
        TAILS[k] = best_ub;
    }
    double t_prep = now_sec() - t0;

    /* 5. Deterministic root expansion to balanced work units (pruning ONLY strictly <= TARGET_LB) */
    int cap = 16384;
    Task *tasks = (Task *)malloc((size_t)cap * sizeof(Task));
    Task *next_tasks = (Task *)malloc((size_t)cap * sizeof(Task));
    int num_tasks = 0;

    for (int r = 0; r < num_roots; r++) {
        Task tk;
        memset(&tk, 0, sizeof(tk));
        tk.depth = TOP_K;
        for (int p = 0; p < TOP_K; p++) {
            int64_t s = sym_roots[r][p];
            tk.signs[p] = sym_roots[r][p];
            const int64_t *row = FLAT_MAT + p * N_COLS;
            for (int j = 0; j < N_COLS; j++) tk.v[j] += s * row[j];
        }
        int64_t l1 = 0;
        for (int j = 0; j < N_COLS; j++) l1 += i64_abs(tk.v[j]);
        int64_t pth = find_witness ? (TARGET_LB - 1) : TARGET_LB;
        if (l1 + TAILS[TOP_K] > pth) {
            tasks[num_tasks++] = tk;
        }
    }

    int target_tasks = 4096;
    for (int lvl = 0; lvl < 10 && num_tasks > 0 && num_tasks < target_tasks; lvl++) {
        int nn = 0;
        int64_t pth = find_witness ? (TARGET_LB - 1) : TARGET_LB;
        for (int t = 0; t < num_tasks; t++) {
            int k = tasks[t].depth;
            if (k >= N_ROWS) {
                next_tasks[nn++] = tasks[t];
                continue;
            }
            const int64_t *row = FLAT_MAT + k * N_COLS;
            int nk = k + 1;
            int64_t tn = TAILS[nk];

            Task tp = tasks[t], tm = tasks[t];
            tp.depth = nk; tm.depth = nk;
            tp.signs[k] = 1; tm.signs[k] = -1;
            int64_t l1p = 0, l1m = 0;
            for (int j = 0; j < N_COLS; j++) {
                tp.v[j] += row[j];
                tm.v[j] -= row[j];
                l1p += i64_abs(tp.v[j]);
                l1m += i64_abs(tm.v[j]);
            }
            if (nn + 2 > cap) {
                cap *= 2;
                next_tasks = (Task *)realloc(next_tasks, (size_t)cap * sizeof(Task));
                tasks = (Task *)realloc(tasks, (size_t)cap * sizeof(Task));
            }
            if (l1p + tn > pth) next_tasks[nn++] = tp;
            if (l1m + tn > pth) next_tasks[nn++] = tm;
        }
        Task *tmp = tasks; tasks = next_tasks; next_tasks = tmp;
        num_tasks = nn;
    }

    printf("[IBB VERIFIER] matrix=%s (%dx%d) target_L1=%" PRId64 " | exact I_h symmetry=OK (60 rots) | "
           "roots=%d (32768/32768 covered) | tails=%d verified (%.2fs, %" PRIu64 " nodes) | "
           "tasks=%d | shard=%d/%d threads=%d\n",
           mat_path, N_ROWS, N_COLS, TARGET_LB, num_roots, TAIL_DEPTH, t_prep, tail_nodes,
           num_tasks, shard_idx, num_shards, n_threads);
    fflush(stdout);

    /* 6. Parallel exhaustive verification of shard k/N */
    atomic_int next_task = 0;
    atomic_int failed = 0;
    atomic_uint_fast64_t total_nodes = 0;
    pthread_mutex_t wit_lock = PTHREAD_MUTEX_INITIALIZER;
    int found_eq = 0;
    int8_t eq_witness[N_ROWS];
    memset(eq_witness, 0, sizeof(eq_witness));

    WorkerArg warg = {
        .tasks = tasks,
        .num_tasks = num_tasks,
        .shard_idx = shard_idx,
        .num_shards = num_shards,
        .find_witness = find_witness,
        .next_task = &next_task,
        .failed = &failed,
        .total_nodes = &total_nodes,
        .wit_lock = &wit_lock,
        .found_eq = &found_eq,
        .eq_witness = eq_witness
    };

    pthread_t threads[64];
    for (int t = 0; t < n_threads; t++) {
        pthread_create(&threads[t], NULL, worker_fn, &warg);
    }
    for (int t = 0; t < n_threads; t++) {
        pthread_join(threads[t], NULL);
    }

    double elapsed = now_sec() - t0;
    uint64_t nodes_done = atomic_load(&total_nodes);
    int is_failed = atomic_load(&failed);

    if (is_failed) {
        fprintf(stderr, "FAIL: found sign vector exceeding %" PRId64 "!\n", TARGET_LB);
        free(tasks);
        free(next_tasks);
        return 1;
    }

    if (find_witness && found_eq) {
        /* Unpermute eq_witness back to original row order and independently verify ||M^T a*||_1 == TARGET_LB! */
        int8_t orig_a[N_ROWS];
        for (int i = 0; i < N_ROWS; i++) orig_a[ROW_ORDER[i]] = eq_witness[i];
        int64_t col[N_COLS] = {0};
        for (int i = 0; i < N_ROWS; i++)
            for (int j = 0; j < N_COLS; j++)
                col[j] += (int64_t)orig_a[i] * M_ORIG[i][j];
        int64_t check_val = 0;
        for (int j = 0; j < N_COLS; j++) check_val += i64_abs(col[j]);
        printf("WITNESS_VERIFIED val=%" PRId64 " a*=", check_val);
        for (int i = 0; i < N_ROWS; i++) putchar(orig_a[i] > 0 ? '+' : '-');
        putchar('\n');
    }

    printf("PASS: shard %d/%d exhaustively certified L_1(M) <= %" PRId64 " (nodes=%" PRIu64 ", time=%.2fs)\n",
           shard_idx, num_shards, TARGET_LB, nodes_done, elapsed);

    free(tasks);
    free(next_tasks);
    return 0;
}
