#!/usr/bin/env julia
#=
Independent FLINT-Arb Ball-Arithmetic Cross-Verifier (Julia 1.11 + Arblib.jl)
for the Two-Sided Grothendieck Constant Bound:

    1.438842579 <= K_G(3) <= 1.447581355
    (0.6908074 <= v_c^{Werner} <= 0.6950031)

Author: Ivan Besevic (Independent Researcher, ORCID: 0009-0004-4124-1465)
License: MIT

Performs zero search and zero optimization. Independently cross-verifies:
  1. SHA-256 checksums of data/SHA256SUMS.
  2. Exact BigInt Pythagorean unit-sphere checks (412/412 vectors), exact
     classical witness a*, and exact Rational{BigInt} + 256-bit FLINT-Arb
     lower bound K_G(3) >= 1.438842579.
  3. Full ico_2x7_m981 polyhedron geometry (m = 981, 3,920 facets, 5,880 edges),
     exact 60-element I_h orthogonality & invariance, solid angle = 4*pi, exhaustive
     strict upper-endpoint supporting-plane convexity (sup(n_F . v - d_F) < 0 across
     all 40 I_h facet orbits x 1,959 non-incident vertices transferred to all 3,920
     facets with ZERO Float64 prefiltering), Stokes+Jensen mean radius rbar, Minkowski
     mean-width hbar, exact-volume third-moment variance bound, K = 8,024 exact rational
     atoms, exact I_h-invariant PSD-splitting residual absorption (with explicit
     res_frob_hi vs r_frob_hi non-regression self-test), and Radial-Voronoi CRA upper
     bound K_G(3) <= 1.447581355 in 256-bit FLINT-Arb ball arithmetic.
=#

using Arblib
using JSON
using LinearAlgebra
using SHA

const PREC = 256
const ARB_ZERO = Arb(0; prec=PREC)
const ARB_ONE  = Arb(1; prec=PREC)
const ARB_TWO  = Arb(2; prec=PREC)
const ARB_HALF = ARB_ONE / ARB_TWO

@inline arb_int(x::Integer) = Arb(string(x); prec=PREC)
@inline arb_lo(x::Arb) = getinterval(Arf, x)[1]
@inline arb_hi(x::Arb) = getinterval(Arf, x)[2]
@inline arb_mid_f64(x::Arb) = Float64(x)
@inline arb_from_arf(a::Arf) = Arb(a; prec=PREC)
@inline arb_from_interval(a::Arf, b::Arf) = Arb((a, b); prec=PREC)
@inline arb_abs_hi(x::Arb)::Arf = max(arb_hi(-x), arb_hi(x))
@inline arb_abs_max_f64(x::Arb) = max(abs(Float64(arb_lo(x))), abs(Float64(arb_hi(x))))

function verify_sha256sums(data_dir::String)
    sums_path = joinpath(data_dir, "SHA256SUMS")
    isfile(sums_path) || error("Missing $sums_path")
    cnt = 0
    for line in eachline(sums_path)
        s = strip(line)
        (isempty(s) || startswith(s, "#")) && continue
        parts = split(s)
        expected = parts[1]
        fname = parts[2]
        actual = open(joinpath(data_dir, fname), "r") do io
            bytes2hex(sha256(io))
        end
        actual == expected || error("SHA-256 mismatch for $fname: $expected vs $actual")
        cnt += 1
    end
    println("[SHA256] Verified $cnt files in $sums_path: PASS")
end

# --- Float64 helpers (topology & orbit indexing only, NEVER trusted for bounds) ---

@inline dot3_f(a::NTuple{3,Float64}, b::NTuple{3,Float64}) = a[1]*b[1] + a[2]*b[2] + a[3]*b[3]
@inline sub3_f(a::NTuple{3,Float64}, b::NTuple{3,Float64}) = (a[1]-b[1], a[2]-b[2], a[3]-b[3])
@inline cross3_f(a::NTuple{3,Float64}, b::NTuple{3,Float64}) = (
    a[2]*b[3] - a[3]*b[2],
    a[3]*b[1] - a[1]*b[3],
    a[1]*b[2] - a[2]*b[1],
)
@inline function normalize3_f(a::NTuple{3,Float64})
    n = sqrt(dot3_f(a, a))
    (a[1]/n, a[2]/n, a[3]/n)
end
function canonical_sign_f(v::NTuple{3,Float64})
    eps = 1e-11
    neg = if abs(v[3]) > eps
        v[3] < 0.0
    elseif abs(v[2]) > eps
        v[2] < 0.0
    else
        v[1] < 0.0
    end
    return neg ? ((-v[1], -v[2], -v[3]), -1) : (v, 1)
end

# --- 256-bit FLINT-Arb vector/matrix helpers ---

const Vec3Arb = NTuple{3,Arb}
const Mat3Arb = NTuple{3,NTuple{3,Arb}}

@inline dot3_a(a::Vec3Arb, b::Vec3Arb) = a[1]*b[1] + a[2]*b[2] + a[3]*b[3]
@inline sub3_a(a::Vec3Arb, b::Vec3Arb) = (a[1]-b[1], a[2]-b[2], a[3]-b[3])
@inline neg3_a(a::Vec3Arb) = (-a[1], -a[2], -a[3])
@inline cross3_a(a::Vec3Arb, b::Vec3Arb) = (
    a[2]*b[3] - a[3]*b[2],
    a[3]*b[1] - a[1]*b[3],
    a[1]*b[2] - a[2]*b[1],
)
@inline norm3_a(a::Vec3Arb) = sqrt(dot3_a(a, a))
@inline function norm3_hi_a(v::Vec3Arb)::Arf
    a1 = arb_from_arf(arb_abs_hi(v[1]))
    a2 = arb_from_arf(arb_abs_hi(v[2]))
    a3 = arb_from_arf(arb_abs_hi(v[3]))
    return arb_hi(sqrt(a1*a1 + a2*a2 + a3*a3))
end
@inline function normalize3_a(a::Vec3Arb)::Vec3Arb
    n = norm3_a(a)
    (a[1]/n, a[2]/n, a[3]/n)
end
function mat3_mul_a(A::Mat3Arb, B::Mat3Arb)::Mat3Arb
    ntuple(i -> ntuple(j -> A[i][1]*B[1][j] + A[i][2]*B[2][j] + A[i][3]*B[3][j], 3), 3)
end
function mat3_vec_a(A::Mat3Arb, v::Vec3Arb)::Vec3Arb
    (
        A[1][1]*v[1] + A[1][2]*v[2] + A[1][3]*v[3],
        A[2][1]*v[1] + A[2][2]*v[2] + A[2][3]*v[3],
        A[3][1]*v[1] + A[3][2]*v[2] + A[3][3]*v[3],
    )
end

function build_icosahedral_group_arb()
    s5 = sqrt(Arb(5; prec=PREC))
    phi = (ARB_ONE + s5) / ARB_TWO
    inv_phi = (s5 - ARB_ONE) / ARB_TWO
    c = inv_phi / ARB_TWO
    p = phi / ARB_TWO
    h = ARB_HALF
    z, o, no = ARB_ZERO, ARB_ONE, -ARB_ONE

    g5::Mat3Arb = ((c, -p, h), (p, h, c), (-h, c, p))
    g3::Mat3Arb = ((z, o, z), (z, z, o), (o, z, z))
    g2::Mat3Arb = ((o, z, z), (z, no, z), (z, z, no))
    gens = (g5, g3, g2)
    ident::Mat3Arb = ((o, z, z), (z, o, z), (z, z, o))

    quant(M::Mat3Arb) = ntuple(k -> round(Int64, arb_mid_f64(M[div(k-1,3)+1][mod(k-1,3)+1]) * 1_000_000), 9)

    group_a = Mat3Arb[ident]
    seen = Set([quant(ident)])
    head = 1
    while head <= length(group_a)
        cur = group_a[head]
        head += 1
        for g in gens
            nxt = mat3_mul_a(cur, g)
            k = quant(nxt)
            if !(k in seen)
                push!(seen, k)
                push!(group_a, nxt)
            end
        end
    end
    length(group_a) == 60 || error("Expected 60 rotations, got $(length(group_a))")
    group_f = [Matrix{Float64}([arb_mid_f64(M[i][j]) for i in 1:3, j in 1:3]) for M in group_a]
    return group_f, group_a
end

function lawson_delaunay_flip!(pts::Vector{NTuple{3,Float64}}, facets::Vector{NTuple{3,Int}})
    for _ in 1:64
        edge_to_faces = Dict{Tuple{Int,Int},Vector{Int}}()
        for (fi, (a, b, c)) in enumerate(facets)
            for (u, v) in ((a, b), (b, c), (c, a))
                key = u < v ? (u, v) : (v, u)
                push!(get!(edge_to_faces, key, Int[]), fi)
            end
        end
        flipped = false
        touched = falses(length(facets))
        for ((u, v), flist) in edge_to_faces
            length(flist) == 2 || continue
            f1, f2 = flist[1], flist[2]
            (touched[f1] || touched[f2]) && continue
            t1, t2 = facets[f1], facets[f2]
            w1 = t1[1] != u && t1[1] != v ? t1[1] : (t1[2] != u && t1[2] != v ? t1[2] : t1[3])
            w2 = t2[1] != u && t2[1] != v ? t2[1] : (t2[2] != u && t2[2] != v ? t2[2] : t2[3])
            n1 = normalize3_f(cross3_f(sub3_f(pts[t1[2]], pts[t1[1]]), sub3_f(pts[t1[3]], pts[t1[1]])))
            d1 = dot3_f(n1, pts[t1[1]])
            if dot3_f(n1, pts[w2]) > d1 + 1e-12
                make_out(a, b, c) = begin
                    n = cross3_f(sub3_f(pts[b], pts[a]), sub3_f(pts[c], pts[a]))
                    dot3_f(n, pts[a]) >= 0.0 ? (a, b, c) : (a, c, b)
                end
                facets[f1] = make_out(w1, w2, u)
                facets[f2] = make_out(w1, w2, v)
                touched[f1] = true
                touched[f2] = true
                flipped = true
            end
        end
        flipped || break
    end
end

function build_geodesic_arb(schedule::Vector{Int})
    s5 = sqrt(Arb(5; prec=PREC))
    phi = (ARB_ONE + s5) / ARB_TWO
    z, o, no, np_ = ARB_ZERO, ARB_ONE, -ARB_ONE, -phi
    raw_a = Vec3Arb[
        (z, o, phi), (z, no, phi), (z, o, np_), (z, no, np_),
        (o, phi, z), (no, phi, z), (o, np_, z), (no, np_, z),
        (phi, z, o), (np_, z, o), (phi, z, no), (np_, z, no),
    ]
    verts_a = [normalize3_a(v) for v in raw_a]
    verts_f = [(arb_mid_f64(v[1]), arb_mid_f64(v[2]), arb_mid_f64(v[3])) for v in verts_a]

    faces = NTuple{3,Int}[]
    for i in 1:12, j in (i+1):12
        if dot3_f(verts_f[i], verts_f[j]) > 0.4
            for l in (j+1):12
                if dot3_f(verts_f[i], verts_f[l]) > 0.4 && dot3_f(verts_f[j], verts_f[l]) > 0.4
                    n = cross3_f(sub3_f(verts_f[j], verts_f[i]), sub3_f(verts_f[l], verts_f[i]))
                    push!(faces, dot3_f(n, verts_f[i]) < 0.0 ? (i, l, j) : (i, j, l))
                end
            end
        end
    end
    length(faces) == 20 || error("Expected 20 icosahedron faces")

    tri_f = [(verts_f[a], verts_f[b], verts_f[c]) for (a, b, c) in faces]
    tri_a = [(verts_a[a], verts_a[b], verts_a[c]) for (a, b, c) in faces]

    for f in schedule
        nxt_f = NTuple{3,NTuple{3,Float64}}[]
        nxt_a = NTuple{3,Vec3Arb}[]
        for ((af, bf, cf), (aa, ba, ca)) in zip(tri_f, tri_a)
            grid_f = Matrix{NTuple{3,Float64}}(undef, f+1, f+1)
            grid_a = Matrix{Vec3Arb}(undef, f+1, f+1)
            for i in 0:f
                for j in 0:(f - i)
                    k = f - i - j
                    grid_f[i+1, j+1] = normalize3_f((
                        i*af[1] + j*bf[1] + k*cf[1],
                        i*af[2] + j*bf[2] + k*cf[2],
                        i*af[3] + j*bf[3] + k*cf[3],
                    ))
                    ii, jj, kk = Arb(i; prec=PREC), Arb(j; prec=PREC), Arb(k; prec=PREC)
                    grid_a[i+1, j+1] = normalize3_a((
                        ii*aa[1] + jj*ba[1] + kk*ca[1],
                        ii*aa[2] + jj*ba[2] + kk*ca[2],
                        ii*aa[3] + jj*ba[3] + kk*ca[3],
                    ))
                end
            end
            for i in 0:(f-1)
                for j in 0:(f-i-1)
                    push!(nxt_f, (grid_f[i+1, j+1], grid_f[i+2, j+1], grid_f[i+1, j+2]))
                    push!(nxt_a, (grid_a[i+1, j+1], grid_a[i+2, j+1], grid_a[i+1, j+2]))
                    if i + j + 1 < f
                        push!(nxt_f, (grid_f[i+2, j+1], grid_f[i+2, j+2], grid_f[i+1, j+2]))
                        push!(nxt_a, (grid_a[i+2, j+1], grid_a[i+2, j+2], grid_a[i+1, j+2]))
                    end
                end
            end
        end
        tri_f, tri_a = nxt_f, nxt_a
    end

    canon_f = NTuple{3,Float64}[]
    canon_a = Vec3Arb[]
    seen = Dict{NTuple{3,Int64},Int}()
    quant_v(v) = (round(Int64, v[1]*1e9), round(Int64, v[2]*1e9), round(Int64, v[3]*1e9))

    for (tf, ta) in zip(tri_f, tri_a)
        for c in 1:3
            cv, sgn = canonical_sign_f(tf[c])
            key = quant_v(cv)
            if !haskey(seen, key)
                found = 0
                for (idx, ex) in enumerate(canon_f)
                    if dot3_f(ex, cv) > 1.0 - 1e-11
                        found = idx
                        break
                    end
                end
                if found != 0
                    seen[key] = found
                else
                    push!(canon_f, cv)
                    push!(canon_a, sgn < 0 ? neg3_a(ta[c]) : ta[c])
                    seen[key] = length(canon_f)
                end
            end
        end
    end

    m = length(canon_f)
    full_f = vcat(canon_f, [(-v[1], -v[2], -v[3]) for v in canon_f])
    lookup_full(v) = begin
        cv, sgn = canonical_sign_f(v)
        key = quant_v(cv)
        base = haskey(seen, key) ? seen[key] : argmax([dot3_f(canon_f[i], cv) for i in 1:m])
        sgn > 0 ? base : base + m
    end

    facets = NTuple{3,Int}[]
    for (a, b, c) in tri_f
        ia, ib, ic = lookup_full(a), lookup_full(b), lookup_full(c)
        n = cross3_f(sub3_f(full_f[ib], full_f[ia]), sub3_f(full_f[ic], full_f[ia]))
        push!(facets, dot3_f(n, full_f[ia]) >= 0.0 ? (ia, ib, ic) : (ia, ic, ib))
    end
    lawson_delaunay_flip!(full_f, facets)
    return canon_f, canon_a, full_f, facets
end

function exact_int_square_3limb(A_int::Matrix{Int64})
    mask = Int64((1 << 15) - 1)
    A0 = Float64.(A_int .& mask)
    A1 = Float64.((A_int .>> 15) .& mask)
    A2 = Float64.(A_int .>> 30)
    maximum(abs.(A2)) < (1 << 14) || error("Limb overflow in exact_int_square_3limb")

    exact_mm(X, Y) = begin
        M = X * Y
        maximum(abs.(M)) < 1e15 || error("Float64 exactness guard tripped")
        round.(Int64, M)
    end
    P0 = exact_mm(A0, A0)
    P01 = exact_mm(A0, A1)
    P02 = exact_mm(A0, A2)
    P11 = exact_mm(A1, A1)
    P12 = exact_mm(A1, A2)
    P22 = exact_mm(A2, A2)
    return (P0, P01 .+ transpose(P01), P02 .+ transpose(P02) .+ P11, P12 .+ transpose(P12), P22)
end

@inline function limbs_to_bigint(limbs, i::Int, j::Int)::BigInt
    P0, P1, P2, P3, P4 = limbs
    return BigInt(P0[i,j]) + (BigInt(P1[i,j]) << 15) + (BigInt(P2[i,j]) << 30) +
           (BigInt(P3[i,j]) << 45) + (BigInt(P4[i,j]) << 60)
end

function verify_lower_bound(data_dir::String)
    t0 = time()
    mat_path = joinpath(data_dir, "kg3_lower_91x321_matrix.txt")
    vec_path = joinpath(data_dir, "kg3_lower_91x321_vectors.json")

    lines = filter(l -> !isempty(strip(l)), readlines(mat_path))
    hdr = parse.(Int64, split(lines[1]))
    n, m, lb = Int(hdr[1]), Int(hdr[2]), hdr[3]
    (n == 91 && m == 321 && lb == 229997168) || error("Unexpected matrix header")
    mat = Matrix{Int64}(undef, n, m)
    for i in 1:n
        vals = parse.(Int64, split(lines[i+1]))
        length(vals) == m || error("Bad row length at $i")
        mat[i, :] .= vals
    end

    vdata = JSON.parsefile(vec_path)
    alice = vdata["alice_vectors"]
    bob = vdata["bob_vectors"]
    (length(alice) == n && length(bob) == m) || error("Vector count mismatch")

    u_coords = [BigInt.(v["coords"]) for v in alice]
    u_dens = [BigInt(v["den"]) for v in alice]
    v_coords = [BigInt.(v["coords"]) for v in bob]
    v_dens = [BigInt(v["den"]) for v in bob]

    # 1. Exact BigInt Pythagorean unit check for all 412 vectors
    for i in 1:n
        c = u_coords[i]; d = u_dens[i]
        (d > 0 && c[1]^2 + c[2]^2 + c[3]^2 == d^2) || error("Alice vector $i failed unit check")
    end
    for j in 1:m
        c = v_coords[j]; d = v_dens[j]
        (d > 0 && c[1]^2 + c[2]^2 + c[3]^2 == d^2) || error("Bob vector $j failed unit check")
    end

    # 2. Verify classical optimal witness a*
    a_star = Int64.(vdata["optimal_classical_alice_signs"])
    length(a_star) == n || error("Bad witness length")
    col = zeros(Int64, m)
    for i in 1:n
        (a_star[i] == 1 || a_star[i] == -1) || error("Invalid sign in a*")
        for j in 1:m
            col[j] += a_star[i] * mat[i, j]
        end
    end
    sum(abs.(col)) == lb || error("Witness L1 mismatch")

    # 3. Exact Rational{BigInt} Q_3(M)
    v_by_den = Dict{BigInt,Vector{Tuple{Int,Vector{BigInt}}}}()
    for j in 1:m
        push!(get!(v_by_den, v_dens[j], Tuple{Int,Vector{BigInt}}[]), (j, v_coords[j]))
    end

    q_exact = Rational{BigInt}(0, 1)
    for i in 1:n
        un = u_coords[i]; ud = u_dens[i]
        row_sum = Rational{BigInt}(0, 1)
        for (vd, items) in v_by_den
            s1 = BigInt(0); s2 = BigInt(0); s3 = BigInt(0)
            for (j, vn) in items
                mij = mat[i, j]
                if mij != 0
                    s1 += mij * vn[1]
                    s2 += mij * vn[2]
                    s3 += mij * vn[3]
                end
            end
            num = un[1]*s1 + un[2]*s2 + un[3]*s3
            if num != 0
                row_sum += num // (ud * vd)
            end
        end
        q_exact += row_sum
    end

    string(numerator(q_exact)) == vdata["exact_q3_numerator"] || error("Q_3 numerator mismatch")
    string(denominator(q_exact)) == vdata["exact_q3_denominator"] || error("Q_3 denominator mismatch")
    numerator(q_exact) * BigInt(10)^9 >= BigInt(1438842579) * denominator(q_exact) * BigInt(lb) ||
        error("Exact lower bound inequality failed")

    q_arb = arb_int(numerator(q_exact)) / arb_int(denominator(q_exact))
    ratio_arb = q_arb / arb_int(lb)
    vc_hi_arb = ARB_ONE / ratio_arb
    arb_lo(ratio_arb) >= arb_lo(Arb("1.438842579"; prec=PREC)) || error("Arb lower bound check failed")

    println("[LOWER] Verified 412/412 exact Pythagorean vectors + exact Rational{BigInt} Q_3(M) ($(round(time()-t0; digits=2))s)")
    println("        L_1(M)     = $lb")
    println("        K_G(3) >=  = $(Float64(arb_lo(ratio_arb))) >= 1.438842579")
    println("        v_c^Wer <= = $(Float64(arb_hi(vc_hi_arb))) <= 0.6950031")
end

@inline function sort3(a::Int, b::Int, c::Int)::NTuple{3,Int}
    if a > b; a, b = b, a; end
    if b > c; b, c = c, b; end
    if a > b; a, b = b, a; end
    return (a, b, c)
end

@inline function map_vertex_ih(pf_g, u::Int, s_sign::Int, m::Int)::Int
    w = pf_g[u]
    return s_sign > 0 ? w : (w <= m ? w + m : w - m)
end

function compute_effective_residual_upper(
    res_frob_hi::Arf,
    kg_krivine_hi::Arf,
    d_plus_hi::Arf,
    d_minus_hi::Arf,
    r_frob_hi::Arf,
)
    arf_zero = Arf(0; prec=PREC)
    (res_frob_hi >= arf_zero && d_plus_hi >= arf_zero && d_minus_hi >= arf_zero && r_frob_hi >= arf_zero) ||
        error("Negative residual quantity")
    kg_krivine_hi >= Arf(1; prec=PREC) || error("Invalid K_G upper bound")
    res_psd_hi = arb_hi(
        arb_from_arf(kg_krivine_hi) * (arb_from_arf(d_plus_hi) + arb_from_arf(d_minus_hi)) +
        arb_from_arf(r_frob_hi)
    )
    res_psd_hi >= r_frob_hi || error("PSD residual bound cannot be smaller than ||R||_F")
    res_eff_hi = min(res_frob_hi, res_psd_hi)
    (res_eff_hi <= res_frob_hi && res_eff_hi <= res_psd_hi) || error("Residual min selection invariant failed")
    return res_psd_hi, res_eff_hi
end

function run_residual_selection_self_test()
    kg = arb_hi(Arb("1.782214"; prec=PREC))
    # Case A: PSD bound improves over initial ||E||_F, strictly dominates ||R||_F via K_G*(d_+ + d_-)
    psd_a, eff_a = compute_effective_residual_upper(
        arb_hi(Arb("3.9e-3"; prec=PREC)),
        kg,
        arb_hi(Arb("7e-5"; prec=PREC)),
        arb_hi(Arb("7e-5"; prec=PREC)),
        arb_hi(Arb("4.5e-12"; prec=PREC)),
    )
    (eff_a == psd_a && eff_a > arb_lo(Arb("2e-4"; prec=PREC)) && eff_a < arb_hi(Arb("3.9e-3"; prec=PREC))) ||
        error("Residual self-test Case A failed")
    # Case B: Initial ||E||_F is smaller than PSD bound; must return res_frob_hi, NEVER r_frob_hi
    frob_b = arb_hi(Arb("1e-5"; prec=PREC))
    psd_b, eff_b = compute_effective_residual_upper(
        frob_b,
        kg,
        arb_hi(Arb("7e-5"; prec=PREC)),
        arb_hi(Arb("7e-5"; prec=PREC)),
        arb_hi(Arb("4.5e-12"; prec=PREC)),
    )
    (eff_b == frob_b && eff_b < psd_b && eff_b > arb_hi(Arb("4.5e-12"; prec=PREC))) ||
        error("Residual self-test Case B failed")
    println("[SELF-TEST] Residual selection non-regression (res_frob_hi vs r_frob_hi): PASS")
end

function verify_upper_bound(data_dir::String)
    t0 = time()
    atoms_path = joinpath(data_dir, "kg3_upper_m981_69200_atoms.txt.gz")

    # 1. Exact 60-element chiral icosahedral group I and ico_2x7_m981 in 256-bit Arb
    group_f, group_a = build_icosahedral_group_arb()
    canon_f, canon_a, full_f, facets = build_geodesic_arb([2, 7])
    m = length(canon_f)
    (m == 981 && length(facets) == 3920) || error("Unexpected polyhedron size")

    arf_zero = Arf(0; prec=PREC)
    v_max_hi = arf_zero
    for i in 1:m
        n2 = dot3_a(canon_a[i], canon_a[i])
        (arb_lo(n2) <= Arf(1; prec=PREC) <= arb_hi(n2) && Float64(arb_hi(n2) - arb_lo(n2)) < 1e-60) ||
            error("Vertex $i norm check failed")
        v_max_hi = max(v_max_hi, arb_hi(sqrt(n2)))
    end

    # Certify orthogonality ||G_g^T G_g - I_3||_F <= eps_R_hi for all 60 rotations G_g in I
    eps_R_hi = arf_zero
    for g in 1:60
        Ga = group_a[g]
        err_sq = ARB_ZERO
        for r_idx in 1:3, c_idx in 1:3
            gtg = Ga[1][r_idx]*Ga[1][c_idx] + Ga[2][r_idx]*Ga[2][c_idx] + Ga[3][r_idx]*Ga[3][c_idx]
            diff = gtg - (r_idx == c_idx ? ARB_ONE : ARB_ZERO)
            ad = arb_from_arf(arb_abs_hi(diff))
            err_sq += ad * ad
        end
        eps_R_hi = max(eps_R_hi, arb_hi(sqrt(err_sq)))
    end
    Float64(eps_R_hi) < 1e-55 || error("Group orthogonality error too large: $(Float64(eps_R_hi))")

    # Signed permutation action of I on 981 canonical antipodal pairs
    verts_mat = Matrix{Float64}(undef, m, 3)
    for i in 1:m
        verts_mat[i, 1] = canon_f[i][1]
        verts_mat[i, 2] = canon_f[i][2]
        verts_mat[i, 3] = canon_f[i][3]
    end
    perm = Matrix{Int}(undef, 60, m)
    signs = Matrix{Int8}(undef, 60, m)
    for g in 1:60
        imgs = verts_mat * transpose(group_f[g])
        dots = imgs * transpose(verts_mat)
        for i in 1:m
            bj = 1; ba = -1.0; bs = Int8(1)
            for j in 1:m
                d = dots[i, j]
                if abs(d) > ba
                    ba = abs(d); bj = j; bs = d >= 0.0 ? Int8(1) : Int8(-1)
                end
            end
            ba > 1.0 - 1e-9 || error("Polyhedron not I-invariant")
            perm[g, i] = bj
            signs[g, i] = bs
        end
        length(Set(@view perm[g, :])) == m || error("Permutation g=$g not bijective on $m antipodal pairs")
    end

    # 256-bit Arb verification of I_h invariance across all 60 x 981 pairs
    eps_V_hi = arf_zero
    for g in 1:60
        Ga = group_a[g]
        for i in 1:m
            img = mat3_vec_a(Ga, canon_a[i])
            j = perm[g, i]
            exp_v = signs[g, i] > 0 ? canon_a[j] : neg3_a(canon_a[j])
            diff_v = sub3_a(img, exp_v)
            for c in 1:3
                arb_abs_max_f64(diff_v[c]) < 1e-55 || error("I_h symmetry failed at g=$g i=$i c=$c")
            end
            eps_V_hi = max(eps_V_hi, norm3_hi_a(diff_v))
        end
    end
    Float64(eps_V_hi) < 2e-55 || error("Vertex invariance norm error too large: $(Float64(eps_V_hi))")
    println("[UPPER 1/5] Built & verified ico_2x7_m981 (m=$m, facets=$(length(facets))) in 256-bit Arb ($(round(time()-t0; digits=2))s)")

    # 2. Polyhedron topology, solid angle = 4*pi, convexity, eta, hbar, rbar, Var(r), sigma
    t1 = time()
    full_a = vcat(canon_a, [neg3_a(v) for v in canon_a])
    dir_edges = Dict{Tuple{Int,Int},Int}()
    for (fi, (a, b, c)) in enumerate(facets)
        for (u, v) in ((a, b), (b, c), (c, a))
            haskey(dir_edges, (u, v)) && error("Duplicate directed edge ($u, $v)")
            dir_edges[(u, v)] = fi
        end
    end
    for (u, v) in keys(dir_edges)
        haskey(dir_edges, (v, u)) || error("Missing twin edge ($v, $u)")
    end

    normals_a = Vector{Vec3Arb}(undef, length(facets))
    d_a_list = Vector{Arb}(undef, length(facets))
    n_max_hi = arf_zero
    total_omega = ARB_ZERO
    rbar_sum = ARB_ZERO
    det_sum = ARB_ZERO
    arf_neg1 = Arf(-1; prec=PREC)
    arf_pos1 = Arf(1; prec=PREC)

    for (fi, (a, b, c)) in enumerate(facets)
        va, vb, vc = full_a[a], full_a[b], full_a[c]
        n = normalize3_a(cross3_a(sub3_a(vb, va), sub3_a(vc, va)))
        n_max_hi = max(n_max_hi, arb_hi(norm3_a(n)))
        # Exact algebraic identity <n_F, va> = <n_F, vb> = <n_F, vc> = d_F for the 3 incident vertices;
        # verify the three ball enclosures overlap and take their hull d_a conservatively.
        da, db, dc = dot3_a(n, va), dot3_a(n, vb), dot3_a(n, vc)
        (arb_lo(da) > arf_zero && arb_lo(db) > arf_zero && arb_lo(dc) > arf_zero) || error("Facet $fi not outward")
        max(arb_lo(da), arb_lo(db), arb_lo(dc)) <= min(arb_hi(da), arb_hi(db), arb_hi(dc)) ||
            error("Facet $fi support-height enclosures failed to overlap")
        d_lo = min(arb_lo(da), arb_lo(db), arb_lo(dc))
        d_hi = max(arb_hi(da), arb_hi(db), arb_hi(dc))
        d_a = arb_from_interval(d_lo, d_hi)
        normals_a[fi] = n
        d_a_list[fi] = d_a

        det = dot3_a(va, cross3_a(vb, vc))
        arb_lo(det) > 0 || error("Facet $fi non-positive det")
        det_sum += det
        denom = ARB_ONE + dot3_a(va, vb) + dot3_a(vb, vc) + dot3_a(vc, va)
        arb_lo(denom) > 0 || error("Facet $fi non-positive denom")
        omega = ARB_TWO * atan(det / denom)
        total_omega += omega

        vec_int = (ARB_ZERO, ARB_ZERO, ARB_ZERO)
        for (vp, vq) in ((va, vb), (vb, vc), (vc, va))
            dp = dot3_a(vp, vq)
            dp_c = arb_from_interval(max(arb_lo(dp), arf_neg1), min(arb_hi(dp), arf_pos1))
            theta = acos(dp_c)
            edge_n = normalize3_a(cross3_a(vp, vq))
            coeff = ARB_HALF * theta
            vec_int = (vec_int[1] + coeff*edge_n[1], vec_int[2] + coeff*edge_n[2], vec_int[3] + coeff*edge_n[3])
        end
        n_dot_vec = dot3_a(n, vec_int)
        arb_lo(n_dot_vec) > 0 || error("Facet $fi Stokes integral <= 0")
        rbar_sum += (d_a * (omega * omega)) / n_dot_vec
    end

    pi_a = Arb(pi; prec=PREC)
    four_pi = Arb(4; prec=PREC) * pi_a
    eight_pi = Arb(8; prec=PREC) * pi_a
    (arb_lo(total_omega) <= arb_hi(four_pi) && arb_hi(total_omega) >= arb_lo(four_pi)) ||
        error("Total solid angle failed to enclose 4*pi")

    # Rigorous supporting-plane convexity across ALL 3,920 x 1,959 non-incident facet-vertex pairs
    # with ZERO Float64 prefiltering and strict UPPER-endpoint certification (sup(n_F . v - d_F) < 0):
    #   (a) Partition all 3,920 facets into exact I_h orbits under Q = s * G_g (g in 1:60, s in {+1, -1}).
    #   (b) Certify ||n_F - s * G_g * n_{F0}||_2 <= eps_n_hi and |d_F - d_{F0}| <= eps_d_hi for all 3,920 facets.
    #   (c) Exhaustively check ALL (canonical facet rep F0, non-incident vertex v) pairs directly in
    #       256-bit FLINT-Arb ball arithmetic, requiring STRICT upper endpoint arb_hi(slack) < 0.
    #   (d) Transfer to all 3,920 facets via the exact algebraic identity with certified perturbation bound.
    perm_full = Matrix{Int}(undef, 60, 2*m)
    for g in 1:60
        for i in 1:m
            j = perm[g, i]
            if signs[g, i] > 0
                perm_full[g, i] = j
                perm_full[g, i + m] = j + m
            else
                perm_full[g, i] = j + m
                perm_full[g, i + m] = j
            end
        end
        length(Set(@view perm_full[g, :])) == 2*m || error("Full vertex permutation g=$g not bijective")
    end

    facet_map = Dict{NTuple{3,Int},Int}()
    for (fi, (a, b, c)) in enumerate(facets)
        facet_map[sort3(a, b, c)] = fi
    end
    length(facet_map) == length(facets) || error("Duplicate unordered facet triple")

    facet_orbit_src = Vector{Tuple{Int,Int,Int}}(undef, length(facets))
    covered = falses(length(facets))
    facet_reps = Int[]
    for (fi, (a, b, c)) in enumerate(facets)
        covered[fi] && continue
        push!(facet_reps, fi)
        for g in 1:60
            pf_g = @view perm_full[g, :]
            for s_sign in (1, -1)
                ta = map_vertex_ih(pf_g, a, s_sign, m)
                tb = map_vertex_ih(pf_g, b, s_sign, m)
                tc = map_vertex_ih(pf_g, c, s_sign, m)
                key = sort3(ta, tb, tc)
                haskey(facet_map, key) || error("Polyhedron facets not I_h-invariant at facet $fi g=$g s=$s_sign")
                fj = facet_map[key]
                if !covered[fj]
                    covered[fj] = true
                    facet_orbit_src[fj] = (fi, g, s_sign)
                end
            end
        end
    end
    all(covered) || error("Uncovered facet in I_h orbit partition")

    eps_n_hi = arf_zero
    eps_d_hi = arf_zero
    for fi in 1:length(facets)
        rep_fi, g, s_sign = facet_orbit_src[fi]
        a0, b0, c0 = facets[rep_fi]
        pf_g = @view perm_full[g, :]
        expected_key = sort3(
            map_vertex_ih(pf_g, a0, s_sign, m),
            map_vertex_ih(pf_g, b0, s_sign, m),
            map_vertex_ih(pf_g, c0, s_sign, m),
        )
        sort3(facets[fi]...) == expected_key || error("Facet orbit vertex-set mismatch at facet $fi")
        rot_n = mat3_vec_a(group_a[g], normals_a[rep_fi])
        if s_sign < 0
            rot_n = neg3_a(rot_n)
        end
        eps_n_hi = max(eps_n_hi, norm3_hi_a(sub3_a(normals_a[fi], rot_n)))
        d_diff = d_a_list[fi] - d_a_list[rep_fi]
        eps_d_hi = max(eps_d_hi, arb_abs_hi(d_diff))
    end
    (Float64(eps_n_hi) < 1e-45 && Float64(eps_d_hi) < 1e-45) ||
        error("Facet I_h transfer error too large: eps_n=$(Float64(eps_n_hi)) eps_d=$(Float64(eps_d_hi))")

    max_rep_slack_hi = Arf(-1e9; prec=PREC)
    checked_pairs = 0
    for rep_fi in facet_reps
        a0, b0, c0 = facets[rep_fi]
        n0 = normals_a[rep_fi]
        d0 = d_a_list[rep_fi]
        for vi in 1:(2*m)
            (vi == a0 || vi == b0 || vi == c0) && continue  # Exact algebraic identity <n_F, v> == d_F
            slack = dot3_a(n0, full_a[vi]) - d0
            sh = arb_hi(slack)
            sh < arf_zero || error("Strict upper-endpoint convexity failed at rep facet $rep_fi vertex $vi: hi=$(Float64(sh))")
            if sh > max_rep_slack_hi
                max_rep_slack_hi = sh
            end
            checked_pairs += 1
        end
    end
    checked_pairs == length(facet_reps) * (2*m - 3) || error("Unexpected checked_pairs count")

    transfer_err_a = (
        arb_from_arf(eps_n_hi) * arb_from_arf(v_max_hi) +
        arb_from_arf(n_max_hi) * sqrt(ARB_ONE + arb_from_arf(eps_R_hi)) * arb_from_arf(eps_V_hi) +
        arb_from_arf(eps_R_hi) * arb_from_arf(n_max_hi) * arb_from_arf(v_max_hi) +
        arb_from_arf(eps_d_hi)
    )
    transfer_err_hi = arb_hi(transfer_err_a)
    global_max_slack_hi = arb_hi(arb_from_arf(max_rep_slack_hi) + transfer_err_a)
    global_max_slack_hi < arf_zero ||
        error("Global supporting-plane convexity failed across all 3,920 facets: hi=$(Float64(global_max_slack_hi))")

    eta_lo = minimum(arb_lo(d) for d in d_a_list)

    # Minkowski mean-width hbar(P)
    mw_a = ARB_ZERO
    num_edges = 0
    for ((u, v), f1) in dir_edges
        u < v || continue
        num_edges += 1
        f2 = dir_edges[(v, u)]
        len_a = norm3_a(sub3_a(full_a[u], full_a[v]))
        c_a = dot3_a(normals_a[f1], normals_a[f2])
        c_lo = max(arb_lo(c_a), arf_neg1)
        c_hi = min(arb_hi(c_a), arf_pos1)
        theta_a = if c_hi >= arf_pos1 && Float64(arf_pos1 - c_lo) < 1e-55
            hi_ang = arb_hi(acos(arb_from_arf(c_lo)))
            arb_from_interval(Arf(0; prec=PREC), hi_ang)
        else
            acos(arb_from_interval(c_lo, c_hi))
        end
        mw_a += len_a * theta_a
    end
    num_edges == 5880 || error("Expected 5880 edges, got $num_edges")

    hbar_lo = arb_lo(mw_a / eight_pi)
    rbar_lo = arb_lo(rbar_sum / four_pi)
    r3_hi = arb_hi(det_sum / eight_pi)

    rbar_lo >= Arf(0.5; prec=PREC) || error("rbar_lo < 1/2")
    eta_pt = arb_from_arf(eta_lo)
    rbar_pt = arb_from_arf(rbar_lo)
    r3_pt = arb_from_arf(r3_hi)
    var_pop_ub = arb_hi(((ARB_ONE - eta_pt)^2) / Arb(4; prec=PREC))
    e_r2_ub = (r3_pt + (ARB_ONE + ARB_TWO*eta_pt)*rbar_pt - eta_pt) / (ARB_TWO + eta_pt)
    var_vol_ub = max(Arf(0; prec=PREC), arb_hi(e_r2_ub - rbar_pt*rbar_pt))
    var_r_ub = min(var_vol_ub, var_pop_ub)

    one_minus_h2_hi = max(Arf(0; prec=PREC), arb_hi(ARB_ONE - arb_from_arf(hbar_lo)^2))
    sigma_ub = arb_hi(sqrt(arb_from_arf(var_r_ub) * arb_from_arf(one_minus_h2_hi)))
    kg_krivine_hi = arb_hi(pi_a / (ARB_TWO * log(ARB_ONE + sqrt(ARB_TWO))))

    println("[UPPER 2/5] Geometry certified ($(round(time()-t1; digits=2))s): facet_orbits=$(length(facet_reps)), max_slack_hi=$(Float64(global_max_slack_hi)) < 0 (transfer_err<=$(Float64(transfer_err_hi))), eta>=$(Float64(eta_lo)), rbar>=$(Float64(rbar_lo)), hbar>=$(Float64(hbar_lo)), sigma<=$(Float64(sigma_ub))")

    # 3. Exact I_h symmetric orbit space (d_orb = 8,242)
    t2 = time()
    orbit_of = fill(0, m, m)
    sign_of = zeros(Int8, m, m)
    visited = falses(m, m)
    weight = Int[]
    orbit_rep_ij = Tuple{Int,Int}[]

    for i in 1:m, j in 1:m
        visited[i, j] && continue
        members = Dict{Tuple{Int,Int},Int8}()
        zero_forced = false
        for g in 1:60
            gi = perm[g, i]; gj = perm[g, j]
            gs = Int8(signs[g, i] * signs[g, j])
            for key in ((gi, gj), (gj, gi))
                if haskey(members, key)
                    if members[key] != gs
                        zero_forced = true
                    end
                else
                    members[key] = gs
                end
            end
        end
        for (ki, kj) in keys(members)
            visited[ki, kj] = true
        end
        if !zero_forced
            push!(weight, length(members))
            push!(orbit_rep_ij, (i, j))
            oid = length(weight)
            for ((ki, kj), s) in members
                orbit_of[ki, kj] = oid
                sign_of[ki, kj] = s
            end
        end
    end
    d_orb = length(weight)
    d_orb == 8242 || error("Expected d_orb=8242, got $d_orb")

    # Verify exact symmetry, I_h invariance, and zero-forced Gram dots
    (orbit_of == transpose(orbit_of) && sign_of == transpose(sign_of)) || error("Orbit symmetry failed")
    for g in 1:60
        pg = perm[g, :]; sg = signs[g, :]
        for j in 1:m, i in 1:m
            oid = orbit_of[i, j]
            orbit_of[pg[i], pg[j]] == oid || error("Orbit I_h invariance failed")
            if oid != 0
                sign_of[pg[i], pg[j]] == Int8(sg[i] * sg[j] * sign_of[i, j]) || error("Sign I_h invariance failed")
            end
        end
    end
    zf_pairs = Tuple{Int,Int}[]
    for j in 1:m, i in 1:m
        if orbit_of[i, j] == 0
            push!(zf_pairs, (i, j))
            arb_abs_max_f64(dot3_a(canon_a[i], canon_a[j])) < 1e-55 || error("Zero-forced ($i,$j) nonzero")
        end
    end
    println("[UPPER 3/5] Orbit space verified (d_orb=$d_orb, zero_forced=$(length(zf_pairs))) ($(round(time()-t2; digits=2))s)")

    # 4. Load K = 8,024 exact rational atoms and accumulate exact integer orbit sums
    t3 = time()
    weights = Int64[]
    A_mat = Matrix{Int8}(undef, 0, 0)
    B_mat = Matrix{Int8}(undef, 0, 0)
    weight_den = Int64(0)
    k_hdr = 0
    open(`gzip -dc $atoms_path`, "r") do io
        hdr = parse.(Int64, split(readline(io)))
        Int(hdr[1]) == m || error("Atom file m mismatch")
        k_hdr = Int(hdr[2])
        weight_den = hdr[3]
        (k_hdr == 8024 && weight_den == 10^15) || error("Unexpected atom header")
        resize!(weights, k_hdr)
        A_mat = Matrix{Int8}(undef, k_hdr, m)
        B_mat = Matrix{Int8}(undef, k_hdr, m)
        for idx in 1:k_hdr
            parts = split(readline(io))
            wk = parse(Int64, parts[1])
            wk > 0 || error("Non-positive weight at $idx")
            weights[idx] = wk
            astr = codeunits(parts[2]); bstr = codeunits(parts[3])
            (length(astr) == m && length(bstr) == m) || error("Bad atom string len")
            for j in 1:m
                ca = astr[j]; cb = bstr[j]
                (ca == UInt8('+') || ca == UInt8('-')) || error("Bad sign char")
                (cb == UInt8('+') || cb == UInt8('-')) || error("Bad sign char")
                A_mat[idx, j] = ca == UInt8('+') ? Int8(1) : Int8(-1)
                B_mat[idx, j] = cb == UInt8('+') ? Int8(1) : Int8(-1)
            end
        end
    end
    sum(BigInt.(weights)) == BigInt(weight_den) || error("Atom weights sum != 10^15")

    # Exact 25-bit split-integer BLAS accumulation C = A^T diag(w) B
    split_shift = 25
    split_mask = Int64((1 << split_shift) - 1)
    w_lo = Float64.(weights .& split_mask)
    w_hi = Float64.(weights .>> split_shift)
    Af = Float64.(A_mat); Bf = Float64.(B_mat)
    C_lo = round.(Int64, transpose(Af .* w_lo) * Bf)
    C_hi = round.(Int64, transpose(Af .* w_hi) * Bf)
    # Pure BigInt spot-check on 200 deterministic entries
    for step in 0:199
        ii = mod(step * 37, m) + 1
        jj = mod(step * 73 + 11, m) + 1
        exact_v = BigInt(0)
        for k in 1:k_hdr
            exact_v += BigInt(weights[k]) * Int(A_mat[k, ii]) * Int(B_mat[k, jj])
        end
        split_v = BigInt(C_lo[ii, jj]) + (BigInt(C_hi[ii, jj]) << split_shift)
        exact_v == split_v || error("Exact integer split mismatch at ($ii,$jj)")
    end

    total_num = zeros(BigInt, d_orb)
    for j in 1:m, i in 1:m
        oid = orbit_of[i, j]
        if oid != 0
            c_ij = BigInt(C_lo[i, j]) + (BigInt(C_hi[i, j]) << split_shift)
            total_num[oid] += Int(sign_of[i, j]) * c_ij
        end
    end

    v_star_a = arb_int(691999400420) / arb_int(10^12)
    e_orb_a = Vector{Arb}(undef, d_orb)
    e_orb_f = Vector{Float64}(undef, d_orb)
    res_sq_a = ARB_ZERO
    for r in 1:d_orb
        wr = weight[r]
        ir, jr = orbit_rep_ij[r]
        sr = Int(sign_of[ir, jr])
        raw_dot = dot3_a(canon_a[ir], canon_a[jr])
        g_r = sr > 0 ? raw_dot : -raw_dot
        x_r = arb_int(total_num[r]) / arb_int(BigInt(weight_den) * BigInt(wr))
        diff = v_star_a * g_r - x_r
        e_orb_a[r] = diff
        e_orb_f[r] = arb_mid_f64(diff)
        res_sq_a += Arb(wr; prec=PREC) * (diff * diff)
    end
    cush = Arb("1e-50"; prec=PREC)
    sym_cushion = Arb(m * m; prec=PREC) * arb_from_interval(-arb_hi(cush), arb_hi(cush))^2
    res_sq_a += sym_cushion
    res_frob_hi = arb_hi(sqrt(res_sq_a))
    println("[UPPER 4/5] Accumulated $k_hdr exact atoms; eps_F <= $(Float64(res_frob_hi)) ($(round(time()-t3; digits=2))s)")

    # 5. Exact I_h-invariant PSD-splitting E = S_+^2 - S_-^2 + R
    t4 = time()
    E_f = zeros(Float64, m, m)
    for j in 1:m, i in 1:m
        oid = orbit_of[i, j]
        if oid != 0
            E_f[i, j] = Float64(sign_of[i, j]) * e_orb_f[oid]
        end
    end
    eig = eigen(Symmetric(E_f))
    Q_eig = eig.vectors
    sp_f = (Q_eig .* transpose(sqrt.(max.(eig.values, 0.0)))) * transpose(Q_eig)
    sm_f = (Q_eig .* transpose(sqrt.(max.(-eig.values, 0.0)))) * transpose(Q_eig)

    q_bits = 40
    q_scale = Float64(Int64(1) << q_bits)
    q_scale_sq_a = arb_int(BigInt(1) << (2 * q_bits))

    sp_orb_int = Vector{Int64}(undef, d_orb)
    sm_orb_int = Vector{Int64}(undef, d_orb)
    for r in 1:d_orb
        ir, jr = orbit_rep_ij[r]
        sr = Float64(sign_of[ir, jr])
        sp_orb_int[r] = round(Int64, sr * sp_f[ir, jr] * q_scale)
        sm_orb_int[r] = round(Int64, sr * sm_f[ir, jr] * q_scale)
    end

    Sp_int = zeros(Int64, m, m)
    Sm_int = zeros(Int64, m, m)
    for j in 1:m, i in 1:m
        oid = orbit_of[i, j]
        if oid != 0
            s = Int64(sign_of[i, j])
            Sp_int[i, j] = s * sp_orb_int[oid]
            Sm_int[i, j] = s * sm_orb_int[oid]
        end
    end
    (Sp_int == transpose(Sp_int) && Sm_int == transpose(Sm_int)) || error("S_pm not symmetric")

    Sp2_limbs = exact_int_square_3limb(Sp_int)
    Sm2_limbs = exact_int_square_3limb(Sm_int)
    # Pure BigInt spot-check on 100 deterministic entries
    for step in 0:99
        ii = mod(step * 53, m) + 1
        jj = mod(step * 97 + 7, m) + 1
        sp_ex = sum(BigInt(Sp_int[ii, k]) * BigInt(Sp_int[k, jj]) for k in 1:m)
        sm_ex = sum(BigInt(Sm_int[ii, k]) * BigInt(Sm_int[k, jj]) for k in 1:m)
        sp_ex == limbs_to_bigint(Sp2_limbs, ii, jj) || error("Sp2 spot-check failed")
        sm_ex == limbs_to_bigint(Sm2_limbs, ii, jj) || error("Sm2 spot-check failed")
    end

    d_plus_int = maximum(limbs_to_bigint(Sp2_limbs, i, i) for i in 1:m)
    d_minus_int = maximum(limbs_to_bigint(Sm2_limbs, i, i) for i in 1:m)
    d_plus_hi = arb_hi(arb_int(d_plus_int) / q_scale_sq_a)
    d_minus_hi = arb_hi(arb_int(d_minus_int) / q_scale_sq_a)

    for (iz, jz) in zf_pairs
        limbs_to_bigint(Sp2_limbs, iz, jz) == limbs_to_bigint(Sm2_limbs, iz, jz) ||
            error("Zero-forced entry ($iz,$jz) nonzero in S_+^2 - S_-^2")
    end

    r_sq_a = sym_cushion
    for r in 1:d_orb
        ir, jr = orbit_rep_ij[r]
        sr = Int(sign_of[ir, jr])
        d2_ij = limbs_to_bigint(Sp2_limbs, ir, jr) - limbs_to_bigint(Sm2_limbs, ir, jr)
        s2_r = arb_int(sr * d2_ij) / q_scale_sq_a
        rem_r = e_orb_a[r] - s2_r
        r_sq_a += Arb(weight[r]; prec=PREC) * (rem_r * rem_r)
    end
    r_frob_hi = arb_hi(sqrt(r_sq_a))

    res_psd_hi, res_eff_hi = compute_effective_residual_upper(
        res_frob_hi, kg_krivine_hi, d_plus_hi, d_minus_hi, r_frob_hi
    )
    # Explicit sanity check: effective residual uses initial ||E||_F vs PSD bound, never ||R||_F alone
    (res_eff_hi == res_psd_hi && res_eff_hi > r_frob_hi && res_eff_hi < res_frob_hi) ||
        error("Effective residual selection sanity check failed")

    v1_lo = arb_lo(v_star_a / (ARB_ONE + arb_from_arf(res_eff_hi)))
    vc_lin_lo = arb_lo(arb_from_arf(v1_lo) * arb_from_arf(eta_lo) * arb_from_arf(hbar_lo))
    kg3_lin_hi = arb_hi(ARB_ONE / arb_from_arf(vc_lin_lo))

    rh_lo = arb_lo(arb_from_arf(rbar_lo) * arb_from_arf(hbar_lo))
    term1 = ARB_ONE / (arb_from_arf(v1_lo) * arb_from_arf(rh_lo))
    term2 = (arb_from_arf(kg_krivine_hi) * arb_from_arf(sigma_ub)) / arb_from_arf(rh_lo)
    kg3_rad_hi = arb_hi(term1 + term2)
    kg3_best_hi = min(kg3_lin_hi, kg3_rad_hi)
    vc_werner_lo = arb_lo(ARB_ONE / arb_from_arf(kg3_best_hi))

    kg3_best_hi <= arb_lo(Arb("1.447581355"; prec=PREC)) || error("Upper bound failed: $(Float64(kg3_best_hi))")
    vc_werner_lo >= arb_hi(Arb("0.690807"; prec=PREC)) || error("Werner visibility bound failed")

    println("[UPPER 5/5] PSD-splitting + Radial-Voronoi certified ($(round(time()-t4; digits=2))s; total $(round(time()-t0; digits=2))s)")
    println("        eps_psd <=  = $(Float64(res_psd_hi)) (vs eps_F <= $(Float64(res_frob_hi)))")
    println("        v1_local >= = $(Float64(v1_lo))")
    println("        K_G(3) lin <= $(Float64(kg3_lin_hi))")
    println("        K_G(3) rad <= $(Float64(kg3_rad_hi)) <= 1.447581355")
    println("        v_c^Wer >=  = $(Float64(vc_werner_lo)) >= 0.690807")
end

function main()
    data_dir = length(ARGS) >= 1 ? ARGS[1] : "data"
    run_residual_selection_self_test()
    verify_sha256sums(data_dir)
    verify_lower_bound(data_dir)
    verify_upper_bound(data_dir)
    println("\nALL_FLINT_ARB_CHECKS_PASSED: 1.438842579 <= K_G(3) <= 1.447581355")
end

main()
