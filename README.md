# Certified Two-Sided Bounds on the Order-3 Real Grothendieck Constant $K_G(3)$

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

**Author:** Ivan Bešević (Independent Researcher, ORCID: [0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465))

This repository contains the archived mathematical witnesses, pure-kernel Lean 4.36.0 formalization, standalone read-only verifiers (C99, Python `mpmath.iv`, Julia `Arblib.jl`), and LaTeX preprint establishing a **new world-record lower bound** and a **certified two-sided enclosure** for the order-3 real Grothendieck constant $K_G(3)$ and the projective critical visibility $v_c^{\mathrm{Werner}} = 1 / K_G(3)$ of two-qubit Werner states:

$$1.438842579 \;\le\; K_G(3) \;\le\; 1.447581355$$

$$0.6908074 \;\le\; v_c^{\mathrm{Werner}} \;\le\; 0.6950031$$

---

## Literature Context

| Reference | $K_G(3)$ Lower | $K_G(3)$ Upper | $v_c^{\mathrm{Werner}}$ Lower | $v_c^{\mathrm{Werner}}$ Upper |
| :--- | :---: | :---: | :---: | :---: |
| Acín, Gisin & Toner (2006) | `1.41421` | `1.5163` | `0.6595` | `0.7071` |
| Vértesi (2008) | `1.41724` | — | — | `0.7056` |
| Hirsch et al. (`arXiv:1609.06114`, 2017) | `1.41724` | `1.4644` | `0.6829` | `0.7056` |
| Diviánszky, Bene & Vértesi (`arXiv:1707.04719`, 2017) | `1.4367` | — | — | `0.6960` |
| Designolle et al. (`arXiv:2302.04721`, 2023/2026) | `1.43670` | `1.45463` | `0.6875` | `0.6960` |
| Márton, Bene, Diviánszky & Vértesi (`arXiv:2611.22893`, Nov 2026) | `1.438746` | — | — | `0.695050` |
| Porto et al. (2026, unpublished, cited in `arXiv:2611.22893`) | — | `1.44705`* | `0.69106`* | — |
| **This work (Dec 2026, machine-checked)** | **`1.438842579`** | **`1.447581355`** | **`0.6908074`** | **`0.6950031`** |

*\*Unpublished preprint cited in `arXiv:2611.22893` with no public witness archive or machine-checked certificate.*

- **Lower bound (`1.438842579`):** **New world record**, strictly surpassing Márton et al. (`arXiv:2611.22893`: `1.438746`) by `+0.0000965` and Designolle et al. (`arXiv:2302.04721`: `1.43670`) by `+0.00214`.
- **Upper bound (`1.447581355`):** Strictly improves Designolle et al.'s published rigorous bound (`1.45463`) by `-0.00705` and Hirsch et al. (`1.4644`) by `-0.01682`. It is the tightest **publicly archived, end-to-end machine-checked** (pure-kernel Lean 4 + outward-rounded ball arithmetic) upper bound to date, within `0.00053` of the unpublished `1.44705`.

---

## Repository Layout

- **`data/`**: Archived static verification witnesses + cryptographic manifest (`data/SHA256SUMS`):
  - `kg3_lower_91x321_matrix.txt`: Exact $I_h$-invariant $91 \times 321$ integer Bell matrix $M$ with $L_1(M) = 229{,}997{,}168$.
  - `kg3_lower_91x321_vectors.json`: All $91$ Alice + $321$ Bob $= 412$ exact rational Pythagorean unit vectors on $S^2$, explicit optimal classical sign witness $a^* \in \{\pm 1\}^{91}$, and exact rational $Q_3(M)$ numerator/denominator.
  - `kg3_upper_m981_69200_atoms.txt.gz`: Compressed exact rational local-polytope decomposition of $K = 8{,}024$ $I_h$-symmetrized atoms on `ico_2x7_m981` (weight denominator $10^{15}$, exact target visibility $v^* = 691{,}999{,}400{,}420 / 10^{12}$).
  - `kg3_upper_m981_summary.json`: Summary of all certified geometric, Radial-Voronoi, and PSD-splitting bounds.
- **`lean/`**: Pure-kernel **Lean 4.36.0** formalization (zero Mathlib, zero external dependencies, zero `sorry`, zero `native_decide`):
  - `GrothKG3/Basic.lean`: Core definitions and division-free rational enclosure lemmas.
  - `GrothKG3/LowerVectors.lean`: Pure-kernel check of all `412/412` Pythagorean unit vectors (`x^2 + y^2 + z^2 = d^2`) and all `321` Bob coordinate enclosures.
  - `GrothKG3/LowerShard0.lean`–`LowerShard6.lean` & `LowerBound.lean`: Pure-kernel certification of all `91` rows of $M$, exact classical witness $\|M^T a^*\|_1 = 229{,}997{,}168$, and $Q_3(M)/L_1(M) \ge 1.438842579$.
  - `GrothKG3/UpperBound.lean`: Algebraic soundness and certified instantiation of Radial-Voronoi CRA + PSD-splitting residual absorption ($K_G(3) \le 1.447581355$).
  - `GrothKG3/Main.lean` & `CheckAxioms.lean`: Master two-sided sandwich theorem `GrothKG3.kg3_two_sided_sandwich` + strict `#print axioms` audit across 21 theorems.
- **`verifiers/`**: Three completely independent, standalone, read-only verifiers:
  - `verify_ibb.c`: Standalone C99 + pthreads verifier exhaustively certifying $L_1(M_{91\times 321}) = 229{,}997{,}168$ via exact $I_h$ symmetry ($60$ rotations, $280$ canonical roots covering all $32{,}768$ top-orbit sign masks) and inductively verified 52-row suffix bounds (`--shard k/16` parallelizable).
  - `verify_kg3_python.py`: Python 3 + 80-digit outward-rounded `mpmath.iv` + exact `Fraction` verifier for `SHA256SUMS`, the lower bound, and the full `ico_2x7_m981` upper bound (`3,920` facets, `8,024` atoms, exact integer-scaled PSD-splitting).
  - `verify_kg3_arb.jl`: Julia 1.11 + 256-bit FLINT-Arb (`Arblib.jl`) independent ball-arithmetic cross-verifier.
- **`paper/`**: Publication-ready 12-page LaTeX preprint (`main.tex` and compiled `main.pdf`).

---

## Independent Verification Commands

```bash
# 1. Verify SHA-256 checksums
(cd data && sha256sum -c SHA256SUMS)

# 2. Pure-kernel Lean 4.36.0 proof & strict axiom audit
(cd lean && lake build && lake env lean CheckAxioms.lean)

# 3. Standalone C99 exhaustive IBB proof of L_1(M_{91x321}) = 229,997,168
cc -std=c99 -O3 -Wall -Wextra -Werror -pthread verifiers/verify_ibb.c -lm -o verify_ibb
./verify_ibb --matrix data/kg3_lower_91x321_matrix.txt --shard 0/1 --threads 8
# (Or run shards 0/16 .. 15/16 in parallel, as done in GitHub Actions CI.)

# 4. Python 3 + 80-digit outward-rounded mpmath.iv verifier
pip install mpmath numpy
python3 verifiers/verify_kg3_python.py

# 5. Julia 1.11 + 256-bit FLINT-Arb (Arblib.jl) cross-verifier
julia -e 'using Pkg; Pkg.add(["Arblib", "JSON"])'
julia verifiers/verify_kg3_arb.jl data

# 6. Compile the LaTeX preprint
tectonic -X compile paper/main.tex
```

---

## Acknowledgments

The author thanks **Google Gemini Neon** for research assistance, formalization support, and verification engineering.

## License

Released under the [MIT License](LICENSE).
