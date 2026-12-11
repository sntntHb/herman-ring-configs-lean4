# Explicit Bell-Type Bounds, Super-Exponential Growth, and Rigidity for $n$-Cycle Configurations of Herman Rings (`arXiv:2512.24118v1`)

[![Lean 4](https://img.shields.io/badge/Lean-4.36.0_(Init--only)-blue)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![unsolved-science PR #4736](https://img.shields.io/badge/unsolved--science-PR%20%234736-purple)](https://github.com/Okidoki9903/unsolved-science/pull/4736)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24990782.svg)](https://doi.org/10.5281/zenodo.24990782)
[![Verify Lean 4](https://github.com/sntntHb/herman-ring-configs-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/herman-ring-configs-lean4/actions/workflows/verify.yml)

Standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, zero custom axioms) resolution of the **Section 4.4 configuration-bound question** and **Section 5 Item 9 combinatorial sharpness / period-unboundedness question** in G. Chakraborty, S. Ghora, and T. Nayak, *Herman Rings: Structure, Dynamics, and Open Problems* (`arXiv:2512.24118v1`, `ARXM-30077`).

## Main Results

For the exact topological-combinatorial axioms `AdmissibleConfig n` of Nayak (2016) and Ghora–Nayak (2020), let $C(n) = \lvert \mathrm{AdmissibleConfig}(n) \rvert$ be the number of admissible $n$-cycle Herman ring configurations:

1. **Complete Rigidity (`rigidity`):** Every admissible $n$-cycle configuration is uniquely determined by its pole set $P \subseteq \mathbb{Z}/n\mathbb{Z}$ and its partition $\Pi$ into $H$-maximal nests.
2. **Explicit Bell-Type Upper Bound (`upper_bound`):** For every $n \ge 3$, $C(n) \le \sum_{m=1}^{\lfloor (n-1)/2 \rfloor} \binom{n-2}{2m-1} B_{n-2m+1} \le 2^{n-3} B_{n-1}$.
3. **Explicit Super-Exponential Lower Bound (`lower_bound`):** For every $t \ge 1$ ($h = 2t$ relevant poles) and every $n \ge t(2t+1) = h(h+1)/2$, $C(n) \ge t^{n - t(2t+1) - 1}$.
4. **Super-Exponential Growth Scale & Period Unboundedness (`super_exponential`, `sharp_min_period_and_unbounded`):** No exponential upper bound holds ($\frac{1}{2} \le \liminf \frac{\log C(n)}{n\log n} \le \limsup \frac{\log C(n)}{n\log n} \le 1$), Ghora–Nayak's $h(h+1)/2$ lower bound is sharp for every even $h \ge 2$, and no combinatorial upper bound on period exists in terms of $h$.

*Scope note:* Completely disjoint from the Chakraborty–Ghora–Nayak omitted-value conjecture (open PR `#2881`).

## Files

- [`HermanRingConfigs.lean`](HermanRingConfigs.lean) — 2,650-line standalone pure Lean 4 (`Init`-only) formalization (8 main exported theorems audited to standard axioms only).
- [`verify_all.py`](verify_all.py) — portable stdlib-only verifier (exact enumeration $C(1)\dots C(7)$, rigidity, bounds, `mkConfig` injectivity, and Lean hygiene).
- [`REPORT.md`](REPORT.md) — complete technical report.

## Verification

```bash
lean HermanRingConfigs.lean
python verify_all.py
```

Requires Lean 4 `v4.36.0` and Python 3.10+.
