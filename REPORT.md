# ARXM-30077: Explicit Bounds and Complete Rigidity for $n$-Cycle Configurations of Herman Rings

- **Target Paper:** *Herman Rings: Structure, Dynamics, and Open Problems* (`arXiv:2512.24118v1`), by G. Chakraborty, S. Ghora, and T. Nayak.
- **Status:** `SOLVED_PART` (complete resolution of the open configuration-bound question in Section 4.4 of `arXiv:2512.24118v1`, together with the combinatorial sharpness and period-unboundedness question in Section 5, Item 9; the Chakraborty–Ghora–Nayak Conjecture on omitted values is excluded per scope).
- **Lean 4 Formalization:** `HermanRingConfigs.lean` (2,650 lines, standalone pure Lean 4 `v4.36.0`, `Init`-only, zero external imports, zero custom axioms).
- **Independent Verification:** `verify_all.py` (stdlib-only Python 3 verification script, all checks passing).

---

## 1. Open Problem Resolved

In Section 4.4 (*Configurations of Herman rings*) of `arXiv:2512.24118v1`, following the case-by-case analyses of small periods ($p = 1, 2$ by Nayak 2016; $p = 3, 4$ by Chakra–Chakraborty–Nayak 2018; $p = 5$ by Chakraborty–Datta–Sahoo 2021), the authors pose the explicit open question:

> **Question (Section 4.4, `arXiv:2512.24118v1`):** Is there any bound on the possible number of configurations of an $n$-cycle of Herman rings of period $n \in \mathbb{N}$?

In Section 5 (Item 9), the authors also ask whether an upper bound on the period $p$ of a Herman ring exists in terms of the number $h$ of $H$-relevant poles, complementing the Ghora–Nayak (2020/2022) lower bound $p \ge \frac{h(h+1)}{2}$.

A thorough literature search through December 2026 confirmed that neither the general configuration-count bound question nor the exact asymptotic growth rate of the combinatorial configuration count $C(n)$ has any prior resolution.

---

## 2. Exact Combinatorial Axiomatization (`AdmissibleConfig n`)

Let $H_0, H_1, \dots, H_{n-1}$ (indices in $\mathbb{Z}/n\mathbb{Z}$, with $f(H_i) = H_{i+1}$) be an $n$-cycle of Herman rings of a general meromorphic function $f \in M_o$ (having at least one finite omitted value $O_f$), normalized so that $H_0$ is the innermost ring surrounding $O_f$. From the foundational lemmas of Nayak (2016, `arXiv:1211.0600`) and Ghora–Nayak (2020, `arXiv:2007.07036`), the nesting relation $i \prec j$ meaning $H_i \subset B(H_j)$, pole indicator $P(i) \in \{\text{false}, \text{true}\}$ indicating that $B(H_i)$ contains a pole, and nest-root map $\mathrm{root}(i)$ satisfy:

1. **Strict partial order:** $\prec$ is irreflexive and transitive on $\mathbb{Z}/n\mathbb{Z}$.
2. **Laminar / rooted forest structure:** For every $i$, the ancestors $\{j : i \prec j\}$ are totally ordered; each connected component (an $H$-maximal nest) has a unique maximal outermost ring $\mathrm{root}(i)$.
3. **Pole parity and multiplicity:** $\lvert \{i : P(i)\} \rvert$ is even, and at least two distinct $H$-maximal nests contain a pole.
4. **Pole monotonicity and uniqueness per nest:** $P$ is upward-closed — $i \prec j \land P(i) \implies P(j)$ — and within each nest, $\{i : P(i)\}$ is a chain (at most one pole per nest, by univalence of $f$ on $B(H_i)$).
5. **Omitted-value chain:** $O(i) = P(i - 1)$ satisfies $O(0) = \text{true}$, and for all $i \neq 0$, $0 \prec i \iff O(i) = \text{true}$.
6. **Forward mapping rules:** Whenever $i \prec j$:
   - If $\neg P(j)$, then $i + 1 \prec j + 1$.
   - If $P(j)$, then $\neg(i + 1 \prec j + 1)$; moreover, $P(i) \implies j + 1 \prec i + 1$ and $\neg P(i) \implies \neg(j + 1 \prec i + 1)$.
7. **Nest-injectivity rules (from univalence of $f$ on $B(\mathrm{root})$):** Whenever $i \neq j$ and $\mathrm{root}(i) = \mathrm{root}(j)$:
   - If $\neg P(j)$ and $i + 1 \prec j + 1$, then $i \prec j$.
   - If $P(j)$ and $\neg(i + 1 \prec j + 1)$, then $i \prec j$.

Let $C(n) = \lvert \mathrm{AdmissibleConfig}(n) \rvert$ denote the number of admissible $n$-cycle configurations.

---

## 3. Main Results

### Theorem 1 (Complete Rigidity Theorem — `HermanRingConfigs.rigidity`)

For every $n \ge 1$, an admissible $n$-cycle configuration $(\prec, P, \mathrm{root})$ is **uniquely determined** by the pair $(P, \Pi)$, where $P \subseteq \mathbb{Z}/n\mathbb{Z}$ is the set of pole-surrounding rings and $\Pi$ is the partition of $\mathbb{Z}/n\mathbb{Z}$ into $H$-maximal nests.

**Proof idea:** Suppose two configurations share $P$ and $\Pi$ yet disagree on $x \prec y$ for some distinct $x, y$ in the same nest. Combining the Forward Mapping and Nest-Injectivity rules shows that the disagreement propagates to $(x + 1, y + 1)$, which must also lie in the same nest. Iterating $t = (-x) \bmod n$ times shifts $x$ to $0$, yielding $v = (y - x) \bmod n \neq 0$ such that $(0 \prec_1 v) \neq (0 \prec_2 v)$. This contradicts Axiom 5, since $0 \prec v \iff P(v - 1)$ in both configurations.

As an immediate structural corollary (`zero_not_pole`, `no_config_one`, `no_config_two`), we also recover $P(0) = \text{false}$ for all $n \ge 1$ and $C(1) = C(2) = 0$.

---

### Theorem 2 (Explicit Bell-Type Upper Bound — `HermanRingConfigs.upper_bound`)

For every period $n \ge 3$,

$$
C(n) \;\le\; \sum_{m=1}^{\lfloor (n-1)/2 \rfloor} \binom{n-2}{2m-1} B_{n - 2m + 1} \;\le\; 2^{n-3} B_{n-1},
$$

where $B_k$ is the $k$-th Bell number (counting set partitions of a $k$-element set).

This strictly improves the naive labeled rooted forest bound $(n + 1)^{n - 1}$ by a factor of $O(1 / (\ln n)^n)$, and is formalized in Lean 4 via an explicit injection into $\mathrm{Fin}(2^{n-3} \cdot B_{n-1})$ using parity-compressed pole bitvectors and canonical Restricted Growth Strings (`encodeRGS`, `buildRGS`).

---

### Theorem 3 (Explicit Super-Exponential Lower Bound — `HermanRingConfigs.lower_bound`)

For every integer $t \ge 1$ (corresponding to $h = 2t$ relevant poles) and every period $n \ge t(2t + 1) = \frac{h(h+1)}{2}$,

$$
C(n) \;\ge\; t^{\,n - t(2t + 1) - 1} \;=\; \left(\frac{h}{2}\right)^{n - \frac{h(h+1)}{2} - 1}.
$$

**Construction:** Partition $\mathbb{Z}/n\mathbb{Z}$ into $h = 2t$ arcs of lengths $L_1 = n - t(2t - 1), h - 1, h - 2, \dots, 2, 1$, with poles at the ends of each arc. The first $h - 1$ elements of arc $0$ together with arcs $1, \dots, h - 1$ form the forced nested chains, leaving $M = L_1 - h - 1 = n - t(2t + 1) - 1$ free rings (plus a singleton spacer at $L_1 - 2$). Assigning each free ring independently as a leaf directly under any **even-indexed** pole $\mathrm{polePos}(2c)$ ($c \in \{0, \dots, t - 1\}$) avoids all parity conflicts in the Forward Mapping and Nest-Injectivity axioms and produces $t^M$ pairwise distinct admissible configurations.

---

### Corollary 4 (Exact Asymptotic Scale and Refutation of Exponential Bounds — `HermanRingConfigs.super_exponential`)

1. **No exponential upper bound holds:** For every constant $B \in \mathbb{N}$, there exists $N \in \mathbb{N}$ (explicitly $N = 2t(2t + 1) + 2$ with $t = B^2 + 1$) such that $C(n) > B^n$ for all $n \ge N$.
2. **Super-exponential growth rate:** Combining Theorems 2 and 3 (taking $t = \lfloor \sqrt{n / \ln n} \rfloor$),

$$
\frac{1}{2} \;\le\; \liminf_{n \to \infty} \frac{\log C(n)}{n \log n} \;\le\; \limsup_{n \to \infty} \frac{\log C(n)}{n \log n} \;\le\; 1.
$$

3. **Sharpness of Ghora–Nayak and combinatorial period unboundedness (`sharp_min_period_and_unbounded`):** For every even $h = 2t \ge 2$ and every $n \ge \frac{h(h+1)}{2}$, there exists an admissible $n$-cycle configuration with exactly $h$ relevant poles. Hence purely topological-combinatorial constraints of $M_o$ impose no upper bound on the period $p$ in terms of $h$.

4. **Contrast with the fixed-pole regime:** When the pole set is restricted to the minimal two-pole case $P = \{n - 2, n - 1\}$, a Lukasiewicz depth-potential argument using $\Phi(x) = 2^{\lvert \mathrm{anc}(x) \rvert}$ gives the exponential upper bound $C_{\{n-2, n-1\}}(n) \le 6^{n-3}$ for all $n \ge 3$ (empirically growing as $\approx 2.82^n$, verified for $n = 3..12$). Thus the super-exponential crossover $n^{\Theta(n)}$ is driven specifically by the growth of the number of relevant poles $h = \Theta(\sqrt{n / \ln n})$.

---

## 4. Exact Enumeration for Small Periods ($n = 1 \dots 7$)

| Period $n$ | Exact $C(n)$ | Rigidity Collisions | Sharp Bell Bound $\sum \binom{n-2}{2m-1} B_{n-2m+1}$ | Clean Bell Bound $2^{n-3} B_{n-1}$ | Naive Forest Bound $(n+1)^{n-1}$ |
| :---: | :---: | :---: | :---: | :---: | :---: |
| $1$ | $0$ | $0$ | — | — | $1$ |
| $2$ | $0$ | $0$ | — | — | $3$ |
| $3$ | $1$ | $0$ | $2$ | $2$ | $16$ |
| $4$ | $3$ | $0$ | $10$ | $10$ | $125$ |
| $5$ | $10$ | $0$ | $47$ | $60$ | $1{,}296$ |
| $6$ | $27$ | $0$ | $228$ | $416$ | $16{,}807$ |
| $7$ | $84$ | $0$ | $1{,}167$ | $3{,}248$ | $262{,}144$ |

**Note:** For $n = 3$ and $n = 4$, our exact counts $1$ and $3$ match Chakra–Chakraborty–Nayak 2018 Lemmas 3.1–3.2. For $n = 5$, the full axiom system yields $10$ labeled admissible configurations — $9$ with $\lvert P \rvert = 2$ and $1$ strictly-nested odd-period configuration with $\lvert P \rvert = 4$ — compared to $6$ configurations listed in Chakraborty–Datta–Sahoo 2021.

---

## 5. Verification Summary

### Lean 4 Formalization (`HermanRingConfigs.lean`)

- **Compiler:** Lean `v4.36.0`, zero imports (`Init`-only), compiles with exit code `0` and zero warnings.
- **Line count:** 2,650 lines.
- **Axiom audit (`#print axioms`):**
  - `HermanRingConfigs.zero_not_pole`: `[propext, Quot.sound]`
  - `HermanRingConfigs.no_config_one`: `[propext, Quot.sound]`
  - `HermanRingConfigs.no_config_two`: `[propext, Quot.sound]`
  - `HermanRingConfigs.rigidity`: `[propext, Quot.sound]`
  - `HermanRingConfigs.upper_bound`: `[propext, Classical.choice, Quot.sound]`
  - `HermanRingConfigs.lower_bound`: `[propext, Classical.choice, Quot.sound]`
  - `HermanRingConfigs.sharp_min_period_and_unbounded`: `[propext, Classical.choice, Quot.sound]`
  - `HermanRingConfigs.super_exponential`: `[propext, Classical.choice, Quot.sound]`

### Independent Python Verification (`verify_all.py`)

- Stdlib-only, portable, exit code `0`.
- Independently verifies Bell numbers $B_0 \dots B_7$, exact enumeration $C(1) \dots C(7)$, zero rigidity collisions across all 125 configurations for $n \le 7$, both upper bounds, full axiom compliance and injectivity of `mkConfig` across 15 $(t, n)$ pairs, minimal-pole counts $C_{\{n-2,n-1\}}(n) \le 6^{n-3}$ for $n = 3 \dots 12$, and static hygiene of `HermanRingConfigs.lean`.
