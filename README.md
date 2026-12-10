# Exact-Slope Quantitative Resolution of Complex Polydisc Slicing Resilience in $\ell_p^n(\mathbb{C})$

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**Preprint:** `ARR-2026-6N2DSEDWGY9VVV5D` (`https://airr.science`)  
**License:** MIT

## Main Results

We resolve the quantitative and exact-slope structure of the complex $\ell_p^n(\mathbb{C})$ slicing phase transition of Jakimiuk–König (*Studia Math.* 283 (2025), 177–201):

1. **Exact Asymptotic Phase Boundary & Vanishing $O(n^{-2})$ Law (Theorem 1.1):**
   $$\frac{1}{2} A_{n,\infty}(a^{(n)}) = 1 - \frac{1}{3n} + 0\cdot n^{-2} + \frac{1}{45 n^3} + O(n^{-4}), \qquad p_0(n) = (6\ln 2)\,n - \left(\ln 2 + \frac{\pi^2}{3\ln 2}\right) + O(n^{-1}),$$
   together with 13 exact-$\mathbb{Q}$ certified crossing brackets $p_0(n)$ for $n \in \{3..10, 15, 20, 30, 50, 100\}$ ($p_0(6) \in [19.68, 19.74] < 20 < 23.79 < p_0(7)$).
2. **Sharp Unconditional Non-Resilience at Optimal Slope $c_* = \frac{1}{6\ln 2}$ (Theorem 1.2):**
   $A_{n,p}(a^{(n)}) > 2^{1-2/p}$ for all $p \ge 3$ and every integer $n \ge \frac{p}{6\ln 2} + 6$ (both even and odd $n$).
3. **Unconditional Exact-Slope Quantitative Resilience for $p \ge 20$ (Theorem 1.3):**
   $A_{n,p}(a) \le 2^{1-2/p}$ for all $p \ge 20$, all $2 \le n \le \max\!\left(6, \lfloor \frac{p}{6\ln 2}\rfloor\right)$, and all $a \in S_{\mathbb{C}}^{n-1}$, with strict uniqueness of $a^{(2)}$ up to complex unimodular coordinate permutations (55 orders of magnitude in $p$ and $365\times$ sharper slope than Jakimiuk–König's $p > 10^{56}, n < p/1520$).
4. **Dimension-Free Resilience Away from Delocalized Vectors (Theorem 1.4):**
   $A_{n,p}(a) \le 2^{1-2/p}$ for all $p \ge 20$, all $n \ge 2$, and all $a \in S_{\mathbb{C}}^{n-1}$ with $\|a\|_\infty \ge \sqrt{2/5}$, with strict uniqueness of $a^{(2)}$.

## Repository Layout

- `src/fp_iv.py` — AST-pure arbitrary-precision integer interval arithmetic (`FP = 10^12`, zero floats).
- `src/cert_complex_polydisc.py` — Full 5-module exact-$\mathbb{Q}$ certifier across 50 uniform contiguous slabs covering $u = 1/p \in [0, 1/20]$ + 13 critical crossing brackets $p_0(n)$.
- `src/verify_zero_float.py` — C01 AST purity auditor and cryptographic SHA-256 manifest generator.
- `certificates/` — Generated `complex_polydisc_certificate.json` and `zero_float_manifest.json`.
- `lean/` — Constructive `Init`-only Lean 4.36.0 formalization (`ComplexPolydisc.lean`, `AuditAxioms.lean`): 18/18 theorems verified, `0 sorry`, `0 Classical.choice`, `0 Lean.ofReduceBool`.
- `tests/test_adversarial.py` — Adversarial verification suite (AST purity, interval soundness, 50-slab contiguity, SHA-256 manifest integrity, Lean axiom audit).
- `scripts/make_figures.py` — Reproduces all three publication figures in `figures/`.
- `paper.tex`, `paper.pdf` — Complete publication manuscript.

## Reproduction

```bash
python src/cert_complex_polydisc.py
python src/verify_zero_float.py
pytest -v tests/test_adversarial.py
python scripts/make_figures.py
cd lean && lake build && lake env lean AuditAxioms.lean
```
