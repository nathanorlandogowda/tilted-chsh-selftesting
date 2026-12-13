# Resolution of Coladangelo's Tilted Self-Testing Conjecture

**Paper:** *Resolution of Coladangelo's Tilted Self-Testing Conjecture: A One-Qubit Refutation at Small Penalty and a Universal Proof for All Dimensions*  
**Author:** Nathan Orlando Gowda (Universitas Padjadjaran, ORCID: `0009-0008-6953-8905`)  
**Target Problem:** Andrea Coladangelo, *Physical Review A* **98**, 052115 (2018) (`arXiv:1803.05904`), Section 3, Conjecture 1 & Open Question 2 ($\delta = 0$ necessity).

## Main Results

1. **Sign Obstruction & One-Qubit EPR Refutation at Small Penalty (Theorem 1):**
   - Under Coladangelo's literal unsigned convention $\alpha_m, \alpha'_m \in [0, 2)$, no non-maximally-entangled target state $|\Psi\rangle = \sum_{i=0}^{d-1} c_i |ii\rangle$ can attain the bound $1 + \mathbf{1}_{\{d>2\}}$ for $d > 2$.
   - Even after adopting the canonical signed convention $\alpha_m, \alpha'_m \in (-2, 2)$, **Conjecture 1 fails for every dimension $d \ge 4$ (even and odd) and every $0 \le \delta < \delta_{\mathrm{EPR}} := (\sqrt{10} - 3)/4 \approx 0.0405694$**: a single qubit maximally entangled EPR pair $|\Phi^+\rangle \in \mathbb{C}^2 \otimes \mathbb{C}^2$ with projective measurements supported on $\{1,2,3\}$ achieves
     $$[tB^\pm(c;\delta)]_p = 1 + \frac{|\alpha_0|}{2 I_{\alpha_0}} + \frac{\sqrt{10}}{4} - \delta \to 1 + \frac{1 + \sqrt{10}}{4} - \delta \approx 2.0405694 - \delta > 2.$$
   - In particular, setting $\delta = 0$ fails both the quantum bound and self-testing in every dimension $d \ge 4$, settling Coladangelo's Open Question 2 for the tilted family.

2. **Universal Proof of Conjecture 1 for All $d \ge 2$ and $\delta > (2+\sqrt{2})/4$ (Theorem 2):**
   - For **all** local dimensions $d \ge 2$ (both even and odd), **all** pure bipartite entangled states $|\Psi\rangle = \sum_{i=0}^{d-1} c_i |ii\rangle$, and **all** $\delta \ge \delta_{\mathrm{univ}} := (2+\sqrt{2})/4 \approx 0.8535534$ (in particular $\delta = 1$),
     $$[tB^\pm(c;\delta)]_p \le 1 + \mathbf{1}_{\{d>2\}} - (\delta - \delta_{\mathrm{univ}})\bigl([\mathrm{CROSS}]_p + [\mathrm{CROSS}']_p\bigr) \le 1 + \mathbf{1}_{\{d>2\}}.$$
   - For every $\delta > (2+\sqrt{2})/4$, equality holds if and only if $p$ is the unique ideal correlation of Coladangelo–Goh–Scarani (2017), uniquely self-testing $|\Psi\rangle$, with explicit cross-term robustness $[\mathrm{CROSS}]_p + [\mathrm{CROSS}']_p \le \varepsilon / (\delta - \delta_{\mathrm{univ}})$.

## Repository Contents

- `paper/paper.tex` and `paper/gowda_coladangelo_tilted_selftest.pdf` — Complete self-contained manuscript with pure human-readable proofs.
- `lean/C92Coladangelo.lean` — Pure Lean 4.36.0 machine-checked proof of all core algebraic identities, sum-of-squares bounds, no-signaling eliminations, and rational EPR refutation witnesses (zero external imports, zero `sorry`, zero `native_decide`).
- `lean/C92Mut.lean` — Mutation controls verifying tightness and necessity of hypotheses.
- `code/verify_c92.py` — Independent Python/SymPy verifier checking all symbolic identities, unified 1-qubit counterexamples across $d \in \{4,5,6,7,8\}$, ideal attainment across $d \in \{2,3,4,5,6\}$, direct matrix-level auxiliary-state embeddings, and 200 random quantum stress tests.

## Reproduction

```bash
lean lean/C92Coladangelo.lean
lean lean/C92Mut.lean
python code/verify_c92.py
```
