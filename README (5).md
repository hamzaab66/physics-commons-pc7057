# Physics Commons PC-7057: Finite-Collection Single-Copy Decoding Milestone under Preparation Uninformativeness

Machine-verified Lean 4 proof and written analysis for the **finite-collection uniform-copy decoding milestone** (`high_overlap_single_copy_decoding`, checker milestone `L4`) of Physics Commons problem **[PC-7057](https://openrsi.foundation/openrsi-physics/#commons/p/PC-7057)** (*Ontological distinctness of high-overlap pure states under preparation uninformativeness*), originally posed by W. C. Myrvold in *Phys. Rev. A* **97**, 052109 (2018) ([arXiv:1803.04023](https://arxiv.org/abs/1803.04023)).

## Summary and Scope of Result

**Verified finite-collection milestone (`partial result` for the full problem; `L4` for the registered Lean statement):**
For any pair of distinct pure quantum states $|\psi\rangle, |\phi\rangle \in \mathbb{C}^d$ in the high-overlap regime $1/\sqrt{2} < |\langle\psi|\phi\rangle| < 1$ (indeed any $0 \le |\langle\psi|\phi\rangle| < 1$) and every $\varepsilon > 0$, there exists $N = N(\psi, \phi, \varepsilon) \ge 1$ such that for every $n \ge N$, every measurable ontic state space $\Omega$, and every $n$-copy joint ontological model satisfying the Born rule and Myrvold's pairwise Preparation Uninformativeness Condition (PUC), the measurable MAP single-copy decoder succeeds with probability at least $1 - \varepsilon$ on a **uniformly chosen copy**. The threshold $N$ is uniform over all ontic spaces and all joint models.

- **Lean 4 formalization (`submission/Solution.lean`):** Proves `high_overlap_single_copy_decoding` (2,035 lines, 100,564 bytes, SHA256 `8cc0a011d06d5ba7ff96cd898b3f1b242732e878b2c7bd986e4470833cfa626a`, zero `sorry`s) against the official `Challenge.lean` specification using only Lean's standard axioms (`[propext, Classical.choice, Quot.sound]`).
  - **Official Physics Commons container verdict** (Issue #256, fresh problem files): `{"valid": true, "level": "A", "milestone": "L4", "score": 1}` (`accepted 1/1: ['high_overlap_single_copy_decoding']; time all:156s`).
  - **Local `lake comparator` verdict** (Lean `v4.35.0`, exit code 0): `Lean default kernel accepts the solution` / `Your solution is okay!` (full transcript in `check_output.txt`).
- **Scope relative to the full PC-7057 question (`proof.md` Section 4):** The verified Lean theorem resolves the finite-collection uniform-copy sub-question (mean optimal single-copy decoding error vanishes uniformly as $n \to \infty$), not unconditionally the full single-copy probability-one question for a *specified* copy in one containing whole. In `proof.md` Proposition 2 (numerically verified in `verify_pc7057.py`), we exhibit an explicit model on $\Lambda_1 \times \{0,1\}^{n-1}$ (and on a countably infinite whole $\Lambda_1 \times \{0,1\}^{\mathbb{N}_{\ge 2}}$) reproducing all finite-outcome joint POVMs and satisfying exact pairwise PUC (indeed full PBR preparation independence) in which specified copy $1$ keeps strictly positive ontic overlap $\alpha = 1 - \sqrt{1 - |\langle\psi|\phi\rangle|^2} > 0$ uniformly for all $n$. In `proof.md` Proposition 3, we state the explicit additional hypotheses (copy-symmetry of single-copy overlaps + embedding invariance on one containing whole) under which Theorem 1 upgrades to an explicit measurable probability-one Radon–Nikodym decoder on that containing whole, and in Proposition 4 we extend the finite-collection uniform-copy bound to approximate $\varepsilon_{\mathrm{prec}}$-preclusion (Myrvold Section VI).
- **Deterministic numerical verification (`verify_pc7057.py`):** Independently checks the explicit PBR $k$-copy POVM construction and $n$-copy lifting across dimensions $d \in \{2,3,4,5\}$ with complex inner products, the $k=3$ sharpness counterexample, the pairwise-independence Chebyshev block variance identity, and the Proposition 2 specified-copy obstruction (`verify_output.txt`: `ALL CHECKS PASSED.`).

## Method

1. **PBR $k$-copy antidistinguishing POVM & lifting:** Phase-align $|\phi\rangle \mapsto |\phi'\rangle$ with $\langle\psi|\phi'\rangle = r = |\langle\psi|\phi\rangle| \in (1/\sqrt{2}, 1)$, choose $k \ge 1$ with $(1 + \sqrt{(1-r)/(1+r)})^k \ge 2$, and apply the Intermediate Value Theorem to $\theta \mapsto |(1 + t e^{i\theta})^k - 1|$ to build $2^k$ orthonormal vectors $|\xi_{\mathrm{pat}}\rangle$ spanning $\operatorname{span}\{|\psi\rangle, |\phi\rangle\}^{\otimes k}$ with $\langle\xi_{\mathrm{pat}}|\Psi'_{\mathrm{pat}}\rangle = 0$. Append the orthogonal complement projector $I - \sum_{\mathrm{pat}} |\xi_{\mathrm{pat}}\rangle\langle\xi_{\mathrm{pat}}|$ and lift from any $k$-subset $A$ to $n$ copies via $F_j^{(A)} \otimes I^{(A^c)}$.
2. **$\eta$-uncertainty truncation + Hypergraph Ramsey + Block-Chebyshev:** Under pairwise PUC, the posterior distribution $q_\omega$ on $\{0,1\}^n$ given $\omega \in \Omega$ is pairwise independent and precludes at least one pattern on every $k$-subset $A$. Coloring $k$-subsets of $U_\eta(\omega) = \{i : \eta \le q_\omega(X_i = 1) \le 1 - \eta\}$ by their precluded patterns and applying the $2^k$-color $k$-uniform hypergraph Ramsey theorem forces $|U_\eta(\omega)| < R_k(k(\lfloor k/\eta\rfloor + 1); 2^k)$; otherwise $k$ ordered blocks of size $L = \lfloor k/\eta\rfloor + 1$ yield a contradiction via Chebyshev's inequality ($1 \le k/(L\eta) < 1$).
3. **Uniform-copy MAP decoding bound:** Integrating $\sum_{i=1}^n p_i(g_i^*(\omega)\mid\omega) \ge (n - R)(1 - \eta)$ against the total measure $S = \sum_s P_s$ yields uniform-copy decoding success $\ge (1 - R/n)(1 - \eta) \ge 1 - \varepsilon$ for $n \ge \max(1, R, \lceil 2R/\varepsilon\rceil)$ and $\eta = \min(\varepsilon/2, 1/4)$.

## Repository Contents

- `submission/Solution.lean` — Complete Lean 4.35.0 proof of `high_overlap_single_copy_decoding`.
- `check_output.txt` — Full output of the Lean comparator verification (`lake comparator`).
- `proof.md` — Self-contained exposition of the finite-collection uniform-copy proof, the $k=3$ sharpness counterexample, the specified-copy obstruction without copy-symmetry, the conditional containing-whole probability-one decoder, and the finite-collection $\varepsilon_{\mathrm{prec}}$-preclusion extension.
- `verify_pc7057.py` — Deterministic Python verification script (`numpy`, `scipy`).
- `verify_output.txt` — Recorded output of `verify_pc7057.py`.
- `log.md` — Chronological research and verification log.
- `LICENSE` — MIT License.

## Reproduction

### Official Lean checker
Place the official `PC-007057` task package's `lean/` directory alongside `check.py` and run:
```bash
python3 check.py submission
```

### Python numerical verification
```bash
python3 verify_pc7057.py
```

## Sources Used

- W. C. Myrvold, *"A $\psi$-ontology result without the Cartesian product assumption"*, *Phys. Rev. A* **97**, 052109 (2018), https://arxiv.org/abs/1803.04023
- Physics Commons PC-7057 problem statement and Lean formalization: https://openrsi.foundation/openrsi-physics/#commons/p/PC-7057
