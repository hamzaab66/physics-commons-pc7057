# Work Log — Physics Commons PC-7057

## Problem
- **Identifier:** PC-7057 (*Ontological distinctness of high-overlap pure states under preparation uninformativeness*)
- **Page:** https://openrsi.foundation/openrsi-physics/#commons/p/PC-7057
- **Primary source:** W. C. Myrvold, *"A $\psi$-ontology result without the Cartesian product assumption"*, *Phys. Rev. A* **97**, 052109 (2018), https://arxiv.org/abs/1803.04023

## Chronological Log

### 1. Problem Selection and Literature Check
- Reviewed the Physics Commons Founding Collection catalog and existing GitHub issues on `OpenRSI-Foundation/physics-commons`. Confirmed PC-7057 had no existing solution submissions and no catalog duplicates.
- Read Myrvold (`arXiv:1803.04023v3`) in full (Sections I–VII and Appendix), specifically the Preparation Uninformativeness Condition (PUC, Eqs. (28)–(29)), the $k=2$ preclusion proof for $|\langle\psi|\phi\rangle| \le 1/\sqrt{2}$ (Sections V–VI, Eqs. (46)–(61)), and the open question in Section I and the final paragraph of Section V regarding $1/\sqrt{2} < |\langle\psi|\phi\rangle| < 1$.
- Verified through literature search that Myrvold's open question for $1/\sqrt{2} < |\langle\psi|\phi\rangle| < 1$ under pairwise PUC remained unresolved.

### 2. Identifying the Obstruction at $k \ge 3$
- Reformulated pairwise PUC under the fair-coin prior on $n$ copies as exact pairwise independence of the posterior random binary vector $X = (X_1, \dots, X_n) \in \{0,1\}^n$ given the complete joint ontic state $\omega \in \Omega$.
- Tested whether Myrvold's $k=2$ support-counting conclusion ("at most one copy is strictly undetermined, i.e., $0 < p_i < 1$") generalizes to $k \ge 3$ copies under pairwise PUC plus $k$-copy preclusion.
- **Disproved** the naive generalization: constructed the explicit Hamming-weight-$\le 2$ distribution on $\{0,1\}^n$ with $q(\mathbf{0}) = (n-1)/(2n)$ and $q(e_i) = q(e_i + e_j) = 1/n^2$. Every copy has $p_i = 1/n \in (0, 1)$, pairwise independence holds identically, and every triple precludes $(1,1,1)$ — yet the mean single-copy optimal decoding error is $1/n \to 0$.

### 3. Proof Strategy: $\eta$-Truncation + Hypergraph Ramsey + Block-Chebyshev
- Replaced the support set $\{i : 0 < p_i < 1\}$ by the $\eta$-uncertain set $U_\eta(\omega) = \{i : \eta \le p_i(\omega) \le 1 - \eta\}$ for arbitrary fixed $\eta \in (0, 1/2)$.
- Combined:
  1. Self-contained PBR $k$-copy antidistinguishing POVM construction via the Intermediate Value Theorem on $\theta \mapsto |(1 + t e^{i\theta})^k - 1|$ with $t = \sqrt{(1 - r)/(1 + r)}$ and $(1+t)^k \ge 2$, lifted from any $k$-subset $A$ to $n$ copies as $E_j = F_j^{(A)} \otimes I^{(A^c)}$ with a $(2^k + 1)$-th complement effect $I - \sum_{\mathrm{pat}} |\xi_{\mathrm{pat}}\rangle\langle\xi_{\mathrm{pat}}|$.
  2. $2^k$-color $k$-uniform finite hypergraph Ramsey theorem yielding a monochromatic subset $T \subseteq U_\eta(\omega)$ of size $kL$ ($L = \lfloor k/\eta\rfloor + 1$) whenever $|U_\eta(\omega)| \ge R_k(kL; 2^k)$.
  3. Partition of $T$ into $k$ ordered blocks of size $L$ and Chebyshev's inequality using pairwise independence inside each block: $q(\forall i \in B_j,\, X_i \ne a_j) \le 1/(L\eta)$, yielding $1 \le k/(L\eta) < 1$, contradiction.
- Concluded $|U_\eta(\omega)| < R_k(kL; 2^k)$ uniformly in $n$ and $M$, giving MAP decoding success $\ge (1 - R/n)(1 - \eta) \ge 1 - \varepsilon$ for $n \ge \max(1, R, \lceil 2R/\varepsilon\rceil)$ and $\eta = \min(\varepsilon/2, 1/4)$.
- Extended the same block argument via random $R$-subset averaging and Jensen's inequality to Myrvold's Section VI $\varepsilon_{\mathrm{prec}}$-preclusion setting.

### 4. Deterministic Numerical Verification
- Wrote and ran `verify_pc7057.py` to independently check:
  - Orthonormality, POVM completeness, positive semidefiniteness, and exact vanishing of precluded and complement Born probabilities for $d \in \{2,3,4,5\}$, $r \in [0.72, 0.85]$ with nontrivial complex phases, and $n=4$ subset lifting (`ortho_err <= 2.44e-15`, `comp_err = 0.00e+00`, `max_precl <= 3.18e-17`, `max_rest <= 1.13e-15`).
  - The $k=3$ sharpness counterexample for $N \in \{3,4,5,6,8,10\}$ (`max_PUC_err <= 6.94e-18`, `max_weight>=3_prob = 0.00e+00`, exact `decoding_error = 1/N`).
  - The pairwise-independent Chebyshev block variance identity on linear ensembles over $\mathbb{F}_2^m$ ($m \in \{3,4,5\}$).

### 5. Lean 4.35.0 Formalization and Machine Verification
- Formalized the complete proof of `high_overlap_single_copy_decoding` in `submission/Solution.lean` (2,035 lines, 100,564 bytes, SHA256 `8cc0a011d06d5ba7ff96cd898b3f1b242732e878b2c7bd986e4470833cfa626a`, zero `sorry`s, zero `check.py` forbidden constructs) targeting Lean `v4.35.0` and the official `Challenge.lean` specification.
- Modules formalized:
  1. `hypergraph_ramsey_vec` / `hypergraph_ramsey` (asymmetric & symmetric finite hypergraph Ramsey theorem).
  2. `block_chebyshev` and `uncertain_card_lt_ramsey` (discrete pairwise-independence variance bound and $\eta$-uncertain cardinality bound).
  3. `splitBasis`, `liftMat` ($*$-homomorphism properties), `dotProduct_liftMat_productState`, `bornProbability_phase_invariant`, `exists_pbr_params`, `exists_pbr_k_vectors`, `pbr_povm_of_vectors`, and `exists_pbr_k_and_povm`.
  4. Measure-theoretic Radon–Nikodym bridge (`totalMeasure_univ`, `isFiniteMeasure_totalMeasure`, `withDensity_posterior`, `ae_sum_posterior_eq_one`, `ae_posterior_mul_response_eq_zero`) and final theorem `high_overlap_single_copy_decoding`.
- Built cleanly with `lake build Solution` (3,386 jobs, exit code 0, zero code warnings).
- Verified axiom usage via `#print axioms high_overlap_single_copy_decoding`: `[propext, Classical.choice, Quot.sound]`.
- Verified declaration-by-declaration statement matching, axiom check, export, and full Lean default kernel replay against `Challenge.lean` via `lake comparator --inadvisably-no-sandbox --config comparator.json` (exit code 0: `Lean default kernel accepts the solution` / `Your solution is okay!`; full transcript recorded in `check_output.txt`).

### 6. Official Container Check and Scope Revision (2026-12-06)
- The official Physics Commons checker ran on commit `e63c19596202` (`submission/Solution.lean`, unchanged) on a fresh copy of the problem files and accepted it:
  `{"valid": true, "level": "A", "milestone": "L4", "score": 1}` (`accepted 1/1: ['high_overlap_single_copy_decoding']; time all:156s`).
- Following review feedback on Issue #256, revised the issue body, `README.md`, and `proof.md` to present the verified result strictly as the **finite-collection uniform-copy decoding milestone** (`Claim: partial result`) rather than an unconditional full solution for a specified copy on one containing whole.
- Added an explicit self-contained counterexample (`proof.md` Proposition 2, verified numerically to $10^{-16}$ in `verify_pc7057.py` Section 4) on $\Lambda_1 \times \{0,1\}^{n-1}$ (and $\Lambda_1 \times \{0,1\}^{\mathbb{N}_{\ge 2}}$) showing that without copy-symmetry, a specified copy retains strictly positive ontic overlap $\alpha = 1 - \sqrt{1 - |\langle\psi|\phi\rangle|^2} > 0$ even while all joint POVMs and full PBR preparation independence hold. Added Proposition 3 in `proof.md` stating the exact conditional symmetry and embedding-invariance hypotheses under which Theorem 1 yields an explicit measurable probability-one Radon–Nikodym decoder on one containing whole.
- `submission/Solution.lean` remains byte-identical (`SHA256: 8cc0a011d06d5ba7ff96cd898b3f1b242732e878b2c7bd986e4470833cfa626a`).
