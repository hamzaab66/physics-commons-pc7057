# Finite-Collection Single-Copy Decoding of High-Overlap Pure States under Preparation Uninformativeness (PC-7057 Milestone)

## Abstract

We prove and machine-verify in Lean 4 the **finite-collection milestone** (`high_overlap_single_copy_decoding`, checker milestone `L4`) of Physics Commons problem **PC-7057** (*Ontological distinctness of high-overlap pure states under preparation uninformativeness*, posed by W. C. Myrvold, *Phys. Rev. A* **97**, 052109 (2018), [arXiv:1803.04023](https://arxiv.org/abs/1803.04023)). Specifically, for any pair of distinct pure quantum states $|\psi\rangle, |\phi\rangle \in \mathbb{C}^d$ in the previously open high-overlap regime $1/\sqrt{2} < |\langle\psi|\phi\rangle| < 1$ (indeed for all $0 \le |\langle\psi|\phi\rangle| < 1$) and every $\varepsilon > 0$, there exists $N = N(\psi, \phi, \varepsilon) \ge 1$ such that for every $n \ge N$, every measurable ontic state space $\Omega$, and every $n$-copy joint ontological model satisfying the Born rule and Myrvold's pairwise Preparation Uninformativeness Condition (PUC), the measurable MAP single-copy decoder succeeds with probability at least $1 - \varepsilon$ on a **uniformly chosen copy**. The threshold $N$ is uniform over all ontic spaces and all joint models.

We first exhibit an explicit $k=3$ pairwise-independent distribution on $\{0,1\}^n$ (supported on Hamming weight $\le 2$ with marginals $p_i = 1/n$) showing that Myrvold's $k=2$ support-counting argument breaks down for $k \ge 3$: all $n$ copies can simultaneously remain strictly undetermined ($0 < p_i < 1$) while satisfying pairwise PUC and exact $3$-copy preclusion. We overcome this obstruction by introducing an $\eta$-uncertainty truncation $U_\eta(\omega) = \{i : \eta \le p_i(\omega) \le 1 - \eta\}$, applying the $2^k$-color $k$-uniform finite hypergraph Ramsey theorem to the PBR $k$-copy antidistinguishing preclusion coloring, and deriving a contradiction via Chebyshev's inequality and pairwise independence across $k$ ordered blocks. This yields a model-independent cardinality bound $|U_\eta(\omega)| < R_k(k(\lfloor k/\eta\rfloor + 1); 2^k)$, forcing uniform-copy decoding success $\ge (1 - R/n)(1 - \eta) \ge 1 - \eta - R/n$ (and $\ge 1 - \eta - R/(2n)$ using $\max(p_i, 1-p_i) \ge 1/2$ on $U_\eta$).

Finally, we carefully delineate the scope of this result relative to the full PC-7057 single-copy question: we construct an elementary explicit joint model on $\Lambda_1 \times \{0,1\}^{n-1}$ (and on a countably infinite whole $\Lambda_1 \times \{0,1\}^{\mathbb{N}_{\ge 2}}$) reproducing all finite-outcome joint POVMs and satisfying exact pairwise PUC (indeed full PBR preparation independence) in which a *specified* copy retains strictly positive ontic overlap $\alpha = 1 - \sqrt{1 - |\langle\psi|\phi\rangle|^2} > 0$ uniformly for all $n$. Thus, lifting the verified finite-collection uniform-copy bound to exact probability-one decoding of a specified copy on one containing whole strictly requires additional symmetry and containing-whole compatibility hypotheses; we state those hypotheses explicitly and show how Theorem 1 then yields a measurable probability-one Radon–Nikodym decoder on that containing whole, and we also extend the finite-collection uniform-copy bound to approximate $\varepsilon_{\mathrm{prec}}$-preclusion (Myrvold Section VI). The complete finite-collection milestone theorem (`high_overlap_single_copy_decoding`) is machine-verified in Lean 4.35.0 (`submission/Solution.lean`).

---

## 1. Setup and Notation

Fix a finite dimension $d \ge 2$ and two unit vectors $|\psi\rangle, |\phi\rangle \in \mathbb{C}^d$ satisfying
$$\frac{1}{2} < |\langle\psi|\phi\rangle|^2 < 1.$$
For $n \ge 1$, let $\{0,1\}^n$ (`Labeling n`) index the $2^n$ product preparations
$$|\Psi_s\rangle := \bigotimes_{i=1}^n |\psi_{s_i}\rangle \in (\mathbb{C}^d)^{\otimes n}, \qquad |\psi_0\rangle := |\psi\rangle,\; |\psi_1\rangle := |\phi\rangle.$$
A joint ontological model $M = (\Omega, \mathcal{S}, \{P_s\}_{s \in \{0,1\}^n})$ assigns a probability measure $P_s$ on a common measurable space $(\Omega, \mathcal{S})$ to each preparation string $s \in \{0,1\}^n$, with no Cartesian-product assumption on $\Omega$.

- **Born rule:** For every finite-outcome joint POVM $E = \{E_j\}_{j=1}^m$ on $(\mathbb{C}^d)^{\otimes n}$ ($E_j \succeq 0$, $\sum_j E_j = I$), there exist measurable response functions $r_j : \Omega \to [0,1]$ satisfying $\sum_j r_j(\omega) = 1$ for all $\omega \in \Omega$ and
  $$\int_\Omega r_j(\omega)\, dP_s(\omega) = \langle\Psi_s|E_j|\Psi_s\rangle \qquad \forall s \in \{0,1\}^n,\; \forall j.$$
- **Posterior distribution:** Define the finite dominating measure $S := \sum_{s \in \{0,1\}^n} P_s$ (with $S(\Omega) = 2^n$). Since $P_s \le S$, each $P_s$ is absolutely continuous with respect to $S$ and admits a Radon–Nikodym derivative $p_s := dP_s/dS : \Omega \to [0,\infty]$, satisfying $\sum_{s \in \{0,1\}^n} p_s(\omega) = 1$ for $S$-almost every $\omega \in \Omega$. Under the independent fair-coin prior $2^{-n}$ on $s \in \{0,1\}^n$, the factor $2^{-n}$ cancels, so $p_s(\omega)$ is the exact conditional probability of string $s$ given $\omega$. Define the single-copy and pair marginals
  $$p_i(a \mid \omega) := \sum_{s:\, s_i = a} p_s(\omega), \qquad p_{ij}(a,b \mid \omega) := \sum_{s:\, s_i = a,\, s_j = b} p_s(\omega).$$
- **Pairwise Preparation Uninformativeness Condition (PUC):** For all distinct $i \ne j$ and all $a, b \in \{0,1\}$,
  $$p_{ij}(a,b \mid \omega) = p_i(a \mid \omega)\, p_j(b \mid \omega) \qquad \text{for } S\text{-a.e. } \omega \in \Omega.$$
  Equivalently, in Myrvold's notation ([arXiv:1803.04023](https://arxiv.org/abs/1803.04023), Eq. (29) and Sec. VI), the averaged pair densities $\bar{\mu}_{ab}^{ij}(\omega) = 4 p_{ij}(a,b \mid \omega)$ satisfy $\bar{\mu}_{00}^{ij}\bar{\mu}_{11}^{ij} = \bar{\mu}_{01}^{ij}\bar{\mu}_{10}^{ij}$ $S$-a.e.
- **Uniform-copy decoding success:** For measurable decoders $g_i : \Omega \to \{0,1\}$ ($i = 1, \dots, n$), the probability of correctly guessing a **uniformly chosen copy's** preparation is
  $$P_{\mathrm{succ}}(g) := \frac{1}{n\,2^n} \sum_{i=1}^n \sum_{s \in \{0,1\}^n} P_s\big(\{\omega \in \Omega : g_i(\omega) = s_i\}\big).$$
  For each individual copy $i$, the MAP decoder $g_i^*(\omega) := \mathbf{1}[p_i(0\mid\omega) \le p_i(1\mid\omega)]$ attains the copywise optimal success probability
  $$P_{\mathrm{succ}, i}(g_i^*) = 1 - \frac{1}{2}\,\omega\big(\bar{P}_0^i, \bar{P}_1^i\big) = \frac{1}{2^n} \int_\Omega \max\big(p_i(0\mid\omega),\, p_i(1\mid\omega)\big)\, dS(\omega),$$
  where $\bar{P}_a^i := 2^{-(n-1)}\sum_{s: s_i = a} P_s$ and $\omega(\cdot,\cdot)$ denotes classical overlap. Averaging over $i \in \{1, \dots, n\}$ gives $P_{\mathrm{succ}}(g^*) = 1 - \frac{1}{2n}\sum_{i=1}^n \omega(\bar{P}_0^i, \bar{P}_1^i)$.

---

## 2. Why Myrvold's $k=2$ Support-Counting Argument Fails for $k \ge 3$

When $|\langle\psi|\phi\rangle| \le 1/\sqrt{2}$, every pair of copies admits a $4$-outcome antidistinguishing measurement. By Myrvold's Theorem 1, pairwise PUC plus $2$-copy preclusion implies that for $S$-a.e. $\omega$, **at most one** copy $i$ can satisfy $0 < p_i(1\mid\omega) < 1$: if two copies $i \ne j$ both had $p_i(1), p_j(1) \in (0,1)$, pairwise independence would make all four pair probabilities $p_{ij}(a,b) = p_i(a)p_j(b)$ strictly positive, contradicting $2$-copy preclusion.

For $k \ge 3$, **no finite bound on the number of strictly undetermined copies holds under pairwise PUC and $k$-copy preclusion alone**.

**Proposition 1 (Sharpness example at $k = 3$).** *For every integer $n \ge 3$, there exists a probability distribution $q$ on $\{0,1\}^n$ such that:*
1. *(Exact pairwise independence / PUC)* $q(X_i = a, X_j = b) = q(X_i = a)\, q(X_j = b)$ *for all $i \ne j$ and $a,b \in \{0,1\}$;*
2. *(Exact $3$-copy preclusion)* $q(X_i = X_j = X_\ell = 1) = 0$ *for every triple of distinct indices $i, j, \ell$;*
3. *(All $n$ copies strictly undetermined)* $q(X_i = 1) = 1/n \in (0, 1)$ *for every $i \in \{1,\dots,n\}$.*

*Proof.* Assign probability masses on $\{0,1\}^n$ by Hamming weight $|x|$:
$$q(\mathbf{0}) = \frac{n - 1}{2n}, \qquad q(e_i) = \frac{1}{n^2}\; (1 \le i \le n), \qquad q(e_i + e_j) = \frac{1}{n^2}\; (1 \le i < j \le n),$$
and $q(x) = 0$ whenever $|x| \ge 3$. All masses are nonnegative and sum to
$$\frac{n-1}{2n} + n\cdot\frac{1}{n^2} + \binom{n}{2}\frac{1}{n^2} = \frac{n-1}{2n} + \frac{1}{n} + \frac{n-1}{2n} = 1.$$
For each $i$, $q(X_i = 1) = \frac{1}{n^2} + (n-1)\frac{1}{n^2} = \frac{1}{n}$. For each $i \ne j$, $q(X_i = 1, X_j = 1) = q(e_i + e_j) = \frac{1}{n^2} = q(X_i = 1)q(X_j = 1)$, which implies full pairwise independence for binary variables. Finally, since $q(x) = 0$ for $|x| \ge 3$, every triple misses $(1,1,1)$. $\square$

Crucially, even though all $n$ copies remain undetermined in Proposition 1, the average optimal decoding error is still $\frac{1}{n}\sum_{i=1}^n \min(p_i, 1 - p_i) = \frac{1}{n} \to 0$. Thus the right quantity to bound is not the set of strictly undetermined copies $\{i : 0 < p_i < 1\}$, but rather the **$\eta$-uncertain set**
$$U_\eta := \big\{ i \in \{1,\dots,n\} : \eta \le p_i(1) \le 1 - \eta \big\}$$
for arbitrary fixed $\eta \in (0, 1/2)$.

---

## 3. Main Verified Theorem (Finite-Collection Milestone) and Complete Proof

### Theorem 1 (Finite-Collection Uniform-Copy Decoding at High Overlap — Machine-Verified in Lean 4)
*Let $|\psi\rangle, |\phi\rangle \in \mathbb{C}^d$ be unit vectors with $1/2 < |\langle\psi|\phi\rangle|^2 < 1$ (the proof applies identically for any $0 < |\langle\psi|\phi\rangle|^2 < 1$). For every $\varepsilon > 0$, there exists an integer $N = N(\psi, \phi, \varepsilon) \ge 1$ such that for every $n \ge N$, every measurable space $(\Omega, \mathcal{S})$, and every $n$-copy ontological model $M$ satisfying the Born rule for $(\psi,\phi)$ and pairwise PUC, the measurable MAP decoder $g_i(\omega) := \mathbf{1}[p_i(0\mid\omega) \le p_i(1\mid\omega)]$ satisfies*
$$P_{\mathrm{succ}}(g) \ge 1 - \varepsilon.$$

The proof proceeds in four modular steps, matching `submission/Solution.lean` (`high_overlap_single_copy_decoding`).

---

### Step 1: Finite Hypergraph Ramsey Theorem

**Lemma 1 (Hypergraph Ramsey).** *For all integers $k \ge 0$, $c \ge 1$, and $r \ge 0$, there exists a finite integer $R = R_k(r; c)$ such that for every finite set $S$ with $|S| \ge R$ and every coloring $\chi : \binom{S}{k} \to \{1,\dots,c\}$, there exist a color $a \in \{1,\dots,c\}$ and a subset $T \subseteq S$ of size $|T| = r$ such that $\chi(A) = a$ for all $A \in \binom{T}{k}$.*

*Proof.* Prove the asymmetric version for target-size vectors $(r_1, \dots, r_c) \in \mathbb{N}^c$ by outer induction on $k$ and inner strong induction on $m = \sum_{a=1}^c r_a$.
- Base $k = 0$: take $R = \max_a r_a$; color $a = \chi(\emptyset)$ works on any $T \subseteq S$ of size $r_a$.
- Step $k \to k + 1$: if some $r_a \le k$, take $R = k$ and any $T \subseteq S$ of size $r_a$ (vacuously monochromatic since $|T| < k + 1$). Otherwise $r_b \ge k + 1 \ge 1$ for all $b$. By inner induction, for each $b$ there is a threshold $R_b$ for the decremented vector $(r_1, \dots, r_b - 1, \dots, r_c)$. By outer induction at uniformity $k$, there is a threshold $R_{\mathrm{prev}}$ for $(R_1, \dots, R_c)$. Set $R = R_{\mathrm{prev}} + 1$. Given $|S| \ge R$, pick $x \in S$, set $S' = S \setminus \{x\}$, and color $B \in \binom{S'}{k}$ by $\chi'(B) = \chi(\{x\} \cup B)$. Outer induction yields $b$ and $T' \subseteq S'$ with $|T'| = R_b$ monochromatic of color $b$ for $\chi'$. Inner induction on $(T', \chi)$ yields $a$ and $T \subseteq T'$. If $a \ne b$, $T$ has size $r_a$ and works directly; if $a = b$, $\{x\} \cup T$ has size $r_b$ and is monochromatic of color $b$ for $\chi$. Setting $r_1 = \dots = r_c = r$ gives the lemma. $\square$

---

### Step 2: Discrete Pairwise-Independence Block-Chebyshev Bound

**Lemma 2 (Block-Chebyshev inequality).** *Let $q$ be a probability distribution on $\{0,1\}^n$ satisfying pairwise independence ($q(X_i = a, X_j = b) = q(X_i = a) q(X_j = b)$ for all $i \ne j$). Let $B \subseteq \{1,\dots,n\}$ be nonempty, $a \in \{0,1\}$, and $\eta > 0$ be such that $p_i(a) := q(X_i = a) \ge \eta$ for all $i \in B$. Then*
$$q\big(\forall i \in B,\; X_i \ne a\big) \le \frac{1}{|B|\,\eta}.$$

*Proof.* Let $Y(s) := \sum_{i \in B} \mathbf{1}[s_i = a]$ and $\mu := \mathbb{E}_q[Y] = \sum_{i \in B} p_i(a) \ge |B|\,\eta > 0$. Expanding $Y^2$ and using pairwise independence on off-diagonal terms $i \ne j$,
$$\mathbb{E}_q[(Y - \mu)^2] = \sum_{i \in B} p_i(a)\big(1 - p_i(a)\big) \le \sum_{i \in B} p_i(a) = \mu.$$
On the event $Z = \{s : \forall i \in B,\, s_i \ne a\}$ we have $Y(s) = 0$, hence $(Y(s) - \mu)^2 = \mu^2$. Thus $\mu^2\, q(Z) \le \mathbb{E}_q[(Y - \mu)^2] \le \mu$, so $q(Z) \le 1/\mu \le 1/(|B|\eta)$. $\square$

**Lemma 3 (Cardinality bound on the $\eta$-uncertain set).** *Fix $k \ge 1$ and $\eta > 0$. Put $L := \lfloor k/\eta \rfloor + 1$ and $R := R_k(kL; 2^k)$. Let $q$ be any pairwise-independent probability distribution on $\{0,1\}^n$ such that for every $k$-subset $A = \{i_1 < \dots < i_k\} \subseteq \{1,\dots,n\}$, there exists a pattern $\mathrm{pat}(A) \in \{0,1\}^k$ with $q(X_{i_1} = \mathrm{pat}_1, \dots, X_{i_k} = \mathrm{pat}_k) = 0$. Then*
$$\big|U_\eta\big| = \big|\{i \in \{1,\dots,n\} : \eta \le q(X_i = 1) \le 1 - \eta\}\big| < R.$$

*Proof.* Suppose for contradiction that $|U_\eta| \ge R$. Color each $k$-subset $A \in \binom{U_\eta}{k}$ by its precluded pattern $\mathrm{pat}(A) \in \{0,1\}^k$ (one of $2^k$ colors). By Lemma 1, there exist a single pattern $\mathrm{pat}^* = (a_1,\dots,a_k) \in \{0,1\}^k$ and a subset $T \subseteq U_\eta$ of size $|T| = kL$ such that every ordered $k$-tuple $i_1 < \dots < i_k$ in $T$ satisfies $q(X_{i_1} = a_1, \dots, X_{i_k} = a_k) = 0$.

Partition $T$ in increasing order into $k$ consecutive blocks $B_1 < B_2 < \dots < B_k$, each of size $L$. For any string $s \in \{0,1\}^n$ such that every block $B_j$ contains some index $i_j \in B_j$ with $s_{i_j} = a_j$, the indices satisfy $i_1 < \dots < i_k$ in $T$ and $s$ matches $\mathrm{pat}^*$ on $\{i_1,\dots,i_k\}$, forcing $q(s) = 0$ (since $q \ge 0$ and the sum over all matching strings vanishes). Consequently, every string $s$ with $q(s) > 0$ must belong to $Z_j := \{s : \forall i \in B_j,\, s_i \ne a_j\}$ for at least one $j \in \{1,\dots,k\}$. By Lemma 2 and the union bound,
$$1 = \sum_{s \in \{0,1\}^n} q(s) \le \sum_{j=1}^k q(Z_j) \le \sum_{j=1}^k \frac{1}{L\eta} = \frac{k}{L\eta} < 1,$$
since $L = \lfloor k/\eta\rfloor + 1 > k/\eta$. Contradiction. $\square$

---

### Step 3: Explicit $k$-Copy PBR Antidistinguishing POVM and $n$-Copy Lifting

**Lemma 4 (Self-contained PBR $k$-copy POVM).** *Let $|\psi\rangle, |\phi\rangle \in \mathbb{C}^d$ be unit vectors with $r := |\langle\psi|\phi\rangle| \in (1/\sqrt{2}, 1)$. Then there exists an integer $k \ge 1$ such that for every $n \ge k$ and every $k$-subset $A = \{i_1 < \dots < i_k\} \subseteq \{1,\dots,n\}$, there exists a $(2^k + 1)$-outcome POVM $E = \{E_{\mathrm{pat}}\}_{\mathrm{pat} \in \{0,1\}^k} \cup \{E_{\mathrm{rest}}\}$ on $(\mathbb{C}^d)^{\otimes n}$ satisfying:*
1. $\langle\Psi_s|E_{\mathrm{rest}}|\Psi_s\rangle = 0$ *for every $s \in \{0,1\}^n$;*
2. $\langle\Psi_s|E_{\mathrm{pat}}|\Psi_s\rangle = 0$ *whenever $(s_{i_1}, \dots, s_{i_k}) = \mathrm{pat}$.*

*Proof.* Set $c := \langle\psi|\phi\rangle$, $r := |c| \in (1/\sqrt{2}, 1)$, $\zeta := \bar{c}/r$ ($|\zeta| = 1$), and $|\phi'\rangle := \zeta |\phi\rangle$. Replacing $|\phi\rangle$ by $|\phi'\rangle$ multiplies each $|\Psi_s\rangle$ by a unit-modulus global phase $\zeta^{|s|}$ and leaves all Born probabilities invariant, while $\langle\psi|\phi'\rangle = r > 0$. Define $c_0 := \sqrt{(1+r)/2} > 0$, $s_0 := \sqrt{(1-r)/2} > 0$, and orthonormal vectors
$$|u_0\rangle := \frac{|\psi\rangle + |\phi'\rangle}{2 c_0}, \qquad |u_1\rangle := \frac{|\psi\rangle - |\phi'\rangle}{2 s_0},$$
so that $|\psi\rangle = c_0|u_0\rangle + s_0|u_1\rangle$ and $|\phi'\rangle = c_0|u_0\rangle - s_0|u_1\rangle$. Let $t := s_0/c_0 = \sqrt{(1-r)/(1+r)} \in (0,1)$, and choose $k \ge 1$ such that $(1 + t)^k \ge 2$. The continuous function $f(\theta) := |(1 + t e^{i\theta})^k - 1|$ satisfies $f(0) = (1+t)^k - 1 \ge 1$ and $f(\pi) = 1 - (1-t)^k < 1$. By the Intermediate Value Theorem there exists $\theta_* \in [0,\pi]$ such that $z := e^{i\theta_*}$ and $g := (1 + t z)^k - 1$ satisfy $|z| = |g| = 1$.

For each $y \in \{0,1\}^k$, let $|e_y\rangle := \bigotimes_{m=1}^k |u_{y_m}\rangle \in (\mathbb{C}^d)^{\otimes k}$, and for each $\mathrm{pat} \in \{0,1\}^k$ define
$$|\xi_{\mathrm{pat}}\rangle := \sum_{y \in \{0,1\}^k} \alpha_{\mathrm{pat}, y}\, |e_y\rangle, \qquad \alpha_{\mathrm{pat}, y} := 2^{-k/2}\!\left(\prod_{m : y_m = 1} (-1)^{\mathrm{pat}_m}\,\bar{z}\right)\!\cdot\begin{cases}-\bar{g} & y = \mathbf{0},\\ 1 & y \ne \mathbf{0}.\end{cases}$$
Direct finite-sum evaluation gives:
- *Orthonormality:* $\langle\xi_{\mathrm{pat}_1}|\xi_{\mathrm{pat}_2}\rangle = \sum_y \bar{\alpha}_{\mathrm{pat}_1,y}\alpha_{\mathrm{pat}_2,y} = 2^{-k}\prod_{m=1}^k(1 + (-1)^{\mathrm{pat}_{1,m} \oplus \mathrm{pat}_{2,m}}) = \delta_{\mathrm{pat}_1, \mathrm{pat}_2}$.
- *Completeness on $\operatorname{span}\{|\psi\rangle, |\phi'\rangle\}^{\otimes k}$:* $\sum_{\mathrm{pat}} \alpha_{\mathrm{pat},y_1}\bar{\alpha}_{\mathrm{pat},y_2} = \delta_{y_1, y_2}$, so for every $s \in \{0,1\}^k$, $\sum_{\mathrm{pat}} |\langle\xi_{\mathrm{pat}}|\Psi'_s\rangle|^2 = \sum_y |\langle e_y|\Psi'_s\rangle|^2 = (c_0^2 + s_0^2)^k = 1$.
- *Preclusion:* Since $\langle e_y|\Psi'_{\mathrm{pat}}\rangle = \prod_{m : y_m = 1} (-1)^{\mathrm{pat}_m} s_0 \cdot \prod_{m : y_m = 0} c_0$, the signs $(-1)^{\mathrm{pat}_m}$ cancel identically, leaving
  $$\langle\xi_{\mathrm{pat}}|\Psi'_{\mathrm{pat}}\rangle = 2^{-k/2}\left(-g\, c_0^k + \sum_{y \ne \mathbf{0}} (z s_0)^{|y|} c_0^{k - |y|}\right) = 2^{-k/2} c_0^k\big(-g + (1 + t z)^k - 1\big) = 0.$$

Define the Hermitian idempotents $F_{\mathrm{pat}} := |\xi_{\mathrm{pat}}\rangle\langle\xi_{\mathrm{pat}}|$ and $F_{\mathrm{rest}} := I_{(\mathbb{C}^d)^{\otimes k}} - \sum_{\mathrm{pat}} F_{\mathrm{pat}}$ on $(\mathbb{C}^d)^{\otimes k}$, and lift each to $(\mathbb{C}^d)^{\otimes n}$ by tensoring with the identity on $A^c$: $E_j := F_j^{(A)} \otimes I^{(A^c)}$. Because lifting is a unital $*$-algebra homomorphism, every $E_j = E_j^\dagger E_j \succeq 0$ and $\sum_j E_j = I$. Because $|\psi\rangle, |\phi'\rangle$ are unit vectors, the $A^c$ trace contributes a factor $1$, giving $\langle\Psi_s|E_j|\Psi_s\rangle = \langle\Psi'_{s|_A}|F_j|\Psi'_{s|_A}\rangle$, which vanishes for $j = \mathrm{rest}$ and for $j = s|_A$. $\square$

---

### Step 4: Measure-Theoretic Synthesis and Proof of Theorem 1

Fix $\varepsilon > 0$. Set $\eta := \min(\varepsilon/2, 1/4) \in (0, 1/4]$. Let $k \ge 1$ be given by Lemma 4 and let $R := R_k(k(\lfloor k/\eta\rfloor + 1); 2^k)$ be given by Lemma 3. Set
$$N := \max\!\left(1,\, R,\, \left\lceil \frac{2R}{\varepsilon} \right\rceil\right).$$
Let $n \ge N$ and let $M = (\Omega, \mathcal{S}, \{P_s\})$ be any $n$-copy ontological model satisfying the Born rule and pairwise PUC.

1. **Almost-everywhere posterior validity.** Since $P_s \le S = \sum_{s'} P_{s'}$ and $S(\Omega) = 2^n < \infty$, the Radon–Nikodym theorem gives $P_s = p_s \, S$ and hence $\sum_s p_s(\omega) = 1$ for $S$-a.e. $\omega$.
2. **Almost-everywhere $k$-tuple preclusion.** For each $k$-subset $A \subseteq \{1,\dots,n\}$, apply the Born rule to the $(2^k+1)$-outcome POVM $E^{(A)}$ of Lemma 4 to obtain measurable responses $\{r_j^{(A)}\}$ with $\sum_j r_j^{(A)}(\omega) = 1$. Since $\int_\Omega p_s(\omega)\, r_{\mathrm{rest}}^{(A)}(\omega)\, dS(\omega) = \int_\Omega r_{\mathrm{rest}}^{(A)}\, dP_s = 0$ for every $s$, summing over $s$ forces $r_{\mathrm{rest}}^{(A)}(\omega) = 0$ for $S$-a.e. $\omega$. Thus for $S$-a.e. $\omega$, $\sum_{\mathrm{pat}} r_{\mathrm{pat}}^{(A)}(\omega) = 1$, so some outcome $\mathrm{pat}(A, \omega) \in \{0,1\}^k$ satisfies $r_{\mathrm{pat}(A,\omega)}^{(A)}(\omega) > 0$. Meanwhile, for every string $s$ matching $\mathrm{pat}$ on $A$, $\int_\Omega p_s\, r_{\mathrm{pat}}^{(A)}\, dS = 0$ implies $p_s(\omega)\, r_{\mathrm{pat}}^{(A)}(\omega) = 0$ $S$-a.e., so $p_s(\omega) = 0$ for every $s$ matching $\mathrm{pat}(A,\omega)$ on $A$.
3. **Uniform MAP decoding bound.** Intersecting the finitely many full-$S$-measure events (sum to $1$, pairwise PUC for all $i \ne j$, and preclusion for all $\binom{n}{k}$ subsets $A$), Lemma 3 applies pointwise at $S$-a.e. $\omega$ to $q_\omega(s) := p_s(\omega)$, yielding $|U_\eta(\omega)| < R$. For the measurable MAP decoder $g_i(\omega) := \mathbf{1}[p_i(0\mid\omega) \le p_i(1\mid\omega)]$, every $i \notin U_\eta(\omega)$ satisfies
   $$p_i(g_i(\omega)\mid\omega) = \max\big(p_i(0\mid\omega),\, p_i(1\mid\omega)\big) \ge 1 - \eta.$$
   Since $|U_\eta(\omega)^c| \ge n - R$, we have $\sum_{i=1}^n p_i(g_i(\omega)\mid\omega) \ge (n - R)(1 - \eta)$ for $S$-a.e. $\omega$. Integrating over $S$ (with $S(\Omega) = 2^n$) yields
   $$P_{\mathrm{succ}}(g) = \frac{1}{n\,2^n} \int_\Omega \sum_{i=1}^n p_i(g_i(\omega)\mid\omega)\, dS(\omega) \ge \left(1 - \frac{R}{n}\right)(1 - \eta) \ge 1 - \eta - \frac{R}{n} \ge 1 - \frac{\varepsilon}{2} - \frac{\varepsilon}{2} = 1 - \varepsilon.$$
This completes the proof of Theorem 1. $\blacksquare$

---

## 4. Scope Relative to the Full PC-7057 Question and Extensions

### 4.1 Scope of the Machine-Verified Milestone
Theorem 1 (`high_overlap_single_copy_decoding` in `submission/Solution.lean`) establishes the **finite-collection uniform-copy milestone** of PC-7057: for every fixed pair $|\psi\rangle, |\phi\rangle$ with $1/\sqrt{2} < |\langle\psi|\phi\rangle| < 1$, the optimal single-copy decoding error averaged over a **uniformly chosen copy** converges uniformly to zero as $n \to \infty$ over all finite-collection joint models satisfying the Born rule and pairwise PUC.

This does **not**, by itself, resolve the full single-copy question for a **specified** copy inside one containing whole without additional assumptions. Proposition 2 below makes this obstruction completely explicit, and Proposition 3 states the exact conditional hypotheses under which Theorem 1 upgrades to a measurable probability-one decoder for a specified copy on one containing whole.

### 4.2 Why Uniform-Copy Convergence Does Not Imply Specified-Copy Distinctness Without Copy-Symmetry

**Proposition 2 (Specified-copy obstruction without copy-symmetry).** *Let $|\psi\rangle, |\phi\rangle \in \mathbb{C}^d$ be any unit vectors with $0 < |\langle\psi|\phi\rangle| < 1$, and set $\alpha := 1 - \sqrt{1 - |\langle\psi|\phi\rangle|^2} \in (0, 1)$. For every $n \ge 1$ (and simultaneously on a single countably infinite containing whole $\Omega_\infty := \{0,1,\star\} \times \{0,1\}^{\mathbb{N}_{\ge 2}}$), there exists a joint ontological model reproducing every finite-outcome joint POVM on $(\mathbb{C}^d)^{\otimes n}$ and satisfying exact pairwise PUC (in fact full PBR preparation independence) such that:*
1. *Every measurable decoder $g_1 : \Omega_n \to \{0,1\}$ for the specified copy $1$ has success probability at most $1 - \alpha/2 < 1$ (independent of $n$);*
2. *Meanwhile, the uniform-copy decoding success across all $n$ copies is $1 - \alpha/(2n) \to 1$.*

*Proof.* Define the three-point space $\Lambda_1 := \{0, 1, \star\}$ with discrete $\sigma$-algebra and single-copy preparation measures
$$P_0^{(1)} := (1 - \alpha)\,\delta_0 + \alpha\,\delta_\star, \qquad P_1^{(1)} := (1 - \alpha)\,\delta_1 + \alpha\,\delta_\star.$$
For any finite-outcome single-copy POVM $M = \{M_j\}_{j=1}^m$ on $\mathbb{C}^d$, set $a_j := \langle\psi|M_j|\psi\rangle$, $b_j := \langle\phi|M_j|\phi\rangle$, $c_j := \min(a_j, b_j) \ge 0$, and $C := \sum_{j=1}^m c_j$. Writing the traceless Hermitian rank-$2$ operator $\Delta := |\psi\rangle\langle\psi| - |\phi\rangle\langle\phi| = \Delta_+ - \Delta_-$ with $\Delta_\pm \succeq 0$ and $\mathrm{Tr}(\Delta_+) = \mathrm{Tr}(\Delta_-) = \sqrt{1 - |\langle\psi|\phi\rangle|^2}$, we have
$$\sum_{j=1}^m |a_j - b_j| = \sum_{j=1}^m |\mathrm{Tr}(M_j\Delta_+ - M_j\Delta_-)| \le \sum_{j=1}^m \mathrm{Tr}(M_j(\Delta_+ + \Delta_-)) = 2\sqrt{1 - |\langle\psi|\phi\rangle|^2},$$
so $C = 1 - \frac{1}{2}\sum_{j=1}^m |a_j - b_j| \ge 1 - \sqrt{1 - |\langle\psi|\phi\rangle|^2} = \alpha > 0$. Setting
$$r_j(\star) := \frac{c_j}{C}, \qquad r_j(0) := \frac{a_j - \alpha\, r_j(\star)}{1 - \alpha}, \qquad r_j(1) := \frac{b_j - \alpha\, r_j(\star)}{1 - \alpha}$$
yields nonnegative probabilities ($r_j(0), r_j(1) \ge 0$ because $\alpha\, r_j(\star) = (\alpha/C) c_j \le c_j \le a_j, b_j$) summing to $1$ at every $\lambda_1 \in \Lambda_1$ and satisfying $\int r_j\, dP_0^{(1)} = a_j$, $\int r_j\, dP_1^{(1)} = b_j$.

Now set $\Omega_n := \Lambda_1 \times \{0,1\}^{n-1}$ and $P_s := P_{s_1}^{(1)} \otimes \delta_{(s_2,\dots,s_n)}$ (or restrict the product measure $P_{s_1}^{(1)} \otimes \delta_{(s_2, s_3, \dots)}$ on $\Omega_\infty := \Lambda_1 \times \{0,1\}^{\mathbb{N}_{\ge 2}}$ to the first $n$ coordinates). For any finite-outcome joint POVM $E = \{E_j\}_{j=1}^m$ on $(\mathbb{C}^d)^{\otimes n}$ and any $(t_2, \dots, t_n) \in \{0,1\}^{n-1}$, define the reduced single-copy POVM $M_j^{(t_2,\dots,t_n)} \in \mathcal{B}(\mathbb{C}^d)$ by
$$\langle u | M_j^{(t_2,\dots,t_n)} | v \rangle := \big\langle u \otimes \psi_{t_2} \otimes \cdots \otimes \psi_{t_n} \big| E_j \big| v \otimes \psi_{t_2} \otimes \cdots \otimes \psi_{t_n} \big\rangle,$$
and set $R_j(\lambda_1, t_2, \dots, t_n) := r_j^{(t_2,\dots,t_n)}(\lambda_1)$. Then $R_j \ge 0$, $\sum_j R_j = 1$, and $\int_{\Omega_n} R_j\, dP_s = \langle\Psi_s|E_j|\Psi_s\rangle$ identically for all $s \in \{0,1\}^n$. Because $P_s$ is a product measure, exact pairwise PUC (and full PIP) holds for every $n$. On the event $\{\lambda_1 = \star\}$ (probability $\alpha$ under both $s_1 = 0$ and $s_1 = 1$), the posterior for copy $1$ is $(1/2, 1/2)$, so $\omega(\bar{P}_0^1, \bar{P}_1^1) = \alpha$ and no decoder for copy $1$ exceeds success probability $1 - \alpha/2 < 1$, whereas copies $2, \dots, n$ are decoded with probability $1$, giving uniform-copy success $1 - \alpha/(2n)$. $\square$

Note that Proposition 2 applies at *all* nonzero overlaps $0 < |\langle\psi|\phi\rangle| < 1$ (including Myrvold's $|\langle\psi|\phi\rangle| \le 1/\sqrt{2}$ regime), demonstrating that any passage from a uniform-copy average bound to a specified copy necessarily relies on an additional symmetry assumption equating the single-copy overlaps across identical copies.

### 4.3 Conditional Probability-One Decoder on One Containing Whole (Beyond the Verified Milestone)

To make precise what additional structure suffices to lift Theorem 1 to a specified copy on a single containing whole (in the spirit of Myrvold's Section V–VI), we state the following conditional corollary:

**Proposition 3 (Conditional single-copy probability-one decoder).** *Fix $|\psi\rangle, |\phi\rangle \in \mathbb{C}^d$ with $1/2 < |\langle\psi|\phi\rangle|^2 < 1$. Suppose there exists a single measurable space $(\Omega, \mathcal{S})$ (one containing whole) carrying, for every sufficiently large $n$, an $n$-copy ontological model $M_n = (\Omega, \mathcal{S}, \{P_s^{(n)}\}_{s \in \{0,1\}^n})$ satisfying the Born rule and pairwise PUC, together with the two additional hypotheses:*
1. *(Copy-symmetry of single-copy overlaps)* *For each $n$ and every $i \in \{1, \dots, n\}$, the single-copy averaged measures $\bar{P}_a^{(n,i)} := 2^{-(n-1)}\sum_{s: s_i = a} P_s^{(n)}$ satisfy $\omega(\bar{P}_0^{(n,i)}, \bar{P}_1^{(n,i)}) = \omega(\bar{P}_0^{(n,1)}, \bar{P}_1^{(n,1)})$;*
2. *(Embedding invariance on the containing whole)* *The averaged single-copy preparation measures for the specified copy $1$ on $(\Omega, \mathcal{S})$ are independent of $n$: $\bar{P}_a^{(n,1)} = \bar{P}_a^{(1)}$ for all $a \in \{0,1\}$ and all sufficiently large $n$.*

*Then $\omega(\bar{P}_0^{(1)}, \bar{P}_1^{(1)}) = 0$, and with $\mu := \bar{P}_0^{(1)} + \bar{P}_1^{(1)}$ and Radon–Nikodym derivatives $h_a := d\bar{P}_a^{(1)}/d\mu$, the single measurable map $g_1^* : \Omega \to \{0,1\}$ defined by $g_1^*(\omega) := \mathbf{1}[h_0(\omega) \le h_1(\omega)]$ decodes copy $1$'s preparation with probability $1$ on $(\Omega, \mathcal{S})$.*

*Proof.* For any $\varepsilon > 0$ and $n \ge N(\psi,\phi,\varepsilon)$ from Theorem 1, the MAP decoder attains the optimal copywise success $1 - \frac{1}{2}\omega(\bar{P}_0^{(n,i)}, \bar{P}_1^{(n,i)})$ on each copy $i$, so Theorem 1 and hypotheses (1)–(2) give
$$1 - \varepsilon \le \frac{1}{n}\sum_{i=1}^n \left(1 - \frac{1}{2}\omega\big(\bar{P}_0^{(n,i)}, \bar{P}_1^{(n,i)}\big)\right) = 1 - \frac{1}{2}\omega\big(\bar{P}_0^{(1)}, \bar{P}_1^{(1)}\big).$$
Since $\varepsilon > 0$ is arbitrary, $\omega(\bar{P}_0^{(1)}, \bar{P}_1^{(1)}) = \int_\Omega \min(h_0, h_1)\, d\mu = 0$. Measurability of $g_1^*$ follows immediately from measurability of $h_0, h_1$, and its error probabilities vanish identically:
$$\bar{P}_0^{(1)}(\{g_1^* = 1\}) = \int_{\{h_0 \le h_1\}} h_0\, d\mu = \int_{\{h_0 \le h_1\}} \min(h_0, h_1)\, d\mu = 0,$$
$$\bar{P}_1^{(1)}(\{g_1^* = 0\}) = \int_{\{h_1 < h_0\}} h_1\, d\mu = \int_{\{h_1 < h_0\}} \min(h_0, h_1)\, d\mu = 0. \qquad \square$$

*(Remark: Proposition 3 is a conditional analytical consequence of Theorem 1 under hypotheses (1)–(2); it is not part of the machine-checked Lean theorem `high_overlap_single_copy_decoding`, which proves Theorem 1 unconditionally.)*

### 4.4 Extension to Approximate ($\varepsilon_{\mathrm{prec}}$-)Preclusion in Finite Collections (Myrvold Section VI)
Myrvold's Section VI relaxes strict preclusion to $\varepsilon_{\mathrm{prec}}$-preclusion for applications to quantum field theory. Our finite-collection uniform-copy proof extends directly to this regime without capping $n$ by a function of $\varepsilon_{\mathrm{prec}}$:

**Proposition 4 (Finite-collection approximate preclusion bound).** *Suppose each $k$-subset $A \subseteq \{1,\dots,n\}$ admits an $m$-outcome measurement $E^{(A)}$ whose outcomes are each $\varepsilon_{\mathrm{prec}}$-precluded by some string in $\{0,1\}^k$. Fix $\eta \in (0,1/2)$, set $L := \lfloor 2k/\eta \rfloor + 1$, $R := R_k(kL; 2^k)$, and $C(k,m,\eta) := \binom{R}{k} \cdot 2 L^k m\, 2^{-k}$. Then for every $n \ge R$ and every $n$-copy model satisfying pairwise PUC, the MAP uniform-copy decoding success satisfies*
$$P_{\mathrm{succ}}(g^*) \ge 1 - \eta - \frac{1}{2}\!\left(\frac{R - 1}{n} + \big(C(k, m, \eta)\,\varepsilon_{\mathrm{prec}}\big)^{1/R}\right).$$

*Proof sketch.* For each $k$-subset $A$, let $m_A(\omega) := \min_{\mathrm{pat} \in \{0,1\}^k} q_\omega(X_A = \mathrm{pat})$. Since each outcome $j$ of $E^{(A)}$ is $\varepsilon_{\mathrm{prec}}$-precluded by some $\mathrm{pat}(j)$,
$$\mathbb{E}_{\bar{P}}[m_A] \le \sum_{j=1}^m \int_\Omega r_j^{(A)}(\omega)\, q_\omega(X_A = \mathrm{pat}(j))\, d\bar{P}(\omega) \le m\,2^{-k}\,\varepsilon_{\mathrm{prec}},$$
where $\bar{P} := 2^{-n} S$. Set $\delta_0 := \frac{1}{2} L^{-k}$ and call $A$ *bad* at $\omega$ if $m_A(\omega) \ge \delta_0$; by Markov's inequality $\bar{P}(A\text{ bad}) \le 2 L^k m\, 2^{-k} \varepsilon_{\mathrm{prec}}$. On any fixed $R$-subset $W \subseteq \{1,\dots,n\}$, if every $k$-subset $A \subseteq W$ is good ($m_A(\omega) < \delta_0$), then $W \not\subseteq U_\eta(\omega)$: otherwise Ramsey gives a monochromatic $T \subseteq W$ of size $kL$ whose $k$ blocks of size $L$ satisfy $q_\omega(\bigcap_{j=1}^k A_j) \ge 1 - \frac{k}{L\eta} > \frac{1}{2}$ by Lemma 2, while $\bigcap_{j=1}^k A_j$ is covered by $L^k$ events of probability $< \delta_0$, giving $< L^k \delta_0 = \frac{1}{2}$, a contradiction. Thus $\bar{P}(W \subseteq U_\eta) \le C(k,m,\eta)\,\varepsilon_{\mathrm{prec}}$ for every $W \in \binom{[n]}{R}$. Averaging over all $\binom{n}{R}$ choices of $W$ gives
$$\mathbb{E}_{\bar{P}}\!\left[\frac{\binom{|U_\eta|}{R}}{\binom{n}{R}}\right] \le C(k,m,\eta)\,\varepsilon_{\mathrm{prec}}.$$
Using $\binom{u}{R}/\binom{n}{R} \ge \max\!\big(\frac{u - R + 1}{n}, 0\big)^R$ and Jensen's inequality yields $\mathbb{E}_{\bar{P}}[|U_\eta|/n] \le \frac{R-1}{n} + (C(k,m,\eta)\varepsilon_{\mathrm{prec}})^{1/R}$, from which the stated lower bound on $P_{\mathrm{succ}}(g^*)$ follows immediately (noting each $i \in U_\eta$ still achieves $\max(p_i, 1 - p_i) \ge 1/2$). Taking $n \to \infty$, then $\varepsilon_{\mathrm{prec}} \to 0^+$, then $\eta \to 0^+$ recovers $P_{\mathrm{succ}} \to 1$. $\square$

---

## 5. Sources

- W. C. Myrvold, *"A $\psi$-ontology result without the Cartesian product assumption"*, *Phys. Rev. A* **97**, 052109 (2018), https://arxiv.org/abs/1803.04023 (Sections IV–VI; open problem stated in Section I and the final paragraph of Section V).
- Physics Commons problem PC-7057 specification and Lean challenge statement: https://openrsi.foundation/openrsi-physics/#commons/p/PC-7057.
