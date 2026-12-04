# FORM-21120 Solution Report: Sharp Nordhaus-Gaddum Bounds for Induced Matchings ($\beta_{\ast}$)

- **Catalog ID:** `FORM-21120`
- **Source Paper:** `arXiv:1805.03334v1` — P-Matchings in Graphs: A Brief Survey with Some Open Problems (Fenstermacher, Ganguly, Hedetniemi, Laskar, 2018; *Congressus Numerantium* 231, pp. 231–238)
- **Resolved Open Question:** **OP-4** (Section 6, lines 660–662 of `source/1805.03334.tex`) — Sharp Nordhaus-Gaddum sum and product bounds for the **induced (strong) matching number** $\beta_{\ast}(G)$ (Example 3.1)
- **Verdict:** `SOLVED_COMPLETE`

---

## 1. Open PR Exclusions and 2018–Dec 2026 Prior-Art Audit

### Open PR Exclusions
- **PR #2260** (`brean0-bipartite-indep-matching-ng-hierarchy`): covers OP-1 hierarchy/separations (namely $\beta_{\ast} \le \beta_{ac} \le \beta_b \le \beta_i \le \min(\beta_0, \beta_1)$ ) and OP-4 Nordhaus-Gaddum bounds for $\beta_b$ and $\beta_i$.
- **PR #2934** (`k-sandhu-acyclic-matching-sharp-bounds`): covers OP-4 Nordhaus-Gaddum bounds for $\beta_{ac}$.
- **Our Scope:** OP-4 Nordhaus-Gaddum sum and product bounds for **induced matching** $\beta_{\ast}$ (Example 3.1), which is not covered by either open PR.

### Literature Audit (2018–December 2026)
Web searches across arXiv, ResearchGate, DBLP, Discrete Mathematics, Discrete Applied Mathematics, and related graph theory venues through December 2026 established:
1. **Complexity of $\beta_{dc}$ (Section 5):** Already resolved in the literature by Gomes, Masquio, Pinto, dos Santos, and Szwarcfiter (*"Disconnected Matchings"*, `arXiv:2112.09248`, 2021), proving $c$-disconnected matching is NP-complete for every fixed $c \ge 2$. Therefore this question was discarded.
2. **Nordhaus-Gaddum bounds for $\beta_{\ast}$ (OP-4 for induced matchings):** While Nordhaus-Gaddum bounds are well known for the standard matching number $\beta_1$ (Aouchiche and Hansen, *Discrete Applied Mathematics*, 2013) and dominating induced matchings on restricted classes, no prior proof of the exact sharp Nordhaus-Gaddum sum and product bounds $1 \le \beta_{\ast}(G) + \beta_{\ast}(\bar{G}) \le \lfloor n/2 \rfloor + 1$ and $0 \le \beta_{\ast}(G) \cdot \beta_{\ast}(\bar{G}) \le \lfloor (\lfloor n/2 \rfloor + 1)^2 / 4 \rfloor$ for general graphs was found through December 2026.

---

## 2. Main Theorem and Proof Summary

For a finite simple loopless graph $G$ on $n$ vertices with complement $\bar{G}$, an **induced (strong) matching** $M$ (Example 3.1 of `1805.03334.tex`) is a matching whose induced subgraph $\langle M \rangle = G[V(M)]$ is a disjoint union of $K_2$ components (verified in Lean by `InducedMatching.unique_neighbor_in_VM`, showing every endpoint in $V(M)$ has a unique neighbor inside $V(M)$ ), and $\beta_{\ast}(G)$ is the maximum cardinality of an induced matching in $G$.

### Exact Nordhaus-Gaddum Theorem for $\beta_{\ast}$
- **Boundary orders ($n \le 2$):**
  - For $n = 0$ or $n = 1$: $\beta_{\ast}(G) = 0$, so $\beta_{\ast}(G) + \beta_{\ast}(\bar{G}) = 0$ and $\beta_{\ast}(G) \cdot \beta_{\ast}(\bar{G}) = 0$.
  - For $n = 2$: $\beta_{\ast}(G) + \beta_{\ast}(\bar{G}) = 1$ and $\beta_{\ast}(G) \cdot \beta_{\ast}(\bar{G}) = 0$.
- **General orders ($n \ge 3$):** For every simple graph $G$ on $n \ge 3$ vertices:
  1. $1 \le \beta_{\ast}(G) + \beta_{\ast}(\bar{G}) \le \lfloor n/2 \rfloor + 1$
  2. $0 \le \beta_{\ast}(G) \cdot \beta_{\ast}(\bar{G}) \le \left\lfloor \frac{(\lfloor n/2 \rfloor + 1)^2}{4} \right\rfloor$
  3. **All four bounds are sharp for every $n \ge 3$:**
     - **Lower sum and product:** $G = K_n$ satisfies $\beta_{\ast}(K_n) = 1$ and $\beta_{\ast}(\bar{K}_n) = 0$, giving sum $1$ and product $0$.
     - **Upper sum:** `witnessDisjointEdges n (n / 2)` (consisting of $\lfloor n/2 \rfloor$ disjoint edges and $n - 2\lfloor n/2 \rfloor$ isolated vertices) satisfies $\beta_{\ast}(G) = \lfloor n/2 \rfloor$ and $\beta_{\ast}(\bar{G}) = 1$, giving sum $\lfloor n/2 \rfloor + 1$.
     - **Upper product:** Let $S = \lfloor n/2 \rfloor + 1$, $a = \lceil S/2 \rceil = \lfloor (S+1)/2 \rfloor$, and $b = \lfloor S/2 \rfloor$. When $n \in \{3, 4, 5\}$ ($b = 1$), `witnessDisjointEdges n (n / 2)` gives $a \cdot b = \lfloor S^2/4 \rfloor$. When $n \ge 6$ ($b \ge 2$), `witnessSplit n a b` gives $\beta_{\ast}(G) = a$ and $\beta_{\ast}(\bar{G}) = b$, achieving $a \cdot b = \lfloor S^2/4 \rfloor$.

### Key Structural Lemma (`no_three_common_vertices` & `inducedMatching_pair_bound`)
If $M_1$ is an induced matching of size $k_1$ in $G$ and $M_2$ is an induced matching of size $k_2$ in $\bar{G}$, then $|V(M_1) \cap V(M_2)| \le 2$. Indeed, among any three distinct vertices $x, y, z \in V(M_1) \cap V(M_2)$, pigeonhole on the $2$-element edges of $M_2$ yields a pivot vertex (say $z$) lying in a different $M_2$-edge from both $x$ and $y$. Since $M_2$ is induced in $\bar{G}$, neither $zx$ nor $zy$ is an edge of $\bar{G}$, so both $zx$ and $zy$ are edges of $G$. Since $M_1$ is induced in $G$, $z$ has at most one neighbor in $V(M_1)$, forcing $x = y$, a contradiction. Therefore:
$$2k_1 + 2k_2 = |V(M_1)| + |V(M_2)| = |V(M_1) \cup V(M_2)| + |V(M_1) \cap V(M_2)| \le n + 2,$$
yielding $k_1 + k_2 \le \lfloor n/2 \rfloor + 1$.

---

## 3. Lean 4.36.0 Formalization & Axiom Audit

- **File:** `InducedMatchingNG.lean` (1112 lines, pure Lean 4 `Init` only, zero external imports)
- **Main Verified Theorems & Axioms (`lean InducedMatchingNG.lean`, exit code 0):**

| Theorem | Axioms Reported by `#print axioms` |
| --- | --- |
| `InducedMatching.unique_neighbor_in_VM` | `[propext, Quot.sound]` |
| `betaStar_n0` | `[propext, Classical.choice, Quot.sound]` |
| `betaStar_n1` | `[propext, Classical.choice, Quot.sound]` |
| `nordhaus_gaddum_n2` | `[propext, Classical.choice, Quot.sound]` |
| `nordhaus_gaddum_sum_lower` | `[propext, Classical.choice, Quot.sound]` |
| `nordhaus_gaddum_sum_upper` | `[propext, Classical.choice, Quot.sound]` |
| `nordhaus_gaddum_prod_upper` | `[propext, Classical.choice, Quot.sound]` |
| `nordhaus_gaddum_lower_sharp` | `[propext, Classical.choice, Quot.sound]` |
| `nordhaus_gaddum_sum_upper_sharp` | `[propext, Classical.choice, Quot.sound]` |
| `nordhaus_gaddum_prod_upper_sharp` | `[propext, Classical.choice, Quot.sound]` |
| `induced_matching_nordhaus_gaddum` | `[propext, Classical.choice, Quot.sound]` |

---

## 4. Independent Verification (`verify_all.py`)

`verify_all.py` (256 lines, Python standard library only) executes four verification suites:
1. **Hygiene audit:** Confirms zero banned tokens and zero external imports across `InducedMatchingNG.lean`, `verify_all.py`, and `REPORT.md`.
2. **Lean compiler & axiom check:** Invokes Lean 4.36.0 on `InducedMatchingNG.lean`, confirms exit code 0 with empty stderr, and checks all 11 `#print axioms` outputs contain only standard axioms.
3. **Exhaustive small-graph check ($n = 1..6$):** Computes exact $\beta_{\ast}(G)$ and $\beta_{\ast}(\bar{G})$ across all labeled graphs up to $n = 6$ (including all $2^{15} = 32{,}768$ graphs at $n=6$), confirming all bounds and exact extremal attainments.
4. **Witness check ($n = 2..12$):** Verifies exact $\beta_{\ast}(G)$ and $\beta_{\ast}(\bar{G})$ for `completeGraph n` ($n = 2..12$), `witnessDisjointEdges n (n / 2)` ($n = 3..12$), and `witnessSplit n a b` ($n = 6..12$).
