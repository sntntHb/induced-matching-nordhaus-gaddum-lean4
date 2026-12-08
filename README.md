# Sharp Nordhaus–Gaddum Bounds for Induced Matchings (Lean 4)

[![Verify Lean 4](https://github.com/sntntHb/induced-matching-nordhaus-gaddum-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/induced-matching-nordhaus-gaddum-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24967392.svg)](https://doi.org/10.5281/zenodo.24967392)
[![unsolved-science PR #4381](https://img.shields.io/badge/unsolved--science-PR%20%234381-blue)](https://github.com/Okidoki9903/unsolved-science/pull/4381)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0%20(Init--only)-brightgreen)](#lean-4-axiom-audit)

Formal resolution and pure Lean 4.36.0 (`Init`-only) verification of **Open Question 4 (OP-4)** for the **induced (strong) matching number** $\beta_{\ast}(G)$ from Fenstermacher, Ganguly, Hedetniemi, and Laskar, *P-Matchings in Graphs: A Brief Survey with Some Open Problems* (`arXiv:1805.03334v1`, Example 3.1 & Section 6; Catalog ID `FORM-21120`; submitted via [`Okidoki9903/unsolved-science#4381`](https://github.com/Okidoki9903/unsolved-science/pull/4381)).

## Zenodo Archive

- **Version `v1.0.0` DOI:** [`10.5281/zenodo.24967392`](https://doi.org/10.5281/zenodo.24967392) ([Record 24967392](https://zenodo.org/records/24967392))
- **Concept DOI (all versions):** [`10.5281/zenodo.24967391`](https://doi.org/10.5281/zenodo.24967391)

## Main Results

For every finite simple loopless graph $G$ on $n$ vertices with complement $\bar{G}$:

- **Small orders ($n \le 2$):**
  - If $n \in \{0, 1\}$, then $\beta_{\ast}(G) = 0$.
  - If $n = 2$, then $\beta_{\ast}(G) + \beta_{\ast}(\bar{G}) = 1$ and $\beta_{\ast}(G) \cdot \beta_{\ast}(\bar{G}) = 0$.
- **General orders ($n \ge 3$):**
  1. **Sum bounds:** $1 \le \beta_{\ast}(G) + \beta_{\ast}(\bar{G}) \le \lfloor n/2 \rfloor + 1$
  2. **Product bounds:** $0 \le \beta_{\ast}(G) \cdot \beta_{\ast}(\bar{G}) \le \left\lfloor \frac{(\lfloor n/2 \rfloor + 1)^2}{4} \right\rfloor$
  3. **Exact sharpness for every $n \ge 3$:**
     - **Lower bounds ($1$ and $0$):** attained by the complete graph $K_n$.
     - **Upper sum bound ($\lfloor n/2 \rfloor + 1$):** attained by `witnessDisjointEdges n (n / 2)` ($\lfloor n/2 \rfloor$ disjoint edges plus at most one isolated vertex).
     - **Upper product bound ($\lfloor (\lfloor n/2 \rfloor + 1)^2 / 4 \rfloor$):** attained by `witnessDisjointEdges n (n / 2)` for $n \in \{3, 4, 5\}$ and `witnessSplit n a b` ($a = \lceil S/2 \rceil$, $b = \lfloor S/2 \rfloor$, $S = \lfloor n/2 \rfloor + 1$) for $n \ge 6$.

## Files

- [`InducedMatchingNG.lean`](InducedMatchingNG.lean) — Standalone pure Lean 4.36.0 (`Init`-only, zero Mathlib / external imports, zero custom axioms) formalization (`1,112` lines).
- [`verify_all.py`](verify_all.py) — Python standard-library verification suite (hygiene audit, Lean 4.36.0 compilation & axiom check, exhaustive verification on all labeled graphs for $n = 1..6$, and witness checks for $n = 2..12$).
- [`REPORT.md`](REPORT.md) — Full mathematical proof summary, literature audit through December 2026, and verification details.

## Reproduction

```bash
lean InducedMatchingNG.lean
python3 verify_all.py
```

## Lean 4 Axiom Audit

All 11 verified theorems in `InducedMatchingNG.lean` compile cleanly with Lean `v4.36.0` (exit code 0, zero warnings) and depend solely on standard axioms (`[propext, Quot.sound]` for `InducedMatching.unique_neighbor_in_VM`; `[propext, Classical.choice, Quot.sound]` for all 10 `betaStar` / Nordhaus–Gaddum theorems).

## Citation

- Source survey: B. Fenstermacher, S. Ganguly, S. M. Hedetniemi, and R. Laskar, *P-Matchings in Graphs: A Brief Survey with Some Open Problems*, `arXiv:1805.03334v1` (2018), *Congressus Numerantium* 231 (2018), 231–238.
