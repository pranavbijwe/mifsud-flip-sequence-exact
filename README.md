# Exact Determination of the Flip-Sequence Function $`q(k) = \lfloor (k - 1)/3 \rfloor`$ for All $`k \ge 4`$ (BCC Problem 30.17)

**Author:** Pranav Bijwe

## Problem Statement

Let $`G = (V, E)`$ be a finite simple $`d`$-regular edge-$`[k]`$-coloured graph with colour-$`j`$ degree $`\deg_j(v) = a_j`$ ($`0 < a_1 < a_2 < \cdots < a_k`$, $`d = \sum_{j=1}^k a_j`$), and let $`e_j[v] := |E_j(N[v])|`$ be the number of colour-$`j`$ edges in the closed neighbourhood $`N[v] = N(v) \cup \{v\}`$. A tuple $`(a_1, \dots, a_k)`$ is a **$k$-flip sequence** if some such graph satisfies

```math
e_k[v] < e_{k-1}[v] < \cdots < e_1[v] \qquad \forall v \in V(G).
```

In *Flip colouring of graphs II* ([`arXiv:2401.02315v3`](https://arxiv.org/abs/2401.02315), revised Nov 2025) and *Problems from the 30th British Combinatorial Conference* ([`arXiv:2409.07216`](https://arxiv.org/abs/2409.07216), **Problem 30.17**), **Xandru Mifsud** (following Caro–Lauri–Mifsud–Yuster–Zarb, *Graphs & Combinatorics* 40, 2024) asked to determine, for $`k > 3`$, the largest integer $`q(k) < k`$ for which there exist fixed $`0 < a_1 < \cdots < a_{q(k)}`$ (equivalently, a fixed bound $`a_{q(k)} = h`$) such that for every $`N \in \mathbb{N}`$ there exists a $`k`$-flip sequence $`(a_1, \dots, a_k)`$ with $`a_k > N`$.

Previously known bounds (Mifsud, `arXiv:2401.02315v3`, Theorems 4.1 & 4.4) left an asymptotic gap between $`k/4`$ and $`k/2`$ for $`3 \nmid k`$ (leaving $`q(5) \in \{1, 2\}`$, $`q(7), q(8) \in \{1, 2, 3\}`$, $`q(10), q(11) \in \{2, 3, 4\}`$, etc. open):

```math
\max\left\{1, \left\lceil \frac{k}{4} \right\rceil - 1\right\} \;\le\; q(k) \;<\; \begin{cases} k/3 & \text{if } k \equiv 0 \pmod 3, \\ \lceil k/2 \rceil & \text{otherwise.} \end{cases}
```

## Main Result — Complete Resolution for Every $`k \ge 4`$

We completely resolve BCC Problem 30.17 by proving matching upper and lower bounds for **every integer** $`k \ge 4`$:

```math
q(k) \;=\; \left\lceil \frac{k}{3} \right\rceil - 1 \;=\; \left\lfloor \frac{k - 1}{3} \right\rfloor \qquad \forall k \ge 4.
```

In particular, **$q(5) = 1$**, **$q(7) = 2$**, **$q(8) = 2$**, **$q(10) = 3$**, **$q(11) = 3$**, **$q(12) = 3$**, and every $`k \ge 4`$ is now pinned exactly.

### Key Theorems (Complete Proof in [`PROOF.md`](PROOF.md))

1. **Theorem 1 (Sharpened Upper Bound via Triangle-Cherry Double Counting):** For any finite simple $`(a_1, \dots, a_k)`$-flip graph on $`n \ge 1`$ vertices and any $`1 \le r < k \le 3r`$, putting $`D = \sum_{i=1}^r a_i`$ and $`A_H = \sum_{j=r+1}^k a_j`$, we have
   ```math
   2 A_H \;<\; D(3D + 1) \qquad \left(\text{in particular } A_H < \frac{3D^2 + D}{2} \le 2D^2 < 2D(D+1)\right).
   ```
   Taking $`r = \lceil k/3 \rceil`$ bounds $`a_k`$ whenever $`a_r`$ is fixed, proving $`q(k) \le \lceil k/3 \rceil - 1 = \lfloor (k-1)/3 \rfloor`$ for all $`k \ge 4`$ (and sharpening Caro et al. Theorem 4.1 at $`k = 3`$ from $`a_3 < 2a_1^2`$ to $`a_2 + a_3 < \frac{3}{2}a_1^2 + \frac{1}{2}a_1`$).
2. **Theorem 2 (Matching Lower Bound for All $`3q < k`$):** For every $`k \ge 4`$ and $`1 \le q`$ with $`3q < k`$, setting $`b = 4k^2 + 10`$, $`F = \square_{j=0}^{q-1} F_j`$ ($`F_0 = K_{b+1}`$, $`F_j = K_{b+1-j} \square K_{2j, 2j}`$), $`K = K_{\binom{k-q}{2}, \binom{k-q}{2}}`$, and $`H = K_{\rho, \rho}`$ ($`\rho = (k-q)t + \binom{k-q}{2}`$), the strong-product graph $`G = H \boxtimes (F \square K)`$ is an explicit finite simple $`k`$-flip graph with fixed low degrees $`a_1 < \cdots < a_q`$ and arbitrarily large $`a_k \to \infty`$ as $`t \to \infty`$.

## Pure-Kernel Lean 4 Formal Verification (Zero `sorry`, Zero Mathlib)

The main mathematical theorem — BOTH the sharpened upper bound (`flip_upper_bound_sharp`, `upper_bound_q_le`) AND the explicit finite-graph product construction (`cartesianProd_deg`, `cartesianProd_closedEdges`, `strongProd_deg`, `strongProd_closedEdges`, `bccUnbounded_of_3q_lt`) AND the exact characterization (`bcc30_17_exact_mifsud`, `bcc30_17_exact_bcc`, `q_exact_value`, `q5_eq_1`, `q7_eq_2`, `q8_eq_2`, `q10_eq_3`) — is machine-checked from first principles in [`lean/MifsudFlipCert.lean`](lean/MifsudFlipCert.lean) (Lean 4.37.1, **zero Mathlib imports**, **zero `sorry`**, **zero `native_decide`**, strictly standard axioms `[propext, Classical.choice, Quot.sound]`).

### Scope of Lean 4 Formalization

- **Formally kernel-checked in Lean 4 (`lean/MifsudFlipCert.lean`, zero Mathlib, 75 theorems):** self-contained definitions of finite simple edge-`[k]`-coloured graphs (`ColoredGraph`), colour degrees (`deg`), closed-neighbourhood colour edge counts (`closedEdges`), `k`-flip graphs and sequences (`IsFlipGraph`, `IsFlipSeq`), and both unboundedness formulations (`MifsudUnbounded`, `BCCUnbounded`); the triangle-cherry double-counting upper bound (`two_mul_T_L_eq`, `two_mul_T_H_eq`, `low_cherry_bound`, `flip_upper_bound_sharp`, `not_mifsudUnbounded_of_le_3q`, `upper_bound_q_le`); explicit finite graph constructors (`completeGraph`, `bipartiteFactored`, `cartesianProd`, `strongProd`, `lowFactor`, `lowProd`) with exact degree and closed-neighbourhood formulas proving the matching `3q < k` lower bound (`bccUnbounded_of_3q_lt`); and the exact equivalence `q(k) = (k - 1) / 3` for all `k >= 4` (`bcc30_17_exact_mifsud`, `bcc30_17_exact_bcc`, `q_exact_value`, `q5_eq_1`, `q7_eq_2`, `q8_eq_2`, `q10_eq_3`).
- **Proved in prose / verified computationally outside Lean 4:** correspondence between the Lean predicates (`ColoredGraph`, `IsFlipGraph`, `MifsudUnbounded`, `BCCUnbounded`) and the prose definitions in Mifsud (`arXiv:2401.02315v3`) / BCC 30.17 (`arXiv:2409.07216`), together with the historical literature comparison (Caro et al., Mifsud Theorems 4.1 & 4.4) and human-readable proofs, are presented in [`PROOF.md`](PROOF.md). Independent brute-force and exact-arithmetic sanity checks on concrete graphs (random Cayley and non-vertex-transitive flip graphs, an explicit 720-vertex product graph, and parameter checks for $`4 \le k \le 30`$) are run outside Lean 4 in [`verify/audit_flip_bounds.py`](verify/audit_flip_bounds.py) and [`verify/verify_lower_bound_construction.py`](verify/verify_lower_bound_construction.py).

## Quick Reproduction

```bash
bash verify/replay.sh
```

This runs:
1. [`verify/audit_flip_bounds.py`](verify/audit_flip_bounds.py) — independent verification of triangle-cherry identities and bounds on genuine flip graphs, random Cayley graphs, and non-vertex-transitive graphs.
2. [`verify/verify_lower_bound_construction.py`](verify/verify_lower_bound_construction.py) — brute-force verification of `CPColourLemma` and `SPColourLemma` on an explicit 720-vertex graph plus exact arithmetic check of the $`q = \lfloor (k-1)/3 \rfloor`$ family for $`4 \le k \le 30`$.
3. `lean lean/MifsudFlipCert.lean` — full pure-kernel Lean 4.37.1 verification.

## AI-Assisted Research Disclosure & Acknowledgments

This project was directed by **Pranav Bijwe** using an autonomous multi-agent AI research and verification workflow powered by **Gemini 4 Neon** (orchestration, primary-source auditing, blind skeptical referee verification, triangle-cherry tightening to $`2A_H < D(3D+1)`$, discovery of the matching $`3q < k`$ construction closing all $`k \ge 4`$, and the zero-Mathlib Lean 4 formalization) and **DeepSeek** (discovery of the $`k \le 3r`$ low-edge/high-triangle double-counting upper bound proving $`q(5) = 1`$ and $`q(k) < \lceil k/3 \rceil`$). All proofs and verifiers were independently audited from scratch before publication.

## License

Released under the [MIT License](LICENSE).
