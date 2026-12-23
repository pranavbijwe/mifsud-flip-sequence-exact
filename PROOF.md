# Complete Proof of $`q(k) = \lfloor (k - 1)/3 \rfloor`$ for All $`k \ge 4`$ (BCC Problem 30.17)

**Author:** Pranav Bijwe

## 1. Definitions

Following X. Mifsud, *Flip colouring of graphs II* (`arXiv:2401.02315v3`, revised November 2025) and *Problems from BCC30* (`arXiv:2409.07216`, §30.17):

- Let $`G = (V, E)`$ be a finite simple graph on $`n = |V| \ge 1`$ vertices with an edge-$`[k]`$-colouring $`c : E \to \{1, \dots, k\}`$.
- For $`v \in V`$ and $`j \in [k]`$, let $`\deg_j(v)`$ be the number of colour-$`j`$ edges incident to $`v`$, let $`N(v)`$ be the open neighbourhood of $`v`$, let $`N[v] = N(v) \cup \{v\}`$ be the closed neighbourhood, let $`t_j(v) := |E_j(N(v))|`$, and let $`e_j[v] := |E_j(N[v])| = \deg_j(v) + t_j(v)`$.
- A strictly increasing sequence of positive integers $`0 < a_1 < a_2 < \cdots < a_k`$ is a **$k$-flip sequence** if there exists a finite simple edge-$`[k]`$-coloured graph $`G`$ with $`\deg_j(v) = a_j`$ and $`e_k[v] < e_{k-1}[v] < \cdots < e_1[v]`$ for every $`v \in V`$.
- For $`k \ge 4`$, $`q(k)`$ is the largest integer $`q < k`$ for which there exist fixed integers $`0 < a_1 < \cdots < a_q`$ such that for every $`N \in \mathbb{N}`$ there exists a $`k`$-flip sequence $`(a_1, \dots, a_q, a_{q+1}, \dots, a_k)`$ with $`a_k > N`$. *(By the infinite pigeonhole principle on the finite set of prefixes $`1 \le a_1 < \cdots < a_q = h`$, this is logically equivalent to Mifsud's definition fixing only $`a_q = h`$.)*

---

## 2. Upper Bound: $`q(k) \le \lfloor (k - 1)/3 \rfloor`$ for All $`k \ge 4`$

**Theorem 1.** Let $`G`$ be a finite simple $`(a_1, \dots, a_k)`$-flip graph on $`n \ge 1`$ vertices, and let $`1 \le r < k`$ satisfy $`k \le 3r`$. Put $`L := \{1, \dots, r\}`$, $`H := \{r + 1, \dots, k\}`$,

```math
D := \sum_{i=1}^r a_i, \qquad A_H := \sum_{j=r+1}^k a_j.
```

Then

```math
2 A_H \;<\; D(3D + 1).
```

In particular, $`A_H < \frac{3D^2 + D}{2} \le 2D^2 < 2D(D + 1)`$.

### Proof

Set $`E_i := \sum_{v \in V} e_i[v]`$, $`T_i := \sum_{v \in V} t_i(v)`$, $`E_L := \sum_{i \in L} E_i = n D + T_L`$, and $`E_H := \sum_{j \in H} E_j = n A_H + T_H`$, where $`T_L := \sum_{i \in L} T_i`$ and $`T_H := \sum_{j \in H} T_j`$.

For each $`s \in \{0, 1, 2, 3\}`$, let $`\Delta_s`$ be the number of unordered triangles in $`G`$ containing exactly $`s`$ edges with colours in $`L`$ (and hence $`3 - s`$ edges with colours in $`H`$). Counting triangle-vertex incidences by the colour of the edge opposite the vertex yields the exact identities

```math
T_L = 3\Delta_3 + 2\Delta_2 + \Delta_1, \qquad T_H = \Delta_2 + 2\Delta_1 + 3\Delta_0.
```

Every vertex $`v \in V`$ has exactly $`D`$ incident $`L`$-edges, so $`G`$ contains at most $`n \binom{D}{2}`$ unordered pairs of $`L`$-edges sharing a vertex (cherries of $`L`$-edges). Each $`\Delta_3`$-triangle contains $`3`$ such $`L`$-cherries, and each $`\Delta_2`$-triangle contains $`1`$ such $`L`$-cherry, so

```math
3\Delta_3 + \Delta_2 \;\le\; n\binom{D}{2} = \frac{n D(D - 1)}{2}.
```

Therefore,

```math
2 T_L - T_H = 6\Delta_3 + 3\Delta_2 - 3\Delta_0 \;\le\; 3(3\Delta_3 + \Delta_2) \;\le\; \frac{3}{2} n D(D - 1).
```

*(Note also the even simpler 2-line bound $`T_H \ge 2(E_L - n D^2)`$ from counting $`L`$-edges induced by $`N_H(v)`$, which already gives $`A_H < 2D^2`$ and the same consequence for $`q(k)`$.)*

Now use the flip inequalities: for every $`v \in V`$, $`e_j[v] < e_r[v]`$ for all $`j \in H`$ and $`e_i[v] \ge e_r[v]`$ for all $`i \in L`$. Since $`n \ge 1`$ and $`k - r \ge 1`$, summing over $`v \in V`$ gives

```math
E_H \;<\; (k - r) E_r \;\le\; 2r E_r \;\le\; 2 E_L,
```

where we used $`k \le 3r \implies k - r \le 2r`$. Substituting $`E_H = n A_H + T_H`$ and $`E_L = n D + T_L`$ yields

```math
n A_H \;<\; 2n D + (2 T_L - T_H) \;\le\; 2n D + \frac{3}{2} n D(D - 1) = \frac{n D(3D + 1)}{2}.
```

Dividing by $`n \ge 1`$ gives $`2 A_H < D(3D + 1)`$. $`\square`$

**Corollary 1.** For every integer $`k \ge 4`$, $`q(k) \le \lceil k/3 \rceil - 1 = \lfloor (k - 1)/3 \rfloor`$.

*Proof.* Set $`r := \lceil k/3 \rceil`$. Since $`k \ge 4`$, $`1 \le r < k \le 3r`$. If $`q(k) \ge r`$, then there exists a bound $`h`$ such that $`a_r \le h`$ (hence $`D = \sum_{i=1}^r a_i \le r h`$) admits $`k`$-flip sequences with arbitrarily large $`a_k`$. By Theorem 1, $`a_k \le A_H < \frac{1}{2} D(3D + 1) \le \frac{1}{2} rh(3rh + 1)`$, a contradiction. $`\square`$

---

## 3. Matching Lower Bound: $`q(k) \ge \lfloor (k - 1)/3 \rfloor`$ for All $`k \ge 4`$

**Theorem 2.** Let $`k \ge 4`$ and $`1 \le q`$ satisfy $`3q < k`$. Then there exist fixed integers $`0 < a_1 < \cdots < a_q`$ such that for every $`N \in \mathbb{N}`$ there is a $`k`$-flip sequence $`(a_1, \dots, a_q, a_{q+1}, \dots, a_k)`$ with $`a_k > N`$. Consequently, $`q(k) \ge \lfloor (k - 1)/3 \rfloor`$.

### Proof

Write $`m := k - q`$; the hypothesis $`3q < k`$ is equivalent to $`m \ge 2q + 1`$. We assemble $`G = H \boxtimes (F \square K)`$ using two standard edge-coloured graph product identities (both proved from first principles in [`lean/MifsudFlipCert.lean`](lean/MifsudFlipCert.lean)):

1. **Cartesian product (`CPColourLemma`):** If $`G_1, G_2`$ are vertex-regular edge-coloured graphs using disjoint colour sets, then in $`G_1 \square G_2`$ every vertex $`(u, v)`$ has the exact same per-colour degree and closed-neighbourhood edge count as in the factor owning that colour.
2. **Strong product (`SPColourLemma`, Mifsud Lemma 2.1):** For edge-$`[k]`$-coloured graphs $`G_1, G_2`$, define $`G_1 \boxtimes G_2`$ on $`V(G_1) \times V(G_2)`$ by colouring an intra-fibre edge $`((u_1, u_2), (u_1, v_2))`$ with $`c_{G_2}(u_2, v_2)`$, and colouring every inter-fibre edge $`((u_1, u_2), (v_1, v_2))`$ (where $`u_1 v_1 \in E(G_1)`$ and either $`u_2 = v_2`$ or $`u_2 v_2 \in E(G_2)`$) with $`c_{G_1}(u_1, v_1)`$. Then for every vertex $`(v_1, v_2)`$ and every colour $`c \in [k]`$ (proved directly in `strongProd_deg` and `strongProd_closedEdges` in [`lean/MifsudFlipCert.lean`](lean/MifsudFlipCert.lean)):
   ```math
   \deg_c^{G_1 \boxtimes G_2}(v_1, v_2) = \deg_c^{G_2}(v_2) + \deg_c^{G_1}(v_1)\bigl(1 + d_{G_2}(v_2)\bigr),
   ```
   ```math
   e_c^{G_1 \boxtimes G_2}[(v_1, v_2)] = e_c^{G_2}[v_2]\bigl(1 + d_{G_1}(v_1)\bigr) + e_c^{G_1}[v_1]\left(1 + d_{G_2}(v_2) + 2\sum_{i=1}^k e_i^{G_2}[v_2]\right).
   ```

### Exact Construction Mechanized in `lean/MifsudFlipCert.lean`

Fix $`b := 4k^2 + 10`$.

1. **Low-colour factor $`F`$ (colours $`1, \dots, q`$):** Define $`F := \square_{j=0}^{q-1} F_j`$, where:
   - $`F_0 := K_{b+1}`$ (monochromatic colour $`1`$): degree $`a_1 = b`$, closed-neighbourhood count $`D_1 = \binom{b+1}{2} = \frac{b(b+1)}{2}`$;
   - For $`1 \le j \le q - 1`$, $`F_j := K_{b+1-j} \square K_{2j, 2j}`$ (monochromatic colour $`j + 1`$): degree $`a_{j+1} = b + j`$, closed-neighbourhood count $`D_{j+1} = \binom{b+1-j}{2} + 2j`$.
   Notice $`0 < a_1 < a_2 < \cdots < a_q`$ and $`D_1 > D_2 > \cdots > D_q`$, with $`a_j = \Theta(b)`$ and $`D_j = \frac{1}{2}b^2 - O(b)`$.

2. **High-colour base factor $`K`$ (colours $`q+1, \dots, k`$):** Take $`K := K_{M, M}`$ where $`M = \binom{m}{2}`$, edge-coloured via cyclic 1-factorization so each high colour $`q + s`$ ($`1 \le s \le m`$) has degree $`m - s`$ (and since $`K`$ is triangle-free, $`e^K_{q+s}[w] = m - s`$). Put $`G_2 := F \square K`$, whose total degree is $`\mu := \sum_{i=1}^q a_i + M`$.

3. **Arbitrarily large outer factor $`G_1 := H = K_{\rho, \rho}`$ (high colours $`q+1, \dots, k`$ only):** For any $`t \ge 1`$, put $`\rho := m t + \binom{m}{2}`$ and partition the $`\rho`$ perfect matchings of $`K_{\rho, \rho}`$ among the $`m`$ high colours so colour $`q + s`$ receives $`r_s := t + (s - 1)`$ matchings (hence $`0 < r_1 < \cdots < r_m`$, $`\sum_{s=1}^m r_s = \rho`$, and $`e^H_{q+s}[h] = r_s`$ since $`H`$ is triangle-free; while $`\deg^H_i = e^H_i = 0`$ for all low colours $`i \le q`$).

4. **Final graph $`G := H \boxtimes (F \square K)`$:** By `SPColourLemma`:
   - Every low colour $`i \in \{1, \dots, q\}`$ has fixed degree $`a_i = \deg^F_i`$ (completely independent of $`t`$) and closed-neighbourhood count $`e^G_i[v] = D_i (1 + \rho)`$.
   - Every high colour $`q + s`$ ($`1 \le s \le m`$) has degree $`(m - s) + r_s(1 + \mu) \to \infty`$ as $`t \to \infty`$ (strictly increasing in $`s`$ for large $`t`$), and closed-neighbourhood count
     ```math
     e^G_{q+s}[v] = (m - s)(1 + \rho) + r_s\left(1 + \mu + 2\sum_{i=1}^q D_i + 2M\right).
     ```
   - Choosing $`t`$ large makes $`e^G_k < \cdots < e^G_{q+1}`$ automatically, while the critical boundary inequality $`e^G_q[v] > e^G_{q+1}[v]`$ (as $`t \to \infty`$, where $`1 + \rho = m t + O(1)`$ and $`r_1 = t`$) holds as soon as the coefficient of $`t`$ is strictly positive:
     ```math
     \bigl(D_q - (m - 1)\bigr) m \;>\; 1 + \mu + 2\sum_{i=1}^q D_i + 2M.
     ```
   - Since $`D_i = \frac{1}{2} b^2 - O(b)`$ and $`\mu = O(b)`$, the left-hand side grows as $`\frac{m}{2} b^2 - O(b)`$ while the right-hand side grows as $`q b^2 + O(b)`$. Their difference is
     ```math
     \frac{m - 2q}{2} b^2 - O_{k,q}(b) \;=\; \frac{k - 3q}{2} b^2 - O_{k,q}(b) \;>\; 0
     ```
     for $`b = 4k^2 + 10`$ whenever **$3q < k$**!

Combining Corollary 1 and Theorem 2 yields **$q(k) = \lceil k/3 \rceil - 1 = \lfloor (k - 1)/3 \rfloor$** for every integer $`k \ge 4`$. $`\square`$
