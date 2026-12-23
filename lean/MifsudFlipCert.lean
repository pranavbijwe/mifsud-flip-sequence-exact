/-!
# Formal Verification of BCC 30.17 (Mifsud, Flip Colouring of Graphs II)

Pure-kernel Lean 4.37.1 formalization (zero Mathlib, zero `sorry`, zero `native_decide`,
zero custom axioms) proving:

1. **Theorem 1 (Sharpened Upper Bound):**
   For any finite simple `(a₁, ..., aₖ)`-flip graph on `n ≥ 1` vertices and any `1 ≤ r < k ≤ 3r`,
   setting `D = ∑_{i < r} a_i` and `A_H = ∑_{j ≥ r} a_j`, we have:
   - `2 * A_H < D * (3 * D + 1)`
   - `A_H < 2 * D * D`
   - `A_H < 2 * D * (D + 1)` (the bound in `PROOF_Q5.md`)
   Hence `q(k) ≤ (k - 1) / 3 = ⌈k/3⌉ - 1` for all `k ≥ 4`, and in particular `q(5) < 2`.

2. **Theorem 2 (Matching Lower Bound — Complete Resolution of BCC 30.17 for ALL `k ≥ 4`):**
   For every `k ≥ 4` and every `1 ≤ q` with `3 * q < k`, there exist fixed positive integers
   `p₁ < ... < p_q` such that for every `N : Nat`, there exists a finite simple `k`-flip graph
   realising `(p₁, ..., p_q, a_{q+1}, ..., a_k)` with `a_k > N`.
   Hence `q(k) ≥ (k - 1) / 3` for all `k ≥ 4`.

3. **Main Theorem (`bcc30_17_exact`):**
   For all `k ≥ 4` and all `q : Nat`:
   `MifsudUnbounded k q ↔ 1 ≤ q ∧ q ≤ (k - 1) / 3`
   `BCCUnbounded k q ↔ 1 ≤ q ∧ q ≤ (k - 1) / 3`
   Pinning `q(k) = (k - 1) / 3 = ⌈k/3⌉ - 1` for EVERY `k ≥ 4`
   (including `q(5) = 1`, `q(7) = 2`, `q(8) = 2`, `q(10) = 3`, ...).
-/

namespace MifsudFlip

/-! ## Section 1: Pure-Kernel Finite Summation Infrastructure -/

def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

def countFin (n : Nat) (p : Fin n → Bool) : Nat :=
  sumFin n (fun i => if p i then 1 else 0)

theorem sumFin_zero (f : Fin 0 → Nat) : sumFin 0 f = 0 := rfl

theorem sumFin_succ (n : Nat) (f : Fin (n + 1) → Nat) :
    sumFin (n + 1) f = sumFin n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩ := rfl

theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin_succ, h]

theorem sumFin_zero_fn (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFin_succ, ih]

theorem sumFin_eq_zero {n : Nat} {f : Fin n → Nat} (h : ∀ i, f i = 0) :
    sumFin n f = 0 := by
  rw [sumFin_congr h, sumFin_zero_fn]

theorem sumFin_const (n c : Nat) : sumFin n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumFin_zero]
  | succ n ih =>
    simp only [sumFin_succ, ih, Nat.succ_mul]

theorem sumFin_add (n : Nat) (f g : Fin n → Nat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin_succ, ih]
    omega

theorem sumFin_mul_left (n c : Nat) (f : Fin n → Nat) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin_zero]
  | succ n ih =>
    simp only [sumFin_succ, ih, Nat.mul_add]

theorem sumFin_mul_right (n c : Nat) (f : Fin n → Nat) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin_zero]
  | succ n ih =>
    simp only [sumFin_succ, ih, Nat.add_mul]

theorem sumFin_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumFin_succ]
    exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h ⟨n, Nat.lt_succ_self n⟩)

theorem sumFin_lt {n : Nat} (hn : 0 < n) {f g : Fin n → Nat} (h : ∀ i, f i < g i) :
    sumFin n f < sumFin n g := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [sumFin_succ]
    have h1 : sumFin m (fun i => f i.castSucc) ≤ sumFin m (fun i => g i.castSucc) :=
      sumFin_le (fun i => Nat.le_of_lt (h i.castSucc))
    have h2 : f ⟨m, Nat.lt_succ_self m⟩ < g ⟨m, Nat.lt_succ_self m⟩ :=
      h ⟨m, Nat.lt_succ_self m⟩
    omega

theorem sumFin_swap (n m : Nat) (f : Fin n → Fin m → Nat) :
    sumFin n (fun i => sumFin m (fun j => f i j)) =
    sumFin m (fun j => sumFin n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [sumFin_zero]
    symm
    exact sumFin_zero_fn m
  | succ n ih =>
    simp only [sumFin_succ, ih]
    rw [← sumFin_add]

theorem sumFin_ite_eq {n : Nat} (a : Fin n) (f : Fin n → Nat) :
    sumFin n (fun i => if i = a then f i else 0) = f a := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    simp only [sumFin_succ]
    by_cases h : a.val = n
    · have ha : a = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext h
      subst ha
      have h0 : sumFin n (fun i : Fin n => if i.castSucc = ⟨n, Nat.lt_succ_self n⟩ then f i.castSucc else 0) = 0 := by
        apply sumFin_eq_zero
        intro i
        have hne : i.castSucc ≠ ⟨n, Nat.lt_succ_self n⟩ := by
          intro heq
          have hv : i.castSucc.val = n := congrArg Fin.val heq
          simp only [Fin.val_castSucc] at hv
          omega
        simp [hne]
      rw [h0]
      simp
    · have hlt : a.val < n := by omega
      let a' : Fin n := ⟨a.val, hlt⟩
      have ha : a = a'.castSucc := Fin.ext rfl
      rw [ha]
      have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ a'.castSucc := by
        intro heq
        have hv : n = a'.castSucc.val := congrArg Fin.val heq
        simp only [Fin.val_castSucc] at hv
        omega
      simp only [hne, ↓reduceIte, Nat.add_zero]
      have hcongr : sumFin n (fun i : Fin n => if i.castSucc = a'.castSucc then f i.castSucc else 0) =
                    sumFin n (fun i : Fin n => if i = a' then f i.castSucc else 0) := by
        apply sumFin_congr
        intro i
        by_cases hi : i = a'
        · simp only [hi, ↓reduceIte]
        · have hi' : i.castSucc ≠ a'.castSucc := by
            intro heq
            have hv : i.castSucc.val = a'.castSucc.val := congrArg Fin.val heq
            simp only [Fin.val_castSucc] at hv
            exact hi (Fin.ext hv)
          simp only [hi, hi', ↓reduceIte]
      rw [hcongr]
      exact ih a' (fun i => f i.castSucc)

theorem sumFin_bij {n m : Nat} (e : Fin n → Fin m) (eInv : Fin m → Fin n)
    (hL : ∀ i, eInv (e i) = i) (hR : ∀ j, e (eInv j) = j) (f : Fin m → Nat) :
    sumFin n (fun i => f (e i)) = sumFin m f := by
  have h1 : sumFin n (fun i => f (e i)) =
            sumFin n (fun i => sumFin m (fun j => if j = e i then f j else 0)) := by
    apply sumFin_congr
    intro i
    exact (sumFin_ite_eq (e i) f).symm
  rw [h1, sumFin_swap]
  apply sumFin_congr
  intro j
  have h2 : sumFin n (fun i => if j = e i then f j else 0) =
            sumFin n (fun i => if i = eInv j then f j else 0) := by
    apply sumFin_congr
    intro i
    by_cases hje : j = e i
    · have hie : i = eInv j := by rw [hje, hL]
      split
      · rfl
      · contradiction
    · have hie : i ≠ eInv j := by
        intro heq
        apply hje
        rw [heq, hR]
      split
      · contradiction
      · rfl
  rw [h2]
  exact sumFin_ite_eq (eInv j) (fun _ => f j)

theorem sumFin_split (a b : Nat) (g : Fin (a + b) → Nat) :
    sumFin (a + b) g =
    sumFin a (fun i => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) +
    sumFin b (fun j => g ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, sumFin_zero]
    exact sumFin_congr (fun i => congrArg g (Fin.ext rfl))
  | succ b ihb =>
    change sumFin ((a + b) + 1) g = _
    rw [sumFin_succ (a + b) g, sumFin_succ b]
    rw [ihb (fun i => g i.castSucc)]
    have h1 : sumFin a (fun i => g (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩ : Fin (a + b)).castSucc) =
              sumFin a (fun i => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a (b + 1))⟩) :=
      sumFin_congr (fun i => congrArg g (Fin.ext rfl))
    have h2 : sumFin b (fun j => g (⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩ : Fin (a + b)).castSucc) =
              sumFin b (fun j => g ⟨a + j.castSucc.val, Nat.add_lt_add_left j.castSucc.isLt a⟩) :=
      sumFin_congr (fun j => congrArg g (Fin.ext rfl))
    have h3 : g ⟨a + b, Nat.lt_succ_self (a + b)⟩ = g ⟨a + (⟨b, Nat.lt_succ_self b⟩ : Fin (b + 1)).val, Nat.add_lt_add_left (Nat.lt_succ_self b) a⟩ :=
      congrArg g (Fin.ext rfl)
    rw [h1, h2, h3]
    omega

theorem div_lt_of_lt_mul_right {p n m : Nat} (h : p < n * m) : p / m < n :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm n m ▸ h)

theorem sumFin_prod (n m : Nat) (hm : 0 < m) (f : Fin n → Fin m → Nat) :
    sumFin (n * m) (fun p =>
      f ⟨p.val / m, div_lt_of_lt_mul_right p.isLt⟩
        ⟨p.val % m, Nat.mod_lt _ hm⟩) =
    sumFin n (fun i => sumFin m (fun j => f i j)) := by
  induction n with
  | zero =>
    rw [sumFin_zero]
    apply sumFin_eq_zero; intro p
    exact absurd p.isLt (by simp)
  | succ n ih =>
    have heq : (n + 1) * m = n * m + m := Nat.succ_mul n m
    let g : Fin (n * m + m) → Nat := fun p =>
      f ⟨p.val / m, div_lt_of_lt_mul_right (heq.symm ▸ p.isLt)⟩
        ⟨p.val % m, Nat.mod_lt _ hm⟩
    have hcast : sumFin ((n + 1) * m) (fun p =>
        f ⟨p.val / m, div_lt_of_lt_mul_right p.isLt⟩
          ⟨p.val % m, Nat.mod_lt _ hm⟩) =
        sumFin (n * m + m) g := by
      have hbij := sumFin_bij
        (e := fun p : Fin ((n + 1) * m) => (⟨p.val, heq ▸ p.isLt⟩ : Fin (n * m + m)))
        (eInv := fun p : Fin (n * m + m) => (⟨p.val, heq.symm ▸ p.isLt⟩ : Fin ((n + 1) * m)))
        (fun i => Fin.ext rfl) (fun j => Fin.ext rfl) g
      exact hbij
    rw [hcast, sumFin_split (n * m) m g, sumFin_succ]
    congr 1
    · rw [← ih (fun i j => f i.castSucc j)]
      apply sumFin_congr; intro p
      simp only [g]
      congr 1
    · apply sumFin_congr; intro j
      have hdiv : (n * m + j.val) / m = n := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm]
        have hj : j.val / m = 0 := Nat.div_eq_of_lt j.isLt
        omega
      have hmod : (n * m + j.val) % m = j.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      simp only [g]
      have h1 : (⟨(n * m + j.val) / m, div_lt_of_lt_mul_right (heq.symm ▸ Nat.add_lt_add_left j.isLt (n * m))⟩ : Fin (n + 1)) =
                ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hdiv
      have h2 : (⟨(n * m + j.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = j := Fin.ext hmod
      rw [h1, h2]

theorem sumFin_prod_congr {n m : Nat} (hm : 0 < m) (g : Fin (n * m) → Nat) (f : Fin n → Fin m → Nat)
    (h : ∀ p : Fin (n * m), g p = f ⟨p.val / m, div_lt_of_lt_mul_right p.isLt⟩ ⟨p.val % m, Nat.mod_lt _ hm⟩) :
    sumFin (n * m) g = sumFin n (fun i => sumFin m (fun j => f i j)) := by
  rw [sumFin_congr h]
  exact sumFin_prod n m hm f

theorem mul_pred_even (m : Nat) : m * (m - 1) % 2 = 0 := by
  induction m with
  | zero => simp
  | succ d ih =>
    simp only [Nat.add_sub_cancel]
    have h : (d + 1) * d = d * (d - 1) + 2 * d := by
      cases d with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_succ, Nat.two_mul, Nat.add_mul, Nat.one_mul]
        omega
    omega

theorem succ_mul_even (x : Nat) : (x + 1) * x % 2 = 0 := by
  simpa using mul_pred_even (x + 1)

theorem countFin_and_ne_diag (n : Nat) (p : Fin n → Bool) :
    sumFin n (fun x => sumFin n (fun y => if p x && p y && decide (x ≠ y) then 1 else 0)) =
    countFin n p * (countFin n p - 1) := by
  have h1 : sumFin n (fun x => sumFin n (fun y => if p x && p y then 1 else 0)) =
            countFin n p * countFin n p := by
    have hinner : ∀ x : Fin n,
        sumFin n (fun y => if p x && p y then 1 else 0) =
        (if p x then 1 else 0) * countFin n p := by
      intro x
      cases hpx : p x
      · simp [sumFin_zero_fn]
      · simp [countFin]
    rw [sumFin_congr hinner, sumFin_mul_right]
    rfl
  have h2 : sumFin n (fun x => sumFin n (fun y => if p x && p y then 1 else 0)) =
            sumFin n (fun x => sumFin n (fun y => if p x && p y && decide (x ≠ y) then 1 else 0)) +
            countFin n p := by
    have hstep : ∀ x : Fin n,
        sumFin n (fun y => if p x && p y then 1 else 0) =
        sumFin n (fun y => if p x && p y && decide (x ≠ y) then 1 else 0) +
        (if p x then 1 else 0) := by
      intro x
      have hdiag : (if p x then 1 else 0) =
                   sumFin n (fun y => if y = x then (if p x then 1 else 0) else 0) :=
        (sumFin_ite_eq x (fun _ => if p x then 1 else 0)).symm
      rw [hdiag, ← sumFin_add]
      apply sumFin_congr
      intro y
      by_cases hyx : y = x
      · subst hyx; cases p y <;> simp
      · have hxy : x ≠ y := fun h => hyx h.symm
        cases p x <;> cases p y <;> simp [hyx, hxy]
    rw [sumFin_congr hstep, sumFin_add]
    rfl
  have hmul : countFin n p * countFin n p = countFin n p * (countFin n p - 1) + countFin n p := by
    cases h : countFin n p with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.mul_succ]
  omega

/-! ## Section 2: Finite Simple Edge-Coloured Graphs & Flip Graphs -/

structure ColoredGraph (n k : Nat) where
  edge : Fin n → Fin n → Option (Fin k)
  irrefl : ∀ v, edge v v = none
  symm : ∀ u v, edge u v = edge v u

namespace ColoredGraph

def adj {n k : Nat} (G : ColoredGraph n k) (u v : Fin n) : Bool :=
  (G.edge u v).isSome

theorem adj_irrefl {n k : Nat} (G : ColoredGraph n k) (v : Fin n) : G.adj v v = false := by
  simp [adj, G.irrefl]

theorem adj_symm {n k : Nat} (G : ColoredGraph n k) (u v : Fin n) : G.adj u v = G.adj v u := by
  simp [adj, G.symm]

theorem ne_of_edge_some {n k : Nat} (G : ColoredGraph n k) {u v : Fin n} {c : Fin k}
    (h : G.edge u v = some c) : u ≠ v := by
  intro heq
  subst heq
  rw [G.irrefl] at h
  cases h

theorem ne_of_adj {n k : Nat} (G : ColoredGraph n k) {u v : Fin n}
    (h : G.adj u v = true) : u ≠ v := by
  intro heq
  subst heq
  rw [G.adj_irrefl] at h
  cases h

def deg {n k : Nat} (G : ColoredGraph n k) (v : Fin n) (c : Fin k) : Nat :=
  countFin n (fun u => G.edge v u == some c)

def closedEdges {n k : Nat} (G : ColoredGraph n k) (v : Fin n) (c : Fin k) : Nat :=
  sumFin n (fun x => sumFin n (fun y =>
    if decide (x.val < y.val) && (x == v || G.adj v x) && (y == v || G.adj v y) && (G.edge x y == some c)
    then 1 else 0))

def openEdges {n k : Nat} (G : ColoredGraph n k) (v : Fin n) (c : Fin k) : Nat :=
  sumFin n (fun x => sumFin n (fun y =>
    if decide (x.val < y.val) && G.adj v x && G.adj v y && (G.edge x y == some c)
    then 1 else 0))

def openEdges2 {n k : Nat} (G : ColoredGraph n k) (v : Fin n) (c : Fin k) : Nat :=
  sumFin n (fun x => sumFin n (fun y =>
    if G.adj v x && G.adj v y && (G.edge x y == some c)
    then 1 else 0))

theorem openEdges2_eq_two_mul {n k : Nat} (G : ColoredGraph n k) (v : Fin n) (c : Fin k) :
    G.openEdges2 v c = 2 * G.openEdges v c := by
  have hgt : sumFin n (fun x => sumFin n (fun y =>
      if decide (y.val < x.val) && G.adj v x && G.adj v y && (G.edge x y == some c) then 1 else 0)) =
      G.openEdges v c := by
    rw [sumFin_swap]
    apply sumFin_congr; intro y
    apply sumFin_congr; intro x
    rw [G.symm x y]
    cases decide (y.val < x.val) <;> cases G.adj v x <;> cases G.adj v y <;> cases (G.edge y x == some c) <;> rfl
  have hsplit : G.openEdges2 v c =
      G.openEdges v c +
      sumFin n (fun x => sumFin n (fun y =>
        if decide (y.val < x.val) && G.adj v x && G.adj v y && (G.edge x y == some c) then 1 else 0)) := by
    simp only [openEdges2, openEdges]
    rw [← sumFin_add]
    apply sumFin_congr; intro x
    rw [← sumFin_add]
    apply sumFin_congr; intro y
    by_cases hxy : G.edge x y = some c
    · have hne : x ≠ y := G.ne_of_edge_some hxy
      have hne_val : x.val ≠ y.val := fun h => hne (Fin.ext h)
      rw [hxy]
      by_cases hlt : x.val < y.val
      · have hngt : ¬(y.val < x.val) := by omega
        cases G.adj v x <;> cases G.adj v y <;> simp [hlt, hngt]
      · have hgt' : y.val < x.val := by omega
        cases G.adj v x <;> cases G.adj v y <;> simp [hlt, hgt']
    · have hbeq : (G.edge x y == some c) = false := beq_false_of_ne hxy
      simp [hbeq]
  rw [hsplit, hgt]
  omega

theorem closedEdges_eq_deg_add_openEdges {n k : Nat} (G : ColoredGraph n k) (v : Fin n) (c : Fin k) :
    G.closedEdges v c = G.deg v c + G.openEdges v c := by
  have hdeg : G.deg v c =
      sumFin n (fun x => sumFin n (fun y =>
        if decide (x.val < y.val) && (x == v) && (G.edge x y == some c) then 1 else 0)) +
      sumFin n (fun x => sumFin n (fun y =>
        if decide (x.val < y.val) && (y == v) && (G.edge x y == some c) then 1 else 0)) := by
    have hpart1 : sumFin n (fun x => sumFin n (fun y =>
        if decide (x.val < y.val) && (x == v) && (G.edge x y == some c) then 1 else 0)) =
        sumFin n (fun y => if decide (v.val < y.val) && (G.edge v y == some c) then 1 else 0) := by
      rw [sumFin_swap]
      apply sumFin_congr; intro y
      have hcongr : sumFin n (fun x => if decide (x.val < y.val) && (x == v) && (G.edge x y == some c) then 1 else 0) =
                    sumFin n (fun x => if x = v then (if decide (v.val < y.val) && (G.edge v y == some c) then 1 else 0) else 0) := by
        apply sumFin_congr; intro x
        by_cases hxv : x = v
        · subst hxv; simp
        · have hb : (x == v) = false := beq_false_of_ne hxv
          simp [hxv, hb]
      rw [hcongr]
      exact sumFin_ite_eq v (fun _ => if decide (v.val < y.val) && (G.edge v y == some c) then 1 else 0)
    have hpart2 : sumFin n (fun x => sumFin n (fun y =>
        if decide (x.val < y.val) && (y == v) && (G.edge x y == some c) then 1 else 0)) =
        sumFin n (fun x => if decide (x.val < v.val) && (G.edge v x == some c) then 1 else 0) := by
      apply sumFin_congr; intro x
      have hcongr : sumFin n (fun y => if decide (x.val < y.val) && (y == v) && (G.edge x y == some c) then 1 else 0) =
                    sumFin n (fun y => if y = v then (if decide (x.val < v.val) && (G.edge v x == some c) then 1 else 0) else 0) := by
        apply sumFin_congr; intro y
        by_cases hyv : y = v
        · subst hyv; rw [G.symm x y]; simp
        · have hb : (y == v) = false := beq_false_of_ne hyv
          simp [hyv, hb]
      rw [hcongr]
      exact sumFin_ite_eq v (fun _ => if decide (x.val < v.val) && (G.edge v x == some c) then 1 else 0)
    rw [hpart1, hpart2, ← sumFin_add]
    simp only [deg, countFin]
    apply sumFin_congr; intro u
    by_cases hvu : G.edge v u = some c
    · have hne : v ≠ u := G.ne_of_edge_some hvu
      have hne_val : v.val ≠ u.val := fun h => hne (Fin.ext h)
      by_cases hlt : v.val < u.val
      · have hngt : ¬(u.val < v.val) := by omega
        simp [hvu, hlt, hngt]
      · have hgt : u.val < v.val := by omega
        simp [hvu, hlt, hgt]
    · have hbeq : (G.edge v u == some c) = false := beq_false_of_ne hvu
      simp [hbeq]
  rw [hdeg]
  simp only [closedEdges, openEdges]
  rw [← sumFin_add, ← sumFin_add]
  apply sumFin_congr; intro x
  rw [← sumFin_add, ← sumFin_add]
  apply sumFin_congr; intro y
  by_cases hlt : x.val < y.val
  · by_cases hxy : G.edge x y = some c
    · by_cases hxv : x = v
      · subst hxv
        have hyv : y ≠ x := fun h => by subst h; omega
        have hyv_b : (y == x) = false := beq_false_of_ne hyv
        have hadj_xy : G.adj x y = true := by simp [adj, hxy]
        have hadj_xx : G.adj x x = false := G.adj_irrefl x
        simp [hlt, hxy, hyv_b, hadj_xy, hadj_xx]
      · have hxv_b : (x == v) = false := beq_false_of_ne hxv
        by_cases hyv : y = v
        · subst hyv
          have hadj_yx : G.adj y x = true := by rw [G.adj_symm]; simp [adj, hxy]
          have hadj_yy : G.adj y y = false := G.adj_irrefl y
          simp [hlt, hxy, hxv_b, hadj_yx, hadj_yy]
        · have hyv_b : (y == v) = false := beq_false_of_ne hyv
          cases G.adj v x <;> cases G.adj v y <;> simp [hlt, hxy, hxv_b, hyv_b]
    · have hbeq : (G.edge x y == some c) = false := beq_false_of_ne hxy
      simp [hlt, hbeq]
  · simp [hlt]

end ColoredGraph

/-! ## Section 3: Flip Graphs & Theorem 1 (Sharpened Upper Bound) -/

structure IsFlipGraph {n k : Nat} (G : ColoredGraph n k) (a : Fin k → Nat) : Prop where
  nonempty : 0 < n
  pos : ∀ c, 0 < a c
  deg_eq : ∀ v c, G.deg v c = a c
  deg_inc : ∀ (c₁ c₂ : Fin k), c₁.val < c₂.val → a c₁ < a c₂
  nbhd_dec : ∀ v (c₁ c₂ : Fin k), c₁.val < c₂.val → G.closedEdges v c₂ < G.closedEdges v c₁

def IsFlipSeq (k : Nat) (a : Fin k → Nat) : Prop :=
  ∃ (n : Nat) (G : ColoredGraph n k), IsFlipGraph G a

/-- Colour predicate for the low block `L = {0, ..., r - 1}`. -/
def isLowEdge {n k : Nat} (G : ColoredGraph n k) (r : Nat) (u v : Fin n) : Bool :=
  match G.edge u v with
  | none => false
  | some c => decide (c.val < r)

/-- Colour predicate for the high block `H = {r, ..., k - 1}`. -/
def isHighEdge {n k : Nat} (G : ColoredGraph n k) (r : Nat) (u v : Fin n) : Bool :=
  match G.edge u v with
  | none => false
  | some c => decide (r ≤ c.val)

theorem isLowEdge_symm {n k : Nat} (G : ColoredGraph n k) (r : Nat) (u v : Fin n) :
    isLowEdge G r u v = isLowEdge G r v u := by
  simp [isLowEdge, G.symm]

theorem isHighEdge_symm {n k : Nat} (G : ColoredGraph n k) (r : Nat) (u v : Fin n) :
    isHighEdge G r u v = isHighEdge G r v u := by
  simp [isHighEdge, G.symm]

theorem edge_low_or_high {n k : Nat} (G : ColoredGraph n k) (r : Nat) (u v : Fin n) :
    (G.adj u v = true → (isLowEdge G r u v = true ∧ isHighEdge G r u v = false) ∨
                        (isLowEdge G r u v = false ∧ isHighEdge G r u v = true)) ∧
    (G.adj u v = false → isLowEdge G r u v = false ∧ isHighEdge G r u v = false) := by
  unfold ColoredGraph.adj isLowEdge isHighEdge
  cases G.edge u v with
  | none => simp
  | some c =>
    constructor
    · intro _
      by_cases h : c.val < r
      · left; exact ⟨by simp [h], by simp [show ¬(r ≤ c.val) by omega]⟩
      · right; exact ⟨by simp [h], by simp [show r ≤ c.val by omega]⟩
    · intro h; cases h

theorem sum_low_indicator {k : Nat} (r : Nat) (hr : r ≤ k) (e : Option (Fin k)) :
    sumFin r (fun i => if e == some ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩ then 1 else 0) =
    match e with
    | none => 0
    | some c => if decide (c.val < r) then 1 else 0 := by
  cases e with
  | none =>
    apply sumFin_eq_zero; intro i; rfl
  | some c =>
    by_cases hc : c.val < r
    · simp only [hc, decide_true, ↓reduceIte]
      let c' : Fin r := ⟨c.val, hc⟩
      have hcongr : sumFin r (fun i : Fin r => if (some c == some ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩) then 1 else 0) =
                    sumFin r (fun i : Fin r => if i = c' then 1 else 0) := by
        apply sumFin_congr; intro i
        by_cases hi : i = c'
        · subst hi
          have h1 : (⟨c'.val, Nat.lt_of_lt_of_le c'.isLt hr⟩ : Fin k) = c := Fin.ext rfl
          simp only [h1, beq_self_eq_true, ↓reduceIte]
        · have hne : some c ≠ some (⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩ : Fin k) := by
            intro heq
            have hv : c.val = i.val := congrArg Fin.val (Option.some.inj heq)
            exact hi (Fin.ext hv.symm)
          simp only [beq_false_of_ne hne, hi, Bool.false_eq_true, ↓reduceIte]
      rw [hcongr]
      exact sumFin_ite_eq c' (fun _ => 1)
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
      apply sumFin_eq_zero; intro i
      have hne : some c ≠ some (⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩ : Fin k) := by
        intro heq
        have hv : c.val = i.val := congrArg Fin.val (Option.some.inj heq)
        omega
      rw [beq_false_of_ne hne]; rfl

theorem sum_high_indicator {k : Nat} (r : Nat) (hr : r ≤ k) (e : Option (Fin k)) :
    sumFin (k - r) (fun j => if e == some ⟨r + j.val, by omega⟩ then 1 else 0) =
    match e with
    | none => 0
    | some c => if decide (r ≤ c.val) then 1 else 0 := by
  cases e with
  | none =>
    apply sumFin_eq_zero; intro j; rfl
  | some c =>
    by_cases hc : r ≤ c.val
    · simp only [hc, decide_true, ↓reduceIte]
      let c' : Fin (k - r) := ⟨c.val - r, by omega⟩
      have hcongr : sumFin (k - r) (fun j : Fin (k - r) => if (some c == some ⟨r + j.val, by omega⟩) then 1 else 0) =
                    sumFin (k - r) (fun j : Fin (k - r) => if j = c' then 1 else 0) := by
        apply sumFin_congr; intro j
        by_cases hj : j = c'
        · subst hj
          have h1 : (⟨r + c'.val, by omega⟩ : Fin k) = c := Fin.ext (by dsimp [c']; omega)
          simp only [h1, beq_self_eq_true, ↓reduceIte]
        · have hne : some c ≠ some (⟨r + j.val, by omega⟩ : Fin k) := by
            intro heq
            have hv : c.val = r + j.val := congrArg Fin.val (Option.some.inj heq)
            exact hj (Fin.ext (by dsimp [c']; omega))
          simp only [beq_false_of_ne hne, hj, Bool.false_eq_true, ↓reduceIte]
      rw [hcongr]
      exact sumFin_ite_eq c' (fun _ => 1)
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
      apply sumFin_eq_zero; intro j
      have hne : some c ≠ some (⟨r + j.val, by omega⟩ : Fin k) := by
        intro heq
        have hv : c.val = r + j.val := congrArg Fin.val (Option.some.inj heq)
        omega
      rw [beq_false_of_ne hne]; rfl

/-- Ordered triangles classified by whether edges `(vx, vy, xy)` lie in `L` (`true`) or `H` (`false`). -/
def triCount {n k : Nat} (G : ColoredGraph n k) (r : Nat) (b1 b2 b3 : Bool) : Nat :=
  sumFin n (fun v => sumFin n (fun x => sumFin n (fun y =>
    if (if b1 then isLowEdge G r v x else isHighEdge G r v x) &&
       (if b2 then isLowEdge G r v y else isHighEdge G r v y) &&
       (if b3 then isLowEdge G r x y else isHighEdge G r x y)
    then 1 else 0)))

theorem triCount_swap_vx {n k : Nat} (G : ColoredGraph n k) (r : Nat) (b1 b2 b3 : Bool) :
    triCount G r b1 b2 b3 = triCount G r b1 b3 b2 := by
  unfold triCount
  rw [sumFin_swap]
  apply sumFin_congr; intro x
  apply sumFin_congr; intro v
  apply sumFin_congr; intro y
  rw [isLowEdge_symm G r x v, isHighEdge_symm G r x v]
  cases b1 <;> cases b2 <;> cases b3 <;>
    cases isLowEdge G r v x <;> cases isHighEdge G r v x <;>
    cases isLowEdge G r v y <;> cases isHighEdge G r v y <;>
    cases isLowEdge G r x y <;> cases isHighEdge G r x y <;> rfl

theorem triCount_swap_xy {n k : Nat} (G : ColoredGraph n k) (r : Nat) (b1 b2 b3 : Bool) :
    triCount G r b1 b2 b3 = triCount G r b2 b1 b3 := by
  unfold triCount
  apply sumFin_congr; intro v
  rw [sumFin_swap]
  apply sumFin_congr; intro y
  apply sumFin_congr; intro x
  rw [isLowEdge_symm G r y x, isHighEdge_symm G r y x]
  cases b1 <;> cases b2 <;> cases b3 <;>
    cases isLowEdge G r v x <;> cases isHighEdge G r v x <;>
    cases isLowEdge G r v y <;> cases isHighEdge G r v y <;>
    cases isLowEdge G r x y <;> cases isHighEdge G r x y <;> rfl

theorem two_mul_T_L_eq {n k : Nat} (G : ColoredGraph n k) (r : Nat) (hr : r ≤ k) :
    2 * sumFin n (fun v => sumFin r (fun i => G.openEdges v ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩)) =
    triCount G r true true true + 2 * triCount G r true true false + triCount G r false false true := by
  have hL : 2 * sumFin n (fun v => sumFin r (fun i => G.openEdges v ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩)) =
            sumFin n (fun v => sumFin n (fun x => sumFin n (fun y =>
              if G.adj v x && G.adj v y && isLowEdge G r x y then 1 else 0))) := by
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro v
    rw [← sumFin_mul_left]
    have h2 : sumFin r (fun i => 2 * G.openEdges v ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩) =
              sumFin r (fun i => G.openEdges2 v ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩) := by
      apply sumFin_congr; intro i
      exact (G.openEdges2_eq_two_mul v _).symm
    rw [h2]
    simp only [ColoredGraph.openEdges2]
    rw [sumFin_swap]
    apply sumFin_congr; intro x
    rw [sumFin_swap]
    apply sumFin_congr; intro y
    by_cases hadj : G.adj v x && G.adj v y
    · simp only [hadj, Bool.true_and]
      have hs := sum_low_indicator r hr (G.edge x y)
      rw [hs]
      unfold isLowEdge
      cases G.edge x y <;> simp
    · have hf : (G.adj v x && G.adj v y) = false := by
        cases h : (G.adj v x && G.adj v y) <;> simp_all
      simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact sumFin_zero_fn r
  rw [hL]
  have hsym1 : triCount G r true false true = triCount G r true true false :=
    triCount_swap_vx G r true false true
  have hsym2 : triCount G r false true true = triCount G r true true false := by
    rw [triCount_swap_xy, hsym1]
  have hdecomp : sumFin n (fun v => sumFin n (fun x => sumFin n (fun y =>
      if G.adj v x && G.adj v y && isLowEdge G r x y then 1 else 0))) =
      triCount G r true true true + triCount G r true false true +
      triCount G r false true true + triCount G r false false true := by
    unfold triCount
    rw [← sumFin_add, ← sumFin_add, ← sumFin_add]
    apply sumFin_congr; intro v
    rw [← sumFin_add, ← sumFin_add, ← sumFin_add]
    apply sumFin_congr; intro x
    rw [← sumFin_add, ← sumFin_add, ← sumFin_add]
    apply sumFin_congr; intro y
    have h1 := edge_low_or_high G r v x
    have h2 := edge_low_or_high G r v y
    cases ha1 : G.adj v x <;> cases ha2 : G.adj v y
    · have ⟨hl1, hh1⟩ := h1.2 ha1; have ⟨hl2, hh2⟩ := h2.2 ha2
      simp [hl1, hh1, hl2, hh2]
    · have ⟨hl1, hh1⟩ := h1.2 ha1
      simp [hl1, hh1]
    · have ⟨hl2, hh2⟩ := h2.2 ha2
      simp [hl2, hh2]
    · rcases h1.1 ha1 with ⟨hl1, hh1⟩ | ⟨hl1, hh1⟩ <;>
      rcases h2.1 ha2 with ⟨hl2, hh2⟩ | ⟨hl2, hh2⟩ <;>
      cases isLowEdge G r x y <;> simp [hl1, hh1, hl2, hh2]
  rw [hdecomp, hsym1, hsym2]
  omega

theorem two_mul_T_H_eq {n k : Nat} (G : ColoredGraph n k) (r : Nat) (hr : r ≤ k) :
    2 * sumFin n (fun v => sumFin (k - r) (fun j => G.openEdges v ⟨r + j.val, by omega⟩)) =
    triCount G r true true false + 2 * triCount G r false false true + triCount G r false false false := by
  have hH : 2 * sumFin n (fun v => sumFin (k - r) (fun j => G.openEdges v ⟨r + j.val, by omega⟩)) =
            sumFin n (fun v => sumFin n (fun x => sumFin n (fun y =>
              if G.adj v x && G.adj v y && isHighEdge G r x y then 1 else 0))) := by
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro v
    rw [← sumFin_mul_left]
    have h2 : sumFin (k - r) (fun j => 2 * G.openEdges v ⟨r + j.val, by omega⟩) =
              sumFin (k - r) (fun j => G.openEdges2 v ⟨r + j.val, by omega⟩) := by
      apply sumFin_congr; intro j
      exact (G.openEdges2_eq_two_mul v _).symm
    rw [h2]
    simp only [ColoredGraph.openEdges2]
    rw [sumFin_swap]
    apply sumFin_congr; intro x
    rw [sumFin_swap]
    apply sumFin_congr; intro y
    by_cases hadj : G.adj v x && G.adj v y
    · simp only [hadj, Bool.true_and]
      have hs := sum_high_indicator r hr (G.edge x y)
      rw [hs]
      unfold isHighEdge
      cases G.edge x y <;> simp
    · have hf : (G.adj v x && G.adj v y) = false := by
        cases h : (G.adj v x && G.adj v y) <;> simp_all
      simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact sumFin_zero_fn (k - r)
  rw [hH]
  have hsym1 : triCount G r false true false = triCount G r false false true :=
    triCount_swap_vx G r false true false
  have hsym2 : triCount G r true false false = triCount G r false false true := by
    rw [triCount_swap_xy, hsym1]
  have hdecomp : sumFin n (fun v => sumFin n (fun x => sumFin n (fun y =>
      if G.adj v x && G.adj v y && isHighEdge G r x y then 1 else 0))) =
      triCount G r true true false + triCount G r true false false +
      triCount G r false true false + triCount G r false false false := by
    unfold triCount
    rw [← sumFin_add, ← sumFin_add, ← sumFin_add]
    apply sumFin_congr; intro v
    rw [← sumFin_add, ← sumFin_add, ← sumFin_add]
    apply sumFin_congr; intro x
    rw [← sumFin_add, ← sumFin_add, ← sumFin_add]
    apply sumFin_congr; intro y
    have h1 := edge_low_or_high G r v x
    have h2 := edge_low_or_high G r v y
    cases ha1 : G.adj v x <;> cases ha2 : G.adj v y
    · have ⟨hl1, hh1⟩ := h1.2 ha1; have ⟨hl2, hh2⟩ := h2.2 ha2
      simp [hl1, hh1, hl2, hh2]
    · have ⟨hl1, hh1⟩ := h1.2 ha1
      simp [hl1, hh1]
    · have ⟨hl2, hh2⟩ := h2.2 ha2
      simp [hl2, hh2]
    · rcases h1.1 ha1 with ⟨hl1, hh1⟩ | ⟨hl1, hh1⟩ <;>
      rcases h2.1 ha2 with ⟨hl2, hh2⟩ | ⟨hl2, hh2⟩ <;>
      cases isHighEdge G r x y <;> simp [hl1, hh1, hl2, hh2]
  rw [hdecomp, hsym1, hsym2]
  omega

theorem low_cherry_bound {n k : Nat} (G : ColoredGraph n k) (a : Fin k → Nat)
    (hdeg : ∀ v c, G.deg v c = a c) (r : Nat) (hr : r ≤ k) :
    triCount G r true true true + triCount G r true true false ≤
    n * ((sumFin r (fun i => a ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩)) *
         ((sumFin r (fun i => a ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩)) - 1)) := by
  let D := sumFin r (fun i => a ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩)
  change triCount G r true true true + triCount G r true true false ≤ n * (D * (D - 1))
  have hlowDeg : ∀ v : Fin n, countFin n (fun x => isLowEdge G r v x) = D := by
    intro v
    have h1 : D = sumFin r (fun i => G.deg v ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩) := by
      apply sumFin_congr; intro i; exact (hdeg v _).symm
    rw [h1]
    simp only [ColoredGraph.deg, countFin]
    rw [sumFin_swap]
    apply sumFin_congr; intro x
    rw [sum_low_indicator r hr (G.edge v x)]
    change (if isLowEdge G r v x = true then 1 else 0) = _
    unfold isLowEdge
    cases G.edge v x <;> simp
  have hsum : triCount G r true true true + triCount G r true true false ≤
      sumFin n (fun v => sumFin n (fun x => sumFin n (fun y =>
        if isLowEdge G r v x && isLowEdge G r v y && decide (x ≠ y) then 1 else 0))) := by
    unfold triCount
    rw [← sumFin_add]
    apply sumFin_le; intro v
    rw [← sumFin_add]
    apply sumFin_le; intro x
    rw [← sumFin_add]
    apply sumFin_le; intro y
    have h3 := edge_low_or_high G r x y
    cases ha : G.adj x y
    · have ⟨hl, hh⟩ := h3.2 ha
      simp [hl, hh]
    · have hne : x ≠ y := G.ne_of_adj ha
      rcases h3.1 ha with ⟨hl, hh⟩ | ⟨hl, hh⟩ <;>
        cases isLowEdge G r v x <;> cases isLowEdge G r v y <;> simp [hl, hh, hne]
  have hcherry : sumFin n (fun v => sumFin n (fun x => sumFin n (fun y =>
      if isLowEdge G r v x && isLowEdge G r v y && decide (x ≠ y) then 1 else 0))) =
      n * (D * (D - 1)) := by
    rw [← sumFin_const]
    apply sumFin_congr; intro v
    rw [countFin_and_ne_diag, hlowDeg v]
  omega

/-- **Theorem 1 (Sharpened Double-Counting Upper Bound):**
For ANY `(a₁, ..., aₖ)`-flip graph on `n ≥ 1` vertices and ANY `1 ≤ r < k ≤ 3r`,
setting `D = ∑_{i < r} a_i` and `A_H = ∑_{j ≥ r} a_j`, we have
`2 * A_H < D * (3 * D + 1)` (and hence `A_H < 2 * D^2` and `A_H < 2 * D * (D + 1)`). -/
theorem flip_upper_bound_sharp {n k : Nat} (G : ColoredGraph n k) (a : Fin k → Nat)
    (hflip : IsFlipGraph G a) (r : Nat) (hr1 : 1 ≤ r) (hrk : r < k) (hk3r : k ≤ 3 * r) :
    2 * sumFin (k - r) (fun j => a ⟨r + j.val, by omega⟩) <
    sumFin r (fun i => a ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hrk)⟩) *
    (3 * sumFin r (fun i => a ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hrk)⟩) + 1) := by
  have hrle : r ≤ k := Nat.le_of_lt hrk
  let D := sumFin r (fun i => a ⟨i.val, Nat.lt_of_lt_of_le i.isLt hrle⟩)
  let A_H := sumFin (k - r) (fun j => a ⟨r + j.val, by omega⟩)
  let E_L := sumFin n (fun v => sumFin r (fun i => G.closedEdges v ⟨i.val, Nat.lt_of_lt_of_le i.isLt hrle⟩))
  let E_H := sumFin n (fun v => sumFin (k - r) (fun j => G.closedEdges v ⟨r + j.val, by omega⟩))
  let T_L := sumFin n (fun v => sumFin r (fun i => G.openEdges v ⟨i.val, Nat.lt_of_lt_of_le i.isLt hrle⟩))
  let T_H := sumFin n (fun v => sumFin (k - r) (fun j => G.openEdges v ⟨r + j.val, by omega⟩))
  let E_r := sumFin n (fun v => G.closedEdges v ⟨r - 1, by omega⟩)
  change 2 * A_H < D * (3 * D + 1)
  -- Step 1: E_L = n * D + T_L and E_H = n * A_H + T_H
  have hEL_eq : E_L = n * D + T_L := by
    have hstep : E_L = sumFin n (fun v => D + sumFin r (fun i => G.openEdges v ⟨i.val, Nat.lt_of_lt_of_le i.isLt hrle⟩)) := by
      apply sumFin_congr; intro v
      have hinner : sumFin r (fun i => G.closedEdges v ⟨i.val, Nat.lt_of_lt_of_le i.isLt hrle⟩) =
                    sumFin r (fun i => a ⟨i.val, Nat.lt_of_lt_of_le i.isLt hrle⟩ +
                                       G.openEdges v ⟨i.val, Nat.lt_of_lt_of_le i.isLt hrle⟩) := by
        apply sumFin_congr; intro i
        rw [G.closedEdges_eq_deg_add_openEdges, hflip.deg_eq]
      rw [hinner, sumFin_add]
    rw [hstep, sumFin_add, sumFin_const]
  have hEH_eq : E_H = n * A_H + T_H := by
    have hstep : E_H = sumFin n (fun v => A_H + sumFin (k - r) (fun j => G.openEdges v ⟨r + j.val, by omega⟩)) := by
      apply sumFin_congr; intro v
      have hinner : sumFin (k - r) (fun j => G.closedEdges v ⟨r + j.val, by omega⟩) =
                    sumFin (k - r) (fun j => a ⟨r + j.val, by omega⟩ +
                                             G.openEdges v ⟨r + j.val, by omega⟩) := by
        apply sumFin_congr; intro j
        rw [G.closedEdges_eq_deg_add_openEdges, hflip.deg_eq]
      rw [hinner, sumFin_add]
    rw [hstep, sumFin_add, sumFin_const]
  -- Step 2: E_H < (k - r) * E_r and r * E_r ≤ E_L, hence E_H < 2 * E_L
  have hEH_lt : E_H < (k - r) * E_r := by
    have h1 : (k - r) * E_r = sumFin n (fun v => sumFin (k - r) (fun _ => G.closedEdges v ⟨r - 1, by omega⟩)) := by
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro v
      rw [sumFin_const]
    rw [h1]
    apply sumFin_lt hflip.nonempty
    intro v
    apply sumFin_lt (by omega : 0 < k - r)
    intro j
    exact hflip.nbhd_dec v ⟨r - 1, by omega⟩ ⟨r + j.val, by omega⟩ (by show r - 1 < r + j.val; omega)
  have hEL_ge : r * E_r ≤ E_L := by
    have h1 : r * E_r = sumFin n (fun v => sumFin r (fun _ => G.closedEdges v ⟨r - 1, by omega⟩)) := by
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro v
      rw [sumFin_const]
    rw [h1]
    apply sumFin_le; intro v
    apply sumFin_le; intro i
    by_cases hi : i.val = r - 1
    · have heq : (⟨i.val, Nat.lt_of_lt_of_le i.isLt hrle⟩ : Fin k) = ⟨r - 1, by omega⟩ := Fin.ext hi
      rw [heq]; exact Nat.le_refl _
    · exact Nat.le_of_lt (hflip.nbhd_dec v ⟨i.val, Nat.lt_of_lt_of_le i.isLt hrle⟩ ⟨r - 1, by omega⟩ (by show i.val < r - 1; omega))
  have hEH_lt_2EL : E_H < 2 * E_L := by
    have hkr : (k - r) * E_r ≤ (2 * r) * E_r := Nat.mul_le_mul_right E_r (by omega)
    have h2r : (2 * r) * E_r = 2 * (r * E_r) := Nat.mul_assoc 2 r E_r
    omega
  -- Step 3: Exact triangle-cherry bound: 4 * T_L ≤ 2 * T_H + 3 * n * (D * (D - 1))
  have hTL2 : 2 * T_L = triCount G r true true true + 2 * triCount G r true true false + triCount G r false false true :=
    two_mul_T_L_eq G r hrle
  have hTH2 : 2 * T_H = triCount G r true true false + 2 * triCount G r false false true + triCount G r false false false :=
    two_mul_T_H_eq G r hrle
  have hch : triCount G r true true true + triCount G r true true false ≤ n * (D * (D - 1)) :=
    low_cherry_bound G a hflip.deg_eq r hrle
  have h4TL : 4 * T_L ≤ 2 * T_H + 3 * (n * (D * (D - 1))) := by omega
  -- Step 4: Combine 2 * E_H < 4 * E_L with 4 * T_L ≤ 2 * T_H + 3 * n * D * (D - 1)
  have hcomb : n * (2 * A_H) < n * (4 * D + 3 * (D * (D - 1))) := by
    have hmul1 : n * (2 * A_H) = 2 * (n * A_H) := by
      rw [← Nat.mul_assoc, Nat.mul_comm n 2, Nat.mul_assoc]
    have hmul2 : n * (4 * D + 3 * (D * (D - 1))) = 4 * (n * D) + 3 * (n * (D * (D - 1))) := by
      rw [Nat.mul_add]
      congr 1
      · rw [← Nat.mul_assoc, Nat.mul_comm n 4, Nat.mul_assoc]
      · rw [← Nat.mul_assoc, Nat.mul_comm n 3, Nat.mul_assoc]
    omega
  have hcancel : 2 * A_H < 4 * D + 3 * (D * (D - 1)) :=
    Nat.lt_of_mul_lt_mul_left hcomb
  have hD_id : 4 * D + 3 * (D * (D - 1)) = D * (3 * D + 1) := by
    cases D with
    | zero => simp
    | succ d =>
      simp only [Nat.add_sub_cancel]
      have h1 : (d + 1) * (3 * (d + 1) + 1) = (d + 1) * (3 * d) + (d + 1) * 4 := by
        rw [show 3 * (d + 1) + 1 = 3 * d + 4 by omega, Nat.mul_add]
      have h2 : (d + 1) * (3 * d) = 3 * ((d + 1) * d) := by
        rw [Nat.mul_left_comm]
      have h3 : (d + 1) * 4 = 4 * (d + 1) := Nat.mul_comm (d + 1) 4
      omega
  omega

theorem flip_upper_bound_2D2 {n k : Nat} (G : ColoredGraph n k) (a : Fin k → Nat)
    (hflip : IsFlipGraph G a) (r : Nat) (hr1 : 1 ≤ r) (hrk : r < k) (hk3r : k ≤ 3 * r) :
    sumFin (k - r) (fun j => a ⟨r + j.val, by omega⟩) <
    2 * sumFin r (fun i => a ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hrk)⟩) *
        sumFin r (fun i => a ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hrk)⟩) := by
  let D := sumFin r (fun i => a ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hrk)⟩)
  let A_H := sumFin (k - r) (fun j => a ⟨r + j.val, by omega⟩)
  change A_H < 2 * D * D
  have h : 2 * A_H < D * (3 * D + 1) := flip_upper_bound_sharp G a hflip r hr1 hrk hk3r
  have hDpos : 1 ≤ D := by
    have h0 : 0 < a ⟨0, by omega⟩ := hflip.pos ⟨0, by omega⟩
    have hge : a ⟨0, by omega⟩ ≤ D := by
      have hite := sumFin_ite_eq (⟨0, by omega⟩ : Fin r) (fun i => a ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hrk)⟩)
      rw [← hite]
      apply sumFin_le; intro i
      by_cases hi : i = ⟨0, by omega⟩
      · simp only [hi, ↓reduceIte]; exact Nat.le_refl _
      · simp only [hi, ↓reduceIte]; exact Nat.zero_le _
    omega
  have hle : D * (3 * D + 1) ≤ 2 * (2 * D * D) := by
    have h1 : 3 * D + 1 ≤ 4 * D := by omega
    have h2 : D * (3 * D + 1) ≤ D * (4 * D) := Nat.mul_le_mul_left D h1
    have h3 : D * (4 * D) = 2 * (2 * D * D) := by
      calc D * (4 * D) = 4 * (D * D) := by rw [Nat.mul_left_comm]
        _ = (2 * 2) * (D * D) := rfl
        _ = 2 * (2 * (D * D)) := Nat.mul_assoc 2 2 (D * D)
        _ = 2 * (2 * D * D) := by rw [Nat.mul_assoc 2 D D]
    omega
  omega

theorem flip_upper_bound_submitted {n k : Nat} (G : ColoredGraph n k) (a : Fin k → Nat)
    (hflip : IsFlipGraph G a) (r : Nat) (hr1 : 1 ≤ r) (hrk : r < k) (hk3r : k ≤ 3 * r) :
    sumFin (k - r) (fun j => a ⟨r + j.val, by omega⟩) <
    2 * sumFin r (fun i => a ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hrk)⟩) *
       (sumFin r (fun i => a ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hrk)⟩) + 1) := by
  let D := sumFin r (fun i => a ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hrk)⟩)
  let A_H := sumFin (k - r) (fun j => a ⟨r + j.val, by omega⟩)
  change A_H < 2 * D * (D + 1)
  have h : A_H < 2 * D * D := flip_upper_bound_2D2 G a hflip r hr1 hrk hk3r
  have hle : 2 * D * D ≤ 2 * D * (D + 1) := Nat.mul_le_mul_left (2 * D) (Nat.le_succ D)
  omega

/-! ## Section 4: Definitions of `MifsudUnbounded` / `BCCUnbounded` & Upper Bound Corollary -/

def MifsudUnbounded (k q : Nat) : Prop :=
  ∃ (hq1 : 1 ≤ q) (hqk : q < k) (h : Nat), ∀ N : Nat, ∃ a : Fin k → Nat,
    IsFlipSeq k a ∧ a ⟨q - 1, by omega⟩ = h ∧ N < a ⟨k - 1, by omega⟩

def BCCUnbounded (k q : Nat) : Prop :=
  ∃ (hq1 : 1 ≤ q) (hqk : q < k) (p : Fin q → Nat), ∀ N : Nat, ∃ a : Fin k → Nat,
    IsFlipSeq k a ∧ (∀ i : Fin q, a ⟨i.val, by omega⟩ = p i) ∧ N < a ⟨k - 1, by omega⟩

theorem bcc_implies_mifsud {k q : Nat} (h : BCCUnbounded k q) : MifsudUnbounded k q := by
  rcases h with ⟨hq1, hqk, p, hp⟩
  refine ⟨hq1, hqk, p ⟨q - 1, by omega⟩, fun N => ?_⟩
  rcases hp N with ⟨a, ha, hpref, hN⟩
  exact ⟨a, ha, hpref ⟨q - 1, by omega⟩, hN⟩

/-- Upper bound: no `q` with `k ≤ 3 * q` can satisfy `MifsudUnbounded k q`. -/
theorem not_mifsudUnbounded_of_le_3q {k q : Nat} (hk3q : k ≤ 3 * q) :
    ¬ MifsudUnbounded k q := by
  intro ⟨hq1, hqk, h, hh⟩
  let B := 2 * (q * h) * (q * h + 1)
  rcases hh B with ⟨a, ⟨n, G, hflip⟩, haq, hB⟩
  let D := sumFin q (fun i => a ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hqk)⟩)
  let A_H := sumFin (k - q) (fun j => a ⟨q + j.val, by omega⟩)
  have hub : A_H < 2 * D * (D + 1) := flip_upper_bound_submitted G a hflip q hq1 hqk hk3q
  have hD_le : D ≤ q * h := by
    rw [← sumFin_const q h]
    apply sumFin_le; intro i
    by_cases hi : i.val = q - 1
    · have heq : (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hqk)⟩ : Fin k) = ⟨q - 1, by omega⟩ :=
        Fin.ext hi
      rw [heq, haq]; exact Nat.le_refl h
    · have hlt := hflip.deg_inc ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hqk)⟩ ⟨q - 1, by omega⟩ (by show i.val < q - 1; omega)
      rw [haq] at hlt
      exact Nat.le_of_lt hlt
  have hak_le : a ⟨k - 1, by omega⟩ ≤ A_H := by
    let last : Fin (k - q) := ⟨k - q - 1, by omega⟩
    have hite := sumFin_ite_eq last (fun j : Fin (k - q) => a ⟨q + j.val, by omega⟩)
    have hlast_eq : (⟨q + last.val, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp [last]; omega)
    rw [hlast_eq] at hite
    rw [← hite]
    apply sumFin_le; intro j
    by_cases hj : j = last
    · simp only [hj, ↓reduceIte]; exact Nat.le_refl _
    · simp only [hj, ↓reduceIte]; exact Nat.zero_le _
  have hmono : 2 * D * (D + 1) ≤ B := by
    apply Nat.mul_le_mul
    · exact Nat.mul_le_mul_left 2 hD_le
    · exact Nat.add_le_add_right hD_le 1
  omega

theorem upper_bound_q_le {k q : Nat} (h : MifsudUnbounded k q) : q ≤ (k - 1) / 3 := by
  by_cases hle : k ≤ 3 * q
  · exact False.elim (not_mifsudUnbounded_of_le_3q hle h)
  · omega

theorem q5_lt_2 : ¬ MifsudUnbounded 5 2 :=
  not_mifsudUnbounded_of_le_3q (by omega)

/-! ## Section 5: Graph Constructors & Product Lemmas (CPColourLemma, SPColourLemma) -/

namespace ColoredGraph

/-- Ordered closed-neighbourhood edges of colour `c` around `v`: equals `2 * closedEdges G v c`. -/
def closedEdges2 {n k : Nat} (G : ColoredGraph n k) (v : Fin n) (c : Fin k) : Nat :=
  sumFin n (fun x => sumFin n (fun y =>
    if (x == v || G.adj v x) && (y == v || G.adj v y) && (G.edge x y == some c)
    then 1 else 0))

def totalDeg {n k : Nat} (G : ColoredGraph n k) (v : Fin n) : Nat :=
  countFin n (fun u => G.adj v u)

theorem totalDeg_eq_sum_deg {n k : Nat} (G : ColoredGraph n k) (v : Fin n) :
    G.totalDeg v = sumFin k (fun c => G.deg v c) := by
  simp only [totalDeg, deg, countFin]
  rw [sumFin_swap]
  apply sumFin_congr; intro u
  have hs := sum_low_indicator k (Nat.le_refl k) (G.edge v u)
  have hcongr : sumFin k (fun c : Fin k => if G.edge v u == some c then 1 else 0) =
                sumFin k (fun c : Fin k => if G.edge v u == some ⟨c.val, Nat.lt_of_lt_of_le c.isLt (Nat.le_refl k)⟩ then 1 else 0) :=
    sumFin_congr (fun c => rfl)
  rw [hcongr, hs]
  change (if G.adj v u = true then 1 else 0) = _
  unfold adj
  cases h : G.edge v u with
  | none => simp
  | some c =>
    have hc : c.val < k := c.isLt
    simp [hc]

theorem closedEdges2_eq_two_mul {n k : Nat} (G : ColoredGraph n k) (v : Fin n) (c : Fin k) :
    G.closedEdges2 v c = 2 * G.closedEdges v c := by
  have hgt : sumFin n (fun x => sumFin n (fun y =>
      if decide (y.val < x.val) && (x == v || G.adj v x) && (y == v || G.adj v y) && (G.edge x y == some c)
      then 1 else 0)) = G.closedEdges v c := by
    rw [sumFin_swap]
    apply sumFin_congr; intro y
    apply sumFin_congr; intro x
    rw [G.symm x y]
    cases decide (y.val < x.val) <;> cases (x == v || G.adj v x) <;> cases (y == v || G.adj v y) <;>
      cases (G.edge y x == some c) <;> rfl
  have hsplit : G.closedEdges2 v c =
      G.closedEdges v c +
      sumFin n (fun x => sumFin n (fun y =>
        if decide (y.val < x.val) && (x == v || G.adj v x) && (y == v || G.adj v y) && (G.edge x y == some c)
        then 1 else 0)) := by
    simp only [closedEdges2, closedEdges]
    rw [← sumFin_add]
    apply sumFin_congr; intro x
    rw [← sumFin_add]
    apply sumFin_congr; intro y
    by_cases hxy : G.edge x y = some c
    · have hne : x ≠ y := G.ne_of_edge_some hxy
      have hne_val : x.val ≠ y.val := fun h => hne (Fin.ext h)
      by_cases hlt : x.val < y.val
      · have hngt : ¬(y.val < x.val) := by omega
        cases (x == v || G.adj v x) <;> cases (y == v || G.adj v y) <;> simp [hxy, hlt, hngt]
      · have hgt' : y.val < x.val := by omega
        cases (x == v || G.adj v x) <;> cases (y == v || G.adj v y) <;> simp [hxy, hlt, hgt']
    · have hbeq : (G.edge x y == some c) = false := beq_false_of_ne hxy
      simp [hbeq]
  rw [hsplit, hgt]
  omega

theorem sum_closedEdges2_eq_adj {n k : Nat} (G : ColoredGraph n k) (v : Fin n) :
    sumFin k (fun c => G.closedEdges2 v c) =
    sumFin n (fun x => sumFin n (fun y =>
      if (x == v || G.adj v x) && (y == v || G.adj v y) && G.adj x y then 1 else 0)) := by
  simp only [closedEdges2]
  rw [sumFin_swap]
  apply sumFin_congr; intro x
  rw [sumFin_swap]
  apply sumFin_congr; intro y
  by_cases hxy : (x == v || G.adj v x) && (y == v || G.adj v y)
  · simp only [hxy, Bool.true_and]
    have hs := sum_low_indicator k (Nat.le_refl k) (G.edge x y)
    have hcongr : sumFin k (fun c : Fin k => if G.edge x y == some c then 1 else 0) =
                  sumFin k (fun c : Fin k => if G.edge x y == some ⟨c.val, Nat.lt_of_lt_of_le c.isLt (Nat.le_refl k)⟩ then 1 else 0) :=
      sumFin_congr (fun _ => rfl)
    rw [hcongr, hs]
    unfold adj
    cases h : G.edge x y with
    | none => simp
    | some c =>
      have hc : c.val < k := c.isLt
      simp [hc]
  · have hf : ((x == v || G.adj v x) && (y == v || G.adj v y)) = false := by
      cases h : ((x == v || G.adj v x) && (y == v || G.adj v y)) <;> simp_all
    simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact sumFin_zero_fn k

theorem closedNbhd_card {n k : Nat} (G : ColoredGraph n k) (v : Fin n) :
    countFin n (fun u => u == v || G.adj v u) = 1 + G.totalDeg v := by
  simp only [totalDeg, countFin]
  have hv : 1 + sumFin n (fun u => if G.adj v u = true then 1 else 0) =
            sumFin n (fun u => if u = v then 1 else 0) + sumFin n (fun u => if G.adj v u = true then 1 else 0) := by
    rw [sumFin_ite_eq v (fun _ => 1)]
  rw [hv, ← sumFin_add]
  apply sumFin_congr; intro u
  by_cases huv : u = v
  · subst huv
    simp [G.adj_irrefl]
  · have hb : (u == v) = false := beq_false_of_ne huv
    change (if (u == v || G.adj v u) = true then 1 else 0) = (if u = v then 1 else 0) + (if G.adj v u = true then 1 else 0)
    rw [hb]
    cases G.adj v u <;> simp [huv]

theorem closedNbhd_refl_or_adj_pairs {n k : Nat} (G : ColoredGraph n k) (v : Fin n) :
    sumFin n (fun x => sumFin n (fun y =>
      if (x == v || G.adj v x) && (y == v || G.adj v y) && (x == y || G.adj x y)
      then 1 else 0)) =
    1 + G.totalDeg v + 2 * sumFin k (fun c => G.closedEdges v c) := by
  have h1 : sumFin n (fun x => sumFin n (fun y =>
      if (x == v || G.adj v x) && (y == v || G.adj v y) && (x == y || G.adj x y)
      then 1 else 0)) =
      sumFin n (fun x => sumFin n (fun y =>
        if (x == v || G.adj v x) && (y == v || G.adj v y) && (x == y) then 1 else 0)) +
      sumFin n (fun x => sumFin n (fun y =>
        if (x == v || G.adj v x) && (y == v || G.adj v y) && G.adj x y then 1 else 0)) := by
    rw [← sumFin_add]
    apply sumFin_congr; intro x
    rw [← sumFin_add]
    apply sumFin_congr; intro y
    by_cases hxy : x = y
    · subst hxy
      simp [G.adj_irrefl]
    · have hb : (x == y) = false := beq_false_of_ne hxy
      cases (x == v || G.adj v x) <;> cases (y == v || G.adj v y) <;> cases G.adj x y <;> simp [hb]
  have hdiag : sumFin n (fun x => sumFin n (fun y =>
      if (x == v || G.adj v x) && (y == v || G.adj v y) && (x == y) then 1 else 0)) =
      1 + G.totalDeg v := by
    rw [← closedNbhd_card G v]
    simp only [countFin]
    apply sumFin_congr; intro x
    have hcongr : sumFin n (fun y => if (x == v || G.adj v x) && (y == v || G.adj v y) && (x == y) then 1 else 0) =
                  sumFin n (fun y => if y = x then (if (x == v || G.adj v x) then 1 else 0) else 0) := by
      apply sumFin_congr; intro y
      by_cases hyx : y = x
      · subst hyx; simp
      · have hne : x ≠ y := fun h => hyx h.symm
        have hb : (x == y) = false := beq_false_of_ne hne
        simp [hyx, hb]
    rw [hcongr]
    exact sumFin_ite_eq x (fun _ => if (x == v || G.adj v x) then 1 else 0)
  have hadj : sumFin n (fun x => sumFin n (fun y =>
      if (x == v || G.adj v x) && (y == v || G.adj v y) && G.adj x y then 1 else 0)) =
      2 * sumFin k (fun c => G.closedEdges v c) := by
    rw [← sum_closedEdges2_eq_adj G v, ← sumFin_mul_left]
    apply sumFin_congr; intro c
    exact closedEdges2_eq_two_mul G v c
  rw [h1, hdiag, hadj]

/-! ### 5.1 Complete Graph `K_m` (all edges coloured `c₀`) -/

def completeGraph (m k : Nat) (c₀ : Fin k) : ColoredGraph m k where
  edge u v := if u = v then none else some c₀
  irrefl v := by simp
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · have h' : v ≠ u := fun heq => h heq.symm
      simp [h, h']

theorem completeGraph_deg (m k : Nat) (c₀ : Fin k) (v : Fin m) (c : Fin k) :
    (completeGraph m k c₀).deg v c = if c = c₀ then m - 1 else 0 := by
  simp only [deg, countFin]
  by_cases hc : c = c₀
  · subst hc
    have h1 : sumFin m (fun u => if (completeGraph m k c).edge v u == some c then 1 else 0) + 1 =
              sumFin m (fun _ => 1) := by
      have hv : sumFin m (fun u => if (completeGraph m k c).edge v u == some c then 1 else 0) + 1 =
                sumFin m (fun u => if (completeGraph m k c).edge v u == some c then 1 else 0) +
                sumFin m (fun u => if u = v then 1 else 0) := by
        rw [sumFin_ite_eq v (fun _ => 1)]
      rw [hv, ← sumFin_add]
      apply sumFin_congr; intro u
      simp only [completeGraph]
      by_cases huv : u = v
      · subst huv; simp
      · have hvu : v ≠ u := fun h => huv h.symm
        simp [huv, hvu]
    rw [sumFin_const] at h1
    have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt
    simp only [↓reduceIte]
    omega
  · simp only [hc, ↓reduceIte]
    apply sumFin_eq_zero; intro u
    simp only [completeGraph]
    by_cases hvu : v = u
    · simp [hvu]
    · have hne : some c₀ ≠ some c := fun h => hc (Option.some.inj h).symm
      simp [hvu, beq_false_of_ne hne]

theorem completeGraph_closedEdges (m k : Nat) (c₀ : Fin k) (v : Fin m) (c : Fin k) :
    (completeGraph m k c₀).closedEdges v c = if c = c₀ then m * (m - 1) / 2 else 0 := by
  have h2 := closedEdges2_eq_two_mul (completeGraph m k c₀) v c
  have hval : (completeGraph m k c₀).closedEdges2 v c = if c = c₀ then m * (m - 1) else 0 := by
    by_cases hc : c = c₀
    · subst hc
      simp only [↓reduceIte]
      have hcongr : (completeGraph m k c).closedEdges2 v c =
          sumFin m (fun x => sumFin m (fun y => if true && true && decide (x ≠ y) then 1 else 0)) := by
        simp only [closedEdges2]
        apply sumFin_congr; intro x
        apply sumFin_congr; intro y
        have hx : (x == v || (completeGraph m k c).adj v x) = true := by
          simp only [adj, completeGraph]
          by_cases hxv : x = v
          · subst hxv; simp
          · have hvx : v ≠ x := fun h => hxv h.symm
            simp [hvx]
        have hy : (y == v || (completeGraph m k c).adj v y) = true := by
          simp only [adj, completeGraph]
          by_cases hyv : y = v
          · subst hyv; simp
          · have hvy : v ≠ y := fun h => hyv h.symm
            simp [hvy]
        change (if ((x == v || (completeGraph m k c).adj v x) && (y == v || (completeGraph m k c).adj v y) &&
                    ((completeGraph m k c).edge x y == some c)) = true then 1 else 0) = _
        rw [hx, hy]
        simp only [completeGraph]
        by_cases hxy : x = y <;> simp [hxy]
      rw [hcongr, countFin_and_ne_diag m (fun _ => true)]
      have hcm : countFin m (fun _ => true) = m := by simp [countFin, sumFin_const]
      rw [hcm]
    · simp only [hc, ↓reduceIte, closedEdges2]
      apply sumFin_eq_zero; intro x
      apply sumFin_eq_zero; intro y
      simp only [completeGraph]
      by_cases hxy : x = y
      · simp [hxy]
      · have hne : some c₀ ≠ some c := fun h => hc (Option.some.inj h).symm
        simp [hxy, beq_false_of_ne hne]
  have heven : m * (m - 1) % 2 = 0 := mul_pred_even m
  by_cases hc : c = c₀
  · subst hc
    simp only [↓reduceIte] at hval ⊢
    omega
  · simp only [hc, ↓reduceIte] at hval ⊢
    omega

/-! ### 5.2 Factored Complete Bipartite Graph `K_{ρ, ρ}` (cyclic 1-factorization) -/

def bipartiteFactored (ρ k : Nat) (f : Fin ρ → Fin k) : ColoredGraph (2 * ρ) k where
  edge u v :=
    if hu : u.val < ρ then
      if hv : ρ ≤ v.val then
        some (f ⟨((v.val - ρ) + ρ - u.val) % ρ, Nat.mod_lt _ (by omega)⟩)
      else none
    else
      if hv : v.val < ρ then
        some (f ⟨((u.val - ρ) + ρ - v.val) % ρ, Nat.mod_lt _ (by omega)⟩)
      else none
  irrefl v := by
    by_cases hv : v.val < ρ
    · have hge : ¬(ρ ≤ v.val) := by omega
      simp [hv, hge]
    · simp [hv]
  symm u v := by
    by_cases hu : u.val < ρ <;> by_cases hv : v.val < ρ
    · have hu' : ¬(ρ ≤ u.val) := by omega
      have hv' : ¬(ρ ≤ v.val) := by omega
      simp [hu, hv, hu', hv']
    · have hv' : ρ ≤ v.val := by omega
      simp [hu, hv, hv']
    · have hu' : ρ ≤ u.val := by omega
      simp [hu, hv, hu']
    · simp [hu, hv]

theorem bipartiteFactored_deg (ρ k : Nat) (hρ : 0 < ρ) (f : Fin ρ → Fin k) (v : Fin (2 * ρ)) (c : Fin k) :
    (bipartiteFactored ρ k f).deg v c = countFin ρ (fun d => f d == c) := by
  simp only [deg, countFin]
  have h2ρ : 2 * ρ = ρ + ρ := Nat.two_mul ρ
  let g : Fin (ρ + ρ) → Nat := fun u =>
    if (bipartiteFactored ρ k f).edge v ⟨u.val, h2ρ.symm ▸ u.isLt⟩ == some c then 1 else 0
  have hcast : sumFin (2 * ρ) (fun u => if (bipartiteFactored ρ k f).edge v u == some c then 1 else 0) =
               sumFin (ρ + ρ) g := by
    exact sumFin_bij
      (e := fun u : Fin (2 * ρ) => (⟨u.val, h2ρ ▸ u.isLt⟩ : Fin (ρ + ρ)))
      (eInv := fun u : Fin (ρ + ρ) => (⟨u.val, h2ρ.symm ▸ u.isLt⟩ : Fin (2 * ρ)))
      (fun _ => Fin.ext rfl) (fun _ => Fin.ext rfl) g
  rw [hcast, sumFin_split ρ ρ g]
  by_cases hv : v.val < ρ
  · -- Left side: no neighbours on left, bijection on right
    have hleft : sumFin ρ (fun i => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right ρ ρ)⟩) = 0 := by
      apply sumFin_eq_zero; intro i
      simp only [g, bipartiteFactored, hv, ↓reduceDIte]
      have hni : ¬(ρ ≤ i.val) := by omega
      simp [hni]
    rw [hleft, Nat.zero_add]
    have hright : sumFin ρ (fun j => g ⟨ρ + j.val, Nat.add_lt_add_left j.isLt ρ⟩) =
                  sumFin ρ (fun j => if f ⟨(j.val + ρ - v.val) % ρ, Nat.mod_lt _ hρ⟩ == c then 1 else 0) := by
      apply sumFin_congr; intro j
      simp only [g, bipartiteFactored, hv, ↓reduceDIte]
      have hge : ρ ≤ ρ + j.val := Nat.le_add_right ρ j.val
      simp only [hge, ↓reduceDIte, Nat.add_sub_cancel_left]
      by_cases hfe : f ⟨(j.val + ρ - v.val) % ρ, Nat.mod_lt _ hρ⟩ = c
      · simp [hfe]
      · have hne1 : some (f ⟨(j.val + ρ - v.val) % ρ, Nat.mod_lt _ hρ⟩) ≠ some c :=
          fun h => hfe (Option.some.inj h)
        simp [beq_false_of_ne hfe, beq_false_of_ne hne1]
    rw [hright]
    exact sumFin_bij
      (e := fun j : Fin ρ => (⟨(j.val + ρ - v.val) % ρ, Nat.mod_lt _ hρ⟩ : Fin ρ))
      (eInv := fun d : Fin ρ => (⟨(d.val + v.val) % ρ, Nat.mod_lt _ hρ⟩ : Fin ρ))
      (fun j => Fin.ext (by
        show (((j.val + ρ - v.val) % ρ) + v.val) % ρ = j.val
        have hj := j.isLt
        by_cases hcmp : v.val ≤ j.val
        · have h1 : (j.val + ρ - v.val) % ρ = j.val - v.val := by
            have heq : j.val + ρ - v.val = (j.val - v.val) + ρ := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          have heq2 : j.val - v.val + v.val = j.val := by omega
          rw [heq2, Nat.mod_eq_of_lt hj]
        · have h1 : (j.val + ρ - v.val) % ρ = j.val + ρ - v.val := Nat.mod_eq_of_lt (by omega)
          rw [h1]
          have heq2 : j.val + ρ - v.val + v.val = j.val + ρ := by omega
          rw [heq2, Nat.add_mod_right, Nat.mod_eq_of_lt hj]))
      (fun d => Fin.ext (by
        show (((d.val + v.val) % ρ) + ρ - v.val) % ρ = d.val
        have hd := d.isLt
        by_cases hcmp : d.val + v.val < ρ
        · rw [Nat.mod_eq_of_lt hcmp]
          have heq : d.val + v.val + ρ - v.val = d.val + ρ := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hd]
        · have h1 : (d.val + v.val) % ρ = d.val + v.val - ρ := by
            calc (d.val + v.val) % ρ = ((d.val + v.val - ρ) + ρ) % ρ := by congr 1; omega
              _ = (d.val + v.val - ρ) % ρ := Nat.add_mod_right _ ρ
              _ = d.val + v.val - ρ := Nat.mod_eq_of_lt (by omega)
          rw [h1]
          have heq2 : d.val + v.val - ρ + ρ - v.val = d.val := by omega
          rw [heq2, Nat.mod_eq_of_lt hd]))
      (fun d => if f d == c then 1 else 0)
  · -- Right side: bijection on left, no neighbours on right
    have hv_ge : ρ ≤ v.val := by omega
    have hv_sub : v.val - ρ < ρ := by omega
    have hright : sumFin ρ (fun j => g ⟨ρ + j.val, Nat.add_lt_add_left j.isLt ρ⟩) = 0 := by
      apply sumFin_eq_zero; intro j
      simp only [g, bipartiteFactored, hv, ↓reduceDIte]
      have hnj : ¬(ρ + j.val < ρ) := by omega
      simp [hnj]
    rw [hright, Nat.add_zero]
    have hleft : sumFin ρ (fun i => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right ρ ρ)⟩) =
                 sumFin ρ (fun i => if f ⟨((v.val - ρ) + ρ - i.val) % ρ, Nat.mod_lt _ hρ⟩ == c then 1 else 0) := by
      apply sumFin_congr; intro i
      simp only [g, bipartiteFactored, hv, i.isLt, ↓reduceDIte]
      by_cases hfe : f ⟨((v.val - ρ) + ρ - i.val) % ρ, Nat.mod_lt _ hρ⟩ = c
      · simp [hfe]
      · have hne1 : some (f ⟨((v.val - ρ) + ρ - i.val) % ρ, Nat.mod_lt _ hρ⟩) ≠ some c :=
          fun h => hfe (Option.some.inj h)
        simp [beq_false_of_ne hfe, beq_false_of_ne hne1]
    rw [hleft]
    let w := v.val - ρ
    have hw : w < ρ := hv_sub
    exact sumFin_bij
      (e := fun i : Fin ρ => (⟨(w + ρ - i.val) % ρ, Nat.mod_lt _ hρ⟩ : Fin ρ))
      (eInv := fun d : Fin ρ => (⟨(w + ρ - d.val) % ρ, Nat.mod_lt _ hρ⟩ : Fin ρ))
      (fun i => Fin.ext (by
        show (w + ρ - ((w + ρ - i.val) % ρ)) % ρ = i.val
        have hi := i.isLt
        by_cases hcmp : i.val ≤ w
        · have h1 : (w + ρ - i.val) % ρ = w - i.val := by
            have heq : w + ρ - i.val = (w - i.val) + ρ := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          have heq2 : w + ρ - (w - i.val) = i.val + ρ := by omega
          rw [heq2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · have h1 : (w + ρ - i.val) % ρ = w + ρ - i.val := Nat.mod_eq_of_lt (by omega)
          rw [h1]
          have heq2 : w + ρ - (w + ρ - i.val) = i.val := by omega
          rw [heq2, Nat.mod_eq_of_lt hi]))
      (fun d => Fin.ext (by
        show (w + ρ - ((w + ρ - d.val) % ρ)) % ρ = d.val
        have hd := d.isLt
        by_cases hcmp : d.val ≤ w
        · have h1 : (w + ρ - d.val) % ρ = w - d.val := by
            have heq : w + ρ - d.val = (w - d.val) + ρ := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          have heq2 : w + ρ - (w - d.val) = d.val + ρ := by omega
          rw [heq2, Nat.add_mod_right, Nat.mod_eq_of_lt hd]
        · have h1 : (w + ρ - d.val) % ρ = w + ρ - d.val := Nat.mod_eq_of_lt (by omega)
          rw [h1]
          have heq2 : w + ρ - (w + ρ - d.val) = d.val := by omega
          rw [heq2, Nat.mod_eq_of_lt hd]))
      (fun d => if f d == c then 1 else 0)

theorem bipartiteFactored_openEdges_zero (ρ k : Nat) (f : Fin ρ → Fin k) (v : Fin (2 * ρ)) (c : Fin k) :
    (bipartiteFactored ρ k f).openEdges v c = 0 := by
  have h2 := (bipartiteFactored ρ k f).openEdges2_eq_two_mul v c
  have h0 : (bipartiteFactored ρ k f).openEdges2 v c = 0 := by
    simp only [openEdges2, adj, bipartiteFactored]
    apply sumFin_eq_zero; intro x
    apply sumFin_eq_zero; intro y
    by_cases hv : v.val < ρ <;> by_cases hx : x.val < ρ <;> by_cases hy : y.val < ρ
    · have hnx : ¬(ρ ≤ x.val) := by omega
      simp [hv, hx, hnx]
    · have hnx : ¬(ρ ≤ x.val) := by omega
      simp [hv, hx, hnx]
    · have hny : ¬(ρ ≤ y.val) := by omega
      simp [hv, hx, hy, hny]
    · simp [hv, hx, hy]
    · have hny : ¬(ρ ≤ y.val) := by omega
      simp [hv, hx, hy, hny]
    · simp [hv, hx, hy]
    · simp [hv, hx, hy]
    · simp [hv, hx, hy]
  omega

theorem bipartiteFactored_closedEdges (ρ k : Nat) (hρ : 0 < ρ) (f : Fin ρ → Fin k) (v : Fin (2 * ρ)) (c : Fin k) :
    (bipartiteFactored ρ k f).closedEdges v c = countFin ρ (fun d => f d == c) := by
  rw [closedEdges_eq_deg_add_openEdges, bipartiteFactored_deg ρ k hρ, bipartiteFactored_openEdges_zero]
  omega

/-! ### 5.3 Cartesian Product `G₁ □ G₂` and Lemma `CPColourLemma` -/

def cartesianProd {n₁ n₂ k : Nat} (hn₂ : 0 < n₂) (G₁ : ColoredGraph n₁ k) (G₂ : ColoredGraph n₂ k) :
    ColoredGraph (n₁ * n₂) k where
  edge u v :=
    let u₁ : Fin n₁ := ⟨u.val / n₂, div_lt_of_lt_mul_right u.isLt⟩
    let u₂ : Fin n₂ := ⟨u.val % n₂, Nat.mod_lt _ hn₂⟩
    let v₁ : Fin n₁ := ⟨v.val / n₂, div_lt_of_lt_mul_right v.isLt⟩
    let v₂ : Fin n₂ := ⟨v.val % n₂, Nat.mod_lt _ hn₂⟩
    if u₁ = v₁ then G₂.edge u₂ v₂
    else if u₂ = v₂ then G₁.edge u₁ v₁
    else none
  irrefl v := by simp [G₂.irrefl]
  symm u v := by
    dsimp only
    by_cases h1 : (⟨u.val / n₂, div_lt_of_lt_mul_right u.isLt⟩ : Fin n₁) = ⟨v.val / n₂, div_lt_of_lt_mul_right v.isLt⟩
    · rw [h1]; simp [G₂.symm]
    · have h1' : (⟨v.val / n₂, div_lt_of_lt_mul_right v.isLt⟩ : Fin n₁) ≠ ⟨u.val / n₂, div_lt_of_lt_mul_right u.isLt⟩ :=
        fun h => h1 h.symm
      simp only [h1, h1', ↓reduceIte]
      by_cases h2 : (⟨u.val % n₂, Nat.mod_lt _ hn₂⟩ : Fin n₂) = ⟨v.val % n₂, Nat.mod_lt _ hn₂⟩
      · rw [h2]; simp [G₁.symm]
      · have h2' : (⟨v.val % n₂, Nat.mod_lt _ hn₂⟩ : Fin n₂) ≠ ⟨u.val % n₂, Nat.mod_lt _ hn₂⟩ :=
          fun h => h2 h.symm
        simp only [h2, h2', ↓reduceIte]

theorem cartesianProd_deg {n₁ n₂ k : Nat} (hn₂ : 0 < n₂)
    (G₁ : ColoredGraph n₁ k) (G₂ : ColoredGraph n₂ k) (v : Fin (n₁ * n₂)) (c : Fin k) :
    (cartesianProd hn₂ G₁ G₂).deg v c =
    G₁.deg ⟨v.val / n₂, div_lt_of_lt_mul_right v.isLt⟩ c +
    G₂.deg ⟨v.val % n₂, Nat.mod_lt _ hn₂⟩ c := by
  let v₁ : Fin n₁ := ⟨v.val / n₂, div_lt_of_lt_mul_right v.isLt⟩
  let v₂ : Fin n₂ := ⟨v.val % n₂, Nat.mod_lt _ hn₂⟩
  change (cartesianProd hn₂ G₁ G₂).deg v c = G₁.deg v₁ c + G₂.deg v₂ c
  have hprod : (cartesianProd hn₂ G₁ G₂).deg v c =
      sumFin n₁ (fun u₁ => sumFin n₂ (fun u₂ =>
        if (if v₁ = u₁ then G₂.edge v₂ u₂ else if v₂ = u₂ then G₁.edge v₁ u₁ else none) == some c then 1 else 0)) := by
    simp only [deg, countFin]
    exact sumFin_prod_congr hn₂ _ _ (fun _ => rfl)
  rw [hprod]
  simp only [deg, countFin]
  have hsplit : sumFin n₁ (fun u₁ => sumFin n₂ (fun u₂ =>
      if (if v₁ = u₁ then G₂.edge v₂ u₂ else if v₂ = u₂ then G₁.edge v₁ u₁ else none) == some c then 1 else 0)) =
      sumFin n₁ (fun u₁ => if u₁ = v₁ then sumFin n₂ (fun u₂ => if G₂.edge v₂ u₂ == some c then 1 else 0)
                           else (if G₁.edge v₁ u₁ == some c then 1 else 0)) := by
    apply sumFin_congr; intro u₁
    by_cases h1 : u₁ = v₁
    · subst h1
      simp only [↓reduceIte]
    · have h1' : v₁ ≠ u₁ := fun h => h1 h.symm
      simp only [h1, h1', ↓reduceIte]
      have hcongr : sumFin n₂ (fun u₂ => if (if v₂ = u₂ then G₁.edge v₁ u₁ else none) == some c then 1 else 0) =
                    sumFin n₂ (fun u₂ => if u₂ = v₂ then (if G₁.edge v₁ u₁ == some c then 1 else 0) else 0) := by
        apply sumFin_congr; intro u₂
        by_cases h2 : u₂ = v₂
        · subst h2; simp
        · have h2' : v₂ ≠ u₂ := fun h => h2 h.symm
          simp [h2, h2']
      rw [hcongr]
      exact sumFin_ite_eq v₂ (fun _ => if G₁.edge v₁ u₁ == some c then 1 else 0)
  rw [hsplit]
  have hadd : sumFin n₁ (fun u₁ => if u₁ = v₁ then sumFin n₂ (fun u₂ => if G₂.edge v₂ u₂ == some c then 1 else 0)
                                   else (if G₁.edge v₁ u₁ == some c then 1 else 0)) =
              sumFin n₁ (fun u₁ => if G₁.edge v₁ u₁ == some c then 1 else 0) +
              sumFin n₁ (fun u₁ => if u₁ = v₁ then sumFin n₂ (fun u₂ => if G₂.edge v₂ u₂ == some c then 1 else 0) else 0) := by
    rw [← sumFin_add]
    apply sumFin_congr; intro u₁
    by_cases h1 : u₁ = v₁
    · subst h1; simp [G₁.irrefl]
    · simp [h1]
  rw [hadd, sumFin_ite_eq v₁]

theorem cartesianProd_closedEdges {n₁ n₂ k : Nat} (hn₂ : 0 < n₂)
    (G₁ : ColoredGraph n₁ k) (G₂ : ColoredGraph n₂ k) (v : Fin (n₁ * n₂)) (c : Fin k) :
    (cartesianProd hn₂ G₁ G₂).closedEdges v c =
    G₁.closedEdges ⟨v.val / n₂, div_lt_of_lt_mul_right v.isLt⟩ c +
    G₂.closedEdges ⟨v.val % n₂, Nat.mod_lt _ hn₂⟩ c := by
  let v₁ : Fin n₁ := ⟨v.val / n₂, div_lt_of_lt_mul_right v.isLt⟩
  let v₂ : Fin n₂ := ⟨v.val % n₂, Nat.mod_lt _ hn₂⟩
  change (cartesianProd hn₂ G₁ G₂).closedEdges v c = G₁.closedEdges v₁ c + G₂.closedEdges v₂ c
  rw [closedEdges_eq_deg_add_openEdges, closedEdges_eq_deg_add_openEdges, closedEdges_eq_deg_add_openEdges]
  rw [cartesianProd_deg hn₂ G₁ G₂ v c]
  have h2G := (cartesianProd hn₂ G₁ G₂).openEdges2_eq_two_mul v c
  have h21 := G₁.openEdges2_eq_two_mul v₁ c
  have h22 := G₂.openEdges2_eq_two_mul v₂ c
  have hop2 : (cartesianProd hn₂ G₁ G₂).openEdges2 v c = G₁.openEdges2 v₁ c + G₂.openEdges2 v₂ c := by
    have hprod1 : (cartesianProd hn₂ G₁ G₂).openEdges2 v c =
        sumFin n₁ (fun x₁ => sumFin n₂ (fun x₂ => sumFin n₁ (fun y₁ => sumFin n₂ (fun y₂ =>
          if (if v₁ = x₁ then G₂.edge v₂ x₂ else if v₂ = x₂ then G₁.edge v₁ x₁ else none).isSome &&
             (if v₁ = y₁ then G₂.edge v₂ y₂ else if v₂ = y₂ then G₁.edge v₁ y₁ else none).isSome &&
             ((if x₁ = y₁ then G₂.edge x₂ y₂ else if x₂ = y₂ then G₁.edge x₁ y₁ else none) == some c)
          then 1 else 0)))) := by
      have h1 : (cartesianProd hn₂ G₁ G₂).openEdges2 v c =
          sumFin n₁ (fun x₁ => sumFin n₂ (fun x₂ =>
            sumFin (n₁ * n₂) (fun y =>
              if (if v₁ = x₁ then G₂.edge v₂ x₂ else if v₂ = x₂ then G₁.edge v₁ x₁ else none).isSome &&
                 (if v₁ = ⟨y.val / n₂, div_lt_of_lt_mul_right y.isLt⟩ then G₂.edge v₂ ⟨y.val % n₂, Nat.mod_lt _ hn₂⟩
                  else if v₂ = ⟨y.val % n₂, Nat.mod_lt _ hn₂⟩ then G₁.edge v₁ ⟨y.val / n₂, div_lt_of_lt_mul_right y.isLt⟩ else none).isSome &&
                 ((if x₁ = ⟨y.val / n₂, div_lt_of_lt_mul_right y.isLt⟩ then G₂.edge x₂ ⟨y.val % n₂, Nat.mod_lt _ hn₂⟩
                   else if x₂ = ⟨y.val % n₂, Nat.mod_lt _ hn₂⟩ then G₁.edge x₁ ⟨y.val / n₂, div_lt_of_lt_mul_right y.isLt⟩ else none) == some c)
              then 1 else 0))) := by
        simp only [openEdges2, adj]
        exact sumFin_prod_congr hn₂ _ _ (fun _ => rfl)
      rw [h1]
      apply sumFin_congr; intro x₁
      apply sumFin_congr; intro x₂
      exact sumFin_prod_congr hn₂ _ _ (fun _ => rfl)
    rw [hprod1]
    -- Split by x₁ = v₁ (gives G₂.openEdges2) vs x₁ ≠ v₁ (gives G₁.openEdges2)
    have hstep : sumFin n₁ (fun x₁ => sumFin n₂ (fun x₂ => sumFin n₁ (fun y₁ => sumFin n₂ (fun y₂ =>
        if (if v₁ = x₁ then G₂.edge v₂ x₂ else if v₂ = x₂ then G₁.edge v₁ x₁ else none).isSome &&
           (if v₁ = y₁ then G₂.edge v₂ y₂ else if v₂ = y₂ then G₁.edge v₁ y₁ else none).isSome &&
           ((if x₁ = y₁ then G₂.edge x₂ y₂ else if x₂ = y₂ then G₁.edge x₁ y₁ else none) == some c)
        then 1 else 0)))) =
        sumFin n₁ (fun x₁ =>
          if x₁ = v₁ then G₂.openEdges2 v₂ c
          else sumFin n₁ (fun y₁ => if G₁.adj v₁ x₁ && G₁.adj v₁ y₁ && (G₁.edge x₁ y₁ == some c) then 1 else 0)) := by
      apply sumFin_congr; intro x₁
      by_cases hx1 : x₁ = v₁
      · subst hx1
        simp only [↓reduceIte, openEdges2, adj]
        apply sumFin_congr; intro x₂
        have hy : sumFin n₁ (fun y₁ => sumFin n₂ (fun y₂ =>
            if (G₂.edge v₂ x₂).isSome &&
               (if v₁ = y₁ then G₂.edge v₂ y₂ else if v₂ = y₂ then G₁.edge v₁ y₁ else none).isSome &&
               ((if v₁ = y₁ then G₂.edge x₂ y₂ else if x₂ = y₂ then G₁.edge v₁ y₁ else none) == some c)
            then 1 else 0)) =
            sumFin n₁ (fun y₁ => if y₁ = v₁ then sumFin n₂ (fun y₂ =>
              if (G₂.edge v₂ x₂).isSome && (G₂.edge v₂ y₂).isSome && (G₂.edge x₂ y₂ == some c) then 1 else 0) else 0) := by
          apply sumFin_congr; intro y₁
          by_cases hy1 : y₁ = v₁
          · subst hy1; simp
          · have hy1' : v₁ ≠ y₁ := fun h => hy1 h.symm
            simp only [hy1, hy1', ↓reduceIte]
            apply sumFin_eq_zero; intro y₂
            by_cases h2 : v₂ = y₂
            · subst h2
              by_cases hx2 : x₂ = v₂
              · subst hx2; simp [G₂.irrefl]
              · simp [hx2]
            · simp [h2]
        rw [hy, sumFin_ite_eq v₁]
        rfl
      · have hx1' : v₁ ≠ x₁ := fun h => hx1 h.symm
        simp only [hx1, hx1', ↓reduceIte, adj]
        have hx2f : sumFin n₂ (fun x₂ => sumFin n₁ (fun y₁ => sumFin n₂ (fun y₂ =>
            if (if v₂ = x₂ then G₁.edge v₁ x₁ else none).isSome &&
               (if v₁ = y₁ then G₂.edge v₂ y₂ else if v₂ = y₂ then G₁.edge v₁ y₁ else none).isSome &&
               ((if x₁ = y₁ then G₂.edge x₂ y₂ else if x₂ = y₂ then G₁.edge x₁ y₁ else none) == some c)
            then 1 else 0))) =
            sumFin n₂ (fun x₂ => if x₂ = v₂ then sumFin n₁ (fun y₁ =>
              if (G₁.edge v₁ x₁).isSome && (G₁.edge v₁ y₁).isSome && (G₁.edge x₁ y₁ == some c) then 1 else 0) else 0) := by
          apply sumFin_congr; intro x₂
          by_cases hx2 : x₂ = v₂
          · subst hx2
            simp only [↓reduceIte]
            apply sumFin_congr; intro y₁
            by_cases hy1 : y₁ = v₁
            · subst hy1
              simp only [G₁.irrefl, Option.isSome_none, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              apply sumFin_eq_zero; intro y₂
              by_cases hy2 : v₂ = y₂
              · subst hy2; simp [G₂.irrefl]
              · simp [hx1, hy2]
            · have hy1' : v₁ ≠ y₁ := fun h => hy1 h.symm
              simp only [hy1', ↓reduceIte]
              have hy2f : sumFin n₂ (fun y₂ =>
                  if (G₁.edge v₁ x₁).isSome &&
                     (if v₂ = y₂ then G₁.edge v₁ y₁ else none).isSome &&
                     ((if x₁ = y₁ then G₂.edge v₂ y₂ else if v₂ = y₂ then G₁.edge x₁ y₁ else none) == some c)
                  then 1 else 0) =
                  sumFin n₂ (fun y₂ => if y₂ = v₂ then
                    (if (G₁.edge v₁ x₁).isSome && (G₁.edge v₁ y₁).isSome && (G₁.edge x₁ y₁ == some c) then 1 else 0) else 0) := by
                apply sumFin_congr; intro y₂
                by_cases hy2 : y₂ = v₂
                · subst hy2
                  by_cases hxy1 : x₁ = y₁
                  · subst hxy1; simp [G₁.irrefl, G₂.irrefl]
                  · simp [hxy1]
                · have hy2' : v₂ ≠ y₂ := fun h => hy2 h.symm
                  simp [hy2, hy2']
              rw [hy2f, sumFin_ite_eq v₂]
          · have hx2' : v₂ ≠ x₂ := fun h => hx2 h.symm
            simp only [hx2, hx2', ↓reduceIte, Option.isSome_none, Bool.false_and, Bool.false_eq_true]
            apply sumFin_eq_zero; intro y₁
            exact sumFin_zero_fn n₂
        rw [hx2f, sumFin_ite_eq v₂]
        rfl
    rw [hstep]
    have hsplit : sumFin n₁ (fun x₁ =>
        if x₁ = v₁ then G₂.openEdges2 v₂ c
        else sumFin n₁ (fun y₁ => if G₁.adj v₁ x₁ && G₁.adj v₁ y₁ && (G₁.edge x₁ y₁ == some c) then 1 else 0)) =
        G₁.openEdges2 v₁ c + sumFin n₁ (fun x₁ => if x₁ = v₁ then G₂.openEdges2 v₂ c else 0) := by
      change _ = sumFin n₁ (fun x₁ => sumFin n₁ (fun y₁ => if G₁.adj v₁ x₁ && G₁.adj v₁ y₁ && (G₁.edge x₁ y₁ == some c) then 1 else 0)) +
                 sumFin n₁ (fun x₁ => if x₁ = v₁ then G₂.openEdges2 v₂ c else 0)
      rw [← sumFin_add]
      apply sumFin_congr; intro x₁
      by_cases hx1 : x₁ = v₁
      · subst hx1
        have h0 : sumFin n₁ (fun y₁ => if G₁.adj v₁ v₁ && G₁.adj v₁ y₁ && (G₁.edge v₁ y₁ == some c) then 1 else 0) = 0 := by
          apply sumFin_eq_zero; intro y₁
          simp [G₁.adj_irrefl]
        simp only [↓reduceIte, h0, Nat.zero_add]
      · simp [hx1]
    rw [hsplit, sumFin_ite_eq v₁]
  have hd1 : G₁.deg ⟨v.val / n₂, div_lt_of_lt_mul_right v.isLt⟩ c = G₁.deg v₁ c := rfl
  have hd2 : G₂.deg ⟨v.val % n₂, Nat.mod_lt _ hn₂⟩ c = G₂.deg v₂ c := rfl
  omega

/-! ### 5.4 Strong Product `G₁ ⊠ G₂` and Lemma `SPColourLemma` (Mifsud Lemma 2.1) -/

def strongProd {n₁ n₂ k : Nat} (hn₂ : 0 < n₂) (G₁ : ColoredGraph n₁ k) (G₂ : ColoredGraph n₂ k) :
    ColoredGraph (n₁ * n₂) k where
  edge u v :=
    let u₁ : Fin n₁ := ⟨u.val / n₂, div_lt_of_lt_mul_right u.isLt⟩
    let u₂ : Fin n₂ := ⟨u.val % n₂, Nat.mod_lt _ hn₂⟩
    let v₁ : Fin n₁ := ⟨v.val / n₂, div_lt_of_lt_mul_right v.isLt⟩
    let v₂ : Fin n₂ := ⟨v.val % n₂, Nat.mod_lt _ hn₂⟩
    if u₁ = v₁ then G₂.edge u₂ v₂
    else if (u₂ == v₂) || G₂.adj u₂ v₂ then G₁.edge u₁ v₁
    else none
  irrefl v := by simp [G₂.irrefl]
  symm u v := by
    dsimp only
    by_cases h1 : (⟨u.val / n₂, div_lt_of_lt_mul_right u.isLt⟩ : Fin n₁) = ⟨v.val / n₂, div_lt_of_lt_mul_right v.isLt⟩
    · rw [h1]; simp [G₂.symm]
    · have h1' : (⟨v.val / n₂, div_lt_of_lt_mul_right v.isLt⟩ : Fin n₁) ≠ ⟨u.val / n₂, div_lt_of_lt_mul_right u.isLt⟩ :=
        fun h => h1 h.symm
      simp only [h1, h1', ↓reduceIte]
      have hcond : ((⟨u.val % n₂, Nat.mod_lt _ hn₂⟩ : Fin n₂) == ⟨v.val % n₂, Nat.mod_lt _ hn₂⟩ ||
                    G₂.adj ⟨u.val % n₂, Nat.mod_lt _ hn₂⟩ ⟨v.val % n₂, Nat.mod_lt _ hn₂⟩) =
                   ((⟨v.val % n₂, Nat.mod_lt _ hn₂⟩ : Fin n₂) == ⟨u.val % n₂, Nat.mod_lt _ hn₂⟩ ||
                    G₂.adj ⟨v.val % n₂, Nat.mod_lt _ hn₂⟩ ⟨u.val % n₂, Nat.mod_lt _ hn₂⟩) := by
        rw [G₂.adj_symm]
        by_cases h2 : (⟨u.val % n₂, Nat.mod_lt _ hn₂⟩ : Fin n₂) = ⟨v.val % n₂, Nat.mod_lt _ hn₂⟩
        · simp [h2]
        · have h2' : (⟨v.val % n₂, Nat.mod_lt _ hn₂⟩ : Fin n₂) ≠ ⟨u.val % n₂, Nat.mod_lt _ hn₂⟩ := fun h => h2 h.symm
          simp [beq_false_of_ne h2, beq_false_of_ne h2']
      rw [hcond, G₁.symm]

theorem strongProd_deg {n₁ n₂ k : Nat} (hn₂ : 0 < n₂)
    (G₁ : ColoredGraph n₁ k) (G₂ : ColoredGraph n₂ k) (v : Fin (n₁ * n₂)) (c : Fin k) :
    (strongProd hn₂ G₁ G₂).deg v c =
    G₂.deg ⟨v.val % n₂, Nat.mod_lt _ hn₂⟩ c +
    G₁.deg ⟨v.val / n₂, div_lt_of_lt_mul_right v.isLt⟩ c * (1 + G₂.totalDeg ⟨v.val % n₂, Nat.mod_lt _ hn₂⟩) := by
  let v₁ : Fin n₁ := ⟨v.val / n₂, div_lt_of_lt_mul_right v.isLt⟩
  let v₂ : Fin n₂ := ⟨v.val % n₂, Nat.mod_lt _ hn₂⟩
  change (strongProd hn₂ G₁ G₂).deg v c = G₂.deg v₂ c + G₁.deg v₁ c * (1 + G₂.totalDeg v₂)
  have hprod : (strongProd hn₂ G₁ G₂).deg v c =
      sumFin n₁ (fun u₁ => sumFin n₂ (fun u₂ =>
        if (if v₁ = u₁ then G₂.edge v₂ u₂ else if (v₂ == u₂) || G₂.adj v₂ u₂ then G₁.edge v₁ u₁ else none) == some c
        then 1 else 0)) := by
    simp only [deg, countFin]
    exact sumFin_prod_congr hn₂ _ _ (fun _ => rfl)
  rw [hprod]
  simp only [deg, countFin]
  have hstep : sumFin n₁ (fun u₁ => sumFin n₂ (fun u₂ =>
      if (if v₁ = u₁ then G₂.edge v₂ u₂ else if (v₂ == u₂) || G₂.adj v₂ u₂ then G₁.edge v₁ u₁ else none) == some c
      then 1 else 0)) =
      sumFin n₁ (fun u₁ =>
        if u₁ = v₁ then sumFin n₂ (fun u₂ => if G₂.edge v₂ u₂ == some c then 1 else 0)
        else (if G₁.edge v₁ u₁ == some c then 1 else 0) * (1 + G₂.totalDeg v₂)) := by
    apply sumFin_congr; intro u₁
    by_cases h1 : u₁ = v₁
    · subst h1; simp
    · have h1' : v₁ ≠ u₁ := fun h => h1 h.symm
      simp only [h1, h1', ↓reduceIte]
      by_cases hedge : G₁.edge v₁ u₁ = some c
      · simp only [hedge, beq_self_eq_true, ↓reduceIte, Nat.one_mul]
        rw [← closedNbhd_card G₂ v₂]
        simp only [countFin]
        apply sumFin_congr; intro u₂
        have hsym : ((v₂ == u₂) || G₂.adj v₂ u₂) = ((u₂ == v₂) || G₂.adj v₂ u₂) := by
          by_cases h2 : u₂ = v₂
          · subst h2; simp
          · have h2' : v₂ ≠ u₂ := fun h => h2 h.symm
            simp [beq_false_of_ne h2, beq_false_of_ne h2']
        change (if (if (v₂ == u₂ || G₂.adj v₂ u₂) = true then some c else none) == some c then 1 else 0) =
               (if (u₂ == v₂ || G₂.adj v₂ u₂) = true then 1 else 0)
        rw [hsym]
        cases ((u₂ == v₂) || G₂.adj v₂ u₂) <;> simp
      · have hbeq : (G₁.edge v₁ u₁ == some c) = false := beq_false_of_ne hedge
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
        apply sumFin_eq_zero; intro u₂
        cases ((v₂ == u₂) || G₂.adj v₂ u₂) <;> simp [hbeq]
  rw [hstep]
  have hsplit : sumFin n₁ (fun u₁ =>
      if u₁ = v₁ then sumFin n₂ (fun u₂ => if G₂.edge v₂ u₂ == some c then 1 else 0)
      else (if G₁.edge v₁ u₁ == some c then 1 else 0) * (1 + G₂.totalDeg v₂)) =
      sumFin n₁ (fun u₁ => if u₁ = v₁ then sumFin n₂ (fun u₂ => if G₂.edge v₂ u₂ == some c then 1 else 0) else 0) +
      sumFin n₁ (fun u₁ => (if G₁.edge v₁ u₁ == some c then 1 else 0) * (1 + G₂.totalDeg v₂)) := by
    rw [← sumFin_add]
    apply sumFin_congr; intro u₁
    by_cases h1 : u₁ = v₁
    · subst h1; simp [G₁.irrefl]
    · simp [h1]
  rw [hsplit, sumFin_ite_eq v₁, sumFin_mul_right]

theorem strongProd_closedEdges {n₁ n₂ k : Nat} (hn₂ : 0 < n₂)
    (G₁ : ColoredGraph n₁ k) (G₂ : ColoredGraph n₂ k) (v : Fin (n₁ * n₂)) (c : Fin k) :
    (strongProd hn₂ G₁ G₂).closedEdges v c =
    G₂.closedEdges ⟨v.val % n₂, Nat.mod_lt _ hn₂⟩ c * (1 + G₁.totalDeg ⟨v.val / n₂, div_lt_of_lt_mul_right v.isLt⟩) +
    G₁.closedEdges ⟨v.val / n₂, div_lt_of_lt_mul_right v.isLt⟩ c *
      (1 + G₂.totalDeg ⟨v.val % n₂, Nat.mod_lt _ hn₂⟩ + 2 * sumFin k (fun i => G₂.closedEdges ⟨v.val % n₂, Nat.mod_lt _ hn₂⟩ i)) := by
  let v₁ : Fin n₁ := ⟨v.val / n₂, div_lt_of_lt_mul_right v.isLt⟩
  let v₂ : Fin n₂ := ⟨v.val % n₂, Nat.mod_lt _ hn₂⟩
  change (strongProd hn₂ G₁ G₂).closedEdges v c =
    G₂.closedEdges v₂ c * (1 + G₁.totalDeg v₁) +
    G₁.closedEdges v₁ c * (1 + G₂.totalDeg v₂ + 2 * sumFin k (fun i => G₂.closedEdges v₂ i))
  have h2G := (strongProd hn₂ G₁ G₂).closedEdges2_eq_two_mul v c
  have h21 := G₁.closedEdges2_eq_two_mul v₁ c
  have h22 := G₂.closedEdges2_eq_two_mul v₂ c
  have hnbhd : ∀ x : Fin (n₁ * n₂),
      (x == v || (strongProd hn₂ G₁ G₂).adj v x) =
      ((⟨x.val / n₂, div_lt_of_lt_mul_right x.isLt⟩ == v₁ || G₁.adj v₁ ⟨x.val / n₂, div_lt_of_lt_mul_right x.isLt⟩) &&
       (⟨x.val % n₂, Nat.mod_lt _ hn₂⟩ == v₂ || G₂.adj v₂ ⟨x.val % n₂, Nat.mod_lt _ hn₂⟩)) := by
    intro x
    let x₁ : Fin n₁ := ⟨x.val / n₂, div_lt_of_lt_mul_right x.isLt⟩
    let x₂ : Fin n₂ := ⟨x.val % n₂, Nat.mod_lt _ hn₂⟩
    have hxeq : (x = v) ↔ (x₁ = v₁ ∧ x₂ = v₂) := by
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · intro ⟨h1, h2⟩
        apply Fin.ext
        have hv1 : x.val / n₂ = v.val / n₂ := congrArg Fin.val h1
        have hv2 : x.val % n₂ = v.val % n₂ := congrArg Fin.val h2
        have hx := Nat.div_add_mod x.val n₂
        have hv := Nat.div_add_mod v.val n₂
        rw [hv1, hv2] at hx
        omega
    change (x == v || (strongProd hn₂ G₁ G₂).adj v x) = ((x₁ == v₁ || G₁.adj v₁ x₁) && (x₂ == v₂ || G₂.adj v₂ x₂))
    by_cases h1 : x₁ = v₁
    · have h1' : v₁ = x₁ := h1.symm
      have hadj_eq : (strongProd hn₂ G₁ G₂).adj v x = G₂.adj v₂ x₂ := by
        simp only [adj, strongProd]
        change (if v₁ = x₁ then G₂.edge v₂ x₂ else _).isSome = (G₂.edge v₂ x₂).isSome
        simp [h1']
      have h1b : (x₁ == v₁) = true := beq_iff_eq.mpr h1
      rw [hadj_eq, h1b]
      by_cases h2 : x₂ = v₂
      · have hxv : x = v := hxeq.mpr ⟨h1, h2⟩
        have hxvb : (x == v) = true := beq_iff_eq.mpr hxv
        have h2b : (x₂ == v₂) = true := beq_iff_eq.mpr h2
        rw [hxvb, h2b]; rfl
      · have hxv : x ≠ v := fun h => h2 (hxeq.mp h).2
        rw [beq_false_of_ne hxv, beq_false_of_ne h2]; simp
    · have h1' : v₁ ≠ x₁ := fun h => h1 h.symm
      have hxv : x ≠ v := fun h => h1 (hxeq.mp h).1
      have hsym2 : ((v₂ == x₂) || G₂.adj v₂ x₂) = ((x₂ == v₂) || G₂.adj v₂ x₂) := by
        by_cases h2 : x₂ = v₂
        · rw [beq_iff_eq.mpr h2.symm, beq_iff_eq.mpr h2]
        · have h2' : v₂ ≠ x₂ := fun h => h2 h.symm
          rw [beq_false_of_ne h2, beq_false_of_ne h2']
      have hadj_eq : (strongProd hn₂ G₁ G₂).adj v x = ((x₂ == v₂ || G₂.adj v₂ x₂) && G₁.adj v₁ x₁) := by
        simp only [adj, strongProd]
        change (if v₁ = x₁ then G₂.edge v₂ x₂ else if (v₂ == x₂) || G₂.adj v₂ x₂ then G₁.edge v₁ x₁ else none).isSome =
               ((x₂ == v₂ || G₂.adj v₂ x₂) && (G₁.edge v₁ x₁).isSome)
        simp only [h1', ↓reduceIte, hsym2]
        cases (x₂ == v₂ || G₂.adj v₂ x₂) <;> simp
      rw [hadj_eq, beq_false_of_ne hxv, beq_false_of_ne h1, Bool.false_or, Bool.false_or, Bool.and_comm]
  have hcl2 : (strongProd hn₂ G₁ G₂).closedEdges2 v c =
      G₂.closedEdges2 v₂ c * (1 + G₁.totalDeg v₁) +
      G₁.closedEdges2 v₁ c * (1 + G₂.totalDeg v₂ + 2 * sumFin k (fun i => G₂.closedEdges v₂ i)) := by
    have hrew : (strongProd hn₂ G₁ G₂).closedEdges2 v c =
        sumFin n₁ (fun x₁ => sumFin n₂ (fun x₂ => sumFin n₁ (fun y₁ => sumFin n₂ (fun y₂ =>
          if (x₁ == v₁ || G₁.adj v₁ x₁) && (x₂ == v₂ || G₂.adj v₂ x₂) &&
             (y₁ == v₁ || G₁.adj v₁ y₁) && (y₂ == v₂ || G₂.adj v₂ y₂) &&
             ((if x₁ = y₁ then G₂.edge x₂ y₂ else if (x₂ == y₂) || G₂.adj x₂ y₂ then G₁.edge x₁ y₁ else none) == some c)
          then 1 else 0)))) := by
      have hcongr1 : (strongProd hn₂ G₁ G₂).closedEdges2 v c =
          sumFin (n₁ * n₂) (fun x => sumFin (n₁ * n₂) (fun y =>
            if (⟨x.val / n₂, div_lt_of_lt_mul_right x.isLt⟩ == v₁ || G₁.adj v₁ ⟨x.val / n₂, div_lt_of_lt_mul_right x.isLt⟩) &&
               (⟨x.val % n₂, Nat.mod_lt _ hn₂⟩ == v₂ || G₂.adj v₂ ⟨x.val % n₂, Nat.mod_lt _ hn₂⟩) &&
               (⟨y.val / n₂, div_lt_of_lt_mul_right y.isLt⟩ == v₁ || G₁.adj v₁ ⟨y.val / n₂, div_lt_of_lt_mul_right y.isLt⟩) &&
               (⟨y.val % n₂, Nat.mod_lt _ hn₂⟩ == v₂ || G₂.adj v₂ ⟨y.val % n₂, Nat.mod_lt _ hn₂⟩) &&
               ((strongProd hn₂ G₁ G₂).edge x y == some c)
            then 1 else 0)) := by
        simp only [closedEdges2]
        apply sumFin_congr; intro x
        apply sumFin_congr; intro y
        rw [hnbhd x, hnbhd y]
        cases (⟨x.val / n₂, div_lt_of_lt_mul_right x.isLt⟩ == v₁ || G₁.adj v₁ ⟨x.val / n₂, div_lt_of_lt_mul_right x.isLt⟩) <;>
        cases (⟨x.val % n₂, Nat.mod_lt _ hn₂⟩ == v₂ || G₂.adj v₂ ⟨x.val % n₂, Nat.mod_lt _ hn₂⟩) <;>
        cases (⟨y.val / n₂, div_lt_of_lt_mul_right y.isLt⟩ == v₁ || G₁.adj v₁ ⟨y.val / n₂, div_lt_of_lt_mul_right y.isLt⟩) <;>
        cases (⟨y.val % n₂, Nat.mod_lt _ hn₂⟩ == v₂ || G₂.adj v₂ ⟨y.val % n₂, Nat.mod_lt _ hn₂⟩) <;> rfl
      rw [hcongr1]
      have hsp1 : sumFin (n₁ * n₂) (fun x => sumFin (n₁ * n₂) (fun y =>
            if (⟨x.val / n₂, div_lt_of_lt_mul_right x.isLt⟩ == v₁ || G₁.adj v₁ ⟨x.val / n₂, div_lt_of_lt_mul_right x.isLt⟩) &&
               (⟨x.val % n₂, Nat.mod_lt _ hn₂⟩ == v₂ || G₂.adj v₂ ⟨x.val % n₂, Nat.mod_lt _ hn₂⟩) &&
               (⟨y.val / n₂, div_lt_of_lt_mul_right y.isLt⟩ == v₁ || G₁.adj v₁ ⟨y.val / n₂, div_lt_of_lt_mul_right y.isLt⟩) &&
               (⟨y.val % n₂, Nat.mod_lt _ hn₂⟩ == v₂ || G₂.adj v₂ ⟨y.val % n₂, Nat.mod_lt _ hn₂⟩) &&
               ((strongProd hn₂ G₁ G₂).edge x y == some c)
            then 1 else 0)) =
          sumFin n₁ (fun x₁ => sumFin n₂ (fun x₂ => sumFin (n₁ * n₂) (fun y =>
            if (x₁ == v₁ || G₁.adj v₁ x₁) && (x₂ == v₂ || G₂.adj v₂ x₂) &&
               (⟨y.val / n₂, div_lt_of_lt_mul_right y.isLt⟩ == v₁ || G₁.adj v₁ ⟨y.val / n₂, div_lt_of_lt_mul_right y.isLt⟩) &&
               (⟨y.val % n₂, Nat.mod_lt _ hn₂⟩ == v₂ || G₂.adj v₂ ⟨y.val % n₂, Nat.mod_lt _ hn₂⟩) &&
               ((if x₁ = ⟨y.val / n₂, div_lt_of_lt_mul_right y.isLt⟩ then G₂.edge x₂ ⟨y.val % n₂, Nat.mod_lt _ hn₂⟩
                 else if (x₂ == ⟨y.val % n₂, Nat.mod_lt _ hn₂⟩) || G₂.adj x₂ ⟨y.val % n₂, Nat.mod_lt _ hn₂⟩ then G₁.edge x₁ ⟨y.val / n₂, div_lt_of_lt_mul_right y.isLt⟩ else none) == some c)
            then 1 else 0))) :=
        sumFin_prod_congr hn₂ _ _ (fun _ => rfl)
      rw [hsp1]
      apply sumFin_congr; intro x₁
      apply sumFin_congr; intro x₂
      exact sumFin_prod_congr hn₂ _ _ (fun _ => rfl)
    rw [hrew]
    -- Reorder sums to (x₁, y₁) outer and (x₂, y₂) inner!
    have hreord : sumFin n₁ (fun x₁ => sumFin n₂ (fun x₂ => sumFin n₁ (fun y₁ => sumFin n₂ (fun y₂ =>
        if (x₁ == v₁ || G₁.adj v₁ x₁) && (x₂ == v₂ || G₂.adj v₂ x₂) &&
           (y₁ == v₁ || G₁.adj v₁ y₁) && (y₂ == v₂ || G₂.adj v₂ y₂) &&
           ((if x₁ = y₁ then G₂.edge x₂ y₂ else if (x₂ == y₂) || G₂.adj x₂ y₂ then G₁.edge x₁ y₁ else none) == some c)
        then 1 else 0)))) =
        sumFin n₁ (fun x₁ => sumFin n₁ (fun y₁ => sumFin n₂ (fun x₂ => sumFin n₂ (fun y₂ =>
          if (x₁ == v₁ || G₁.adj v₁ x₁) && (y₁ == v₁ || G₁.adj v₁ y₁) &&
             (x₂ == v₂ || G₂.adj v₂ x₂) && (y₂ == v₂ || G₂.adj v₂ y₂) &&
             ((if x₁ = y₁ then G₂.edge x₂ y₂ else if (x₂ == y₂) || G₂.adj x₂ y₂ then G₁.edge x₁ y₁ else none) == some c)
          then 1 else 0)))) := by
      apply sumFin_congr; intro x₁
      rw [sumFin_swap]
      apply sumFin_congr; intro y₁
      apply sumFin_congr; intro x₂
      apply sumFin_congr; intro y₂
      cases (x₁ == v₁ || G₁.adj v₁ x₁) <;> cases (x₂ == v₂ || G₂.adj v₂ x₂) <;>
      cases (y₁ == v₁ || G₁.adj v₁ y₁) <;> cases (y₂ == v₂ || G₂.adj v₂ y₂) <;> rfl
    rw [hreord]
    -- Evaluate inner (x₂, y₂) sum for each (x₁, y₁)
    let M₂ := 1 + G₂.totalDeg v₂ + 2 * sumFin k (fun i => G₂.closedEdges v₂ i)
    have hinner : ∀ x₁ y₁,
        sumFin n₂ (fun x₂ => sumFin n₂ (fun y₂ =>
          if (x₁ == v₁ || G₁.adj v₁ x₁) && (y₁ == v₁ || G₁.adj v₁ y₁) &&
             (x₂ == v₂ || G₂.adj v₂ x₂) && (y₂ == v₂ || G₂.adj v₂ y₂) &&
             ((if x₁ = y₁ then G₂.edge x₂ y₂ else if (x₂ == y₂) || G₂.adj x₂ y₂ then G₁.edge x₁ y₁ else none) == some c)
          then 1 else 0)) =
        (if x₁ = y₁ then (if (x₁ == v₁ || G₁.adj v₁ x₁) then G₂.closedEdges2 v₂ c else 0)
         else (if (x₁ == v₁ || G₁.adj v₁ x₁) && (y₁ == v₁ || G₁.adj v₁ y₁) && (G₁.edge x₁ y₁ == some c) then M₂ else 0)) := by
      intro x₁ y₁
      by_cases hxy : x₁ = y₁
      · subst hxy
        simp only [↓reduceIte, Bool.and_self]
        cases h1 : (x₁ == v₁ || G₁.adj v₁ x₁)
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          apply sumFin_eq_zero; intro x₂; exact sumFin_zero_fn n₂
        · simp only [Bool.true_and, ↓reduceIte, closedEdges2]
      · simp only [hxy, ↓reduceIte]
        by_cases h1 : (x₁ == v₁ || G₁.adj v₁ x₁) && (y₁ == v₁ || G₁.adj v₁ y₁) && (G₁.edge x₁ y₁ == some c)
        · have ⟨h1a, h1b⟩ := Bool.and_eq_true_iff.mp h1
          have ⟨h1x, h1y⟩ := Bool.and_eq_true_iff.mp h1a
          have hRHS : (if ((x₁ == v₁ || G₁.adj v₁ x₁) && (y₁ == v₁ || G₁.adj v₁ y₁) && (G₁.edge x₁ y₁ == some c)) = true then M₂ else 0) = M₂ := by
            simp [h1]
          rw [hRHS, show M₂ = sumFin n₂ (fun x₂ => sumFin n₂ (fun y₂ =>
            if (x₂ == v₂ || G₂.adj v₂ x₂) && (y₂ == v₂ || G₂.adj v₂ y₂) && (x₂ == y₂ || G₂.adj x₂ y₂) then 1 else 0))
            from (closedNbhd_refl_or_adj_pairs G₂ v₂).symm]
          apply sumFin_congr; intro x₂
          apply sumFin_congr; intro y₂
          simp only [h1x, h1y, Bool.true_and]
          cases ((x₂ == y₂) || G₂.adj x₂ y₂) <;> simp [h1b]
        · have hf : ((x₁ == v₁ || G₁.adj v₁ x₁) && (y₁ == v₁ || G₁.adj v₁ y₁) && (G₁.edge x₁ y₁ == some c)) = false := by
            cases h : ((x₁ == v₁ || G₁.adj v₁ x₁) && (y₁ == v₁ || G₁.adj v₁ y₁) && (G₁.edge x₁ y₁ == some c)) <;> simp_all
          simp only [hf, Bool.false_eq_true, ↓reduceIte]
          apply sumFin_eq_zero; intro x₂
          apply sumFin_eq_zero; intro y₂
          cases h1x : (x₁ == v₁ || G₁.adj v₁ x₁) <;> cases h1y : (y₁ == v₁ || G₁.adj v₁ y₁) <;>
            cases h1e : (G₁.edge x₁ y₁ == some c) <;> cases ((x₂ == y₂) || G₂.adj x₂ y₂) <;> simp_all
    rw [sumFin_congr (fun x₁ => sumFin_congr (fun y₁ => hinner x₁ y₁))]
    -- Split into x₁ = y₁ term and x₁ ≠ y₁ term
    have hsplit : sumFin n₁ (fun x₁ => sumFin n₁ (fun y₁ =>
        if x₁ = y₁ then (if (x₁ == v₁ || G₁.adj v₁ x₁) then G₂.closedEdges2 v₂ c else 0)
        else (if (x₁ == v₁ || G₁.adj v₁ x₁) && (y₁ == v₁ || G₁.adj v₁ y₁) && (G₁.edge x₁ y₁ == some c) then M₂ else 0))) =
        sumFin n₁ (fun x₁ => sumFin n₁ (fun y₁ =>
          if y₁ = x₁ then (if (x₁ == v₁ || G₁.adj v₁ x₁) then G₂.closedEdges2 v₂ c else 0) else 0)) +
        sumFin n₁ (fun x₁ => sumFin n₁ (fun y₁ =>
          if (x₁ == v₁ || G₁.adj v₁ x₁) && (y₁ == v₁ || G₁.adj v₁ y₁) && (G₁.edge x₁ y₁ == some c) then M₂ else 0)) := by
      rw [← sumFin_add]
      apply sumFin_congr; intro x₁
      rw [← sumFin_add]
      apply sumFin_congr; intro y₁
      by_cases hxy : x₁ = y₁
      · subst hxy; simp [G₁.irrefl]
      · have hyx : y₁ ≠ x₁ := fun h => hxy h.symm
        simp [hxy, hyx]
    rw [hsplit]
    have hterm1 : sumFin n₁ (fun x₁ => sumFin n₁ (fun y₁ =>
        if y₁ = x₁ then (if (x₁ == v₁ || G₁.adj v₁ x₁) then G₂.closedEdges2 v₂ c else 0) else 0)) =
        G₂.closedEdges2 v₂ c * (1 + G₁.totalDeg v₁) := by
      have h1 : sumFin n₁ (fun x₁ => sumFin n₁ (fun y₁ =>
          if y₁ = x₁ then (if (x₁ == v₁ || G₁.adj v₁ x₁) then G₂.closedEdges2 v₂ c else 0) else 0)) =
          sumFin n₁ (fun x₁ => (if (x₁ == v₁ || G₁.adj v₁ x₁) then 1 else 0) * G₂.closedEdges2 v₂ c) := by
        apply sumFin_congr; intro x₁
        rw [sumFin_ite_eq x₁]
        cases (x₁ == v₁ || G₁.adj v₁ x₁) <;> simp
      rw [h1, sumFin_mul_right]
      change countFin n₁ (fun x₁ => x₁ == v₁ || G₁.adj v₁ x₁) * G₂.closedEdges2 v₂ c = _
      rw [closedNbhd_card G₁ v₁, Nat.mul_comm]
    have hterm2 : sumFin n₁ (fun x₁ => sumFin n₁ (fun y₁ =>
        if (x₁ == v₁ || G₁.adj v₁ x₁) && (y₁ == v₁ || G₁.adj v₁ y₁) && (G₁.edge x₁ y₁ == some c) then M₂ else 0)) =
        G₁.closedEdges2 v₁ c * M₂ := by
      have h1 : sumFin n₁ (fun x₁ => sumFin n₁ (fun y₁ =>
          if (x₁ == v₁ || G₁.adj v₁ x₁) && (y₁ == v₁ || G₁.adj v₁ y₁) && (G₁.edge x₁ y₁ == some c) then M₂ else 0)) =
          sumFin n₁ (fun x₁ => sumFin n₁ (fun y₁ =>
            (if (x₁ == v₁ || G₁.adj v₁ x₁) && (y₁ == v₁ || G₁.adj v₁ y₁) && (G₁.edge x₁ y₁ == some c) then 1 else 0) * M₂)) := by
        apply sumFin_congr; intro x₁; apply sumFin_congr; intro y₁
        cases ((x₁ == v₁ || G₁.adj v₁ x₁) && (y₁ == v₁ || G₁.adj v₁ y₁) && (G₁.edge x₁ y₁ == some c)) <;> simp
      rw [h1]
      have h2 : sumFin n₁ (fun x₁ => sumFin n₁ (fun y₁ =>
          (if (x₁ == v₁ || G₁.adj v₁ x₁) && (y₁ == v₁ || G₁.adj v₁ y₁) && (G₁.edge x₁ y₁ == some c) then 1 else 0) * M₂)) =
          sumFin n₁ (fun x₁ => (sumFin n₁ (fun y₁ =>
            if (x₁ == v₁ || G₁.adj v₁ x₁) && (y₁ == v₁ || G₁.adj v₁ y₁) && (G₁.edge x₁ y₁ == some c) then 1 else 0)) * M₂) :=
        sumFin_congr (fun x₁ => sumFin_mul_right n₁ M₂ _)
      rw [h2, sumFin_mul_right]
      rfl
    rw [hterm1, hterm2]
  -- Cancel factor of 2 from 2 * closedEdges = 2 * (...)
  rw [h2G, h21, h22] at hcl2
  have hmul : 2 * (G₂.closedEdges v₂ c * (1 + G₁.totalDeg v₁) +
                   G₁.closedEdges v₁ c * (1 + G₂.totalDeg v₂ + 2 * sumFin k (fun i => G₂.closedEdges v₂ i))) =
              (2 * G₂.closedEdges v₂ c) * (1 + G₁.totalDeg v₁) +
              (2 * G₁.closedEdges v₁ c) * (1 + G₂.totalDeg v₂ + 2 * sumFin k (fun i => G₂.closedEdges v₂ i)) := by
    rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
  omega

end ColoredGraph

/-! ## Section 6: Theorem 2 (Matching Lower Bound for ALL `k ≥ 4`) & Exact Resolution of BCC 30.17 -/

/-- Monochromatic factor `F_j` for colour `j < q`:
`F_0 = K_{b+1}` and `F_{j'+1} = K_{b-j'} □ K_{2(j'+1), 2(j'+1)}`.
Every vertex has colour-`j` degree `b + j` and closed-neighbourhood count `(b+1-j)*(b-j)/2 + 2*j`. -/
def lowFactor (b k : Nat) : (j : Nat) → (hj : j < k) → Σ n : Nat, ColoredGraph n k
  | 0, hj => ⟨b + 1, ColoredGraph.completeGraph (b + 1) k ⟨0, hj⟩⟩
  | j' + 1, hj =>
    ⟨(b - j') * (2 * (2 * (j' + 1))),
      ColoredGraph.cartesianProd (by omega : 0 < 2 * (2 * (j' + 1)))
        (ColoredGraph.completeGraph (b - j') k ⟨j' + 1, hj⟩)
        (ColoredGraph.bipartiteFactored (2 * (j' + 1)) k (fun _ => ⟨j' + 1, hj⟩))⟩

theorem lowFactor_nonempty (b k : Nat) : (j : Nat) → (hj : j < k) → (hb : j < b) →
    0 < (lowFactor b k j hj).1
  | 0, _, _ => Nat.succ_pos b
  | j' + 1, _, hb => Nat.mul_pos (by omega) (by omega)

theorem lowFactor_deg (b k : Nat) : (j : Nat) → (hj : j < k) → (hb : j < b) →
    ∀ (v : Fin (lowFactor b k j hj).1) (c : Fin k),
    (lowFactor b k j hj).2.deg v c = if c.val = j then b + j else 0
  | 0, hj, _, v, c => by
    dsimp only [lowFactor] at v ⊢
    rw [ColoredGraph.completeGraph_deg]
    by_cases hc : c.val = 0
    · have hce : c = ⟨0, hj⟩ := Fin.ext hc
      simp [hce]
    · have hne : c ≠ ⟨0, hj⟩ := fun h => hc (congrArg Fin.val h)
      simp [hc, hne]
  | j' + 1, hj, hb, v, c => by
    dsimp only [lowFactor] at v ⊢
    rw [ColoredGraph.cartesianProd_deg, ColoredGraph.completeGraph_deg,
        ColoredGraph.bipartiteFactored_deg (2 * (j' + 1)) k (by omega)]
    by_cases hc : c.val = j' + 1
    · have hce : c = ⟨j' + 1, hj⟩ := Fin.ext hc
      subst hce
      have hcnt : countFin (2 * (j' + 1)) (fun _ : Fin (2 * (j' + 1)) => (⟨j' + 1, hj⟩ : Fin k) == ⟨j' + 1, hj⟩) = 2 * (j' + 1) := by
        simp [countFin, sumFin_const]
      simp only [↓reduceIte, hcnt]
      omega
    · have hne : c ≠ ⟨j' + 1, hj⟩ := fun h => hc (congrArg Fin.val h)
      have hbeq : ((⟨j' + 1, hj⟩ : Fin k) == c) = false := beq_false_of_ne (fun h => hne h.symm)
      have hcnt : countFin (2 * (j' + 1)) (fun _ : Fin (2 * (j' + 1)) => (⟨j' + 1, hj⟩ : Fin k) == c) = 0 := by
        simp [countFin, hbeq, sumFin_zero_fn]
      simp [hc, hne, hcnt]

theorem lowFactor_closedEdges (b k : Nat) : (j : Nat) → (hj : j < k) → (hb : j < b) →
    ∀ (v : Fin (lowFactor b k j hj).1) (c : Fin k),
    (lowFactor b k j hj).2.closedEdges v c = if c.val = j then (b + 1 - j) * (b - j) / 2 + 2 * j else 0
  | 0, hj, _, v, c => by
    dsimp only [lowFactor] at v ⊢
    rw [ColoredGraph.completeGraph_closedEdges]
    by_cases hc : c.val = 0
    · have hce : c = ⟨0, hj⟩ := Fin.ext hc
      simp [hce]
    · have hne : c ≠ ⟨0, hj⟩ := fun h => hc (congrArg Fin.val h)
      simp [hc, hne]
  | j' + 1, hj, hb, v, c => by
    dsimp only [lowFactor] at v ⊢
    rw [ColoredGraph.cartesianProd_closedEdges, ColoredGraph.completeGraph_closedEdges,
        ColoredGraph.bipartiteFactored_closedEdges (2 * (j' + 1)) k (by omega)]
    by_cases hc : c.val = j' + 1
    · have hce : c = ⟨j' + 1, hj⟩ := Fin.ext hc
      subst hce
      have hcnt : countFin (2 * (j' + 1)) (fun _ : Fin (2 * (j' + 1)) => (⟨j' + 1, hj⟩ : Fin k) == ⟨j' + 1, hj⟩) = 2 * (j' + 1) := by
        simp [countFin, sumFin_const]
      have h1 : b + 1 - (j' + 1) = b - j' := by omega
      have h2 : b - j' - 1 = b - (j' + 1) := by omega
      simp only [↓reduceIte, hcnt, h1, h2]
    · have hne : c ≠ ⟨j' + 1, hj⟩ := fun h => hc (congrArg Fin.val h)
      have hbeq : ((⟨j' + 1, hj⟩ : Fin k) == c) = false := beq_false_of_ne (fun h => hne h.symm)
      have hcnt : countFin (2 * (j' + 1)) (fun _ : Fin (2 * (j' + 1)) => (⟨j' + 1, hj⟩ : Fin k) == c) = 0 := by
        simp [countFin, hbeq, sumFin_zero_fn]
      simp [hc, hne, hcnt]

/-- Iterated Cartesian product `F = F_0 □ F_1 □ ... □ F_{q'}` for `q = q' + 1` colours `0, ..., q'`. -/
def lowProd (b k : Nat) : (q' : Nat) → (hq : q' + 1 ≤ k) → (hb : q' + 1 ≤ b) → Σ n : Nat, ColoredGraph n k
  | 0, hq, _ => lowFactor b k 0 (by omega)
  | q' + 1, hq, hb =>
    let prev := lowProd b k q' (by omega) (by omega)
    let cur := lowFactor b k (q' + 1) (by omega)
    ⟨prev.1 * cur.1,
      ColoredGraph.cartesianProd (lowFactor_nonempty b k (q' + 1) (by omega) (by omega)) prev.2 cur.2⟩

theorem lowProd_nonempty (b k : Nat) : (q' : Nat) → (hq : q' + 1 ≤ k) → (hb : q' + 1 ≤ b) →
    0 < (lowProd b k q' hq hb).1
  | 0, hq, hb => lowFactor_nonempty b k 0 (by omega) (by omega)
  | q' + 1, hq, hb =>
    Nat.mul_pos (lowProd_nonempty b k q' (by omega) (by omega))
                (lowFactor_nonempty b k (q' + 1) (by omega) (by omega))

theorem lowProd_deg (b k : Nat) : (q' : Nat) → (hq : q' + 1 ≤ k) → (hb : q' + 1 ≤ b) →
    ∀ (v : Fin (lowProd b k q' hq hb).1) (c : Fin k),
    (lowProd b k q' hq hb).2.deg v c = if c.val < q' + 1 then b + c.val else 0
  | 0, hq, hb, v, c => by
    dsimp only [lowProd] at v ⊢
    rw [lowFactor_deg b k 0 (by omega) (by omega)]
    by_cases hc : c.val = 0
    · simp [hc]
    · have hlt : ¬(c.val < 1) := by omega
      simp [hc, hlt]
  | q' + 1, hq, hb, v, c => by
    dsimp only [lowProd] at v ⊢
    rw [ColoredGraph.cartesianProd_deg,
        lowProd_deg b k q' (by omega) (by omega),
        lowFactor_deg b k (q' + 1) (by omega) (by omega)]
    by_cases hlt : c.val < q' + 1
    · have hne : c.val ≠ q' + 1 := by omega
      have hlt2 : c.val < q' + 2 := by omega
      simp [hlt, hne, hlt2]
    · by_cases heq : c.val = q' + 1
      · simp [heq]
      · have hlt2 : ¬(c.val < q' + 2) := by omega
        simp [hlt, heq, hlt2]

theorem lowProd_closedEdges (b k : Nat) : (q' : Nat) → (hq : q' + 1 ≤ k) → (hb : q' + 1 ≤ b) →
    ∀ (v : Fin (lowProd b k q' hq hb).1) (c : Fin k),
    (lowProd b k q' hq hb).2.closedEdges v c =
    if c.val < q' + 1 then (b + 1 - c.val) * (b - c.val) / 2 + 2 * c.val else 0
  | 0, hq, hb, v, c => by
    dsimp only [lowProd] at v ⊢
    rw [lowFactor_closedEdges b k 0 (by omega) (by omega)]
    by_cases hc : c.val = 0
    · simp [hc]
    · have hlt : ¬(c.val < 1) := by omega
      simp [hc, hlt]
  | q' + 1, hq, hb, v, c => by
    dsimp only [lowProd] at v ⊢
    rw [ColoredGraph.cartesianProd_closedEdges,
        lowProd_closedEdges b k q' (by omega) (by omega),
        lowFactor_closedEdges b k (q' + 1) (by omega) (by omega)]
    by_cases hlt : c.val < q' + 1
    · have hne : c.val ≠ q' + 1 := by omega
      have hlt2 : c.val < q' + 2 := by omega
      simp [hlt, hne, hlt2]
    · by_cases heq : c.val = q' + 1
      · simp [heq]
      · have hlt2 : ¬(c.val < q' + 2) := by omega
        simp [hlt, heq, hlt2]

/-- General matching-assignment helper: given `m` colours `q, ..., q + m - 1` with multiplicities
`mult : Fin m → Nat`, build an explicit function `Fin (sumFin m mult) → Fin k` attaining each multiplicity! -/
def assignColors (k q : Nat) : (m : Nat) → (hm : q + m ≤ k) → (mult : Fin m → Nat) → Fin (sumFin m mult) → Fin k
  | 0, _, _, d => Fin.elim0 d
  | m + 1, hm, mult, d =>
    if hlt : d.val < sumFin m (fun i => mult i.castSucc) then
      assignColors k q m (by omega) (fun i => mult i.castSucc) ⟨d.val, hlt⟩
    else
      ⟨q + m, by omega⟩

theorem countFin_assignColors (k q : Nat) (m : Nat) (hm : q + m ≤ k) (mult : Fin m → Nat) (c : Fin k) :
    countFin (sumFin m mult) (fun d => assignColors k q m hm mult d == c) =
    if h : q ≤ c.val ∧ c.val < q + m then mult ⟨c.val - q, by omega⟩ else 0 := by
  induction m with
  | zero =>
    have hno : ¬(q ≤ c.val ∧ c.val < q + 0) := by omega
    simp only [hno, ↓reduceDIte]
    rfl
  | succ m ih =>
    let S := sumFin m (fun i => mult i.castSucc)
    let M := mult ⟨m, Nat.lt_succ_self m⟩
    have hsp : countFin (sumFin (m + 1) mult) (fun d => assignColors k q (m + 1) hm mult d == c) =
               sumFin S (fun i => if assignColors k q (m + 1) hm mult ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right S M)⟩ == c then 1 else 0) +
               sumFin M (fun j => if assignColors k q (m + 1) hm mult ⟨S + j.val, Nat.add_lt_add_left j.isLt S⟩ == c then 1 else 0) :=
      sumFin_split S M (fun d => if assignColors k q (m + 1) hm mult d == c then 1 else 0)
    have hleft : sumFin S (fun i => if assignColors k q (m + 1) hm mult ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right S M)⟩ == c then 1 else 0) =
                 countFin S (fun i => assignColors k q m (by omega) (fun j => mult j.castSucc) i == c) := by
      simp only [countFin]
      apply sumFin_congr; intro i
      have hi : i.val < sumFin m (fun i => mult i.castSucc) := i.isLt
      simp only [assignColors, hi, ↓reduceDIte]
      rfl
    have hright : sumFin M (fun j => if assignColors k q (m + 1) hm mult ⟨S + j.val, Nat.add_lt_add_left j.isLt S⟩ == c then 1 else 0) =
                  if c.val = q + m then M else 0 := by
      have hcongr : sumFin M (fun j => if assignColors k q (m + 1) hm mult ⟨S + j.val, Nat.add_lt_add_left j.isLt S⟩ == c then 1 else 0) =
                    sumFin M (fun _ => if c.val = q + m then 1 else 0) := by
        apply sumFin_congr; intro j
        have hnot : ¬(S + j.val < sumFin m (fun i => mult i.castSucc)) := by dsimp only [S]; omega
        simp only [assignColors, hnot, ↓reduceDIte]
        by_cases hc : c.val = q + m
        · have hce : (⟨q + m, by omega⟩ : Fin k) = c := Fin.ext hc.symm
          simp [hc, hce]
        · have hne : (⟨q + m, by omega⟩ : Fin k) ≠ c := fun h => hc (congrArg Fin.val h).symm
          simp [hc, beq_false_of_ne hne]
      rw [hcongr]
      by_cases hc : c.val = q + m
      · simp only [hc, ↓reduceIte, sumFin_const, Nat.mul_one]
      · simp only [hc, ↓reduceIte, sumFin_zero_fn]
    rw [hsp, hleft, hright, ih (by omega) (fun i => mult i.castSucc)]
    by_cases hc1 : q ≤ c.val ∧ c.val < q + m
    · have hc2 : c.val ≠ q + m := by omega
      have hc3 : q ≤ c.val ∧ c.val < q + (m + 1) := by omega
      simp only [hc1, hc2, hc3, and_self, ↓reduceDIte, ↓reduceIte, Nat.add_zero]
      rfl
    · by_cases hc2 : c.val = q + m
      · split
        · contradiction
        · simp only [hc2, Nat.zero_add]
          split
          · have hidx : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = ⟨q + m - q, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            exact congrArg mult hidx
          · omega
      · have hc3 : ¬(q ≤ c.val ∧ c.val < q + (m + 1)) := by omega
        simp only [hc1, hc2, hc3, ↓reduceDIte, ↓reduceIte]

theorem sumFin_range_down (r : Nat) :
    2 * sumFin r (fun j => r - 1 - j.val) = r * (r - 1) := by
  induction r with
  | zero => simp [sumFin_zero]
  | succ r ih =>
    rw [sumFin_succ]
    have hshift : sumFin r (fun i : Fin r => r + 1 - 1 - i.castSucc.val) =
                  sumFin r (fun i : Fin r => (r - 1 - i.val) + 1) := by
      apply sumFin_congr; intro i
      have hi := i.isLt
      simp only [Fin.val_castSucc]
      omega
    rw [hshift, sumFin_add, sumFin_const]
    have hlast : r + 1 - 1 - (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)).val = 0 := by simp
    rw [hlast]
    have hsub : r + 1 - 1 = r := Nat.add_sub_cancel r 1
    rw [hsub]
    have hmul : (r + 1) * r = r * (r - 1) + 2 * r := by
      cases r with
      | zero => simp
      | succ d =>
        simp only [Nat.add_sub_cancel]
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_succ, Nat.two_mul, Nat.add_mul, Nat.one_mul]
        omega
    omega

theorem sumFin_shift_t (r t : Nat) :
    2 * sumFin r (fun j => t + j.val) = 2 * r * t + r * (r - 1) := by
  induction r with
  | zero => simp [sumFin_zero]
  | succ r ih =>
    rw [sumFin_succ]
    have hcast : sumFin r (fun i : Fin r => t + i.castSucc.val) = sumFin r (fun i : Fin r => t + i.val) := rfl
    rw [hcast]
    have hsub : r + 1 - 1 = r := Nat.add_sub_cancel r 1
    rw [hsub]
    have hlast : (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)).val = r := rfl
    rw [hlast]
    have hmul : (r + 1) * r = r * (r - 1) + 2 * r := by
      cases r with
      | zero => simp
      | succ d =>
        simp only [Nat.add_sub_cancel]
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_succ, Nat.two_mul, Nat.add_mul, Nat.one_mul]
        omega
    have hmul2 : 2 * (r + 1) * t = 2 * r * t + 2 * t := by
      rw [Nat.mul_add, Nat.add_mul]
    omega

/-- **Theorem 2 (Matching Lower Bound — Complete Elementary Construction):**
For EVERY `k ≥ 4` and EVERY `q` with `1 ≤ q` and `3 * q < k`, `BCCUnbounded k q` holds!
(Uses ZERO external theorems: only `K_m`, cyclic-factored `K_{ρ,ρ}`, `□`, and `⊠`.) -/
theorem bccUnbounded_of_3q_lt {k q : Nat} (hk4 : 4 ≤ k) (hq1 : 1 ≤ q) (h3qk : 3 * q < k) :
    BCCUnbounded k q := by
  have hqk : q < k := by omega
  let r := k - q
  have hr3 : 3 ≤ r := by omega
  have hr2q1 : 2 * q + 1 ≤ r := by omega
  let b := 4 * k * k + 10
  have hqb : q + 2 ≤ b := by
    have hk2 : 4 * k ≤ 4 * k * k := Nat.le_mul_of_pos_right (4 * k) (by omega)
    omega
  -- Fixed prefix p_i = b + i for i < q
  refine ⟨hq1, hqk, fun i => b + i.val, fun N => ?_⟩
  -- Build F = lowProd b k (q - 1) (colours 0..q-1)
  let F := lowProd b k (q - 1) (by omega) (by omega)
  have hFn : 0 < F.1 := lowProd_nonempty b k (q - 1) (by omega) (by omega)
  -- Build K = bipartiteFactored ρ_K k (assigning r - 1 - j matchings to colour q + j)
  let multK : Fin r → Nat := fun j => r - 1 - j.val
  let ρK := sumFin r multK
  have h2ρK : 2 * ρK = r * (r - 1) := sumFin_range_down r
  have hρK_pos : 0 < ρK := by
    have h1 : 6 ≤ r * (r - 1) := by
      have : 3 * 2 ≤ r * (r - 1) := Nat.mul_le_mul hr3 (by omega)
      omega
    omega
  let K := ColoredGraph.bipartiteFactored ρK k (assignColors k q r (by omega) multK)
  have hKn : 0 < 2 * ρK := by omega
  -- Build M = F □ K
  let M := ColoredGraph.cartesianProd hKn F.2 K
  have hMn : 0 < F.1 * (2 * ρK) := Nat.mul_pos hFn hKn
  -- Exact degree and closedEdges formulas for M (independent of vertex!)
  let degM : Fin k → Nat := fun c => if c.val < q then b + c.val else k - 1 - c.val
  let clM : Fin k → Nat := fun c =>
    if c.val < q then (b + 1 - c.val) * (b - c.val) / 2 + 2 * c.val else k - 1 - c.val
  have hM_deg : ∀ v c, M.deg v c = degM c := by
    intro v c
    simp only [M, degM]
    rw [ColoredGraph.cartesianProd_deg, lowProd_deg b k (q - 1) (by omega) (by omega),
        ColoredGraph.bipartiteFactored_deg ρK k hρK_pos, countFin_assignColors]
    have hqeq : q - 1 + 1 = q := by omega
    rw [hqeq]
    by_cases hlt : c.val < q
    · have hno : ¬(q ≤ c.val ∧ c.val < q + r) := by omega
      simp only [hlt, hno, ↓reduceIte, ↓reduceDIte, Nat.add_zero]
    · have hyes : q ≤ c.val ∧ c.val < q + r := by omega
      simp only [hlt, hyes, and_self, ↓reduceIte, ↓reduceDIte, Nat.zero_add]
      dsimp only [multK]
      omega
  have hM_cl : ∀ v c, M.closedEdges v c = clM c := by
    intro v c
    simp only [M, clM]
    rw [ColoredGraph.cartesianProd_closedEdges, lowProd_closedEdges b k (q - 1) (by omega) (by omega),
        ColoredGraph.bipartiteFactored_closedEdges ρK k hρK_pos, countFin_assignColors]
    have hqeq : q - 1 + 1 = q := by omega
    rw [hqeq]
    by_cases hlt : c.val < q
    · have hno : ¬(q ≤ c.val ∧ c.val < q + r) := by omega
      simp only [hlt, hno, ↓reduceIte, ↓reduceDIte, Nat.add_zero]
    · have hyes : q ≤ c.val ∧ c.val < q + r := by omega
      simp only [hlt, hyes, and_self, ↓reduceIte, ↓reduceDIte, Nat.zero_add]
      dsimp only [multK]
      omega
  let μ := sumFin k degM
  let sumClM := sumFin k clM
  let W := 1 + μ + 2 * sumClM
  have hM_totDeg : ∀ v, M.totalDeg v = μ := by
    intro v
    rw [ColoredGraph.totalDeg_eq_sum_deg]
    exact sumFin_congr (fun c => hM_deg v c)
  -- KEY BOUNDARY INEQUALITY: (D_{q-1} - (r - 1)) * r > W
  let Dq := (b + 1 - (q - 1)) * (b - (q - 1)) / 2 + 2 * (q - 1)
  have hBoundary : W < (Dq - (r - 1)) * r ∧ r - 1 < Dq := by
    have h2Dq : 2 * Dq = (b + 1 - (q - 1)) * (b - (q - 1)) + 4 * (q - 1) := by
      have he := succ_mul_even (b - (q - 1))
      have hsub : b + 1 - (q - 1) = (b - (q - 1)) + 1 := by omega
      dsimp only [Dq]
      rw [hsub]
      omega
    have h2Dq_ge : (b - q) * (b - q) ≤ 2 * Dq := by
      have h1 : b - q ≤ b + 1 - (q - 1) := by omega
      have h2 : b - q ≤ b - (q - 1) := by omega
      have hmul := Nat.mul_le_mul h1 h2
      omega
    -- Upper bound 2 * μ ≤ 2 * (q * (b + q)) + r * r
    have hμ_le : 2 * μ ≤ 2 * (q * (b + q)) + r * r := by
      have hsplit_k : k = q + r := by omega
      have hcast : μ = sumFin (q + r) (fun c => degM ⟨c.val, hsplit_k.symm ▸ c.isLt⟩) := by
        dsimp only [μ]
        exact sumFin_bij (e := fun c : Fin k => (⟨c.val, hsplit_k ▸ c.isLt⟩ : Fin (q + r)))
                         (eInv := fun c : Fin (q + r) => (⟨c.val, hsplit_k.symm ▸ c.isLt⟩ : Fin k))
                         (fun _ => Fin.ext rfl) (fun _ => Fin.ext rfl)
                         (fun c => degM ⟨c.val, hsplit_k.symm ▸ c.isLt⟩)
      rw [hcast, sumFin_split q r]
      dsimp only
      have hlow : sumFin q (fun i => degM ⟨i.val, by omega⟩) ≤ q * (b + q) := by
        rw [← sumFin_const q (b + q)]
        apply sumFin_le; intro i
        simp only [degM, i.isLt, ↓reduceIte]
        omega
      have hhigh : sumFin r (fun j => degM ⟨q + j.val, by omega⟩) = ρK := by
        apply sumFin_congr; intro j
        have hnot : ¬(q + j.val < q) := by omega
        simp only [degM, hnot, ↓reduceIte, multK]
        omega
      rw [hhigh]
      have hrr : r * (r - 1) ≤ r * r := Nat.mul_le_mul_left r (Nat.sub_le r 1)
      omega
    -- Upper bound 2 * sumClM ≤ q * (b * b + b + 4 * q) + r * r
    have hCl_le : 2 * sumClM ≤ q * (b * b + b + 4 * q) + r * r := by
      have hsplit_k : k = q + r := by omega
      have hcast : sumClM = sumFin (q + r) (fun c => clM ⟨c.val, hsplit_k.symm ▸ c.isLt⟩) := by
        dsimp only [sumClM]
        exact sumFin_bij (e := fun c : Fin k => (⟨c.val, hsplit_k ▸ c.isLt⟩ : Fin (q + r)))
                         (eInv := fun c : Fin (q + r) => (⟨c.val, hsplit_k.symm ▸ c.isLt⟩ : Fin k))
                         (fun _ => Fin.ext rfl) (fun _ => Fin.ext rfl)
                         (fun c => clM ⟨c.val, hsplit_k.symm ▸ c.isLt⟩)
      rw [hcast, sumFin_split q r]
      dsimp only
      have hlow : 2 * sumFin q (fun i => clM ⟨i.val, by omega⟩) ≤ q * (b * b + b + 4 * q) := by
        rw [← sumFin_mul_left, ← sumFin_const q (b * b + b + 4 * q)]
        apply sumFin_le; intro i
        simp only [clM, i.isLt, ↓reduceIte]
        have he := succ_mul_even (b - i.val)
        have hsub : b + 1 - i.val = (b - i.val) + 1 := by omega
        have h2i : 2 * ((b + 1 - i.val) * (b - i.val) / 2 + 2 * i.val) =
                   (b + 1 - i.val) * (b - i.val) + 4 * i.val := by
          rw [hsub]; omega
        have hm1 : (b + 1 - i.val) * (b - i.val) ≤ (b + 1) * b :=
          Nat.mul_le_mul (by omega) (by omega)
        have hm2 : (b + 1) * b = b * b + b := by rw [Nat.add_mul, Nat.one_mul]
        omega
      have hhigh : sumFin r (fun j => clM ⟨q + j.val, by omega⟩) = ρK := by
        apply sumFin_congr; intro j
        have hnot : ¬(q + j.val < q) := by omega
        simp only [clM, hnot, ↓reduceIte, multK]
        omega
      rw [hhigh]
      have hrr : r * (r - 1) ≤ r * r := Nat.mul_le_mul_left r (Nat.sub_le r 1)
      omega
    -- Combine: 2 * W ≤ 2*q*(b*b) + 4*(q*b) + 10*(q*q) + 3*(r*r) + 2
    have h2W_le : 2 * W ≤ 2 * q * (b * b) + 4 * (q * b) + 10 * (q * q) + 3 * (r * r) + 2 := by
      have h1 : 2 * (q * (b + q)) = 2 * (q * b) + 2 * (q * q) := by
        rw [Nat.mul_add, Nat.mul_add]
      have h2 : 2 * (q * (b * b + b + 4 * q)) = 2 * q * (b * b) + 2 * (q * b) + 8 * (q * q) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
        have ha : 2 * (q * (b * b)) = 2 * q * (b * b) := (Nat.mul_assoc 2 q (b * b)).symm
        have hc : 2 * (q * (4 * q)) = 8 * (q * q) := by
          rw [Nat.mul_left_comm q 4 q, ← Nat.mul_assoc]
        omega
      omega
    -- First show r - 1 < Dq
    have hDq_gt : r - 1 < Dq := by
      have hbq : 2 * k ≤ b - q := by
        have hk2 : 4 * k ≤ 4 * k * k := Nat.le_mul_of_pos_right (4 * k) (by omega)
        omega
      have hsq : 4 * k * k ≤ (b - q) * (b - q) := by
        have h1 := Nat.mul_le_mul hbq hbq
        have h2 : (2 * k) * (2 * k) = 4 * k * k := by
          rw [Nat.mul_assoc, Nat.mul_left_comm k 2 k, ← Nat.mul_assoc, ← Nat.mul_assoc]
        omega
      have hk1 : 2 * k ≤ 4 * k * k := by
        have := Nat.le_mul_of_pos_right (4 * k) (by omega : 0 < k)
        omega
      omega
    -- Lower bound 2 * ((Dq - (r - 1)) * r)
    have h2LHS_ge : (2 * q + 1) * ((b - q) * (b - q)) ≤ 2 * ((Dq - (r - 1)) * r) + 2 * (r * r) := by
      have h1 : 2 * ((Dq - (r - 1)) * r) + 2 * ((r - 1) * r) = (2 * Dq) * r := by
        have hsub : (Dq - (r - 1)) * r + (r - 1) * r = Dq * r := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hDq_gt)]
        have h2 : 2 * (Dq * r) = (2 * Dq) * r := (Nat.mul_assoc 2 Dq r).symm
        omega
      have h2 : (r - 1) * r ≤ r * r := Nat.mul_le_mul_right r (Nat.sub_le r 1)
      have h3 : (2 * q + 1) * ((b - q) * (b - q)) ≤ r * (2 * Dq) :=
        Nat.mul_le_mul hr2q1 h2Dq_ge
      rw [Nat.mul_comm r (2 * Dq)] at h3
      omega
    -- (b - q)^2 + 2*(q*b) ≥ b^2
    have hsq_id : b * b ≤ (b - q) * (b - q) + 2 * (q * b) := by
      have hqle : q ≤ b := by omega
      have h1 : b * b = ((b - q) + q) * ((b - q) + q) := by rw [Nat.sub_add_cancel hqle]
      have h2 : ((b - q) + q) * ((b - q) + q) = (b - q) * (b - q) + 2 * (q * (b - q)) + q * q := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have hcomm : q * (b - q) = (b - q) * q := Nat.mul_comm q (b - q)
        have h2m : 2 * (q * (b - q)) = q * (b - q) + q * (b - q) := Nat.two_mul _
        omega
      have h3 : 2 * (q * (b - q)) + q * q ≤ 2 * (q * b) := by
        have hm : q * (b - q) + q * q = q * b := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hqle]
        omega
      omega
    have hmul_sq : (2 * q + 1) * (b * b) ≤ (2 * q + 1) * ((b - q) * (b - q)) + (2 * q + 1) * (2 * (q * b)) := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left (2 * q + 1) hsq_id
    -- Show (2*q + 1)*(2*(q*b)) + 4*(q*b) + 10*q^2 + 5*r^2 + 2 < b * b
    have hdom : (2 * q + 1) * (2 * (q * b)) + 4 * (q * b) + 10 * (q * q) + 5 * (r * r) + 2 < b * b := by
      have hcoef1 : (2 * q + 1) * (2 * q) + 4 * q ≤ 2 * (k * k) := by
        have hq3 : 3 * q ≤ k := by omega
        have h1 : (2 * q + 1) * (2 * q) = 4 * (q * q) + 2 * q := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_left_comm q 2 q, ← Nat.mul_assoc]
        have h2 : 9 * (q * q) ≤ k * k := by
          have := Nat.mul_le_mul hq3 hq3
          have h9 : (3 * q) * (3 * q) = 9 * (q * q) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm q 3 q, ← Nat.mul_assoc]
          omega
        have h3 : 6 * q ≤ 2 * k := by omega
        have h4 : 2 * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
        omega
      have hterm_b : (2 * q + 1) * (2 * (q * b)) + 4 * (q * b) ≤ (2 * (k * k)) * b := by
        have hassoc1 : (2 * q + 1) * (2 * (q * b)) = ((2 * q + 1) * (2 * q)) * b := by
          rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_assoc (2 * q + 1) 2 q]
        have hassoc2 : 4 * (q * b) = (4 * q) * b := (Nat.mul_assoc 4 q b).symm
        rw [hassoc1, hassoc2, ← Nat.add_mul]
        exact Nat.mul_le_mul_right b hcoef1
      have hconst : 10 * (q * q) + 5 * (r * r) + 2 < (2 * (k * k) + 10) * b := by
        have hqq : q * q ≤ k * k := Nat.mul_le_mul (by omega) (by omega)
        have hrr : r * r ≤ k * k := Nat.mul_le_mul (by omega) (by omega)
        have hb16 : 16 ≤ b := by
          have hkk : 16 ≤ k * k := Nat.mul_le_mul hk4 hk4
          have h4kk : 4 * (k * k) = 4 * k * k := (Nat.mul_assoc 4 k k).symm
          omega
        have h1 : 16 * (k * k) ≤ (2 * (k * k)) * b := by
          have h2 : 16 * (k * k) = (k * k) * 16 := Nat.mul_comm 16 (k * k)
          have h3 : (k * k) * 16 ≤ (2 * (k * k)) * b := Nat.mul_le_mul (by omega) hb16
          omega
        have h3 : (2 * (k * k) + 10) * b = (2 * (k * k)) * b + 10 * b := Nat.add_mul _ _ _
        omega
      have hbb : (2 * (k * k)) * b + (2 * (k * k) + 10) * b = b * b := by
        rw [← Nat.add_mul]
        have h4kk : 4 * (k * k) = 4 * k * k := (Nat.mul_assoc 4 k k).symm
        have hsum : 2 * (k * k) + (2 * (k * k) + 10) = b := by dsimp [b]; omega
        rw [hsum]
      omega
    have hexp : (2 * q + 1) * (b * b) = 2 * q * (b * b) + b * b := by
      rw [Nat.add_mul, Nat.one_mul]
    exact ⟨by omega, hDq_gt⟩
  -- Choose t = max (W + 1) (N + 1) so t > W and a_{k-1} > N
  let t := W + N + 1
  have htW : W < t := by omega
  have htN : N < t := by omega
  -- Build H = bipartiteFactored ρH k (assigning t + j matchings to colour q + j for j < r)
  let multH : Fin r → Nat := fun j => t + j.val
  let ρH := sumFin r multH
  have h2ρH : 2 * ρH = 2 * r * t + r * (r - 1) := sumFin_shift_t r t
  have hρH_gt : r * t < ρH + 1 := by
    have h6 : 6 ≤ r * (r - 1) := by
      have := Nat.mul_le_mul hr3 (by omega : 2 ≤ r - 1)
      omega
    have h2rt : 2 * r * t = 2 * (r * t) := Nat.mul_assoc 2 r t
    omega
  have hρH_pos : 0 < ρH := by omega
  let H := ColoredGraph.bipartiteFactored ρH k (assignColors k q r (by omega) multH)
  have hH_deg : ∀ u c, H.deg u c = if c.val < q then 0 else t + (c.val - q) := by
    intro u c
    simp only [H]
    rw [ColoredGraph.bipartiteFactored_deg ρH k hρH_pos, countFin_assignColors]
    by_cases hlt : c.val < q
    · have hno : ¬(q ≤ c.val ∧ c.val < q + r) := by omega
      simp [hlt, hno]
    · have hyes : q ≤ c.val ∧ c.val < q + r := by omega
      simp [hlt, hyes, multH]
  have hH_cl : ∀ u c, H.closedEdges u c = if c.val < q then 0 else t + (c.val - q) := by
    intro u c
    simp only [H]
    rw [ColoredGraph.bipartiteFactored_closedEdges ρH k hρH_pos, countFin_assignColors]
    by_cases hlt : c.val < q
    · have hno : ¬(q ≤ c.val ∧ c.val < q + r) := by omega
      simp [hlt, hno]
    · have hyes : q ≤ c.val ∧ c.val < q + r := by omega
      simp [hlt, hyes, multH]
  have hH_totDeg : ∀ u, H.totalDeg u = ρH := by
    intro u
    rw [ColoredGraph.totalDeg_eq_sum_deg]
    have hsplit_k : k = q + r := by omega
    have hcast : sumFin k (fun c => H.deg u c) =
                 sumFin (q + r) (fun c => H.deg u ⟨c.val, hsplit_k.symm ▸ c.isLt⟩) :=
      sumFin_bij (e := fun c : Fin k => (⟨c.val, hsplit_k ▸ c.isLt⟩ : Fin (q + r)))
                 (eInv := fun c : Fin (q + r) => (⟨c.val, hsplit_k.symm ▸ c.isLt⟩ : Fin k))
                 (fun _ => Fin.ext rfl) (fun _ => Fin.ext rfl)
                 (fun c => H.deg u ⟨c.val, hsplit_k.symm ▸ c.isLt⟩)
    rw [hcast, sumFin_split q r]
    have hlow : sumFin q (fun i => H.deg u ⟨i.val, by omega⟩) = 0 := by
      apply sumFin_eq_zero; intro i
      rw [hH_deg]; simp [i.isLt]
    have hhigh : sumFin r (fun j => H.deg u ⟨q + j.val, by omega⟩) = ρH := by
      apply sumFin_congr; intro j
      rw [hH_deg]
      have hnot : ¬(q + j.val < q) := by omega
      simp only [hnot, ↓reduceIte, multH]
      omega
    rw [hlow, hhigh, Nat.zero_add]
  -- Build final graph G = H ⊠ M
  let G := ColoredGraph.strongProd hMn H M
  let a : Fin k → Nat := fun c =>
    if c.val < q then b + c.val else (k - 1 - c.val) + (t + (c.val - q)) * (1 + μ)
  refine ⟨a, ⟨(2 * ρH) * (F.1 * (2 * ρK)), G, ?_⟩, ?_, ?_⟩
  · -- Prove IsFlipGraph G a
    have hG_deg : ∀ v c, G.deg v c = a c := by
      intro v c
      simp only [G, a]
      rw [ColoredGraph.strongProd_deg, hM_deg, hH_deg, hM_totDeg]
      by_cases hlt : c.val < q
      · simp [degM, hlt]
      · simp [degM, hlt]
    have hG_cl : ∀ v c, G.closedEdges v c =
        clM c * (1 + ρH) + (if c.val < q then 0 else t + (c.val - q)) * W := by
      intro v c
      simp only [G]
      rw [ColoredGraph.strongProd_closedEdges, hM_cl, hH_cl, hH_totDeg, hM_totDeg]
      have hsum : sumFin k (fun i => M.closedEdges ⟨v.val % (F.1 * (2 * ρK)), Nat.mod_lt _ hMn⟩ i) = sumClM :=
        sumFin_congr (fun i => hM_cl _ i)
      rw [hsum]
    have hμ_ge : b + q ≤ μ := by
      -- μ ≥ degM ⟨q - 1, _⟩ + degM ⟨q, _⟩ = (b + q - 1) + (r - 1) ≥ b + q + 1
      let c1 : Fin k := ⟨q - 1, by omega⟩
      let c2 : Fin k := ⟨q, by omega⟩
      have hne : c1 ≠ c2 := by
        intro h
        have hv : c1.val = c2.val := congrArg Fin.val h
        dsimp only [c1, c2] at hv
        omega
      have hge : degM c1 + degM c2 ≤ μ := by
        have h1 : degM c1 + degM c2 = sumFin k (fun c => if c = c1 then degM c else if c = c2 then degM c else 0) := by
          have hs1 := sumFin_ite_eq c1 degM
          have hs2 := sumFin_ite_eq c2 degM
          rw [← hs1, ← hs2, ← sumFin_add]
          apply sumFin_congr; intro c
          by_cases hc1 : c = c1
          · subst hc1; simp [hne]
          · by_cases hc2 : c = c2
            · subst hc2; simp [hc1]
            · simp [hc1, hc2]
        rw [h1]
        apply sumFin_le; intro c
        by_cases hc1 : c = c1
        · simp [hc1]
        · by_cases hc2 : c = c2
          · simp [hc2]
          · simp [hc1, hc2]
      have hd1 : degM c1 = b + (q - 1) := by simp [degM, c1]; omega
      have hd2 : degM c2 = k - 1 - q := by simp [degM, c2]
      omega
    refine ⟨Nat.mul_pos (by omega) hMn, ?_, hG_deg, ?_, ?_⟩
    · -- pos: ∀ c, 0 < a c
      intro c
      simp only [a]
      by_cases hlt : c.val < q
      · simp [hlt]; omega
      · simp only [hlt, ↓reduceIte]
        have hpos : 0 < (t + (c.val - q)) * (1 + μ) := Nat.mul_pos (by omega) (by omega)
        omega
    · -- deg_inc: a c₁ < a c₂ for c₁ < c₂
      intro c₁ c₂ hlt
      simp only [a]
      by_cases h1 : c₁.val < q <;> by_cases h2 : c₂.val < q
      · simp only [h1, h2, ↓reduceIte]; omega
      · simp only [h1, h2, ↓reduceIte]
        have hmul : 1 + μ ≤ (t + (c₂.val - q)) * (1 + μ) := Nat.le_mul_of_pos_left (1 + μ) (by omega)
        omega
      · omega
      · simp only [h1, h2, ↓reduceIte]
        have hstep : t + (c₂.val - q) = (t + (c₁.val - q)) + (c₂.val - c₁.val) := by omega
        have hmul : (t + (c₂.val - q)) * (1 + μ) =
                    (t + (c₁.val - q)) * (1 + μ) + (c₂.val - c₁.val) * (1 + μ) := by
          rw [hstep, Nat.add_mul]
        have h1' : (c₂.val - c₁.val) * (1 + μ) = (c₂.val - c₁.val) + (c₂.val - c₁.val) * μ := by
          rw [Nat.mul_add, Nat.mul_one]
        have h2' : 1 ≤ (c₂.val - c₁.val) * μ := Nat.mul_pos (by omega) (by omega)
        omega
    · -- nbhd_dec: closedEdges v c₂ < closedEdges v c₁ for c₁ < c₂
      intro v c₁ c₂ hlt
      rw [hG_cl v c₁, hG_cl v c₂]
      -- Show clM is strictly decreasing on [0, q-1]
      have hcl_low_dec : ∀ i j : Nat, i < j → j < q →
          (b + 1 - j) * (b - j) / 2 + 2 * j < (b + 1 - i) * (b - i) / 2 + 2 * i := by
        intro i j hij hjq
        have hi_ev := succ_mul_even (b - i)
        have hj_ev := succ_mul_even (b - j)
        have hsubi : b + 1 - i = (b - i) + 1 := by omega
        have hsubj : b + 1 - j = (b - j) + 1 := by omega
        have h2i : 2 * ((b + 1 - i) * (b - i) / 2 + 2 * i) = (b + 1 - i) * (b - i) + 4 * i := by
          rw [hsubi]; omega
        have h2j : 2 * ((b + 1 - j) * (b - j) / 2 + 2 * j) = (b + 1 - j) * (b - j) + 4 * j := by
          rw [hsubj]; omega
        have hd : b - i = (b - j) + (j - i) := by omega
        have hd1 : b + 1 - i = (b + 1 - j) + (j - i) := by omega
        have hexp : (b + 1 - i) * (b - i) =
            (b + 1 - j) * (b - j) + (b + 1 - j) * (j - i) + (j - i) * (b - j) + (j - i) * (j - i) := by
          rw [hd, hd1, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        have hbj : 3 ≤ b - j := by omega
        have h3ji : 3 * (j - i) ≤ (j - i) * (b - j) := by
          rw [Nat.mul_comm (j - i)]; exact Nat.mul_le_mul_right (j - i) hbj
        have h3ji2 : 3 * (j - i) ≤ (b + 1 - j) * (j - i) := Nat.mul_le_mul_right (j - i) (by omega)
        omega
      by_cases h1 : c₁.val < q <;> by_cases h2 : c₂.val < q
      · -- Both low: c₁ < c₂ < q
        simp only [h1, h2, ↓reduceIte, Nat.zero_mul, Nat.add_zero, clM]
        exact Nat.mul_lt_mul_of_pos_right (hcl_low_dec c₁.val c₂.val hlt h2) (by omega)
      · -- Cross boundary: c₁ < q ≤ c₂
        simp only [h1, h2, ↓reduceIte, Nat.zero_mul, Nat.add_zero, clM]
        -- Step A: clM c₁ ≥ Dq
        have hDq_le : Dq ≤ (b + 1 - c₁.val) * (b - c₁.val) / 2 + 2 * c₁.val := by
          by_cases hlast : c₁.val = q - 1
          · rw [hlast]; exact Nat.le_refl _
          · exact Nat.le_of_lt (hcl_low_dec c₁.val (q - 1) (by omega) (by omega))
        -- Step B: For c₂ = q, Dq*(1+ρH) > (r-1)*(1+ρH) + t*W
        -- And for c₂ > q, each step decreases by (1+ρH) - W > 0!
        have hstep_pos : W < 1 + ρH := by
          have hr1 : t ≤ r * t := Nat.le_mul_of_pos_left t (by omega)
          omega
        have hhigh_dec : (k - 1 - c₂.val) * (1 + ρH) + (t + (c₂.val - q)) * W ≤
                         (r - 1) * (1 + ρH) + t * W := by
          let d := c₂.val - q
          have hr_eq : r - 1 = (k - 1 - c₂.val) + d := by omega
          have ht_eq : t + (c₂.val - q) = t + d := rfl
          have h1 : (r - 1) * (1 + ρH) = (k - 1 - c₂.val) * (1 + ρH) + d * (1 + ρH) := by
            rw [hr_eq, Nat.add_mul]
          have h2 : (t + (c₂.val - q)) * W = t * W + d * W := by
            rw [ht_eq, Nat.add_mul]
          have hdW : d * W ≤ d * (1 + ρH) := Nat.mul_le_mul_left d (Nat.le_of_lt hstep_pos)
          omega
        have hcross : (r - 1) * (1 + ρH) + t * W < Dq * (1 + ρH) := by
          have hsub : (r - 1) * (1 + ρH) + (Dq - (r - 1)) * (1 + ρH) = Dq * (1 + ρH) := by
            rw [← Nat.add_mul, Nat.add_comm, Nat.sub_add_cancel (Nat.le_of_lt hBoundary.2)]
          have h1 : t * W < t * ((Dq - (r - 1)) * r) := Nat.mul_lt_mul_of_pos_left hBoundary.1 (by omega)
          have h2 : t * ((Dq - (r - 1)) * r) = (Dq - (r - 1)) * (r * t) := by
            rw [Nat.mul_comm t, Nat.mul_assoc, Nat.mul_comm r t]
          have h3 : (Dq - (r - 1)) * (r * t) ≤ (Dq - (r - 1)) * (1 + ρH) :=
            Nat.mul_le_mul_left _ (by omega)
          omega
        have hDq_mul : Dq * (1 + ρH) ≤ ((b + 1 - c₁.val) * (b - c₁.val) / 2 + 2 * c₁.val) * (1 + ρH) :=
          Nat.mul_le_mul_right (1 + ρH) hDq_le
        omega
      · omega
      · -- Both high: q ≤ c₁ < c₂
        simp only [h1, h2, ↓reduceIte, clM]
        have hstep_pos : W < 1 + ρH := by
          have hr1 : t ≤ r * t := Nat.le_mul_of_pos_left t (by omega)
          omega
        let d := c₂.val - c₁.val
        have hd_pos : 0 < d := by omega
        have heq1 : k - 1 - c₁.val = (k - 1 - c₂.val) + d := by omega
        have heq2 : t + (c₂.val - q) = (t + (c₁.val - q)) + d := by omega
        have h1 : (k - 1 - c₁.val) * (1 + ρH) = (k - 1 - c₂.val) * (1 + ρH) + d * (1 + ρH) := by
          rw [heq1, Nat.add_mul]
        have h2 : (t + (c₂.val - q)) * W = (t + (c₁.val - q)) * W + d * W := by
          rw [heq2, Nat.add_mul]
        have hd_lt : d * W < d * (1 + ρH) := Nat.mul_lt_mul_of_pos_left hstep_pos hd_pos
        omega
  · -- Fixed prefix matches p
    intro i
    simp only [a, i.isLt, ↓reduceIte]
  · -- Largest colour-degree a_{k-1} > N
    simp only [a]
    have hnot : ¬(k - 1 < q) := by omega
    simp only [hnot, ↓reduceIte]
    have hmul : t + (k - 1 - q) ≤ (t + (k - 1 - q)) * (1 + μ) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega

/-! ## Section 7: Complete Exact Characterization of `q(k)` (BCC 30.17) -/

/-- **Main Theorem (Complete Resolution of BCC 30.17 for ALL `k ≥ 4`):**
Both Mifsud's definition (`MifsudUnbounded`) and the BCC 30.17 definition (`BCCUnbounded`)
hold if and only if `1 ≤ q ≤ (k - 1) / 3 = ⌈k/3⌉ - 1`. -/
theorem bcc30_17_exact_mifsud {k q : Nat} (hk4 : 4 ≤ k) :
    MifsudUnbounded k q ↔ (1 ≤ q ∧ q ≤ (k - 1) / 3) := by
  constructor
  · intro h
    exact ⟨h.1, upper_bound_q_le h⟩
  · intro ⟨hq1, hqle⟩
    exact bcc_implies_mifsud (bccUnbounded_of_3q_lt hk4 hq1 (by omega))

theorem bcc30_17_exact_bcc {k q : Nat} (hk4 : 4 ≤ k) :
    BCCUnbounded k q ↔ (1 ≤ q ∧ q ≤ (k - 1) / 3) := by
  constructor
  · intro h
    have hm := bcc_implies_mifsud h
    exact ⟨hm.1, upper_bound_q_le hm⟩
  · intro ⟨hq1, hqle⟩
    exact bccUnbounded_of_3q_lt hk4 hq1 (by omega)

/-- Exact maximum value `q(k) = (k - 1) / 3 = ⌈k/3⌉ - 1` for EVERY `k ≥ 4`. -/
theorem q_exact_value {k : Nat} (hk4 : 4 ≤ k) :
    MifsudUnbounded k ((k - 1) / 3) ∧
    BCCUnbounded k ((k - 1) / 3) ∧
    (∀ q, MifsudUnbounded k q → q ≤ (k - 1) / 3) :=
  ⟨(bcc30_17_exact_mifsud hk4).mpr ⟨by omega, Nat.le_refl _⟩,
   (bcc30_17_exact_bcc hk4).mpr ⟨by omega, Nat.le_refl _⟩,
   fun _ h => upper_bound_q_le h⟩

/-- Concrete pinned values: `q(5) = 1`, `q(7) = 2`, `q(8) = 2`, `q(10) = 3`. -/
theorem q5_eq_1 : MifsudUnbounded 5 1 ∧ ∀ q, MifsudUnbounded 5 q → q ≤ 1 :=
  ⟨(q_exact_value (k := 5) (by omega)).1, (q_exact_value (k := 5) (by omega)).2.2⟩

theorem q7_eq_2 : MifsudUnbounded 7 2 ∧ ∀ q, MifsudUnbounded 7 q → q ≤ 2 :=
  ⟨(q_exact_value (k := 7) (by omega)).1, (q_exact_value (k := 7) (by omega)).2.2⟩

theorem q8_eq_2 : MifsudUnbounded 8 2 ∧ ∀ q, MifsudUnbounded 8 q → q ≤ 2 :=
  ⟨(q_exact_value (k := 8) (by omega)).1, (q_exact_value (k := 8) (by omega)).2.2⟩

theorem q10_eq_3 : MifsudUnbounded 10 3 ∧ ∀ q, MifsudUnbounded 10 q → q ≤ 3 :=
  ⟨(q_exact_value (k := 10) (by omega)).1, (q_exact_value (k := 10) (by omega)).2.2⟩

end MifsudFlip

#print axioms MifsudFlip.flip_upper_bound_sharp
#print axioms MifsudFlip.flip_upper_bound_submitted
#print axioms MifsudFlip.bcc30_17_exact_mifsud
#print axioms MifsudFlip.bcc30_17_exact_bcc
#print axioms MifsudFlip.q_exact_value
#print axioms MifsudFlip.q5_eq_1
#print axioms MifsudFlip.q7_eq_2
#print axioms MifsudFlip.q8_eq_2
#print axioms MifsudFlip.q10_eq_3
