/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Theorem 1.3.8 of Csaba–Kühn–Lo–Osthus–Treglown (the bipartite case)

B. Csaba, D. Kühn, A. Lo, D. Osthus, A. Treglown, *Proof of the 1-factorization and Hamilton
decomposition conjectures*, Memoirs of the AMS 244 (2016), no. 1154 (arXiv:1401.4159),
Theorem 1.3.8.

`CKLOT.theorem138 : CKLOT.Theorem138`: for every `α > 0` there are `ε_ex > 0` and `n₀` such that
the following holds. Let `F` be a graph on `n ≥ n₀` vertices which is `ε_ex`-bipartite and has
minimum degree `δ(F) ≥ (1/2 − ε_ex) n`. Let `G ≤ F` be a `D`-regular spanning subgraph with
`n/100 ≤ D ≤ (1/2 − α) n` and `D` even. Then `F` contains `D/2` edge-disjoint Hamilton cycles.

* `pairs G A B`: the ordered pairs `(a, b)` with `a ∈ A`, `b ∈ B`, `a ~ b`; so
  `#(pairs G A A) = 2 e(A)`.
* `IsEpsBipartite G ε`: some `A` with `|A| = ⌊n/2⌋` has `e(A) ≤ ε n²` and `e(V ∖ A) ≤ ε n²`
  (memoir §1.3.1), written as `#(pairs G A A) ≤ 2 ε n²` and `#(pairs G Aᶜ Aᶜ) ≤ 2 ε n²`.
* `CycChain R L`: the list `L`, read cyclically, follows `R`: consecutive entries, and the last
  and the first entry, are `R`-related.
* `Theorem138`: the `D/2` Hamilton cycles are lists `T s` without repetitions through every vertex
  whose cyclically consecutive entries are related by `E s`; the relations `E s` are symmetric,
  contained in the adjacency of `F` and pairwise disjoint.
-/

@[expose] public section

namespace CKLOT

open Finset

section Pairs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Ordered adjacent pairs from `A` to `B`. -/
def pairs (A B : Finset V) : Finset (V × V) :=
  univ.filter fun p => p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2

end Pairs

section CycChain

variable {α : Type*}

/-- `L`, read cyclically, follows `R`: consecutive entries and the pair (last, first) are
`R`-related. -/
def CycChain (R : α → α → Prop) (L : List α) : Prop := (L ++ L.take 1).IsChain R

end CycChain

universe u

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `G` is `ε`-bipartite (memoir §1.3.1): some `A` with `|A| = ⌊n/2⌋` has `e(A) ≤ ε n²` and
`e(V ∖ A) ≤ ε n²`. -/
def IsEpsBipartite (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) : Prop :=
  ∃ A : Finset V, #A = Fintype.card V / 2 ∧
    (#(pairs G A A) : ℝ) ≤ 2 * ε * (Fintype.card V : ℝ) ^ 2 ∧
    (#(pairs G Aᶜ Aᶜ) : ℝ) ≤ 2 * ε * (Fintype.card V : ℝ) ^ 2

/-- **Theorem 1.3.8** of the CKLOT memoir (statement). -/
def Theorem138 : Prop :=
  ∀ α : ℝ, 0 < α → ∃ εex : ℝ, 0 < εex ∧ ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (F G : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel G.Adj] (D : ℕ),
    n₀ ≤ Fintype.card V → IsEpsBipartite F εex →
    (∀ v, (1 / 2 - εex) * (Fintype.card V : ℝ) ≤ F.degree v) → G ≤ F →
    G.IsRegularOfDegree D → (Fintype.card V : ℝ) / 100 ≤ D →
    (D : ℝ) ≤ (1 / 2 - α) * Fintype.card V → Even D →
    ∃ T : Fin (D / 2) → List V, ∃ E : Fin (D / 2) → V → V → Prop,
      (∀ s, (T s).Nodup ∧ (∀ v, v ∈ T s) ∧ CycChain (E s) (T s)) ∧
      (∀ s u v, E s u v → F.Adj u v) ∧ (∀ s u v, E s u v → E s v u) ∧
      (∀ s t u v, s ≠ t → E s u v → ¬ E t u v)

/-- **Theorem 1.3.8** of Csaba–Kühn–Lo–Osthus–Treglown. -/
theorem theorem138 : Theorem138.{u} := by
  sorry

end CKLOT
