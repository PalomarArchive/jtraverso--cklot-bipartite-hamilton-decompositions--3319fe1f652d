/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.Trichotomy
public import CKLOTTwoCliques.TwoCliques.CyclicList
public import OverfullWork.RobustHamiltonDecomposition

/-!
# The bipartite case: statement of CKLOT, Theorem 1.3.8

* `IsEpsBipartite G ε`: some `A` with `|A| = ⌊n/2⌋` and `e(A), e(V ∖ A) ≤ εn²` (memoir §1.3.1;
  `e(A) = |pairs G A A| / 2`).
* `Theorem138`: for `α > 0` there are `εex, n₀` such that if `F` is `εex`-bipartite on `n ≥ n₀`
  vertices with `δ(F) ≥ (1/2 − εex) n` and `F` has a `D`-regular spanning subgraph with
  `n/100 ≤ D ≤ (1/2 − α) n` and `D` even, then `F` contains `D/2` edge-disjoint Hamilton cycles
  (recorded as in Theorem 1.3.9: cyclic enumerations `T s` whose consecutive pairs are
  `E s`-related, the `E s` symmetric, pairwise disjoint and contained in `F`).

Sanity checks: `isEpsBipartite_bot` (the empty graph is `ε`-bipartite for `ε ≥ 0`) and
`isEpsBipartite_mono` (monotone in `ε` and under taking subgraphs).
-/

@[expose] public section

namespace CKLOT

open OverfullWork.PrunedCore OverfullWork.DirectedRobustExpansion Finset

universe u

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `G` is `ε`-bipartite (memoir §1.3.1). -/
def IsEpsBipartite (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) : Prop :=
  ∃ A : Finset V, #A = Fintype.card V / 2 ∧
    (#(pairs G A A) : ℝ) ≤ 2 * ε * (Fintype.card V : ℝ) ^ 2 ∧
    (#(pairs G Aᶜ Aᶜ) : ℝ) ≤ 2 * ε * (Fintype.card V : ℝ) ^ 2

theorem pairs_mono {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G ≤ H)
    (A B : Finset V) : pairs G A B ⊆ pairs H A B := by
  intro p hp
  simp only [pairs, mem_filter, mem_univ, true_and] at hp ⊢
  exact ⟨hp.1, hp.2.1, h hp.2.2⟩

theorem isEpsBipartite_mono {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : G ≤ H) {ε ε' : ℝ} (hε : ε ≤ ε') (hH : IsEpsBipartite H ε) : IsEpsBipartite G ε' := by
  obtain ⟨A, hA, h1, h2⟩ := hH
  have hn : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by positivity
  have hle : 2 * ε * (Fintype.card V : ℝ) ^ 2 ≤ 2 * ε' * (Fintype.card V : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hε hn
    linarith
  refine ⟨A, hA, ?_, ?_⟩
  · exact (Nat.cast_le.2 (card_le_card (pairs_mono h A A))).trans (h1.trans hle)
  · exact (Nat.cast_le.2 (card_le_card (pairs_mono h Aᶜ Aᶜ))).trans (h2.trans hle)

theorem isEpsBipartite_bot {ε : ℝ} (hε : 0 ≤ ε) : IsEpsBipartite (⊥ : SimpleGraph V) ε := by
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq (s := (univ : Finset V))
    (n := Fintype.card V / 2) (by rw [card_univ]; exact Nat.div_le_self _ _)
  have h0 : ∀ X Y : Finset V, pairs (⊥ : SimpleGraph V) X Y = ∅ := by
    intro X Y
    ext p
    simp [pairs]
  refine ⟨A, hA, ?_, ?_⟩ <;> rw [h0] <;> simp only [card_empty, Nat.cast_zero] <;> positivity

/-- **Theorem 1.3.8** (many edge-disjoint Hamilton cycles in the near-bipartite case). -/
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

end CKLOT
