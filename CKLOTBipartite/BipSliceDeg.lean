/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipSlices432

/-!
# Maximum degree of a localized slice (memoir (4.3.5))

For a bi-framework `(G, A, A₀, B, B₀)` and localized slices `H^A_{ij}` (`IsLocSlices` on the side
`(A₀, A₁, …, A_K)`), every vertex has at most `(D/2 + 5ε₁n)/K²` neighbours in `H^A_{ij}`:
vertices of `A₀` by (vi) and `d(v, A) ≤ D/2 + εn` ((BFR2), (BFR7)), vertices of `A` by (BFR5)
(`d(v, A') ≤ ε'n`, with `K²ε' ≤ 5ε₁`), and all other vertices are isolated.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **(4.3.5)**: `Δ(H^A_{ij}) ≤ (D/2 + 5ε₁n)/K²`. -/
theorem slice_degree_le {G : SimpleGraph V} [DecidableRel G.Adj] {ε ε' ε₁ ε₂ : ℝ} {K D : ℕ}
    {A A₀ B B₀ : Finset V} {Acl : Fin K → Finset V} {σ : V → V → Fin K × Fin K}
    (hB : IsBiFramework G ε ε' K D A A₀ B B₀) (hS : IsLocSlices G K ε₁ ε₂ A₀ Acl σ)
    (hAcl : clusterUnion Acl = A) (hK : 0 < K) (hεε₁ : ε ≤ ε₁)
    (hε' : (K : ℝ) ^ 2 * ε' ≤ 5 * ε₁) (i j : Fin K) (v : V) :
    (neighboursIn (bipSlice G (A₀ ∪ clusterUnion Acl) σ i j) (A₀ ∪ clusterUnion Acl) v : ℝ) ≤
      ((D : ℝ) / 2 + 5 * ε₁ * Fintype.card V) / (K : ℝ) ^ 2 := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hK2 : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
  have hn0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hnpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨v⟩
  have hε0 : 0 ≤ ε := by
    have h := hB.small
    push_cast at h
    have : 0 ≤ ε * Fintype.card V := le_trans (by positivity) h
    exact (mul_nonneg_iff_of_pos_right hnpos).mp this
  by_cases hv : v ∈ A₀ ∪ clusterUnion Acl
  · rcases mem_union.1 hv with hv | hv
    · -- `v ∈ A₀`
      have h1 := hS.deg i j v hv
      have h2 : (neighboursIn G (clusterUnion Acl) v : ℝ) ≤ D / 2 + ε * Fintype.card V := by
        have h3 := hB.halfA v (mem_union_right _ hv)
        have h4 : G.degree v = D := hB.bal.b2 v (mem_union_left _ hv)
        have h5 : neighboursIn G (clusterUnion Acl) v ≤ neighboursIn G (A ∪ A₀) v := by
          rw [hAcl]; exact neighboursIn_mono G subset_union_left v
        rw [h4] at h3
        have : (neighboursIn G (clusterUnion Acl) v : ℝ) ≤ neighboursIn G (A ∪ A₀) v := by
          exact_mod_cast h5
        linarith
      rw [abs_le] at h1
      have e1 : (neighboursIn G (clusterUnion Acl) v : ℝ) / (K : ℝ) ^ 2 + 4 * ε₁ *
          Fintype.card V / (K : ℝ) ^ 2 ≤ ((D : ℝ) / 2 + 5 * ε₁ * Fintype.card V) / (K : ℝ) ^ 2 := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hK2.le
        have : ε * Fintype.card V ≤ ε₁ * Fintype.card V := mul_le_mul_of_nonneg_right hεε₁ hn0
        linarith
      linarith [h1.2]
    · -- `v ∈ A`
      have h1 : neighboursIn (bipSlice G (A₀ ∪ clusterUnion Acl) σ i j) (A₀ ∪ clusterUnion Acl) v ≤ neighboursIn G (A ∪ A₀) v := by
        calc neighboursIn (bipSlice G (A₀ ∪ clusterUnion Acl) σ i j) (A₀ ∪ clusterUnion Acl) v
            ≤ neighboursIn G (A₀ ∪ clusterUnion Acl) v :=
              neighboursIn_mono_graph (G := bipSlice G (A₀ ∪ clusterUnion Acl) σ i j) (fun _ _ h => h.1) _ v
          _ = neighboursIn G (A ∪ A₀) v := by rw [hAcl, union_comm]
      have h2 := hB.intA v (hAcl ▸ hv)
      have h3 : ε' * Fintype.card V ≤ ((D : ℝ) / 2 + 5 * ε₁ * Fintype.card V) / (K : ℝ) ^ 2 := by
        rw [le_div_iff₀ hK2]
        have : (K : ℝ) ^ 2 * ε' * Fintype.card V ≤ 5 * ε₁ * Fintype.card V :=
          mul_le_mul_of_nonneg_right hε' hn0
        nlinarith
      have : (neighboursIn (bipSlice G (A₀ ∪ clusterUnion Acl) σ i j) (A₀ ∪ clusterUnion Acl) v : ℝ) ≤ neighboursIn G (A ∪ A₀) v := by
        exact_mod_cast h1
      linarith
  · -- isolated
    have h0 : neighboursIn (bipSlice G (A₀ ∪ clusterUnion Acl) σ i j) (A₀ ∪ clusterUnion Acl) v = 0 := by
      unfold neighboursIn
      rw [card_eq_zero, filter_eq_empty_iff]
      intro w hw _
      rw [SimpleGraph.mem_neighborFinset, bipSlice_adj] at hw
      exact hv hw.2.1
    rw [h0, Nat.cast_zero]
    have : 0 ≤ ε₁ := le_trans hε0 hεε₁
    positivity

end CKLOT
