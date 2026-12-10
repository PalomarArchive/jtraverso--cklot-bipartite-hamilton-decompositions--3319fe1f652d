/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipPathDecomp434

/-!
# The combinatorial core of Lemma 4.3.5

In each of the cases of the memoir's proof of Lemma 4.3.5 a localized slice `H` is treated in the
same way: Lemma 4.3.3 removes a sparse subgraph `G_{ij}` so that exactly `N` edges remain (`F`),
and Lemma 4.3.4 decomposes `F` into `k` path systems with interior vertices in `A₀` whose sizes
differ by at most one. `slice_decomp_core` does both steps for an arbitrary graph `H`; the
numerical case analysis of Lemma 4.3.5 (the choice of `N = (a − b)t`, `(a + q)t + t*`, …) only has
to check its hypotheses.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem IsPathSys.mono {R R' : V → V → Prop} {P : Finset (List V)} (h : IsPathSys R P)
    (hR : ∀ u v, R u v → R' u v) : IsPathSys R' P :=
  ⟨h.len, h.nodup, h.disj, fun p hp => (h.chain p hp).imp fun {_ _} => hR _ _⟩

/-- **Core of Lemma 4.3.5.** -/
theorem slice_decomp_core (H : SimpleGraph V) [DecidableRel H.Adj] (A₀ : Finset V)
    {k Δ₀ N r : ℕ} (hk : 0 < k) (hΔ : ∀ v, H.degree v ≤ Δ₀) (hΔk : Δ₀ ≤ 2 * k - 2)
    (hA : ∀ v, v ∉ A₀ → H.degree v ≤ k - 1) (hA₀ : ∀ v ∈ A₀, neighboursIn H A₀ v ≤ k - 1)
    (hN : N ≤ #(orientPairs H univ)) (hr : r ≤ Δ₀ + 1)
    (hbig : #(orientPairs H univ) ≤ N + r * (#(orientPairs H univ) / (Δ₀ + 1))) :
    ∃ (F : Finset (V × V)) (Q : Fin k → Finset (V × V)) (P : Fin k → Finset (List V)),
      F ⊆ orientPairs H univ ∧ #F = N ∧ (∀ v, edgeDeg (orientPairs H univ \ F) v ≤ r) ∧
      (∀ s, Q s ⊆ F) ∧ (∀ p ∈ F, ∃! s, p ∈ Q s) ∧ (∀ s s', #(Q s) ≤ #(Q s') + 1) ∧
      (∀ s, IsPathSys H.Adj (P s)) ∧ (∀ s, ∀ L ∈ P s, ∀ v ∈ L.tail.dropLast, v ∈ A₀) ∧
      (∀ s u v, psAdj (P s) u v ↔ (u, v) ∈ Q s ∨ (v, u) ∈ Q s) := by
  classical
  set E := orientPairs H univ with hE
  have hdegE : ∀ v, edgeDeg E v ≤ Δ₀ := fun v => by
    show edgeDeg (orientPairs H univ) v ≤ Δ₀
    have h1 := edgeDeg_orientPairs_le (G := H) univ v
    have h2 : neighboursIn H univ v = H.degree v := by
      unfold neighboursIn
      rw [filter_true_of_mem fun _ _ => mem_univ _, SimpleGraph.card_neighborFinset_eq_degree]
    have := hΔ v
    omega
  obtain ⟨F, hFE, hFc, hFr⟩ := lemma_4_3_3 (fun p hp => orientPairs_ne hp)
    (fun p hp p' hp' h => orientPairs_orient hp hp' h) hdegE hN hr hbig
  -- the graph `H'` with edge set `F`
  let H' : SimpleGraph V := SimpleGraph.fromRel fun u v => (u, v) ∈ F
  have hH'adj : ∀ u v, H'.Adj u v ↔ (u, v) ∈ F ∨ (v, u) ∈ F := by
    intro u v
    simp only [H', SimpleGraph.fromRel_adj]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨fun huv => ?_, h⟩
      subst huv
      rcases h with h | h <;> exact orientPairs_ne (hFE h) rfl
  have hH'le : H' ≤ H := fun u v h => by
    rcases (hH'adj u v).1 h with h | h
    · exact (mem_orientPairs.1 (hFE h)).1.2.2
    · exact (mem_orientPairs.1 (hFE h)).1.2.2.symm
  have hOF : orientPairs H' univ = F := by
    ext p
    rw [mem_orientPairs]
    constructor
    · rintro ⟨⟨-, -, h⟩, hord⟩
      rcases (hH'adj _ _).1 h with h | h
      · exact h
      · have := (mem_orientPairs.1 (hFE h)).2
        simp only at this
        omega
    · intro hp
      refine ⟨⟨mem_univ _, mem_univ _, (hH'adj _ _).2 (Or.inl hp)⟩, (mem_orientPairs.1 (hFE hp)).2⟩
  have hdeg' : ∀ v, H'.degree v ≤ H.degree v := fun v => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    exact card_le_card fun w hw => by
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢; exact hH'le hw
  obtain ⟨Q, P, hQ1, hQ2, hQ3, hP1, hP2, hP3⟩ := lemma_4_3_4 H' A₀ hk
    (fun v => (hdeg' v).trans ((hΔ v).trans hΔk))
    (fun v hv => (hdeg' v).trans (hA v hv))
    (fun v hv => (neighboursIn_mono_graph hH'le A₀ v).trans (hA₀ v hv))
  rw [hOF] at hQ1 hQ2
  exact ⟨F, Q, P, hFE, hFc, hFr, hQ1, hQ2, hQ3,
    fun s => (hP1 s).mono fun u v h => hH'le h, hP2, hP3⟩

end CKLOT
