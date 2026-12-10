/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipMatchings

/-!
# Lemma 4.3.3: removing a sparse subgraph of prescribed size

The memoir proves Lemma 4.3.3 with a random subgraph (each edge with probability `11γ/10`,
Chernoff). We use a deterministic argument: an equitable colouring of `E(G)` with `d + 1`
matchings (`exists_equitable_matchCol_gen`, `Δ(G) ≤ d`) has all classes of size at least
`⌊e(G)/(d + 1)⌋`; the union `H'` of `r` classes has `Δ(H') ≤ r` and at least
`r ⌊e(G)/(d + 1)⌋ ≥ e(G) − N` edges, and any `H` with `E(G) ∖ H' ⊆ H ⊆ E(G)`, `e(H) = N` works.

`lemma_4_3_3`: edges are an oriented edge set `E` (each edge once), `Δ ≤ d`; if
`e(G) ≤ N + r ⌊e(G)/(d + 1)⌋` and `r ≤ d + 1`, there is `F ⊆ E` with `|F| = N` and
`Δ(E ∖ F) ≤ r`. With `N = ⌈(1 − γ)e(G)⌉`, `d = ⌊αn⌋` and `r = ⌊6γαn/5⌋` the hypothesis holds as soon
as `e(G) ≥ βn` and `n` is large, which is the memoir's statement.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- In an equitable partition of `m` objects into `k` classes, every class has at least
`⌊m / k⌋` objects. -/
theorem le_of_equitable {k m : ℕ} (s : ℕ → ℕ) (heq : ∀ i < k, ∀ j < k, s i ≤ s j + 1)
    (hsum : ∑ i ∈ range k, s i = m) {i : ℕ} (hi : i < k) : m / k ≤ s i := by
  by_contra hlt
  push Not at hlt
  have hb : ∀ j ∈ range k, s j ≤ m / k := fun j hj => by
    have := heq j (mem_range.1 hj) i hi; omega
  have h1 : ∑ j ∈ (range k).erase i, s j ≤ (k - 1) * (m / k) := by
    calc ∑ j ∈ (range k).erase i, s j ≤ ∑ _j ∈ (range k).erase i, m / k :=
          sum_le_sum fun j hj => hb j (mem_of_mem_erase hj)
      _ = (k - 1) * (m / k) := by
          rw [sum_const, card_erase_of_mem (mem_range.2 hi), card_range, smul_eq_mul]
  have h2 := add_sum_erase (range k) s (mem_range.2 hi)
  have h3 : k * (m / k) ≤ m := Nat.mul_div_le m k
  have h4 : (k - 1) * (m / k) + m / k = k * (m / k) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  omega

/-- **Lemma 4.3.3** (deterministic form). -/
theorem lemma_4_3_3 {E : Finset (V × V)} (hne : ∀ p ∈ E, p.1 ≠ p.2)
    (horient : ∀ p ∈ E, ∀ p' ∈ E, s(p.1, p.2) = s(p'.1, p'.2) → p = p')
    {d : ℕ} (hdeg : ∀ v, edgeDeg E v ≤ d) {N r : ℕ} (hN : N ≤ #E) (hr : r ≤ d + 1)
    (hbig : #E ≤ N + r * (#E / (d + 1))) :
    ∃ F ⊆ E, #F = N ∧ ∀ v, edgeDeg (E \ F) v ≤ r := by
  obtain ⟨c, hc, hdisj, heq⟩ := exists_equitable_matchCol_gen hne horient hdeg
  have hsum : ∑ i ∈ range (d + 1), #(cls E c i) = #E := by
    simp only [cls]
    exact (card_eq_sum_card_fiberwise fun p hp => mem_range.2 (hc p hp)).symm
  have hlow : ∀ i < d + 1, #E / (d + 1) ≤ #(cls E c i) := fun i hi =>
    le_of_equitable (fun i => #(cls E c i)) heq hsum hi
  set H' := E.filter fun p => c p < r with hH'
  have hcardH' : #H' = ∑ i ∈ range r, #(cls E c i) := by
    rw [card_eq_sum_card_fiberwise (f := c) (t := range r)
      (fun p hp => mem_range.2 (mem_filter.1 hp).2)]
    refine sum_congr rfl fun i hi => ?_
    congr 1
    ext p
    simp only [cls, hH', mem_filter]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ mem_range.1 hi⟩, h2⟩
  have hbigH' : r * (#E / (d + 1)) ≤ #H' := by
    rw [hcardH']
    calc r * (#E / (d + 1)) = ∑ _i ∈ range r, #E / (d + 1) := by
          rw [sum_const, card_range, smul_eq_mul]
      _ ≤ _ := sum_le_sum fun i hi => hlow i (by have := mem_range.1 hi; omega)
  have hdegH' : ∀ v, edgeDeg H' v ≤ r := by
    intro v
    unfold edgeDeg
    calc #(H'.filter fun p => p.1 = v ∨ p.2 = v) ≤ #(range r) := by
          refine card_le_card_of_injOn c (fun p hp => ?_) (fun p hp p' hp' h => ?_)
          · have hp' := mem_coe.1 hp
            rw [mem_filter, hH', mem_filter] at hp'
            exact mem_coe.2 (mem_range.2 hp'.1.2)
          · have hp1 := mem_coe.1 hp
            have hp2 := mem_coe.1 hp'
            rw [mem_filter, hH', mem_filter] at hp1 hp2
            by_contra hne'
            have := hdisj p hp1.1.1 p' hp2.1.1 h hne'
            rcases hp1.2 with h1 | h1 <;> rcases hp2.2 with h2 | h2
            · exact this.1 (h1.trans h2.symm)
            · exact this.2.1 (h1.trans h2.symm)
            · exact this.2.2.1 (h1.trans h2.symm)
            · exact this.2.2.2 (h1.trans h2.symm)
      _ = r := card_range r
  have hsub : E \ H' ⊆ E := sdiff_subset
  have hc1 := card_sdiff_add_card_eq_card (filter_subset (fun p => c p < r) E)
  rw [← hH'] at hc1
  obtain ⟨F, hF1, hF2, hF3⟩ := exists_subsuperset_card_eq hsub (by omega : #(E \ H') ≤ N) hN
  refine ⟨F, hF2, hF3, fun v => (edgeDeg_mono (fun p hp => ?_) v).trans (hdegH' v)⟩
  rw [mem_sdiff] at hp
  by_contra hpH
  exact hp.2 (hF1 (mem_sdiff.2 ⟨hp.1, hpH⟩))

end CKLOT
