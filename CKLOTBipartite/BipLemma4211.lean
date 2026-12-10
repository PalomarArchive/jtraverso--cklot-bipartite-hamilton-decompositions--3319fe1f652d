/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipLemma4210

/-!
# Lemma 4.2.11 and Corollary 4.2.12: bi-frameworks

* `lemma_4_2_11`: from a weak framework with `|A₀| ≥ |B₀|`, removing the `r = a + b ≤ εn`
  Hamilton cycles of Lemma 4.2.10 gives a bi-framework `(G − ⋃ Cᵢ, A, A₀, B, B₀)` of degree
  `D − 2r`; the cycles lie in `F`, are edge-disjoint, avoid `G'` and contain `G − G'`.
* `IsWeakFramework.swap`: weak frameworks are symmetric in `(A, A₀) ↔ (B, B₀)`.
* `cor_4_2_12` (**Corollary 4.2.12**): Lemma 4.2.4 followed by Lemma 4.2.11 (after swapping the
  sides if `|A₀| < |B₀|`), with the constants of Lemma 4.2.4 explicit; `F` keeps (WF5).
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

set_option linter.unusedSectionVars false

universe u

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem IsWeakFramework.swap {F G : SimpleGraph V} [DecidableRel F.Adj] [DecidableRel G.Adj]
    {ε ε' : ℝ} {K D : ℕ} {A A₀ B B₀ : Finset V} (hW : IsWeakFramework F G ε ε' K D A A₀ B B₀) :
    IsWeakFramework F G ε ε' K D B B₀ A A₀ := by
  have hP := hW.part
  refine ⟨⟨⟨hP.2.1, hP.1, by rw [← hP.compl_eq, compl_compl]⟩, hW.le, ⟨?_, ?_⟩, hW.eB, hW.eA,
    hW.card_eq.symm, by rw [← hW.card_eq]; exact hW.dvd, by rw [add_comm]; exact hW.small,
    hW.intB, hW.intA⟩, hW.halfB, hW.halfA⟩
  · have := hW.bal.b1; linarith
  · intro v hv; exact hW.bal.b2 v (by rw [union_comm]; exact hv)

/-- **Lemma 4.2.11.** -/
theorem lemma_4_2_11 (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (F G : SimpleGraph V)
      [DecidableRel F.Adj] [DecidableRel G.Adj] (ε ε' : ℝ) (K D : ℕ) (A A₀ B B₀ : Finset V),
      IsWeakFramework F G ε ε' K D A A₀ B B₀ → #B₀ ≤ #A₀ → N₀ ≤ #A →
      14 * (#A₀ + #B₀) ≤ D → 2 * ε' * Fintype.card V ≤ D → ε + ε' ≤ α / 4 →
      24 * ((#A₀ + #B₀ : ℕ) : ℝ) ≤ α * #A →
      (∀ v, (1 / 4 + α) * (Fintype.card V : ℝ) ≤ F.degree v) →
      ∃ r : ℕ, (r : ℝ) ≤ ε * Fintype.card V ∧ 2 * r ≤ D ∧ ∃ T : ℕ → List V,
        IsBiFramework (delCyc G T r) ε ε' K (D - 2 * r) A A₀ B B₀ ∧
        (∀ i < r, (T i).Nodup ∧ (∀ v, v ∈ T i) ∧ CycChain F.Adj (T i)) ∧
        (∀ i < r, ∀ j < r, i ≠ j → ∀ u v, CycAdj (T i) u v → ¬ CycAdj (T j) u v) ∧
        (∀ i < r, ∀ u v, CycAdj (T i) u v → ¬ (delCyc G T r).Adj u v) ∧
        (∀ u v, G.Adj u v → ¬ (delCyc G T r).Adj u v → ∃ i < r, CycAdj (T i) u v) := by
  obtain ⟨N₀, hN₀⟩ := lemma_4_2_10.{u} α hα hα1
  refine ⟨N₀, ?_⟩
  intro V _ _ F G _ _ ε ε' K D A A₀ B B₀ hW hba hN hD hD' hεα hR hδ
  obtain ⟨T, hT, hdisj, hcov, hbal⟩ := hN₀ F G ε ε' K D A A₀ B B₀ hW hba hN hD hD' hεα hR hδ
  set r := #A₀ + #B₀ with hr
  have hP := hW.part
  have hrε : (r : ℝ) ≤ ε * Fintype.card V := hW.small
  refine ⟨r, hrε, by omega, T, ?_, hT, hdisj, ?_, ?_⟩
  · have hdeg : ∀ v, (G.degree v : ℝ) ≤ (delCyc G T r).degree v + 2 * r := fun v => by
      exact_mod_cast degree_delCyc_ge G (T := T) (r := r) (fun j hj => (hT j hj).1) v
    refine ⟨hP, hbal, ?_, ?_, hW.card_eq, hW.dvd, hba, hW.small, ?_, ?_, ?_, ?_, ?_⟩
    · exact (Nat.cast_le.2 (card_le_card (pairs_mono (delCyc_le G T r) _ _))).trans hW.eA
    · exact (Nat.cast_le.2 (card_le_card (pairs_mono (delCyc_le G T r) _ _))).trans hW.eB
    · intro v hv
      exact (Nat.cast_le.2 ((neighboursIn_mono_graph (delCyc_le G T r) _ v).trans
        (neighboursIn_mono_graph hW.le _ v))).trans (hW.intA v hv)
    · intro v hv
      exact (Nat.cast_le.2 ((neighboursIn_mono_graph (delCyc_le G T r) _ v).trans
        (neighboursIn_mono_graph hW.le _ v))).trans (hW.intB v hv)
    · intro x hx y hy h
      obtain ⟨i, hi, hc⟩ := hcov x hx y hy h.1
      exact h.2 ⟨i, hi, hc⟩
    · intro v hv
      have h1 : (neighboursIn (delCyc G T r) (A ∪ A₀) v : ℝ) ≤ neighboursIn G (A ∪ A₀) v := by
        exact_mod_cast neighboursIn_mono_graph (delCyc_le G T r) _ v
      have h2 : ((2 * neighboursIn G (A ∪ A₀) v : ℕ) : ℝ) ≤ G.degree v := by
        exact_mod_cast hW.halfA v hv
      push_cast at h2
      have := hdeg v
      linarith
    · intro v hv
      have h1 : (neighboursIn (delCyc G T r) (B ∪ B₀) v : ℝ) ≤ neighboursIn G (B ∪ B₀) v := by
        exact_mod_cast neighboursIn_mono_graph (delCyc_le G T r) _ v
      have h2 : ((2 * neighboursIn G (B ∪ B₀) v : ℕ) : ℝ) ≤ G.degree v := by
        exact_mod_cast hW.halfB v hv
      push_cast at h2
      have := hdeg v
      linarith
  · intro i hi u v hc h
    exact h.2 ⟨i, hi, hc⟩
  · intro u v h h'
    by_contra hc
    exact h' ⟨h, hc⟩

/-- `|A| + |A₀| + |B| + |B₀| = n`. -/
theorem IsPart4.card_sum {A A₀ B B₀ : Finset V} (hP : IsPart4 A A₀ B B₀) :
    #A + #A₀ + #B + #B₀ = Fintype.card V := by
  have h := card_add_card_compl (A ∪ A₀)
  rw [hP.compl_eq, card_union_of_disjoint hP.1, card_union_of_disjoint hP.2.1] at h
  omega

/-- **Corollary 4.2.12.** Lemma 4.2.4 (with its explicit constants `t`, `ε₁`) and
Lemma 4.2.11. -/
theorem cor_4_2_12 (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (F G : SimpleGraph V)
      [DecidableRel F.Adj] [DecidableRel G.Adj] (ε t ε' ε₁ : ℝ) (K D : ℕ),
      0 < K → 0 < t → 0 ≤ ε → ε ≤ t ^ 2 → 5 * t ≤ ε' → 10 * t * Fintype.card V ≤ D →
      (Fintype.card V : ℝ) ≤ 200 * D →
      800 * ε * Fintype.card V + 8 * t * Fintype.card V + 2 * K ≤ ε₁ * Fintype.card V →
      2 * ε ≤ ε₁ → IsEpsBipartite F ε → G ≤ F → G.IsRegularOfDegree D →
      14 * ε₁ * Fintype.card V ≤ D → 2 * ε' * Fintype.card V ≤ D → ε₁ + ε' ≤ α / 4 →
      48 * ε₁ ≤ α * (1 - ε₁) → 2 * (N₀ : ℝ) ≤ (1 - ε₁) * Fintype.card V →
      (∀ v, (1 / 4 + α) * (Fintype.card V : ℝ) ≤ F.degree v) →
      ∃ A A₀ B B₀ : Finset V, ∃ r : ℕ, (r : ℝ) ≤ ε₁ * Fintype.card V ∧ 2 * r ≤ D ∧
        ∃ T : ℕ → List V,
        IsBiFramework (delCyc G T r) ε₁ ε' K (D - 2 * r) A A₀ B B₀ ∧
        (∀ v ∈ A, (neighboursIn F (A ∪ A₀) v : ℝ) ≤ ε' * Fintype.card V) ∧
        (∀ v ∈ B, (neighboursIn F (B ∪ B₀) v : ℝ) ≤ ε' * Fintype.card V) ∧
        (∀ i < r, (T i).Nodup ∧ (∀ v, v ∈ T i) ∧ CycChain F.Adj (T i)) ∧
        (∀ i < r, ∀ j < r, i ≠ j → ∀ u v, CycAdj (T i) u v → ¬ CycAdj (T j) u v) ∧
        (∀ i < r, ∀ u v, CycAdj (T i) u v → ¬ (delCyc G T r).Adj u v) ∧
        (∀ u v, G.Adj u v → ¬ (delCyc G T r).Adj u v → ∃ i < r, CycAdj (T i) u v) := by
  obtain ⟨N₀, hN₀⟩ := lemma_4_2_11.{u} α hα hα1
  refine ⟨N₀, ?_⟩
  intro V _ _ F G _ _ ε t ε' ε₁ K D hK ht hε hεt ht' hDt hDn hε₁ hε₁' hF hGF hreg h14 h2 hsum
    h48 hN hδ
  obtain ⟨A, A₀, B, B₀, hW⟩ := exists_weakFramework hK ht hε hεt ht' hDt hDn hε₁ hε₁' hF hGF hreg
  set n : ℝ := (Fintype.card V : ℝ)
  -- the numerical conditions of Lemma 4.2.11 for a weak framework `(…, X, X₀, Y, Y₀)`
  have key : ∀ X X₀ Y Y₀ : Finset V, IsWeakFramework F G ε₁ ε' K D X X₀ Y Y₀ →
      N₀ ≤ #X ∧ 14 * (#X₀ + #Y₀) ≤ D ∧ 24 * ((#X₀ + #Y₀ : ℕ) : ℝ) ≤ α * #X := by
    intro X X₀ Y Y₀ hW'
    have hs := hW'.small
    have hcs := hW'.part.card_sum
    have hc : (#X : ℝ) = #Y := by exact_mod_cast hW'.card_eq
    have hcs' : (#X : ℝ) + #X₀ + #Y + #Y₀ = n := by
      show _ = (Fintype.card V : ℝ); exact_mod_cast hcs
    push_cast at hs ⊢
    have hX : (1 - ε₁) * n ≤ 2 * #X := by nlinarith
    refine ⟨?_, ?_, ?_⟩
    · have : (N₀ : ℝ) ≤ #X := by linarith
      exact_mod_cast this
    · have : ((14 * (#X₀ + #Y₀) : ℕ) : ℝ) ≤ D := by push_cast; nlinarith
      exact_mod_cast this
    · have h0 : (0 : ℝ) ≤ #X₀ + #Y₀ := by positivity
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      have e1 := mul_le_mul_of_nonneg_right h48 hn0
      have e2 := mul_le_mul_of_nonneg_left hX hα.le
      nlinarith
  by_cases hba : #B₀ ≤ #A₀
  · obtain ⟨hNA, hD14, h24⟩ := key A A₀ B B₀ hW
    obtain ⟨r, hr, hrD, T, h1, h2', h3, h4, h5⟩ :=
      hN₀ F G ε₁ ε' K D A A₀ B B₀ hW hba hNA hD14 h2 hsum h24 hδ
    exact ⟨A, A₀, B, B₀, r, hr, hrD, T, h1, hW.intA, hW.intB, h2', h3, h4, h5⟩
  · have hW' := hW.swap
    obtain ⟨hNA, hD14, h24⟩ := key B B₀ A A₀ hW'
    obtain ⟨r, hr, hrD, T, h1, h2', h3, h4, h5⟩ :=
      hN₀ F G ε₁ ε' K D B B₀ A A₀ hW' (by omega) hNA hD14 h2 hsum h24 hδ
    exact ⟨B, B₀, A, A₀, r, hr, hrD, T, h1, hW'.intA, hW'.intB, h2', h3, h4, h5⟩

end CKLOT
