/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipLemma439Main
public import CKLOTBipartite.BipLemma439b

/-!
# Corollary 4.3.10

Lemma 4.3.2 (localized slices), Corollary 4.3.7, Lemma 4.3.8 and Lemma 4.3.9 (a), (b) together:
`k` edge-disjoint Hamilton cycles `T i` of `F` and, for every `τ = (i₁, i₂, i₃, i₄)`, `t_K`
`τ`-balanced exceptional systems `J τ z` such that
(i) the `J τ z` are pairwise edge-disjoint and edge-disjoint from the cycles,
(iii) both cycle edges at a vertex of `V₀` lie in `G`, and
(iv) every edge of `G` outside all `J τ z` and all cycles is an `AB`-edge (so `G⋄` is bipartite
with classes `A'`, `B'` and `V₀` is isolated in it).

The memoir's `δ(F) ≥ 2n/5` is used with `α = 1/20` in Lemma 4.3.9 (b), which needs
`(1/4 + α)n + 2k ≤ δ(F)`, i.e. `200ε₄ ≤ 1` and `D ≤ n`. The hierarchy
`ε ≪ ε₀ ≪ ε' ≪ ε₁ ≪ ε₂ ≪ ε₃ ≪ ε₄ ≪ 1/K` is replaced by the explicit inequalities used by the
components; the two inequalities `hnum` (Hall numerics of Lemma 4.3.9 (a)) and `hQnum` (number of
paths of `Q_i` for Lemma 4.2.9) are stated as such.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

set_option linter.unusedSectionVars false

universe u

set_option maxHeartbeats 8000000 in
/-- **Corollary 4.3.10.** -/
theorem cor_4_3_10 (K : ℕ) (hK : 0 < K) (ε₁ ε₂ : ℝ) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G F : SimpleGraph V)
      [DecidableRel G.Adj] [DecidableRel F.Adj] (m : ℕ) (ε ε' ε₃ ε₄ ε₀ : ℝ) (D t tK k : ℕ)
      (A A₀ B B₀ : Finset V) (Acl Bcl : Fin K → Finset V),
      IsBiFramework G ε ε' K D A A₀ B B₀ → IsBipKPart G K m ε ε₁ ε₂ A A₀ B B₀ Acl Bcl →
      N₀ ≤ Fintype.card V → N₀ ≤ #A →
      G ≤ F → (∀ v, (2 / 5 : ℝ) * Fintype.card V ≤ F.degree v) →
      (∀ v ∈ A, (neighboursIn F (A ∪ A₀) v : ℝ) ≤ ε' * Fintype.card V) →
      (∀ v ∈ B, (neighboursIn F (B ∪ B₀) v : ℝ) ≤ ε' * Fintype.card V) →
      0 ≤ ε → 0 ≤ ε' → 8 * (K : ℝ) ^ 4 * ε ≤ ε₁ ^ 2 → (K : ℝ) ^ 2 * ε ≤ ε₁ → ε ≤ ε₁ →
      (K : ℝ) ^ 2 * ε' ≤ 5 * ε₁ → 48000 * ε₁ ≤ 1 → 9 * ε₂ ≤ 2 * ε₃ ^ 2 → 0 < ε₃ →
      1000 * ε₃ ≤ ε₄ → 16 * (K : ℝ) ^ 2 * ε₃ ≤ ε₄ → 200 * ε₄ ≤ 1 → 1000 * ε₁ ≤ ε₄ →
      ε + ε' ≤ 1 / 40 →
      (Fintype.card V : ℝ) ≤ 200 * D → (D : ℝ) ≤ Fintype.card V →
      800 * (K : ℝ) ^ 2 ≤ ε₄ * Fintype.card V → 400 * (K : ℝ) ^ 4 ≤ ε₄ * Fintype.card V →
      (K : ℝ) ^ 4 ≤ ε₃ * ε₄ * Fintype.card V →
      2000 * K * (ε * Fintype.card V) ≤ ε₄ * D → 4 * (K : ℝ) ≤ ε₄ * D →
      802 * ε * Fintype.card V + 2 ≤ ε₀ * Fintype.card V →
      (t : ℝ) = (1 - 20 * ε₄) * D / (2 * (K : ℝ) ^ 2) → t = K ^ 2 * tK →
      (k : ℝ) = 10 * ε₄ * D → 2 * (K ^ 2 * t + k) = D →
      4 * (ε * Fintype.card V) * t < (ε₄ * D / (4 * (K : ℝ) ^ 4)) ^ 2 →
      2 * (ε * (Fintype.card V : ℝ) ^ 2 / k + 1) + 2 * ε' * Fintype.card V +
        4 * ε * Fintype.card V + 13 * ε₄ * D < 2 * k →
      4 * (ε * (Fintype.card V : ℝ) ^ 2 / k + 1) + ε * Fintype.card V ≤ 1 / 80 * #A →
      ∃ (T : ℕ → List V) (J : Fin K × Fin K × Fin K × Fin K → Fin tK → Finset (List V)),
        (∀ i < k, (T i).Nodup ∧ (∀ v, v ∈ T i) ∧ CycChain F.Adj (T i)) ∧
        (∀ i < k, ∀ j < k, i ≠ j → ∀ u v, CycAdj (T i) u v → ¬ CycAdj (T j) u v) ∧
        (∀ τ z, IsPathSys G.Adj (J τ z) ∧
          IsBES A A₀ B B₀ Acl Bcl τ.1 τ.2.1 τ.2.2.1 τ.2.2.2 ε₀ (J τ z)) ∧
        (∀ τ z, ∀ i < k, ∀ u v, psAdj (J τ z) u v → ¬ CycAdj (T i) u v) ∧
        (∀ τ z τ' z', (τ, z) ≠ (τ', z') → ∀ u v, psAdj (J τ z) u v → ¬ psAdj (J τ' z') u v) ∧
        (∀ i < k, ∀ v ∈ A₀ ∪ B₀, ∀ w, CycAdj (T i) v w → G.Adj v w) ∧
        (∀ u v, G.Adj u v → (∀ τ z, ¬ psAdj (J τ z) u v) → (∀ i < k, ¬ CycAdj (T i) u v) →
          (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) := by
  obtain ⟨N₁, hN₁⟩ := lemma_4_3_2.{u} K hK ε₁ ε₂ hε₁ hε₂
  obtain ⟨N₂, hN₂⟩ := lemma_4_3_9b.{u} (1 / 20) (by norm_num) (by norm_num)
  refine ⟨max N₁ N₂, ?_⟩
  intro V _ _ G F _ _ m ε ε' ε₃ ε₄ ε₀ D t tK k A A₀ B B₀ Acl Bcl hB hP hN hNA hGF hδ hFA hFB
    hε0 hε'0 h8 hKε hεε₁ hε' hε₁' hε₂' hε₃ h34 h34' hε₄ h14 hεα hD hDn hn hn' hn'' hKε2 hKD h0
    ht htK hk hDk hsplit hnum hQnum
  classical
  have hAcl := hP.unionA
  have hBcl := hP.unionB
  have hpart := hB.part
  obtain ⟨σA, σB, hSA, hSB⟩ := hN₁ G m ε A A₀ B B₀ Acl Bcl hP (le_of_max_le_left hN) h8 hKε
  have hε₄' : ε₄ ≤ 1 / 100 := by linarith
  have hε₄0 : 0 < ε₄ := by linarith
  obtain ⟨tsK, MA, MB, PA, PB, LgA, LgB, kst, QgA, QgB, PgA, PgB, e, htsK, hMA, hMB, hsz, hsm,
    hdisj, hdA, hdB, hgA, hgB, hsz', hdgA, hdgB⟩ := cor_4_3_7 hB hSA hSB hAcl hBcl hK hε0 hKε
      hεε₁ hε' hε₁' hε₂.le hε₂' hε₃ h34 h34' hε₄' h14 hD hn hn' hn'' ht htK hk hDk hsplit
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hK2 : (0 : ℝ) < (K : ℝ) ^ 2 := pow_pos hKR 2
  have htK' : (tK : ℝ) = (1 - 20 * ε₄) * D / (2 * (K : ℝ) ^ 4) := by
    have h1 : (t : ℝ) = (K : ℝ) ^ 2 * tK := by rw [htK]; push_cast; ring
    rw [eq_div_iff (by positivity)]
    rw [eq_div_iff (by positivity), h1] at ht
    linear_combination ht
  have hZ : Fintype.card (Fin tsK ⊕ Fin (tK - tsK)) = tK := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  obtain ⟨J, hJ, hJA, hJB, hJc, hJd⟩ := lemma_4_3_8 hB hP hSA hSB MA MB PA PB hMA hMB hsz hsm
    hdisj hdA hdB hZ htK' hK hε0 hεε₁ h14 hD hKε2 hKD h0
  have hn0 : (0 : ℝ) < Fintype.card V := by
    have : (0 : ℝ) < 800 * (K : ℝ) ^ 2 := by positivity
    by_contra hc
    push Not at hc
    have : ε₄ * Fintype.card V ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε₄0.le hc
    linarith
  have hD0 : (0 : ℝ) < D := by linarith
  have hk0 : 0 < k := by
    have : (0 : ℝ) < k := by rw [hk]; positivity
    exact_mod_cast this
  have hDk' : D = 2 * (K ^ 4 * tK + k) := by rw [← hDk, htK]; ring
  obtain ⟨Q, hQ1, hQ2, hQ3, hQ4, hQ5, hQ6, hQ7, hQ8⟩ := lemma_4_3_9a hB hAcl hBcl MA MB PA PB hMA
    hMB J hJ hJA hJB hJc hJd e hgA hgB hsz' hdgA hdgB hZ hDk' hk0 hK hε₄0.le hε0 hε'0 hnum
  obtain ⟨Q', hQ'⟩ : ∃ Q' : ℕ → Finset (List V), ∀ i (hi : i < k), Q' i = Q ⟨i, hi⟩ :=
    ⟨fun i => if h : i < k then Q ⟨i, h⟩ else ∅, fun i hi => dif_pos hi⟩
  have hδ' : ∀ v, (1 / 4 + 1 / 20) * (Fintype.card V : ℝ) + 2 * k ≤ F.degree v := by
    intro v
    have h1 := hδ v
    have h2 : ε₄ * D ≤ ε₄ * Fintype.card V := mul_le_mul_of_nonneg_left hDn hε₄0.le
    have h3 : ε₄ * (Fintype.card V : ℝ) ≤ 1 / 200 * Fintype.card V := by nlinarith
    rw [hk]
    nlinarith
  have hsmall := hB.small
  obtain ⟨T, hT, hTd⟩ := hN₂ F ε ε' A A₀ B B₀ G.Adj k Q' hpart hB.card_eq hsmall hFA hFB
    (le_of_max_le_right hNA) (by linarith) hδ'
    (fun i hi => by
      rw [hQ' i hi]
      exact ⟨(hQ1 _).1, (hQ1 _).2.1, (hQ1 _).2.2, by have := hQ7 ⟨i, hi⟩; linarith⟩)
    (fun i hi j hj hij u v h h' => by
      rw [hQ' i hi] at h
      rw [hQ' j hj] at h'
      exact hQ3 ⟨i, hi⟩ ⟨j, hj⟩ (fun e => hij (Fin.mk.inj e)) u v h h')
    (fun i hi u v h => by rw [hQ' i hi] at h; exact hQ6 ⟨i, hi⟩ u v h)
  have hsymm : ∀ (P : Finset (List V)) (a b : V), psAdj P a b ∨ abEdge F A B a b →
      psAdj P b a ∨ abEdge F A B b a :=
    fun P a b h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
  have hGadj : ∀ i < k, ∀ u v, psAdj (Q' i) u v → G.Adj u v := by
    intro i hi u v h
    rw [hQ' i hi] at h
    rcases rel_of_psAdj (hQ1 _).1 h with h | h
    · exact h
    · exact h.symm
  set eZ : Fin tK ≃ (Fin tsK ⊕ Fin (tK - tsK)) :=
    (finSumFinEquiv.trans (finCongr (by omega : tsK + (tK - tsK) = tK))).symm with heZ
  have hAB' : Disjoint (A ∪ A₀) (B ∪ B₀) := hpart.disjoint_AB
  refine ⟨T, fun τ z => J τ (eZ z), fun i hi => ⟨(hT i hi).1, (hT i hi).2.1, ?_⟩, hTd,
    fun τ z => hJ τ (eZ z), ?_, ?_, ?_, ?_⟩
  · exact List.IsChain.imp (fun u v h => h.elim (fun h => hGF (hGadj i hi u v h)) fun h => h.1)
      (hT i hi).2.2.1
  · intro τ z i hi u v hJ' hC
    rcases (hT i hi).2.2.1.cycAdj_le (hsymm _) hC with h | h
    · rw [hQ' i hi] at h
      exact hQ4 ⟨i, hi⟩ u v h τ (eZ z) hJ'
    · exact hQ8 τ (eZ z) u v hJ' h.2
  · intro τ z τ' z' hne u v h h'
    refine hJd τ (eZ z) τ' (eZ z') (fun e => hne ?_) u v h h'
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [e1, eZ.injective e2]
  · intro i hi v hv w hC
    rcases (hT i hi).2.2.1.cycAdj_le (hsymm _) hC with h | h
    · exact hGadj i hi v w h
    · exfalso
      rcases h.2 with ⟨h1, -⟩ | ⟨h1, -⟩
      · rcases mem_union.1 hv with hv | hv
        · exact disjoint_left.1 hpart.1 h1 hv
        · exact disjoint_left.1 hAB' (mem_union_left _ h1) (mem_union_right _ hv)
      · rcases mem_union.1 hv with hv | hv
        · exact disjoint_left.1 hAB' (mem_union_right _ hv) (mem_union_left _ h1)
        · exact disjoint_left.1 hpart.2.1 h1 hv
  · intro u v huv hJn hCn
    by_contra hAB
    obtain ⟨i, hi⟩ := hQ5 u v huv (fun τ z' h => hJn τ (eZ.symm z') (by simpa using h)) hAB
    refine hCn i.1 i.2 (cycAdj_of_psAdj (hT i.1 i.2).2.2.2 ?_)
    rw [hQ' i.1 i.2]
    exact hi

end CKLOT
