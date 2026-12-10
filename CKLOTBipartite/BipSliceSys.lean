/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipSliceCore
public import CKLOTBipartite.BipSliceDeg

/-!
# Tools for Lemma 4.3.5

* `lemma_4_3_3_avg`: Lemma 4.3.3 with the averaging hypothesis `(d + 1)(e − N) ≤ r e`. The union of
  the `r` *largest* classes of an equitable colouring with `d + 1` matchings has at least
  `r e/(d + 1)` edges (`exists_top_classes`). The floor form `e ≤ N + r⌊e/(d + 1)⌋` of
  `lemma_4_3_3` is too weak for Lemma 4.3.5: a localized slice may have fewer edges than its
  maximum degree (`e(H) ≈ ε₃ n/K²`, `Δ(H) ≈ D/2K²`), and then `⌊e/(d + 1)⌋ = 0`.
* `slice_decomp_core_avg`: `slice_decomp_core` with this hypothesis.
* `equitable_exact`: equitable sizes summing to `Lt + t*` (`t* < t`) are `L` or `L + 1`, the latter
  exactly `t*` times.
* `slice_degree_le_side`: (4.3.5) for an arbitrary side `(X, X₀, X₁, …, X_K)`.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Equitable class sizes on `range k` are `q` or `q + 1` with `q` the minimum. -/
theorem equitable_min_struct {k : ℕ} (s : ℕ → ℕ) (heq : ∀ i < k, ∀ j < k, s i ≤ s j + 1)
    (hk : 0 < k) : ∃ q, ∃ i0 < k, s i0 = q ∧ ∀ i < k, s i = q ∨ s i = q + 1 := by
  obtain ⟨i0, hi0, hmin⟩ := exists_min_image (range k) s ⟨0, mem_range.2 hk⟩
  refine ⟨s i0, i0, mem_range.1 hi0, rfl, fun i hi => ?_⟩
  have h1 := hmin i (mem_range.2 hi)
  have h2 := heq i hi i0 (mem_range.1 hi0)
  omega

theorem sum_eq_q_add_card {S : Finset ℕ} (s : ℕ → ℕ) {q : ℕ}
    (h : ∀ i ∈ S, s i = q ∨ s i = q + 1) :
    ∑ i ∈ S, s i = #S * q + #(S.filter fun i => s i = q + 1) := by
  rw [card_filter, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rcases h i hi with h' | h' <;> simp [h']

/-- **The `r` largest classes** of an equitable partition carry at least the average share. -/
theorem exists_top_classes {k r : ℕ} (s : ℕ → ℕ) (heq : ∀ i < k, ∀ j < k, s i ≤ s j + 1)
    (hr : r ≤ k) :
    ∃ S ⊆ range k, #S = r ∧ r * ∑ i ∈ range k, s i ≤ k * ∑ i ∈ S, s i := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨∅, empty_subset _, by simp; omega, by simp⟩
  obtain ⟨q, -, -, -, hq⟩ := equitable_min_struct s heq hk
  have hq' : ∀ i ∈ range k, s i = q ∨ s i = q + 1 := fun i hi => hq i (mem_range.1 hi)
  set Big := (range k).filter fun i => s i = q + 1 with hBig
  have htot := sum_eq_q_add_card s hq'
  rw [card_range, ← hBig] at htot
  have hBk : #Big ≤ k := (card_filter_le _ _).trans (card_range k).le
  by_cases hrb : r ≤ #Big
  · obtain ⟨S, hSB, hSc⟩ := exists_subset_card_eq hrb
    have hSsub : S ⊆ range k := hSB.trans (filter_subset _ _)
    have hS : ∑ i ∈ S, s i = r * (q + 1) := by
      rw [sum_congr rfl fun i hi => (mem_filter.1 (hSB hi)).2, sum_const, hSc, smul_eq_mul]
    refine ⟨S, hSsub, hSc, ?_⟩
    rw [htot, hS]
    have := Nat.mul_le_mul_left r hBk
    nlinarith
  · push Not at hrb
    obtain ⟨S, hBS, hSk, hSc⟩ := exists_subsuperset_card_eq (filter_subset _ (range k))
      (hrb.le) (by rw [card_range]; exact hr)
    have hS := sum_eq_q_add_card (S := S) s (fun i hi => hq' i (hSk hi))
    have hfil : S.filter (fun i => s i = q + 1) = Big := by
      ext i
      simp only [mem_filter, hBig]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨hSk h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨hBS (mem_filter.2 ⟨h1, h2⟩), h2⟩
    rw [hfil, hSc] at hS
    refine ⟨S, hSk, hSc, ?_⟩
    rw [htot, hS]
    have := Nat.mul_le_mul_right #Big hr
    nlinarith

/-- **Lemma 4.3.3** (deterministic, averaging form). -/
theorem lemma_4_3_3_avg {E : Finset (V × V)} (hne : ∀ p ∈ E, p.1 ≠ p.2)
    (horient : ∀ p ∈ E, ∀ p' ∈ E, s(p.1, p.2) = s(p'.1, p'.2) → p = p')
    {d : ℕ} (hdeg : ∀ v, edgeDeg E v ≤ d) {N r : ℕ} (hN : N ≤ #E) (hr : r ≤ d + 1)
    (hbig : (d + 1) * (#E - N) ≤ r * #E) :
    ∃ F ⊆ E, #F = N ∧ ∀ v, edgeDeg (E \ F) v ≤ r := by
  obtain ⟨c, hc, hdisj, heq⟩ := exists_equitable_matchCol_gen hne horient hdeg
  have hsum : ∑ i ∈ range (d + 1), #(cls E c i) = #E := by
    simp only [cls]
    exact (card_eq_sum_card_fiberwise fun p hp => mem_range.2 (hc p hp)).symm
  obtain ⟨S, hSk, hSc, hSbig⟩ := exists_top_classes (fun i => #(cls E c i)) heq hr
  rw [hsum] at hSbig
  set H' := E.filter fun p => c p ∈ S with hH'
  have hcardH' : #H' = ∑ i ∈ S, #(cls E c i) := by
    rw [card_eq_sum_card_fiberwise (s := H') (f := c) (t := S) (fun p hp => (mem_filter.1 hp).2)]
    refine sum_congr rfl fun i hi => ?_
    congr 1
    ext p
    simp only [cls, hH', mem_filter]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hi⟩, h2⟩
  have hdegH' : ∀ v, edgeDeg H' v ≤ r := by
    intro v
    unfold edgeDeg
    rw [← hSc]
    refine card_le_card_of_injOn c (fun p hp => ?_) (fun p hp p' hp' h => ?_)
    · have hp' := mem_coe.1 hp
      rw [mem_filter, hH', mem_filter] at hp'
      exact mem_coe.2 hp'.1.2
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
  have hsub : E \ H' ⊆ E := sdiff_subset
  have hc1 := card_sdiff_add_card_eq_card (filter_subset (fun p => c p ∈ S) E)
  rw [← hH'] at hc1
  have hH'big : #E - N ≤ #H' := by
    rw [hcardH']
    by_contra hlt
    push Not at hlt
    have : (d + 1) * ∑ i ∈ S, #(cls E c i) < (d + 1) * (#E - N) :=
      Nat.mul_lt_mul_of_pos_left hlt (Nat.succ_pos d)
    have := hbig.trans hSbig
    omega
  obtain ⟨F, hF1, hF2, hF3⟩ := exists_subsuperset_card_eq hsub (by omega : #(E \ H') ≤ N) hN
  refine ⟨F, hF2, hF3, fun v => (edgeDeg_mono (fun p hp => ?_) v).trans (hdegH' v)⟩
  rw [mem_sdiff] at hp
  by_contra hpH
  exact hp.2 (hF1 (mem_sdiff.2 ⟨hp.1, hpH⟩))

/-- **Core of Lemma 4.3.5**, averaging form. -/
theorem slice_decomp_core_avg (H : SimpleGraph V) [DecidableRel H.Adj] (A₀ : Finset V)
    {k Δ₀ N r : ℕ} (hk : 0 < k) (hΔ : ∀ v, H.degree v ≤ Δ₀) (hΔk : Δ₀ ≤ 2 * k - 2)
    (hA : ∀ v, v ∉ A₀ → H.degree v ≤ k - 1) (hA₀ : ∀ v ∈ A₀, neighboursIn H A₀ v ≤ k - 1)
    (hN : N ≤ #(orientPairs H univ)) (hr : r ≤ Δ₀ + 1)
    (hbig : (Δ₀ + 1) * (#(orientPairs H univ) - N) ≤ r * #(orientPairs H univ)) :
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
  obtain ⟨F, hFE, hFc, hFr⟩ := lemma_4_3_3_avg (fun p hp => orientPairs_ne hp)
    (fun p hp p' hp' h => orientPairs_orient hp hp' h) hdegE hN hr hbig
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

/-- The sizes of the classes of a partition of `F` add up to `|F|`. -/
theorem sum_card_parts {k : ℕ} {F : Finset (V × V)} {Q : Fin k → Finset (V × V)}
    (hQF : ∀ s, Q s ⊆ F) (hpart : ∀ p ∈ F, ∃! s, p ∈ Q s) : ∑ s, #(Q s) = #F := by
  classical
  have hdisj : ((univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint Q := by
    intro s _ s' _ hss'
    rw [Function.onFun, disjoint_left]
    intro p hp hp'
    exact hss' ((hpart p (hQF s hp)).unique hp hp')
  have hU : univ.biUnion Q = F := by
    ext p
    rw [mem_biUnion]
    constructor
    · rintro ⟨s, -, hs⟩; exact hQF s hs
    · intro hp
      obtain ⟨s, hs, -⟩ := hpart p hp
      exact ⟨s, mem_univ _, hs⟩
  rw [← hU, card_biUnion hdisj]

/-- **Exact sizes.** Equitable sizes summing to `L t + t*` with `t* < t` are `L` or `L + 1`, and
`L + 1` occurs exactly `t*` times. -/
theorem equitable_exact {t L ts : ℕ} (s : Fin t → ℕ) (heq : ∀ i j, s i ≤ s j + 1)
    (hsum : ∑ i, s i = L * t + ts) (hts : ts < t) :
    (∀ i, s i = L ∨ s i = L + 1) ∧ #(univ.filter fun i => s i = L + 1) = ts := by
  have ht : 0 < t := by omega
  obtain ⟨i0, -, hmin⟩ := exists_min_image (univ : Finset (Fin t)) s ⟨⟨0, ht⟩, mem_univ _⟩
  set q := s i0 with hq
  have hstr : ∀ i, s i = q ∨ s i = q + 1 := fun i => by
    have h1 := hmin i (mem_univ _)
    have h2 := heq i i0
    omega
  have htot : ∑ i, s i = t * q + #(univ.filter fun i => s i = q + 1) := by
    have e : ∀ i, s i = q + (if s i = q + 1 then 1 else 0) := fun i => by
      rcases hstr i with h' | h' <;> simp [h']
    rw [card_filter, sum_congr rfl (fun i _ => e i), sum_add_distrib, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hnb : #(univ.filter fun i => s i = q + 1) < t := by
    have hsub : univ.filter (fun i => s i = q + 1) ⊆ univ.erase i0 := by
      intro i hi
      rw [mem_filter] at hi
      rw [mem_erase]
      exact ⟨fun h => by subst h; omega, mem_univ _⟩
    have := card_le_card hsub
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
    omega
  rw [htot] at hsum
  set nb := #(univ.filter fun i => s i = q + 1)
  have hqL : q = L := by
    rcases lt_trichotomy q L with h | h | h
    · exfalso
      have : t * q + nb < t * (q + 1) := by nlinarith
      have : t * (q + 1) ≤ L * t := by nlinarith
      omega
    · exact h
    · exfalso
      have : L * t + ts < t * (L + 1) := by nlinarith
      have : t * (L + 1) ≤ t * q := by nlinarith
      omega
  subst hqL
  refine ⟨hstr, ?_⟩
  have : t * q = q * t := mul_comm _ _
  omega

/-- **(4.3.5), one side.** `Δ(H_{ij}) ≤ (D/2 + 5ε₁n)/K²` for localized slices of a side
`(X, X₀, X₁, …, X_K)` of a bi-framework. -/
theorem slice_degree_le_side {G : SimpleGraph V} [DecidableRel G.Adj] {ε ε' ε₁ ε₂ : ℝ} {K D : ℕ}
    {X X₀ : Finset V} {Xcl : Fin K → Finset V} {σ : V → V → Fin K × Fin K}
    (hS : IsLocSlices G K ε₁ ε₂ X₀ Xcl σ) (hXcl : clusterUnion Xcl = X)
    (hb2 : ∀ v ∈ X₀, G.degree v = D)
    (hhalf : ∀ v ∈ X ∪ X₀, (neighboursIn G (X ∪ X₀) v : ℝ) ≤ G.degree v / 2 + ε * Fintype.card V)
    (hint : ∀ v ∈ X, (neighboursIn G (X ∪ X₀) v : ℝ) ≤ ε' * Fintype.card V)
    (hK : 0 < K) (hε0 : 0 ≤ ε) (hεε₁ : ε ≤ ε₁)
    (hε' : (K : ℝ) ^ 2 * ε' ≤ 5 * ε₁) (i j : Fin K) (v : V) :
    (neighboursIn (bipSlice G (X₀ ∪ clusterUnion Xcl) σ i j) (X₀ ∪ clusterUnion Xcl) v : ℝ) ≤
      ((D : ℝ) / 2 + 5 * ε₁ * Fintype.card V) / (K : ℝ) ^ 2 := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hK2 : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
  have hn0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  by_cases hv : v ∈ X₀ ∪ clusterUnion Xcl
  · rcases mem_union.1 hv with hv | hv
    · have h1 := hS.deg i j v hv
      have h2 : (neighboursIn G (clusterUnion Xcl) v : ℝ) ≤ D / 2 + ε * Fintype.card V := by
        have h3 := hhalf v (mem_union_right _ hv)
        have h4 : G.degree v = D := hb2 v hv
        have h5 : neighboursIn G (clusterUnion Xcl) v ≤ neighboursIn G (X ∪ X₀) v := by
          rw [hXcl]; exact neighboursIn_mono G subset_union_left v
        rw [h4] at h3
        have : (neighboursIn G (clusterUnion Xcl) v : ℝ) ≤ neighboursIn G (X ∪ X₀) v := by
          exact_mod_cast h5
        linarith
      rw [abs_le] at h1
      have e1 : (neighboursIn G (clusterUnion Xcl) v : ℝ) / (K : ℝ) ^ 2 + 4 * ε₁ *
          Fintype.card V / (K : ℝ) ^ 2 ≤ ((D : ℝ) / 2 + 5 * ε₁ * Fintype.card V) / (K : ℝ) ^ 2 := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hK2.le
        have : ε * Fintype.card V ≤ ε₁ * Fintype.card V := mul_le_mul_of_nonneg_right hεε₁ hn0
        linarith
      linarith [h1.2]
    · have h1 : neighboursIn (bipSlice G (X₀ ∪ clusterUnion Xcl) σ i j) (X₀ ∪ clusterUnion Xcl) v ≤
          neighboursIn G (X ∪ X₀) v := by
        calc neighboursIn (bipSlice G (X₀ ∪ clusterUnion Xcl) σ i j) (X₀ ∪ clusterUnion Xcl) v
            ≤ neighboursIn G (X₀ ∪ clusterUnion Xcl) v :=
              neighboursIn_mono_graph (G := bipSlice G (X₀ ∪ clusterUnion Xcl) σ i j)
                (fun _ _ h => h.1) _ v
          _ = neighboursIn G (X ∪ X₀) v := by rw [hXcl, union_comm]
      have h2 := hint v (hXcl ▸ hv)
      have h3 : ε' * Fintype.card V ≤ ((D : ℝ) / 2 + 5 * ε₁ * Fintype.card V) / (K : ℝ) ^ 2 := by
        rw [le_div_iff₀ hK2]
        have : (K : ℝ) ^ 2 * ε' * Fintype.card V ≤ 5 * ε₁ * Fintype.card V :=
          mul_le_mul_of_nonneg_right hε' hn0
        nlinarith
      have : (neighboursIn (bipSlice G (X₀ ∪ clusterUnion Xcl) σ i j) (X₀ ∪ clusterUnion Xcl) v : ℝ)
          ≤ neighboursIn G (X ∪ X₀) v := by exact_mod_cast h1
      linarith
  · have h0 : neighboursIn (bipSlice G (X₀ ∪ clusterUnion Xcl) σ i j) (X₀ ∪ clusterUnion Xcl) v
        = 0 := by
      unfold neighboursIn
      rw [card_eq_zero, filter_eq_empty_iff]
      intro w hw _
      rw [SimpleGraph.mem_neighborFinset, bipSlice_adj] at hw
      exact hv hw.2.1
    rw [h0, Nat.cast_zero]
    have : 0 ≤ ε₁ := le_trans hε0 hεε₁
    positivity

end CKLOT
