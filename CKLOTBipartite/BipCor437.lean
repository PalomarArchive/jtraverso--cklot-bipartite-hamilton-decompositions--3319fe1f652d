/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipSplit

/-!
# Corollary 4.3.7

The sets `M_{i₁i₂i₃i₄}` are indexed by tuples `τ = (i₁, i₂, i₃, i₄)`; each consists of `t_K` pairs
`(MA τ z, MB τ z)` of (edge sets of) path systems, `z ∈ Fin t*_K ⊕ Fin (t_K − t*_K)` (`inl`: the
pairs of large path systems, `inr`: small). `MA τ z` is a path system of the localized slice
`H^A_{i₁i₂}` with interior vertices in `A₀` (`(i₁, i₂, A)`-localized), `MB τ z` one of `H^B_{i₃i₄}`.

(a) localized; `e(P) − e(P') = a − b`; `e(P), e(P') ≤ 400εn + 1`.
(b), (c) all `MA τ z` are pairwise edge-disjoint, and so are all `MB τ z` (and `A'`-edges are never
`B'`-edges); `Σ_z d_{MA τ z}(x) ≥ (d_G(x, A) − 15ε₄D)/K⁴` for `x ∈ A₀`, same for `B₀`.
(d) the rest `G_glob` of `G[A'] ∪ G[B']` decomposes into `k` path systems on each side, paired by
`e : Fin k ≃ Fin k` with `e(Q_{s,A}) − e(Q_{e s,B}) = a − b`, and `Δ(G_glob) ≤ K²⌊13ε₄D/K²⌋`.

The memoir's random assignment with a Chernoff–Hoeffding bound is replaced by
`exists_slice_assignment` (Chebyshev, union bound; hypothesis `hsplit`).
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem edgeDeg_le_two_of_ps {H : SimpleGraph V} [DecidableRel H.Adj] {R : V → V → Prop}
    {Q : Finset (V × V)} {P : Finset (List V)} (hQ : Q ⊆ orientPairs H univ)
    (hP : IsPathSys R P) (hE : ∀ u v, psAdj P u v ↔ (u, v) ∈ Q ∨ (v, u) ∈ Q) (x : V) :
    edgeDeg Q x ≤ 2 := by
  classical
  have hsub : Q ⊆ orientPairs (psGraph P) univ := by
    intro p hp
    have h := mem_orientPairs.1 (hQ hp)
    exact mem_orientPairs.2 ⟨⟨mem_univ _, mem_univ _,
      (psGraph_adj_of_nodup hP).2 ((hE _ _).2 (Or.inl hp))⟩, h.2⟩
  have h1 := (edgeDeg_mono hsub x).trans (edgeDeg_orientPairs_le univ x)
  have h2 : neighboursIn (psGraph P) univ x = (psGraph P).degree x := by
    unfold neighboursIn
    rw [filter_true_of_mem fun _ _ => mem_univ _, SimpleGraph.card_neighborFinset_eq_degree]
  have h3 := degree_psGraph_le_two hP x
  omega

theorem degree_le_edgeDeg (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) :
    H.degree v ≤ edgeDeg (orientPairs H univ) v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  unfold edgeDeg
  refine card_le_card_of_injOn (fun w => if (Fintype.equivFin V v : ℕ) < Fintype.equivFin V w
    then (v, w) else (w, v)) ?_ ?_
  · intro w hw
    have hw' := (H.mem_neighborFinset _ _).1 (mem_coe.1 hw)
    have hne : (Fintype.equivFin V v : ℕ) ≠ Fintype.equivFin V w := fun h =>
      hw'.ne ((Fintype.equivFin V).injective (Fin.ext h))
    refine mem_coe.2 (mem_filter.2 ⟨?_, ?_⟩)
    · dsimp only
      split_ifs with h
      · exact mem_orientPairs.2 ⟨⟨mem_univ _, mem_univ _, hw'⟩, h⟩
      · exact mem_orientPairs.2 ⟨⟨mem_univ _, mem_univ _, hw'.symm⟩, by simp only; omega⟩
    · dsimp only
      split_ifs <;> simp
  · intro w hw w' hw' h
    have n1 := H.ne_of_adj ((H.mem_neighborFinset _ _).1 (mem_coe.1 hw))
    simp only at h
    split_ifs at h <;> simp only [Prod.mk.injEq] at h
    · exact h.2
    · exact absurd h.2.symm n1
    · exact absurd h.1 n1.symm
    · exact h.1

theorem sum_edgeDeg_parts {k : ℕ} {F : Finset (V × V)} {Q : Fin k → Finset (V × V)}
    (hQF : ∀ s, Q s ⊆ F) (hpart : ∀ p ∈ F, ∃! s, p ∈ Q s) (x : V) :
    ∑ s, edgeDeg (Q s) x = edgeDeg F x := by
  unfold edgeDeg
  refine sum_card_parts (F := F.filter fun p => p.1 = x ∨ p.2 = x)
    (Q := fun s => (Q s).filter fun p => p.1 = x ∨ p.2 = x)
    (fun s => filter_subset_filter _ (hQF s)) (fun p hp => ?_)
  obtain ⟨s, hs, hu⟩ := hpart p (mem_filter.1 hp).1
  exact ⟨s, mem_filter.2 ⟨hs, (mem_filter.1 hp).2⟩, fun s' hs' => hu s' (mem_filter.1 hs').1⟩

theorem exists_size_equiv {k : ℕ} (bA bB : Fin k → Prop) [DecidablePred bA] [DecidablePred bB]
    (h : #(univ.filter bA) = #(univ.filter bB)) : ∃ e : Fin k ≃ Fin k, ∀ s, bA s ↔ bB (e s) := by
  have h1 : Fintype.card {s // bA s} = Fintype.card {s // bB s} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, h]
  have h2 : Fintype.card {s // ¬ bA s} = Fintype.card {s // ¬ bB s} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h1]
  let e := Equiv.subtypeCongr (Fintype.equivOfCardEq h1) (Fintype.equivOfCardEq h2)
  refine ⟨e, fun s => ?_⟩
  by_cases hs : bA s
  · have : e s = ((Fintype.equivOfCardEq h1) ⟨s, hs⟩ : Fin k) := by
      simp [e, Equiv.subtypeCongr, hs]
    rw [this]
    exact iff_of_true hs ((Fintype.equivOfCardEq h1) ⟨s, hs⟩).2
  · have : e s = ((Fintype.equivOfCardEq h2) ⟨s, hs⟩ : Fin k) := by
      simp [e, Equiv.subtypeCongr, hs]
    rw [this]
    exact iff_of_false hs ((Fintype.equivOfCardEq h2) ⟨s, hs⟩).2

/-- Degree bound (c) for one slice: `Σ_z d(x) ≥ (d(x, X) − 15ε₄D)/K⁴`. -/
theorem num_437c {S eF degH d r lam ε₁ ε₄ n D kk : ℝ} (hkk : 0 < kk)
    (hS : (1 / kk) * eF - 2 * lam ≤ S) (heF : degH - r ≤ eF)
    (hdeg : d / kk - 4 * ε₁ * n / kk ≤ degH) (hr : r ≤ 13 * ε₄ * D / kk)
    (hlam : lam = ε₄ * D / (4 * kk ^ 2)) (h1 : 4 * ε₁ * n ≤ ε₄ * D) (hε₄D : 0 ≤ ε₄ * D) :
    (d - 15 * ε₄ * D) / kk ^ 2 ≤ S := by
  set u := 1 / kk with hu
  have hu0 : 0 < u := by positivity
  have e1 : d / kk = u * d := by rw [hu]; ring
  have e2 : 4 * ε₁ * n / kk = u * (4 * ε₁ * n) := by rw [hu]; ring
  have e3 : 13 * ε₄ * D / kk = u * (13 * ε₄ * D) := by rw [hu]; ring
  have e4 : lam = u * u * (ε₄ * D / 4) := by rw [hlam, hu]; field_simp
  have e5 : (d - 15 * ε₄ * D) / kk ^ 2 = u * u * (d - 15 * ε₄ * D) := by rw [hu]; field_simp
  rw [e1, e2] at hdeg
  rw [e3] at hr
  rw [e5]
  have h2 : u * (degH - r) ≤ u * eF := mul_le_mul_of_nonneg_left heF hu0.le
  have h3 : u * (u * d - u * (4 * ε₁ * n)) ≤ u * degH := mul_le_mul_of_nonneg_left hdeg hu0.le
  have h4 : u * r ≤ u * (u * (13 * ε₄ * D)) := mul_le_mul_of_nonneg_left hr hu0.le
  have h5 : u * u * (4 * ε₁ * n) ≤ u * u * (ε₄ * D) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  rw [e4] at hS
  have h6 : 0 ≤ u * u * (ε₄ * D) := mul_nonneg (by positivity) hε₄D
  linarith

set_option maxHeartbeats 2000000 in
/-- **Corollary 4.3.7.** -/
theorem cor_4_3_7 {G : SimpleGraph V} [DecidableRel G.Adj] {ε ε' ε₁ ε₂ ε₃ ε₄ : ℝ}
    {K D t tK k : ℕ} {A A₀ B B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
    {σA σB : V → V → Fin K × Fin K}
    (hB : IsBiFramework G ε ε' K D A A₀ B B₀)
    (hSA : IsLocSlices G K ε₁ ε₂ A₀ Acl σA) (hSB : IsLocSlices G K ε₁ ε₂ B₀ Bcl σB)
    (hAcl : clusterUnion Acl = A) (hBcl : clusterUnion Bcl = B)
    (hK : 0 < K) (hε0 : 0 ≤ ε) (hKε : (K : ℝ) ^ 2 * ε ≤ ε₁) (hεε₁ : ε ≤ ε₁)
    (hε' : (K : ℝ) ^ 2 * ε' ≤ 5 * ε₁) (hε₁ : 48000 * ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂)
    (hε₂ : 9 * ε₂ ≤ 2 * ε₃ ^ 2) (hε₃ : 0 < ε₃) (h34 : 1000 * ε₃ ≤ ε₄)
    (h34' : 16 * (K : ℝ) ^ 2 * ε₃ ≤ ε₄) (hε₄ : ε₄ ≤ 1 / 100) (h14 : 1000 * ε₁ ≤ ε₄)
    (hD : (Fintype.card V : ℝ) ≤ 200 * D) (hn : 800 * (K : ℝ) ^ 2 ≤ ε₄ * Fintype.card V)
    (hn' : 400 * (K : ℝ) ^ 4 ≤ ε₄ * Fintype.card V)
    (hn'' : (K : ℝ) ^ 4 ≤ ε₃ * ε₄ * Fintype.card V)
    (ht : (t : ℝ) = (1 - 20 * ε₄) * D / (2 * (K : ℝ) ^ 2)) (htK : t = K ^ 2 * tK)
    (hk : (k : ℝ) = 10 * ε₄ * D) (hDk : 2 * (K ^ 2 * t + k) = D)
    (hsplit : 4 * (ε * Fintype.card V) * t < (ε₄ * D / (4 * (K : ℝ) ^ 4)) ^ 2) :
    ∃ (tsK : ℕ)
      (MA MB : Fin K × Fin K × Fin K × Fin K → Fin tsK ⊕ Fin (tK - tsK) → Finset (V × V))
      (PA PB : Fin K × Fin K × Fin K × Fin K → Fin tsK ⊕ Fin (tK - tsK) → Finset (List V))
      (LgA LgB kst : ℕ) (QgA QgB : Fin k → Finset (V × V)) (PgA PgB : Fin k → Finset (List V))
      (e : Fin k ≃ Fin k),
      tsK ≤ tK ∧ (∀ τ z, MA τ z ⊆ orientPairs (bipSlice G (A₀ ∪ clusterUnion Acl) σA τ.1 τ.2.1) univ ∧
        IsPathSys G.Adj (PA τ z) ∧ (∀ p ∈ PA τ z, ∀ v ∈ p.tail.dropLast, v ∈ A₀) ∧
        ∀ u v, psAdj (PA τ z) u v ↔ (u, v) ∈ MA τ z ∨ (v, u) ∈ MA τ z) ∧
      (∀ τ z, MB τ z ⊆ orientPairs (bipSlice G (B₀ ∪ clusterUnion Bcl) σB τ.2.2.1 τ.2.2.2) univ ∧
        IsPathSys G.Adj (PB τ z) ∧ (∀ p ∈ PB τ z, ∀ v ∈ p.tail.dropLast, v ∈ B₀) ∧
        ∀ u v, psAdj (PB τ z) u v ↔ (u, v) ∈ MB τ z ∨ (v, u) ∈ MB τ z) ∧
      (∀ τ z, #(MA τ z) + #B₀ = #(MB τ z) + #A₀) ∧
      (∀ τ z, (#(MA τ z) : ℝ) ≤ 400 * ε * Fintype.card V + 1 ∧
        (#(MB τ z) : ℝ) ≤ 400 * ε * Fintype.card V + 1) ∧
      (∀ τ z τ' z', (τ, z) ≠ (τ', z') → Disjoint (MA τ z) (MA τ' z') ∧
        Disjoint (MB τ z) (MB τ' z')) ∧
      (∀ τ, ∀ x ∈ A₀, ((neighboursIn G (clusterUnion Acl) x : ℝ) - 15 * ε₄ * D) / (K : ℝ) ^ 4 ≤
        ∑ z, (edgeDeg (MA τ z) x : ℝ)) ∧
      (∀ τ, ∀ y ∈ B₀, ((neighboursIn G (clusterUnion Bcl) y : ℝ) - 15 * ε₄ * D) / (K : ℝ) ^ 4 ≤
        ∑ z, (edgeDeg (MB τ z) y : ℝ)) ∧
      IsPSDecomp G.Adj (orientPairs G (A₀ ∪ clusterUnion Acl) \
        (univ : Finset ((Fin K × Fin K × Fin K × Fin K) × (Fin tsK ⊕ Fin (tK - tsK)))).biUnion
          (fun q => MA q.1 q.2)) A₀ k LgA kst QgA PgA ∧
      IsPSDecomp G.Adj (orientPairs G (B₀ ∪ clusterUnion Bcl) \
        (univ : Finset ((Fin K × Fin K × Fin K × Fin K) × (Fin tsK ⊕ Fin (tK - tsK)))).biUnion
          (fun q => MB q.1 q.2)) B₀ k LgB kst QgB PgB ∧
      (∀ s, #(QgA s) + #B₀ = #(QgB (e s)) + #A₀) ∧
      (∀ v, edgeDeg (orientPairs G (A₀ ∪ clusterUnion Acl) \
        (univ : Finset ((Fin K × Fin K × Fin K × Fin K) × (Fin tsK ⊕ Fin (tK - tsK)))).biUnion
          (fun q => MA q.1 q.2)) v ≤ K ^ 2 * ⌊13 * ε₄ * D / (K : ℝ) ^ 2⌋₊) ∧
      (∀ v, edgeDeg (orientPairs G (B₀ ∪ clusterUnion Bcl) \
        (univ : Finset ((Fin K × Fin K × Fin K × Fin K) × (Fin tsK ⊕ Fin (tK - tsK)))).biUnion
          (fun q => MB q.1 q.2)) v ≤ K ^ 2 * ⌊13 * ε₄ * D / (K : ℝ) ^ 2⌋₊) := by
  classical
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hK2 : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
  have hK1 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    nlinarith
  have hn0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hε₄0 : 0 ≤ ε₄ := by linarith
  have hε₁0 : 0 ≤ ε₁ := hε0.trans hεε₁
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hε₄D : 4 ≤ ε₄ * D := by
    have := mul_le_mul_of_nonneg_left hD hε₄0
    nlinarith
  have hε₁n : ε₁ * Fintype.card V ≤ 200 * ε₁ * D := by
    have := mul_le_mul_of_nonneg_left hD hε₁0; linarith
  obtain ⟨hLab, hLAb, hLBb, hts, hdvd, hsA, hsB⟩ := lemma_4_3_5 hB hSA hSB hAcl hBcl hK hε0 hKε
    hεε₁ hε' hε₁ hε₂0 hε₂ hε₃ h34 h34' hε₄ hD hn hn' hn'' ht
  set LA := ellA435 ε₃ (Fintype.card V) D #A₀ #B₀ #(pairs G (A ∪ A₀) (A ∪ A₀))
    #(pairs G (B ∪ B₀) (B ∪ B₀)) with hLA
  set LB := ellB435 ε₃ (Fintype.card V) D #(pairs G (B ∪ B₀) (B ∪ B₀)) with hLB
  set ts := tstar435 ε₃ (Fintype.card V) D K t #(pairs G (B ∪ B₀) (B ∪ B₀)) with hts_def
  set r := ⌊13 * ε₄ * D / (K : ℝ) ^ 2⌋₊ with hr_def
  choose FA QA PA' hA using hsA
  choose FB QB PB' hBs using hsB
  -- numerics for Lemma 4.3.6
  have hrR : (r : ℝ) ≤ 13 * ε₄ * D / (K : ℝ) ^ 2 := Nat.floor_le (by positivity)
  have hK2r : ((K ^ 2 * r : ℕ) : ℝ) ≤ 13 * ε₄ * D := by
    push_cast
    have := mul_le_mul_of_nonneg_left hrR hK2.le
    rw [mul_div_cancel₀ _ hK2.ne'] at this
    exact this
  have hk0 : 0 < k := by
    have : (0 : ℝ) < k := by rw [hk]; linarith
    exact_mod_cast this
  have hrk : K ^ 2 * r + 2 ≤ 2 * k := by
    have : ((K ^ 2 * r + 2 : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by
      push_cast at hK2r ⊢; rw [hk]; linarith
    exact_mod_cast this
  have hε'n : ε' * Fintype.card V ≤ 5 * ε₁ * Fintype.card V := by
    by_cases h : 0 ≤ ε'
    · have h1 : ε' ≤ (K : ℝ) ^ 2 * ε' := le_mul_of_one_le_left h hK1
      have := mul_le_mul_of_nonneg_right (h1.trans hε') hn0
      linarith
    · push Not at h
      have : ε' * Fintype.card V ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h.le hn0
      have : 0 ≤ 5 * ε₁ * Fintype.card V := by positivity
      linarith
  have hε₁D : 1000 * (ε₁ * D) ≤ ε₄ * D := by
    have := mul_le_mul_of_nonneg_right h14 hD0; linarith
  have hintk : ε' * (Fintype.card V : ℝ) + 1 ≤ k := by rw [hk]; linarith
  have hεn : ε * Fintype.card V ≤ ε₁ * Fintype.card V := mul_le_mul_of_nonneg_right hεε₁ hn0
  have hsmallA : (#A₀ : ℝ) ≤ ε * Fintype.card V := by
    have := hB.small; push_cast at this; have : (0 : ℝ) ≤ #B₀ := Nat.cast_nonneg _; linarith
  have hsmallB : (#B₀ : ℝ) ≤ ε * Fintype.card V := by
    have := hB.small; push_cast at this; have : (0 : ℝ) ≤ #A₀ := Nat.cast_nonneg _; linarith
  have hA₀k : #A₀ + 1 ≤ k := by
    have : ((#A₀ + 1 : ℕ) : ℝ) ≤ k := by push_cast; rw [hk]; linarith
    exact_mod_cast this
  have hB₀k : #B₀ + 1 ≤ k := by
    have : ((#B₀ + 1 : ℕ) : ℝ) ≤ k := by push_cast; rw [hk]; linarith
    exact_mod_cast this
  obtain ⟨hi, hgA, hgB, hmod, hdiv, ⟨QgA, PgA, hQgA⟩, ⟨QgB, PgB, hQgB⟩⟩ := lemma_4_3_6 hB hSA hSB
    hAcl hBcl FA FB (fun i j => (hA i j).sub) (fun i j => (hBs i j).sub)
    (fun i j => (hA i j).card) (fun i j => (hBs i j).card) (fun i j => (hA i j).leftover)
    (fun i j => (hBs i j).leftover) hLab hDk hk0 hrk hintk hA₀k hB₀k
  -- the assignments
  set tsK := ts / K ^ 2 with htsK
  have hts_eq : ts = K ^ 2 * tsK := (Nat.mul_div_cancel' hdvd).symm
  have hCcard : Fintype.card (Fin K × Fin K) = K ^ 2 := by simp [sq]
  set lam : ℝ := ε₄ * D / (4 * (K : ℝ) ^ 4) with hlam_def
  have hlam : 0 < lam := by positivity
  have hbX : ∀ X₀ : Finset V, (#X₀ : ℝ) ≤ ε * Fintype.card V →
      4 * (Fintype.card {x // x ∈ X₀} : ℝ) * t < lam ^ 2 := by
    intro X₀ hX
    rw [Fintype.card_coe]
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX (by norm_num : (0 : ℝ) ≤ 4))
      ht0
    linarith
  have hw2A : ∀ i j s x, (edgeDeg (QA i j s) x : ℝ) ≤ 2 := fun i j s x => by
    have := edgeDeg_le_two_of_ps (((hA i j).part_sub s).trans (hA i j).sub) ((hA i j).path s)
      ((hA i j).edges s) x
    exact_mod_cast this
  have hw2B : ∀ i j s x, (edgeDeg (QB i j s) x : ℝ) ≤ 2 := fun i j s x => by
    have := edgeDeg_le_two_of_ps (((hBs i j).part_sub s).trans (hBs i j).sub) ((hBs i j).path s)
      ((hBs i j).edges s) x
    exact_mod_cast this
  have asgA := fun i j => exists_slice_assignment (C := Fin K × Fin K) (tK := tK) (tsK := tsK)
    (by rw [hCcard]; positivity) (fun s => #(QA i j s) = LA + 1)
    (by rw [hCcard, (hA i j).size_big, hts_eq]) (by rw [hCcard]; exact htK)
    (fun (x : {x // x ∈ A₀}) s => (edgeDeg (QA i j s) x.1 : ℝ)) hlam
    (fun x s => ⟨Nat.cast_nonneg _, hw2A i j s x.1⟩)
    (hbX A₀ hsmallA)
  have asgB := fun i j => exists_slice_assignment (C := Fin K × Fin K) (tK := tK) (tsK := tsK)
    (by rw [hCcard]; positivity) (fun s => #(QB i j s) = LB + 1)
    (by rw [hCcard, (hBs i j).size_big, hts_eq]) (by rw [hCcard]; exact htK)
    (fun (x : {x // x ∈ B₀}) s => (edgeDeg (QB i j s) x.1 : ℝ)) hlam
    (fun x s => ⟨Nat.cast_nonneg _, hw2B i j s x.1⟩)
    (hbX B₀ hsmallB)
  choose φA hφA1 hφA2 hφA3 hφA4 using asgA
  choose φB hφB1 hφB2 hφB3 hφB4 using asgB
  let MA : Fin K × Fin K × Fin K × Fin K → Fin tsK ⊕ Fin (tK - tsK) → Finset (V × V) :=
    fun τ z => QA τ.1 τ.2.1 (φA τ.1 τ.2.1 (τ.2.2.1, τ.2.2.2) z)
  let PA : Fin K × Fin K × Fin K × Fin K → Fin tsK ⊕ Fin (tK - tsK) → Finset (List V) :=
    fun τ z => PA' τ.1 τ.2.1 (φA τ.1 τ.2.1 (τ.2.2.1, τ.2.2.2) z)
  let MB : Fin K × Fin K × Fin K × Fin K → Fin tsK ⊕ Fin (tK - tsK) → Finset (V × V) :=
    fun τ z => QB τ.2.2.1 τ.2.2.2 (φB τ.2.2.1 τ.2.2.2 (τ.1, τ.2.1) z)
  let PB : Fin K × Fin K × Fin K × Fin K → Fin tsK ⊕ Fin (tK - tsK) → Finset (List V) :=
    fun τ z => PB' τ.2.2.1 τ.2.2.2 (φB τ.2.2.1 τ.2.2.2 (τ.1, τ.2.1) z)
  -- the union of the `M`'s is the union of the `F`'s
  have hUA : (univ : Finset (Fin K × Fin K)).biUnion (fun ij => FA ij.1 ij.2) =
      (univ : Finset ((Fin K × Fin K × Fin K × Fin K) × (Fin tsK ⊕ Fin (tK - tsK)))).biUnion
        (fun q => MA q.1 q.2) := by
    ext p
    simp only [mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, j⟩, hp⟩
      obtain ⟨s, hs, -⟩ := (hA i j).part p hp
      obtain ⟨c, z, hcz⟩ := hφA3 i j s
      refine ⟨((i, j, c.1, c.2), z), ?_⟩
      show p ∈ QA i j (φA i j (c.1, c.2) z)
      rw [hcz]; exact hs
    · rintro ⟨⟨τ, z⟩, hp⟩
      exact ⟨(τ.1, τ.2.1), (hA _ _).part_sub _ hp⟩
  have hUB : (univ : Finset (Fin K × Fin K)).biUnion (fun ij => FB ij.1 ij.2) =
      (univ : Finset ((Fin K × Fin K × Fin K × Fin K) × (Fin tsK ⊕ Fin (tK - tsK)))).biUnion
        (fun q => MB q.1 q.2) := by
    ext p
    simp only [mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, j⟩, hp⟩
      obtain ⟨s, hs, -⟩ := (hBs i j).part p hp
      obtain ⟨c, z, hcz⟩ := hφB3 i j s
      refine ⟨((c.1, c.2, i, j), z), ?_⟩
      show p ∈ QB i j (φB i j (c.1, c.2) z)
      rw [hcz]; exact hs
    · rintro ⟨⟨τ, z⟩, hp⟩
      exact ⟨(τ.2.2.1, τ.2.2.2), (hBs _ _).part_sub _ hp⟩
  have hGA : globSet G (A₀ ∪ clusterUnion Acl) FA = orientPairs G (A₀ ∪ clusterUnion Acl) \
      (univ : Finset ((Fin K × Fin K × Fin K × Fin K) × (Fin tsK ⊕ Fin (tK - tsK)))).biUnion
        (fun q => MA q.1 q.2) := by rw [globSet, hUA]
  have hGB : globSet G (B₀ ∪ clusterUnion Bcl) FB = orientPairs G (B₀ ∪ clusterUnion Bcl) \
      (univ : Finset ((Fin K × Fin K × Fin K × Fin K) × (Fin tsK ⊕ Fin (tK - tsK)))).biUnion
        (fun q => MB q.1 q.2) := by rw [globSet, hUB]
  rw [hGA] at hgA hQgA hdiv hmod
  rw [hGB] at hgB hQgB hdiv hmod
  rw [← hmod] at hQgB
  -- the pairing of the global path systems
  obtain ⟨e, he⟩ := exists_size_equiv
    (fun s => #(QgA s) = #(orientPairs G (A₀ ∪ clusterUnion Acl) \
      (univ : Finset ((Fin K × Fin K × Fin K × Fin K) × (Fin tsK ⊕ Fin (tK - tsK)))).biUnion
        (fun q => MA q.1 q.2)) / k + 1)
    (fun s => #(QgB s) = #(orientPairs G (B₀ ∪ clusterUnion Bcl) \
      (univ : Finset ((Fin K × Fin K × Fin K × Fin K) × (Fin tsK ⊕ Fin (tK - tsK)))).biUnion
        (fun q => MB q.1 q.2)) / k + 1)
    (hQgA.size_big.trans hQgB.size_big.symm)
  -- degree bound (c), one side
  have degc : ∀ {X₀ : Finset V} {Xcl : Fin K → Finset V} {σ : V → V → Fin K × Fin K}
      {F : Finset (V × V)} {L : ℕ} {Q : Fin t → Finset (V × V)} {P : Fin t → Finset (List V)}
      {i j : Fin K}, IsLocSlices G K ε₁ ε₂ X₀ Xcl σ →
      IsSliceSys (bipSlice G (X₀ ∪ clusterUnion Xcl) σ i j) X₀ t L ts r F Q P →
      ∀ x ∈ X₀, ∀ S : ℝ, (1 / (K : ℝ) ^ 2) * ∑ s, (edgeDeg (Q s) x : ℝ) - 2 * lam ≤ S →
      ((neighboursIn G (clusterUnion Xcl) x : ℝ) - 15 * ε₄ * D) / (K : ℝ) ^ 4 ≤ S := by
    intro X₀ Xcl σ F L Q P i j hS hsys x hx S hSle
    set H := bipSlice G (X₀ ∪ clusterUnion Xcl) σ i j
    have e1 : ∑ s, (edgeDeg (Q s) x : ℝ) = edgeDeg F x := by
      rw [← sum_edgeDeg_parts hsys.part_sub hsys.part x]; push_cast; rfl
    have e2 : edgeDeg (orientPairs H univ) x = edgeDeg F x + edgeDeg (orientPairs H univ \ F) x := by
      rw [← edgeDeg_union disjoint_sdiff, union_sdiff_of_subset hsys.sub]
    have hdeg1 := degree_le_edgeDeg H x
    have hdeg2 := hS.deg i j x hx
    rw [← degree_bipSlice, abs_le] at hdeg2
    have hlo : edgeDeg (orientPairs H univ \ F) x ≤ r := hsys.leftover x
    have heF : (H.degree x : ℝ) - r ≤ edgeDeg F x := by
      have : H.degree x ≤ edgeDeg F x + r := by omega
      have : (H.degree x : ℝ) ≤ edgeDeg F x + r := by exact_mod_cast this
      linarith
    have hdH : (neighboursIn G (clusterUnion Xcl) x : ℝ) / (K : ℝ) ^ 2 -
        4 * ε₁ * Fintype.card V / (K : ℝ) ^ 2 ≤ H.degree x := by linarith [hdeg2.1]
    rw [e1] at hSle
    have h4 : (K : ℝ) ^ 4 = ((K : ℝ) ^ 2) ^ 2 := by ring
    rw [h4]
    exact num_437c hK2 hSle heF hdH hrR (by rw [hlam_def, h4]) (by nlinarith) (by linarith)
  refine ⟨tsK, MA, MB, PA, PB, _, _, _, QgA, QgB, PgA, PgB, e, ?_, fun τ z => ?_, fun τ z => ?_,
    fun τ z => ?_, fun τ z => ?_, fun τ z τ' z' hne => ?_, fun τ x hx => ?_, fun τ y hy => ?_,
    hQgA, hQgB, fun s => ?_, hgA, hgB⟩
  · have h1 : K ^ 2 * tsK < K ^ 2 * tK := by rw [← hts_eq, ← htK]; exact hts
    exact (Nat.lt_of_mul_lt_mul_left h1).le
  · exact ⟨((hA _ _).part_sub _).trans (hA _ _).sub,
      ((hA _ _).path _).mono fun u v h => (bipSlice_adj.1 h).1, (hA _ _).inner _,
      (hA _ _).edges _⟩
  · exact ⟨((hBs _ _).part_sub _).trans (hBs _ _).sub,
      ((hBs _ _).path _).mono fun u v h => (bipSlice_adj.1 h).1, (hBs _ _).inner _,
      (hBs _ _).edges _⟩
  · -- (a)(ii)
    have s1 := (hA τ.1 τ.2.1).size (φA τ.1 τ.2.1 (τ.2.2.1, τ.2.2.2) z)
    have s2 := (hBs τ.2.2.1 τ.2.2.2).size (φB τ.2.2.1 τ.2.2.2 (τ.1, τ.2.1) z)
    have b1 := hφA2 τ.1 τ.2.1 (τ.2.2.1, τ.2.2.2) z
    have b2 := hφB2 τ.2.2.1 τ.2.2.2 (τ.1, τ.2.1) z
    show #(QA τ.1 τ.2.1 (φA τ.1 τ.2.1 (τ.2.2.1, τ.2.2.2) z)) + #B₀ =
      #(QB τ.2.2.1 τ.2.2.2 (φB τ.2.2.1 τ.2.2.2 (τ.1, τ.2.1) z)) + #A₀
    rcases z with a | b
    · simp only [Sum.isLeft_inl, iff_true] at b1 b2
      omega
    · simp only [Sum.isLeft_inr] at b1 b2
      have b1' : ¬ #(QA τ.1 τ.2.1 (φA τ.1 τ.2.1 (τ.2.2.1, τ.2.2.2) (Sum.inr b))) = LA + 1 :=
        fun h => Bool.false_ne_true (b1.1 h)
      have b2' : ¬ #(QB τ.2.2.1 τ.2.2.2 (φB τ.2.2.1 τ.2.2.2 (τ.1, τ.2.1) (Sum.inr b))) = LB + 1 :=
        fun h => Bool.false_ne_true (b2.1 h)
      omega
  · -- (a)(iii)
    have s1 := (hA τ.1 τ.2.1).size (φA τ.1 τ.2.1 (τ.2.2.1, τ.2.2.2) z)
    have s2 := (hBs τ.2.2.1 τ.2.2.2).size (φB τ.2.2.1 τ.2.2.2 (τ.1, τ.2.1) z)
    have c1 : (#(MA τ z) : ℝ) ≤ LA + 1 := by
      show (#(QA τ.1 τ.2.1 (φA τ.1 τ.2.1 (τ.2.2.1, τ.2.2.2) z)) : ℝ) ≤ LA + 1
      have : #(QA τ.1 τ.2.1 (φA τ.1 τ.2.1 (τ.2.2.1, τ.2.2.2) z)) ≤ LA + 1 := by omega
      exact_mod_cast this
    have c2 : (#(MB τ z) : ℝ) ≤ LB + 1 := by
      show (#(QB τ.2.2.1 τ.2.2.2 (φB τ.2.2.1 τ.2.2.2 (τ.1, τ.2.1) z)) : ℝ) ≤ LB + 1
      have : #(QB τ.2.2.1 τ.2.2.2 (φB τ.2.2.1 τ.2.2.2 (τ.1, τ.2.1) z)) ≤ LB + 1 := by omega
      exact_mod_cast this
    exact ⟨by linarith, by linarith⟩
  · -- (b): disjointness
    obtain ⟨i1, i2, i3, i4⟩ := τ
    obtain ⟨j1, j2, j3, j4⟩ := τ'
    constructor
    · show Disjoint (QA i1 i2 (φA i1 i2 (i3, i4) z)) (QA j1 j2 (φA j1 j2 (j3, j4) z'))
      rw [disjoint_left]
      intro p hp hp'
      have h1 := (mem_orientPairs.1 ((hA i1 i2).sub ((hA i1 i2).part_sub _ hp))).1.2.2
      have h2 := (mem_orientPairs.1 ((hA j1 j2).sub ((hA j1 j2).part_sub _ hp'))).1.2.2
      obtain ⟨rfl, rfl⟩ := hSA.unique _ _ _ _ _ _ h1 h2
      have hs := ((hA i1 i2).part p ((hA i1 i2).part_sub _ hp)).unique hp hp'
      obtain ⟨hc, hz⟩ := hφA1 i1 i2 _ _ _ _ hs
      simp only [Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact hne (by rw [hz])
    · show Disjoint (QB i3 i4 (φB i3 i4 (i1, i2) z)) (QB j3 j4 (φB j3 j4 (j1, j2) z'))
      rw [disjoint_left]
      intro p hp hp'
      have h1 := (mem_orientPairs.1 ((hBs i3 i4).sub ((hBs i3 i4).part_sub _ hp))).1.2.2
      have h2 := (mem_orientPairs.1 ((hBs j3 j4).sub ((hBs j3 j4).part_sub _ hp'))).1.2.2
      obtain ⟨rfl, rfl⟩ := hSB.unique _ _ _ _ _ _ h1 h2
      have hs := ((hBs i3 i4).part p ((hBs i3 i4).part_sub _ hp)).unique hp hp'
      obtain ⟨hc, hz⟩ := hφB1 i3 i4 _ _ _ _ hs
      simp only [Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact hne (by rw [hz])
  · -- (c), side A
    have h := hφA4 τ.1 τ.2.1 ⟨x, hx⟩ (τ.2.2.1, τ.2.2.2)
    rw [hCcard] at h
    push_cast at h
    exact degc hSA (hA τ.1 τ.2.1) x hx _ h
  · -- (c), side B
    have h := hφB4 τ.2.2.1 τ.2.2.2 ⟨y, hy⟩ (τ.1, τ.2.1)
    rw [hCcard] at h
    push_cast at h
    exact degc hSB (hBs τ.2.2.1 τ.2.2.2) y hy _ h
  · -- (d): pairing
    have s1 := hQgA.size s
    have s2 := hQgB.size (e s)
    have h := he s
    omega

end CKLOT
