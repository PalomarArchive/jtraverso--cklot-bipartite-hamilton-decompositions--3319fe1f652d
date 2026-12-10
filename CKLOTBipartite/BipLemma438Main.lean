/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipLemma438

/-!
# Lemma 4.3.8

See `BipLemma438` for the strategy. The input families are those of `cor_4_3_7` (any index type
`Z` with `|Z| = t_K`); the size hypotheses are explicit: `1000ε₁ ≤ ε₄`, `2000K·εn ≤ ε₄D`,
`4K ≤ ε₄D`, `802εn + 2 ≤ ε₀n`.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 4000000 in
/-- **Lemma 4.3.8.** -/
theorem lemma_4_3_8 {G : SimpleGraph V} [DecidableRel G.Adj] {ε ε' ε₁ ε₂ ε₄ ε₀ : ℝ}
    {K D m tK : ℕ} {A A₀ B B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
    {σA σB : V → V → Fin K × Fin K} {Z : Type*} [Fintype Z] [DecidableEq Z]
    (hB : IsBiFramework G ε ε' K D A A₀ B B₀)
    (hP : IsBipKPart G K m ε ε₁ ε₂ A A₀ B B₀ Acl Bcl)
    (hSA : IsLocSlices G K ε₁ ε₂ A₀ Acl σA) (hSB : IsLocSlices G K ε₁ ε₂ B₀ Bcl σB)
    (MA MB : Fin K × Fin K × Fin K × Fin K → Z → Finset (V × V))
    (PA PB : Fin K × Fin K × Fin K × Fin K → Z → Finset (List V))
    (hMA : ∀ τ z, MA τ z ⊆ orientPairs (bipSlice G (A₀ ∪ clusterUnion Acl) σA τ.1 τ.2.1) univ ∧
        IsPathSys G.Adj (PA τ z) ∧ (∀ p ∈ PA τ z, ∀ v ∈ p.tail.dropLast, v ∈ A₀) ∧
        ∀ u v, psAdj (PA τ z) u v ↔ (u, v) ∈ MA τ z ∨ (v, u) ∈ MA τ z)
    (hMB : ∀ τ z,
        MB τ z ⊆ orientPairs (bipSlice G (B₀ ∪ clusterUnion Bcl) σB τ.2.2.1 τ.2.2.2) univ ∧
        IsPathSys G.Adj (PB τ z) ∧ (∀ p ∈ PB τ z, ∀ v ∈ p.tail.dropLast, v ∈ B₀) ∧
        ∀ u v, psAdj (PB τ z) u v ↔ (u, v) ∈ MB τ z ∨ (v, u) ∈ MB τ z)
    (hsz : ∀ τ z, #(MA τ z) + #B₀ = #(MB τ z) + #A₀)
    (hsm : ∀ τ z, (#(MA τ z) : ℝ) ≤ 400 * ε * Fintype.card V + 1 ∧
        (#(MB τ z) : ℝ) ≤ 400 * ε * Fintype.card V + 1)
    (hdisj : ∀ τ z τ' z', (τ, z) ≠ (τ', z') → Disjoint (MA τ z) (MA τ' z') ∧
        Disjoint (MB τ z) (MB τ' z'))
    (hdA : ∀ τ, ∀ x ∈ A₀, ((neighboursIn G (clusterUnion Acl) x : ℝ) - 15 * ε₄ * D) /
        (K : ℝ) ^ 4 ≤ ∑ z, (edgeDeg (MA τ z) x : ℝ))
    (hdB : ∀ τ, ∀ y ∈ B₀, ((neighboursIn G (clusterUnion Bcl) y : ℝ) - 15 * ε₄ * D) /
        (K : ℝ) ^ 4 ≤ ∑ z, (edgeDeg (MB τ z) y : ℝ))
    (hZ : Fintype.card Z = tK) (htK : (tK : ℝ) = (1 - 20 * ε₄) * D / (2 * (K : ℝ) ^ 4))
    (hK : 0 < K) (hε0 : 0 ≤ ε) (hεε₁ : ε ≤ ε₁) (h14 : 1000 * ε₁ ≤ ε₄)
    (hD : (Fintype.card V : ℝ) ≤ 200 * D)
    (hKε : 2000 * K * (ε * Fintype.card V) ≤ ε₄ * D) (hKD : 4 * (K : ℝ) ≤ ε₄ * D)
    (h0 : 802 * ε * Fintype.card V + 2 ≤ ε₀ * Fintype.card V) :
    ∃ J : Fin K × Fin K × Fin K × Fin K → Z → Finset (List V),
      (∀ τ z, IsPathSys G.Adj (J τ z) ∧
        IsBES A A₀ B B₀ Acl Bcl τ.1 τ.2.1 τ.2.2.1 τ.2.2.2 ε₀ (J τ z)) ∧
      (∀ τ z u v, psAdj (PA τ z) u v → psAdj (J τ z) u v) ∧
      (∀ τ z u v, psAdj (PB τ z) u v → psAdj (J τ z) u v) ∧
      (∀ τ z u v, psAdj (J τ z) u v → psAdj (PA τ z) u v ∨ psAdj (PB τ z) u v ∨
        (u ∈ A₀ ∧ v ∈ Bcl τ.2.2.1) ∨ (v ∈ A₀ ∧ u ∈ Bcl τ.2.2.1) ∨
        (u ∈ B₀ ∧ v ∈ Acl τ.1) ∨ (v ∈ B₀ ∧ u ∈ Acl τ.1)) ∧
      (∀ τ z τ' z', (τ, z) ≠ (τ', z') → ∀ u v, psAdj (J τ z) u v → ¬ psAdj (J τ' z') u v) := by
  classical
  set n := Fintype.card V with hn_def
  have hpart := hB.part
  have hAB := hpart.disjoint_AB
  have hAcl : clusterUnion Acl = A := hP.unionA
  have hBcl : clusterUnion Bcl = B := hP.unionB
  have hAclA : ∀ i, Acl i ⊆ A := fun i v hv => hAcl ▸ mem_clusterUnion.2 ⟨i, hv⟩
  have hBclB : ∀ i, Bcl i ⊆ B := fun i v hv => hBcl ▸ mem_clusterUnion.2 ⟨i, hv⟩
  have hA'B' : ∀ v, v ∈ A ∪ A₀ → v ∈ B ∪ B₀ → False := fun v h1 h2 => disjoint_left.1 hAB h1 h2
  -- positions of the vertices of the `PA`, `PB` paths
  have locA : ∀ (τ : Fin K × Fin K × Fin K × Fin K) (u v : V), (bipSlice G (A₀ ∪ clusterUnion Acl) σA τ.1 τ.2.1).Adj u v →
      (u ∈ A₀ ∨ u ∈ Acl τ.1 ∨ u ∈ Acl τ.2.1) ∧ (v ∈ A₀ ∨ v ∈ Acl τ.1 ∨ v ∈ Acl τ.2.1) ∧
      (u ∈ A → v ∈ A → (u ∈ Acl τ.1 ∧ v ∈ Acl τ.2.1) ∨ (u ∈ Acl τ.2.1 ∧ v ∈ Acl τ.1)) := by
    intro τ u v h
    obtain ⟨-, h⟩ := hSA.loc _ _ u v h
    have hA0 : ∀ w, w ∈ A → w ∈ A₀ → False := fun w h1 h2 => disjoint_left.1 hpart.1 h1 h2
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨Or.inl h1, Or.inl h2, fun hu _ => (hA0 u hu h1).elim⟩
    · exact ⟨Or.inl h1, Or.inr (Or.inl h2), fun hu _ => (hA0 u hu h1).elim⟩
    · exact ⟨Or.inr (Or.inl h1), Or.inl h2, fun _ hv => (hA0 v hv h2).elim⟩
    · exact ⟨Or.inr (Or.inl h1), Or.inr (Or.inr h2), fun _ _ => Or.inl ⟨h1, h2⟩⟩
    · exact ⟨Or.inr (Or.inr h1), Or.inr (Or.inl h2), fun _ _ => Or.inr ⟨h1, h2⟩⟩
  have locB : ∀ (τ : Fin K × Fin K × Fin K × Fin K) (u v : V), (bipSlice G (B₀ ∪ clusterUnion Bcl) σB τ.2.2.1 τ.2.2.2).Adj u v →
      (u ∈ B₀ ∨ u ∈ Bcl τ.2.2.1 ∨ u ∈ Bcl τ.2.2.2) ∧ (v ∈ B₀ ∨ v ∈ Bcl τ.2.2.1 ∨ v ∈ Bcl τ.2.2.2) ∧
      (u ∈ B → v ∈ B → (u ∈ Bcl τ.2.2.1 ∧ v ∈ Bcl τ.2.2.2) ∨
        (u ∈ Bcl τ.2.2.2 ∧ v ∈ Bcl τ.2.2.1)) := by
    intro τ u v h
    obtain ⟨-, h⟩ := hSB.loc _ _ u v h
    have hB0 : ∀ w, w ∈ B → w ∈ B₀ → False := fun w h1 h2 => disjoint_left.1 hpart.2.1 h1 h2
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨Or.inl h1, Or.inl h2, fun hu _ => (hB0 u hu h1).elim⟩
    · exact ⟨Or.inl h1, Or.inr (Or.inl h2), fun hu _ => (hB0 u hu h1).elim⟩
    · exact ⟨Or.inr (Or.inl h1), Or.inl h2, fun _ hv => (hB0 v hv h2).elim⟩
    · exact ⟨Or.inr (Or.inl h1), Or.inr (Or.inr h2), fun _ _ => Or.inl ⟨h1, h2⟩⟩
    · exact ⟨Or.inr (Or.inr h1), Or.inr (Or.inl h2), fun _ _ => Or.inr ⟨h1, h2⟩⟩
  have adjA : ∀ τ z u v, psAdj (PA τ z) u v →
      (bipSlice G (A₀ ∪ clusterUnion Acl) σA τ.1 τ.2.1).Adj u v := by
    intro τ z u v h
    rcases ((hMA τ z).2.2.2 u v).1 h with h | h
    · exact (mem_orientPairs.1 ((hMA τ z).1 h)).1.2.2
    · exact (mem_orientPairs.1 ((hMA τ z).1 h)).1.2.2.symm
  have adjB : ∀ τ z u v, psAdj (PB τ z) u v →
      (bipSlice G (B₀ ∪ clusterUnion Bcl) σB τ.2.2.1 τ.2.2.2).Adj u v := by
    intro τ z u v h
    rcases ((hMB τ z).2.2.2 u v).1 h with h | h
    · exact (mem_orientPairs.1 ((hMB τ z).1 h)).1.2.2
    · exact (mem_orientPairs.1 ((hMB τ z).1 h)).1.2.2.symm
  have posA : ∀ τ z, ∀ p ∈ PA τ z, ∀ v ∈ p, v ∈ A₀ ∨ v ∈ Acl τ.1 ∨ v ∈ Acl τ.2.1 := by
    intro τ z p hp v hv
    obtain ⟨w, hw⟩ := exists_psAdj_of_mem (hMA τ z).2.1 hp hv
    exact (locA τ v w (adjA τ z v w hw)).1
  have posB : ∀ τ z, ∀ p ∈ PB τ z, ∀ v ∈ p, v ∈ B₀ ∨ v ∈ Bcl τ.2.2.1 ∨ v ∈ Bcl τ.2.2.2 := by
    intro τ z p hp v hv
    obtain ⟨w, hw⟩ := exists_psAdj_of_mem (hMB τ z).2.1 hp hv
    exact (locB τ v w (adjB τ z v w hw)).1
  have posA' : ∀ τ z, ∀ p ∈ PA τ z, ∀ v ∈ p, v ∈ A ∪ A₀ := by
    intro τ z p hp v hv
    rcases posA τ z p hp v hv with h | h | h
    · exact mem_union_right _ h
    · exact mem_union_left _ (hAclA _ h)
    · exact mem_union_left _ (hAclA _ h)
  have posB' : ∀ τ z, ∀ p ∈ PB τ z, ∀ v ∈ p, v ∈ B ∪ B₀ := by
    intro τ z p hp v hv
    rcases posB τ z p hp v hv with h | h | h
    · exact mem_union_right _ h
    · exact mem_union_left _ (hBclB _ h)
    · exact mem_union_left _ (hBclB _ h)
  have psA' : ∀ τ z u v, psAdj (PA τ z) u v → u ∈ A ∪ A₀ ∧ v ∈ A ∪ A₀ := by
    intro τ z u v h
    obtain ⟨p, hp, h⟩ := h
    rcases h with h | h
    · exact ⟨posA' τ z p hp u (mem_of_pair_infix h).1, posA' τ z p hp v (mem_of_pair_infix h).2⟩
    · exact ⟨posA' τ z p hp u (mem_of_pair_infix h).2, posA' τ z p hp v (mem_of_pair_infix h).1⟩
  have psB' : ∀ τ z u v, psAdj (PB τ z) u v → u ∈ B ∪ B₀ ∧ v ∈ B ∪ B₀ := by
    intro τ z u v h
    obtain ⟨p, hp, h⟩ := h
    rcases h with h | h
    · exact ⟨posB' τ z p hp u (mem_of_pair_infix h).1, posB' τ z p hp v (mem_of_pair_infix h).2⟩
    · exact ⟨posB' τ z p hp u (mem_of_pair_infix h).2, posB' τ z p hp v (mem_of_pair_infix h).1⟩
  -- the empty case
  by_cases hne : Nonempty ((Fin K × Fin K × Fin K × Fin K) × Z)
  swap
  · refine ⟨fun _ _ => ∅, fun τ z => absurd ⟨(τ, z)⟩ hne, fun τ z => absurd ⟨(τ, z)⟩ hne,
      fun τ z => absurd ⟨(τ, z)⟩ hne, fun τ z => absurd ⟨(τ, z)⟩ hne,
      fun τ z => absurd ⟨(τ, z)⟩ hne⟩
  obtain ⟨q0⟩ := hne
  obtain ⟨R, hR⟩ : ∃ R, R = Fintype.card ((Fin K × Fin K × Fin K × Fin K) × Z) := ⟨_, rfl⟩
  let eqv : ((Fin K × Fin K × Fin K × Fin K) × Z) ≃ Fin R :=
    (Fintype.equivFin _).trans (finCongr hR.symm)
  let qq : ℕ → (Fin K × Fin K × Fin K × Fin K) × Z := fun j =>
    if h : j < R then eqv.symm ⟨j, h⟩ else q0
  have hqq : ∀ q, qq (eqv q) = q := by
    intro q
    simp only [qq, dif_pos (eqv q).isLt, Fin.eta, Equiv.symm_apply_apply]
  have hinj : ∀ a < R, ∀ b < R, qq a = qq b → a = b := by
    intro a ha b hb h
    simp only [qq, dif_pos ha, dif_pos hb] at h
    have := eqv.symm.injective h
    simpa using this
  let Mi : ℕ → Finset (List V) := fun j => PA (qq j).1 (qq j).2 ∪ PB (qq j).1 (qq j).2
  let SAi : ℕ → Finset V := fun j => Acl (qq j).1.1
  let SBi : ℕ → Finset V := fun j => Bcl (qq j).1.2.2.1
  let Ui : ℕ → Finset V := fun j => bipPairVerts (MA (qq j).1 (qq j).2 ∪ MB (qq j).1 (qq j).2)
  have hMpath : ∀ τ z, IsPathSys G.Adj (PA τ z ∪ PB τ z) := fun τ z =>
    (hMA τ z).2.1.union (hMB τ z).2.1 fun p hp q hq v hv hvq =>
      hA'B' v (posA' τ z p hp v hv) (posB' τ z q hq v hvq)
  have hMin : ∀ τ z, ∀ p ∈ PA τ z ∪ PB τ z, ∀ v ∈ p.tail.dropLast, v ∈ A₀ ∪ B₀ := by
    intro τ z p hp v hv
    rcases mem_union.1 hp with h | h
    · exact mem_union_left _ ((hMA τ z).2.2.1 p h v hv)
    · exact mem_union_right _ ((hMB τ z).2.2.1 p h v hv)
  have hUcard : ∀ τ z, (#(bipPairVerts (MA τ z ∪ MB τ z)) : ℝ) ≤ 4 * (400 * ε * n + 1) := by
    intro τ z
    have h1 := card_pairVerts_le (MA τ z ∪ MB τ z)
    have h2 := card_union_le (MA τ z) (MB τ z)
    have : (#(bipPairVerts (MA τ z ∪ MB τ z)) : ℝ) ≤ 2 * (#(MA τ z) + #(MB τ z)) := by
      exact_mod_cast h1.trans (by omega)
    linarith [(hsm τ z).1, (hsm τ z).2]
  have hV0 : ((#(A₀ ∪ B₀) : ℕ) : ℝ) ≤ ε * n := by
    have := hB.small
    have h2 : #(A₀ ∪ B₀) ≤ #A₀ + #B₀ := card_union_le _ _
    have : ((#(A₀ ∪ B₀) : ℕ) : ℝ) ≤ ((#A₀ + #B₀ : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  -- numerics shared by both sides
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hε₁0 : 0 ≤ ε₁ := hε0.trans hεε₁
  have hε₄0 : 0 ≤ ε₄ := by linarith
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hεn1 : ε * n ≤ ε₁ * n := mul_le_mul_of_nonneg_right hεε₁ hn0
  have hε₁n : ε₁ * n ≤ ε₄ * D / 5 := by
    have := mul_le_mul_of_nonneg_left hD hε₁0
    have := mul_le_mul_of_nonneg_right h14 hD0
    linarith
  have hK4 : (K : ℝ) ^ 4 * tK = (1 - 20 * ε₄) * D / 2 := by rw [htK]; field_simp
  -- the final numerical step, one side
  have numfin : ∀ (nb blk U L d d' : ℝ), 0 ≤ blk →
      (K : ℝ) * nb ≥ D - d' - ε₁ * n → d' ≤ d + ε * n →
      blk ≤ (K : ℝ) ^ 3 * (2 * tK - L) → (K : ℝ) ^ 4 * L = d - 15 * ε₄ * D →
      U ≤ 4 * (400 * ε * n + 1) →
      2 * (ε * n) + blk + U ≤ nb := by
    intro nb blk U L d d' hblk0 hnb hd' hblk hL hU
    have e1 : (K : ℝ) * blk ≤ (K : ℝ) * ((K : ℝ) ^ 3 * (2 * tK - L)) :=
      mul_le_mul_of_nonneg_left hblk hKR.le
    have e2 : (K : ℝ) * ((K : ℝ) ^ 3 * (2 * tK - L)) = 2 * ((K : ℝ) ^ 4 * tK) - (K : ℝ) ^ 4 * L := by
      ring
    have e3 : (K : ℝ) * U ≤ (K : ℝ) * (4 * (400 * ε * n + 1)) := mul_le_mul_of_nonneg_left hU hKR.le
    have hfin : (K : ℝ) * (2 * (ε * n) + blk + U) ≤ (K : ℝ) * nb := by
      have e5 : (K : ℝ) * (4 * (400 * ε * n + 1)) = 1600 * (K * (ε * n)) + 4 * K := by ring
      have e6 : (K : ℝ) * (2 * (ε * n) + blk + U) =
          2 * (K * (ε * n)) + (K : ℝ) * blk + (K : ℝ) * U := by ring
      rw [e6]
      linarith
    exact le_of_mul_le_mul_left hfin hKR
  -- degrees into the clusters of the other side
  have degB : ∀ x ∈ A₀, ∀ c, (K : ℝ) * neighboursIn G (Bcl c) x ≥
      D - neighboursIn G (A ∪ A₀) x - ε₁ * n := by
    intro x hx c
    have h1 := hP.P2B x c
    rw [← hn_def, abs_le] at h1
    have h2 : G.degree x = D := hB.bal.b2 x (mem_union_left _ hx)
    have h3 := degree_eq_add G (A ∪ A₀) x
    rw [hpart.compl_eq, neighboursIn_union_disj G hpart.2.1] at h3
    have h4 : neighboursIn G B₀ x = 0 := by
      unfold neighboursIn
      rw [card_eq_zero, filter_eq_empty_iff]
      intro w hw hwB
      exact hB.noA0B0 x hx w hwB ((G.mem_neighborFinset _ _).1 hw)
    have h5 : (neighboursIn G B x : ℝ) = D - neighboursIn G (A ∪ A₀) x := by
      have : neighboursIn G B x + neighboursIn G (A ∪ A₀) x = D := by omega
      have : ((neighboursIn G B x + neighboursIn G (A ∪ A₀) x : ℕ) : ℝ) = D := by
        exact_mod_cast this
      push_cast at this; linarith
    have h6 : (K : ℝ) * (neighboursIn G B x / K) = neighboursIn G B x := by field_simp
    have h7 : (K : ℝ) * (ε₁ * n / K) = ε₁ * n := by field_simp
    have := mul_le_mul_of_nonneg_left h1.1 hKR.le
    rw [mul_neg, mul_sub, h6, h7] at this
    linarith
  have degA : ∀ y ∈ B₀, ∀ c, (K : ℝ) * neighboursIn G (Acl c) y ≥
      D - neighboursIn G (B ∪ B₀) y - ε₁ * n := by
    intro y hy c
    have h1 := hP.P2A y c
    rw [← hn_def, abs_le] at h1
    have h2 : G.degree y = D := hB.bal.b2 y (mem_union_right _ hy)
    have hcomp : (B ∪ B₀)ᶜ = A ∪ A₀ := by rw [← hpart.compl_eq, compl_compl]
    have h3 := degree_eq_add G (B ∪ B₀) y
    rw [hcomp, neighboursIn_union_disj G hpart.1] at h3
    have h4 : neighboursIn G A₀ y = 0 := by
      unfold neighboursIn
      rw [card_eq_zero, filter_eq_empty_iff]
      intro w hw hwA
      exact hB.noA0B0 w hwA y hy ((G.mem_neighborFinset _ _).1 hw).symm
    have h5 : (neighboursIn G A y : ℝ) = D - neighboursIn G (B ∪ B₀) y := by
      have : neighboursIn G A y + neighboursIn G (B ∪ B₀) y = D := by omega
      have : ((neighboursIn G A y + neighboursIn G (B ∪ B₀) y : ℕ) : ℝ) = D := by
        exact_mod_cast this
      push_cast at this; linarith
    have h6 : (K : ℝ) * (neighboursIn G A y / K) = neighboursIn G A y := by field_simp
    have h7 : (K : ℝ) * (ε₁ * n / K) = ε₁ * n := by field_simp
    have := mul_le_mul_of_nonneg_left h1.1 hKR.le
    rw [mul_neg, mul_sub, h6, h7] at this
    linarith
  have dA' : ∀ x ∈ A₀, (neighboursIn G (A ∪ A₀) x : ℝ) ≤ neighboursIn G (clusterUnion Acl) x +
      ε * n := by
    intro x _
    rw [neighboursIn_union_disj G hpart.1, hAcl]
    have h1 : neighboursIn G A₀ x ≤ #A₀ := by
      unfold neighboursIn; exact card_le_card fun w hw => (mem_filter.1 hw).2
    have h2 : (#A₀ : ℝ) ≤ ε * n := by
      have := hB.small; push_cast at this; have : (0 : ℝ) ≤ #B₀ := Nat.cast_nonneg _; linarith
    push_cast
    have : (neighboursIn G A₀ x : ℝ) ≤ #A₀ := by exact_mod_cast h1
    linarith
  have dB' : ∀ y ∈ B₀, (neighboursIn G (B ∪ B₀) y : ℝ) ≤ neighboursIn G (clusterUnion Bcl) y +
      ε * n := by
    intro y _
    rw [neighboursIn_union_disj G hpart.2.1, hBcl]
    have h1 : neighboursIn G B₀ y ≤ #B₀ := by
      unfold neighboursIn; exact card_le_card fun w hw => (mem_filter.1 hw).2
    have h2 : (#B₀ : ℝ) ≤ ε * n := by
      have := hB.small; push_cast at this; have : (0 : ℝ) ≤ #A₀ := Nat.cast_nonneg _; linarith
    push_cast
    have : (neighboursIn G B₀ y : ℝ) ≤ #B₀ := by exact_mod_cast h1
    linarith
  -- the classification of the edges of a good system
  have kindG : ∀ {SA SB : Finset V} {M : Finset (List V)} {Q : ℕ → Finset (List V)} {i : ℕ}
      {P : Finset (List V)}, GoodB G A A₀ B B₀ SA SB M Q i P → ∀ u v, psAdj P u v →
      psAdj M u v ∨ PendB G A₀ B₀ SA SB Q i u v ∨ PendB G A₀ B₀ SA SB Q i v u := by
    intro SA SB M Q i P hG u v h
    obtain ⟨p', hp', h | h⟩ := h
    · exact hG.2.2.2.2 p' hp' u v h
    · rcases hG.2.2.2.2 p' hp' v u h with h | h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
  have contG : ∀ {SA SB : Finset V} {M : Finset (List V)} {Q : ℕ → Finset (List V)} {i : ℕ}
      {P : Finset (List V)}, GoodB G A A₀ B B₀ SA SB M Q i P → ∀ u v, psAdj M u v →
      psAdj P u v := by
    intro SA SB M Q i P hG u v h
    obtain ⟨p, hp, h⟩ := h
    obtain ⟨p', hp', hpp'⟩ := hG.2.2.1 p hp
    rcases h with h | h
    · exact ⟨p', hp', Or.inl (h.trans hpp')⟩
    · exact ⟨p', hp', Or.inr (h.trans hpp')⟩
  -- the greedy construction
  obtain ⟨Q, hQ⟩ := exists_bes_family (G := G) hpart Mi R SAi SBi (fun j => hAclA _)
    (fun j => hBclB _) (fun i _ => ⟨hMpath _ _, hMin _ _⟩) Ui
    (fun i _ p hp w hw _ => by
      rcases mem_union.1 hp with h | h
      · obtain ⟨w', hw'⟩ := exists_psAdj_of_mem (hMA _ _).2.1 h hw
        rw [mem_bipPairVerts]
        rcases ((hMA _ _).2.2.2 w w').1 hw' with e | e
        · exact ⟨_, mem_union_left _ e, Or.inl rfl⟩
        · exact ⟨_, mem_union_left _ e, Or.inr rfl⟩
      · obtain ⟨w', hw'⟩ := exists_psAdj_of_mem (hMB _ _).2.1 h hw
        rw [mem_bipPairVerts]
        rcases ((hMB _ _).2.2.2 w w').1 hw' with e | e
        · exact ⟨_, mem_union_right _ e, Or.inl rfl⟩
        · exact ⟨_, mem_union_right _ e, Or.inr rfl⟩)
    (fun i hi Q hgood => by
      constructor
      · -- `x ∈ A₀`
        intro x hx
        set c := (qq i).1.2.2.1 with hc
        let NB : ℕ → Finset V := fun j => ((psGraph (Q j)).neighborFinset x).filter (· ∈ B)
        have hblk : blockedB Q i (SBi i) x ⊆
            ((range i).filter fun j => (qq j).1.2.2.1 = c).biUnion NB := by
          intro w hw
          unfold blockedB at hw
          obtain ⟨hwS, j, hj, hadj⟩ := mem_filter.1 hw
          have hwB : w ∈ B := hBclB _ hwS
          rw [mem_biUnion]
          refine ⟨j, mem_filter.2 ⟨mem_range.2 hj, ?_⟩, ?_⟩
          · rcases kindG (hgood j hj) x w hadj with h | h | h
            · rcases psAdj_union.1 h with h | h
              · exact (hA'B' w (psA' _ _ x w h).2 (mem_union_left _ hwB)).elim
              · exact (hA'B' x (mem_union_right _ hx) (psB' _ _ x w h).1).elim
            · rcases h.1 with ⟨-, h1⟩ | ⟨h1, -⟩
              · by_contra hne
                exact disjoint_left.1 (hP.part.disj_B hne) h1 hwS
              · exact (hA'B' x (mem_union_right _ hx) (mem_union_right _ h1)).elim
            · rcases h.1 with ⟨h1, -⟩ | ⟨h1, -⟩
              · exact (hA'B' w (mem_union_right _ h1) (mem_union_left _ hwB)).elim
              · exact (disjoint_left.1 hpart.2.1 hwB h1).elim
          · exact mem_filter.2 ⟨(SimpleGraph.mem_neighborFinset _ _ _).2
              ((psGraph_adj_of_nodup (hgood j hj).1).2 hadj), hwB⟩
        have hNB : ∀ j < i, #(NB j) + edgeDeg (MA (qq j).1 (qq j).2) x ≤ 2 := by
          intro j hj
          set NA := (psGraph (PA (qq j).1 (qq j).2)).neighborFinset x with hNA
          have h1 : edgeDeg (MA (qq j).1 (qq j).2) x ≤ #NA := by
            rw [hNA, SimpleGraph.card_neighborFinset_eq_degree]
            exact edgeDeg_le_degree_psGraph (hMA _ _).1 (hMA _ _).2.1 (hMA _ _).2.2.2 x
          have hsub : NA ∪ NB j ⊆ (psGraph (Q j)).neighborFinset x := by
            intro w hw
            rcases mem_union.1 hw with hw | hw
            · rw [hNA, SimpleGraph.mem_neighborFinset, psGraph_adj_of_nodup (hMA _ _).2.1] at hw
              rw [SimpleGraph.mem_neighborFinset, psGraph_adj_of_nodup (hgood j hj).1]
              exact contG (hgood j hj) x w (psAdj_union.2 (Or.inl hw))
            · exact (mem_filter.1 hw).1
          have hdisj' : Disjoint NA (NB j) := by
            rw [disjoint_left]
            intro w hw hw'
            rw [hNA, SimpleGraph.mem_neighborFinset, psGraph_adj_of_nodup (hMA _ _).2.1] at hw
            exact hA'B' w (psA' _ _ x w hw).2 (mem_union_left _ (mem_filter.1 hw').2)
          have h2 := card_le_card hsub
          rw [card_union_of_disjoint hdisj'] at h2
          have h4 : #((psGraph (Q j)).neighborFinset x) = (psGraph (Q j)).degree x :=
            SimpleGraph.card_neighborFinset_eq_degree _ _
          have h3 := degree_psGraph_le_two (hgood j hj).1 x
          omega
        have hcount := blocked_count (V := V) qq hi.le hinj
          (fun τ : Fin K × Fin K × Fin K × Fin K => τ.2.2.1) c
          (fun τ z => edgeDeg (MA τ z) x)
          (fun τ z => edgeDeg_le_two_of_ps (hMA τ z).1 (hMA τ z).2.1 (hMA τ z).2.2.2 x)
          (blockedB Q i (SBi i) x) NB hblk hNB
          (((neighboursIn G (clusterUnion Acl) x : ℝ) - 15 * ε₄ * D) / (K : ℝ) ^ 4)
          (fun τ _ => hdA τ x hx) (K ^ 3) (card_filter_tuple3 c)
        rw [hZ] at hcount
        have hU := hUcard (qq i).1 (qq i).2
        have hfin := numfin (neighboursIn G (SBi i) x) (#(blockedB Q i (SBi i) x))
          (#(Ui i)) (((neighboursIn G (clusterUnion Acl) x : ℝ) - 15 * ε₄ * D) / (K : ℝ) ^ 4)
          (neighboursIn G (clusterUnion Acl) x) (neighboursIn G (A ∪ A₀) x) (Nat.cast_nonneg _)
          (degB x hx c) (dA' x hx) (by push_cast at hcount ⊢; exact hcount)
          (by field_simp) hU
        have : ((2 * #(A₀ ∪ B₀) + #(blockedB Q i (SBi i) x) + #(Ui i) : ℕ) : ℝ) ≤
            neighboursIn G (SBi i) x := by
          push_cast; linarith
        exact_mod_cast this
      · -- `y ∈ B₀`
        intro y hy
        set c := (qq i).1.1 with hc
        let NB : ℕ → Finset V := fun j => ((psGraph (Q j)).neighborFinset y).filter (· ∈ A)
        have hblk : blockedB Q i (SAi i) y ⊆
            ((range i).filter fun j => (qq j).1.1 = c).biUnion NB := by
          intro w hw
          unfold blockedB at hw
          obtain ⟨hwS, j, hj, hadj⟩ := mem_filter.1 hw
          have hwA : w ∈ A := hAclA _ hwS
          rw [mem_biUnion]
          refine ⟨j, mem_filter.2 ⟨mem_range.2 hj, ?_⟩, ?_⟩
          · rcases kindG (hgood j hj) y w hadj with h | h | h
            · rcases psAdj_union.1 h with h | h
              · exact (hA'B' y (psA' _ _ y w h).1 (mem_union_right _ hy)).elim
              · exact (hA'B' w (mem_union_left _ hwA) (psB' _ _ y w h).2).elim
            · rcases h.1 with ⟨h1, -⟩ | ⟨-, h1⟩
              · exact (hA'B' y (mem_union_right _ h1) (mem_union_right _ hy)).elim
              · by_contra hne
                exact disjoint_left.1 (hP.part.disj_A hne) h1 hwS
            · rcases h.1 with ⟨h1, -⟩ | ⟨h1, -⟩
              · exact (disjoint_left.1 hpart.1 hwA h1).elim
              · exact (hA'B' w (mem_union_left _ hwA) (mem_union_right _ h1)).elim
          · exact mem_filter.2 ⟨(SimpleGraph.mem_neighborFinset _ _ _).2
              ((psGraph_adj_of_nodup (hgood j hj).1).2 hadj), hwA⟩
        have hNB : ∀ j < i, #(NB j) + edgeDeg (MB (qq j).1 (qq j).2) y ≤ 2 := by
          intro j hj
          set NA := (psGraph (PB (qq j).1 (qq j).2)).neighborFinset y with hNA
          have h1 : edgeDeg (MB (qq j).1 (qq j).2) y ≤ #NA := by
            rw [hNA, SimpleGraph.card_neighborFinset_eq_degree]
            exact edgeDeg_le_degree_psGraph (hMB _ _).1 (hMB _ _).2.1 (hMB _ _).2.2.2 y
          have hsub : NA ∪ NB j ⊆ (psGraph (Q j)).neighborFinset y := by
            intro w hw
            rcases mem_union.1 hw with hw | hw
            · rw [hNA, SimpleGraph.mem_neighborFinset, psGraph_adj_of_nodup (hMB _ _).2.1] at hw
              rw [SimpleGraph.mem_neighborFinset, psGraph_adj_of_nodup (hgood j hj).1]
              exact contG (hgood j hj) y w (psAdj_union.2 (Or.inr hw))
            · exact (mem_filter.1 hw).1
          have hdisj' : Disjoint NA (NB j) := by
            rw [disjoint_left]
            intro w hw hw'
            rw [hNA, SimpleGraph.mem_neighborFinset, psGraph_adj_of_nodup (hMB _ _).2.1] at hw
            exact hA'B' w (mem_union_left _ (mem_filter.1 hw').2) (psB' _ _ y w hw).2
          have h2 := card_le_card hsub
          rw [card_union_of_disjoint hdisj'] at h2
          have h4 : #((psGraph (Q j)).neighborFinset y) = (psGraph (Q j)).degree y :=
            SimpleGraph.card_neighborFinset_eq_degree _ _
          have h3 := degree_psGraph_le_two (hgood j hj).1 y
          omega
        have hcount := blocked_count (V := V) qq hi.le hinj
          (fun τ : Fin K × Fin K × Fin K × Fin K => τ.1) c
          (fun τ z => edgeDeg (MB τ z) y)
          (fun τ z => edgeDeg_le_two_of_ps (hMB τ z).1 (hMB τ z).2.1 (hMB τ z).2.2.2 y)
          (blockedB Q i (SAi i) y) NB hblk hNB
          (((neighboursIn G (clusterUnion Bcl) y : ℝ) - 15 * ε₄ * D) / (K : ℝ) ^ 4)
          (fun τ _ => hdB τ y hy) (K ^ 3) (card_filter_tuple0 c)
        rw [hZ] at hcount
        have hU := hUcard (qq i).1 (qq i).2
        have hfin := numfin (neighboursIn G (SAi i) y) (#(blockedB Q i (SAi i) y))
          (#(Ui i)) (((neighboursIn G (clusterUnion Bcl) y : ℝ) - 15 * ε₄ * D) / (K : ℝ) ^ 4)
          (neighboursIn G (clusterUnion Bcl) y) (neighboursIn G (B ∪ B₀) y) (Nat.cast_nonneg _)
          (degA y hy c) (dB' y hy) (by push_cast at hcount ⊢; exact hcount)
          (by field_simp) hU
        have : ((2 * #(A₀ ∪ B₀) + #(blockedB Q i (SAi i) y) + #(Ui i) : ℕ) : ℝ) ≤
            neighboursIn G (SAi i) y := by
          push_cast; linarith
        exact_mod_cast this)
  -- the systems `J τ z`
  let J : Fin K × Fin K × Fin K × Fin K → Z → Finset (List V) := fun τ z => Q (eqv (τ, z))
  have hG : ∀ τ z, GoodB G A A₀ B B₀ (Acl τ.1) (Bcl τ.2.2.1) (PA τ z ∪ PB τ z) Q
      (eqv (τ, z)) (J τ z) := by
    intro τ z
    have h := hQ (eqv (τ, z)) (eqv (τ, z)).isLt
    have e := hqq (τ, z)
    simp only [Mi, SAi, SBi, e] at h
    exact h
  have hABV0 : ∀ v, v ∈ A ∪ B → v ∈ A₀ ∪ B₀ → False := by
    intro v h1 h2
    rcases mem_union.1 h1 with h1 | h1 <;> rcases mem_union.1 h2 with h2 | h2
    · exact disjoint_left.1 hpart.1 h1 h2
    · exact hA'B' v (mem_union_left _ h1) (mem_union_right _ h2)
    · exact hA'B' v (mem_union_right _ h2) (mem_union_left _ h1)
    · exact disjoint_left.1 hpart.2.1 h1 h2
  have inA : ∀ v, v ∈ A ∪ A₀ → v ∈ A ∪ B → v ∈ A := by
    intro v h1 h2
    rcases mem_union.1 h2 with h | h
    · exact h
    · exact (hA'B' v h1 (mem_union_left _ h)).elim
  have inB : ∀ v, v ∈ B ∪ B₀ → v ∈ A ∪ B → v ∈ B := by
    intro v h1 h2
    rcases mem_union.1 h2 with h | h
    · exact (hA'B' v (mem_union_left _ h) h1).elim
    · exact h
  have pendPos : ∀ {SA SB : Finset V} {Q' : ℕ → Finset (List V)} {k : ℕ} {u v : V},
      SA ⊆ A → SB ⊆ B → PendB G A₀ B₀ SA SB Q' k u v → (u ∈ A₀ ∧ v ∈ B) ∨ (u ∈ B₀ ∧ v ∈ A) := by
    intro SA SB Q' k u v hSA hSB h
    rcases h.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, hSB h2⟩
    · exact Or.inr ⟨h1, hSA h2⟩
  have crossM : ∀ τ z u v, psAdj (PA τ z ∪ PB τ z) u v →
      ¬ ((u ∈ A₀ ∧ v ∈ B) ∨ (u ∈ B₀ ∧ v ∈ A)) := by
    intro τ z u v h hc
    rcases psAdj_union.1 h with h | h
    · obtain ⟨hu, hv⟩ := psA' τ z u v h
      rcases hc with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact hA'B' v hv (mem_union_left _ h2)
      · exact hA'B' u hu (mem_union_right _ h1)
    · obtain ⟨hu, hv⟩ := psB' τ z u v h
      rcases hc with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact hA'B' u (mem_union_right _ h1) hu
      · exact hA'B' v (mem_union_left _ h2) hv
  have Mcase : ∀ τ z τ' z', (τ, z) ≠ (τ', z') → ∀ u v, psAdj (PA τ z ∪ PB τ z) u v →
      psAdj (PA τ' z' ∪ PB τ' z') u v → False := by
    intro τ z τ' z' hne u v h h'
    rcases psAdj_union.1 h with h | h <;> rcases psAdj_union.1 h' with h' | h'
    · rcases ((hMA τ z).2.2.2 u v).1 h with e | e <;>
        rcases ((hMA τ' z').2.2.2 u v).1 h' with e' | e'
      · exact disjoint_left.1 (hdisj τ z τ' z' hne).1 e e'
      · have o1 := (mem_orientPairs.1 ((hMA τ z).1 e)).2
        have o2 := (mem_orientPairs.1 ((hMA τ' z').1 e')).2
        simp only at o1 o2; omega
      · have o1 := (mem_orientPairs.1 ((hMA τ z).1 e)).2
        have o2 := (mem_orientPairs.1 ((hMA τ' z').1 e')).2
        simp only at o1 o2; omega
      · exact disjoint_left.1 (hdisj τ z τ' z' hne).1 e e'
    · exact hA'B' u (psA' τ z u v h).1 (psB' τ' z' u v h').1
    · exact hA'B' u (psA' τ' z' u v h').1 (psB' τ z u v h).1
    · rcases ((hMB τ z).2.2.2 u v).1 h with e | e <;>
        rcases ((hMB τ' z').2.2.2 u v).1 h' with e' | e'
      · exact disjoint_left.1 (hdisj τ z τ' z' hne).2 e e'
      · have o1 := (mem_orientPairs.1 ((hMB τ z).1 e)).2
        have o2 := (mem_orientPairs.1 ((hMB τ' z').1 e')).2
        simp only at o1 o2; omega
      · have o1 := (mem_orientPairs.1 ((hMB τ z).1 e)).2
        have o2 := (mem_orientPairs.1 ((hMB τ' z').1 e')).2
        simp only at o1 o2; omega
      · exact disjoint_left.1 (hdisj τ z τ' z' hne).2 e e'
  -- the edge-disjointness, one ordered case
  have disjLt : ∀ τ z τ' z', (τ, z) ≠ (τ', z') → (eqv (τ, z) : ℕ) < eqv (τ', z') →
      ∀ u v, psAdj (J τ z) u v → ¬ psAdj (J τ' z') u v := by
    intro τ z τ' z' hne hlt u v h h'
    rcases kindG (hG τ' z') u v h' with k2 | k2 | k2
    · rcases kindG (hG τ z) u v h with k1 | k1 | k1
      · exact Mcase τ z τ' z' hne u v k1 k2
      · exact crossM τ' z' u v k2 (pendPos (hAclA _) (hBclB _) k1)
      · exact crossM τ' z' v u k2.symm (pendPos (hAclA _) (hBclB _) k1)
    · exact k2.2.2 _ hlt h
    · exact k2.2.2 _ hlt h.symm
  refine ⟨J, fun τ z => ⟨(hG τ z).1, ?_⟩, fun τ z u v h => contG (hG τ z) u v
    (psAdj_union.2 (Or.inl h)), fun τ z u v h => contG (hG τ z) u v (psAdj_union.2 (Or.inr h)),
    fun τ z u v h => ?_, fun τ z τ' z' hne u v h h' => ?_⟩
  · obtain ⟨hpath, hA0B0, hinf, hverts, hedges⟩ := hG τ z
    refine ⟨fun p hp v hv => ?_, hA0B0.inner, fun v hv => ?_, fun u v h hu hv => ?_, ?_, ?_⟩
    · simp only [mem_union]
      rcases hverts p hp v hv with ⟨q, hq, hvq⟩ | h | h | h
      · rcases mem_union.1 hq with hq | hq
        · rcases posA τ z q hq v hvq with h | h | h <;> simp only [h, true_or, or_true]
        · rcases posB τ z q hq v hvq with h | h | h <;> simp only [h, true_or, or_true]
      · rcases mem_union.1 h with h | h <;> simp only [h, true_or, or_true]
      · simp only [h, true_or, or_true]
      · simp only [h, true_or, or_true]
    · obtain ⟨p, hp, hvp⟩ := hA0B0.cover v hv
      refine ⟨p, hp, ?_⟩
      rcases mem_iff_head_last_inner.1 hvp with h | h | h
      · exact (hABV0 v (hA0B0.head_mem p hp v h) hv).elim
      · exact (hABV0 v (hA0B0.last_mem p hp v h) hv).elim
      · exact h
    · rcases kindG (hG τ z) u v h with k | k | k
      · rcases psAdj_union.1 k with k | k
        · have huA := inA u (psA' τ z u v k).1 hu
          have hvA := inA v (psA' τ z u v k).2 hv
          rcases ((hMA τ z).2.2.2 u v).1 k with e | e
          · rcases (locA τ u v (mem_orientPairs.1 ((hMA τ z).1 e)).1.2.2).2.2 huA hvA with
              h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          · rcases (locA τ v u (mem_orientPairs.1 ((hMA τ z).1 e)).1.2.2).2.2 hvA huA with
              h | h
            · exact Or.inr (Or.inl ⟨h.2, h.1⟩)
            · exact Or.inl ⟨h.2, h.1⟩
        · have huB := inB u (psB' τ z u v k).1 hu
          have hvB := inB v (psB' τ z u v k).2 hv
          rcases ((hMB τ z).2.2.2 u v).1 k with e | e
          · rcases (locB τ u v (mem_orientPairs.1 ((hMB τ z).1 e)).1.2.2).2.2 huB hvB with
              h | h
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr h))
          · rcases (locB τ v u (mem_orientPairs.1 ((hMB τ z).1 e)).1.2.2).2.2 hvB huB with
              h | h
            · exact Or.inr (Or.inr (Or.inr ⟨h.2, h.1⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩))
      · rcases k.1 with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact (hABV0 u hu (mem_union_left _ h1)).elim
        · exact (hABV0 u hu (mem_union_right _ h1)).elim
      · rcases k.1 with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact (hABV0 v hv (mem_union_left _ h1)).elim
        · exact (hABV0 v hv (mem_union_right _ h1)).elim
    · -- (BES3)
      refine isBalanced_psGraph_of_inside2 hpart hpath hA0B0 hB.card_eq (MA τ z) (MB τ z)
        (fun e he => ?_) (fun e he hs => swap_not_mem_orientPairs ((hMA τ z).1 he)
          ((hMA τ z).1 hs)) (fun u v hu hv h => ?_) (fun e he => ?_)
        (fun e he hs => swap_not_mem_orientPairs ((hMB τ z).1 he) ((hMB τ z).1 hs))
        (fun u v hu hv h => ?_) (hsz τ z)
      · have hp : psAdj (PA τ z) e.1 e.2 := ((hMA τ z).2.2.2 _ _).2 (Or.inl he)
        exact ⟨(psA' _ _ _ _ hp).1, (psA' _ _ _ _ hp).2,
          contG (hG τ z) _ _ (psAdj_union.2 (Or.inl hp))⟩
      · rcases kindG (hG τ z) u v h with k | k | k
        · rcases psAdj_union.1 k with k | k
          · exact ((hMA τ z).2.2.2 u v).1 k
          · exact (hA'B' u hu (psB' τ z u v k).1).elim
        · rcases pendPos (hAclA _) (hBclB _) k with ⟨-, h2⟩ | ⟨h1, -⟩
          · exact (hA'B' v hv (mem_union_left _ h2)).elim
          · exact (hA'B' u hu (mem_union_right _ h1)).elim
        · rcases pendPos (hAclA _) (hBclB _) k with ⟨-, h2⟩ | ⟨h1, -⟩
          · exact (hA'B' u hu (mem_union_left _ h2)).elim
          · exact (hA'B' v hv (mem_union_right _ h1)).elim
      · have hp : psAdj (PB τ z) e.1 e.2 := ((hMB τ z).2.2.2 _ _).2 (Or.inl he)
        exact ⟨(psB' _ _ _ _ hp).1, (psB' _ _ _ _ hp).2,
          contG (hG τ z) _ _ (psAdj_union.2 (Or.inr hp))⟩
      · rcases kindG (hG τ z) u v h with k | k | k
        · rcases psAdj_union.1 k with k | k
          · exact (hA'B' u (psA' τ z u v k).1 hu).elim
          · exact ((hMB τ z).2.2.2 u v).1 k
        · rcases pendPos (hAclA _) (hBclB _) k with ⟨h1, -⟩ | ⟨-, h2⟩
          · exact (hA'B' u (mem_union_right _ h1) hu).elim
          · exact (hA'B' v (mem_union_left _ h2) hv).elim
        · rcases pendPos (hAclA _) (hBclB _) k with ⟨h1, -⟩ | ⟨-, h2⟩
          · exact (hA'B' v (mem_union_right _ h1) hv).elim
          · exact (hA'B' u (mem_union_left _ h2) hu).elim
    · -- (BES4)
      set E := orientPairs (psGraph (J τ z)) univ with hE
      have hsub : E ⊆ MA τ z ∪ MB τ z ∪ (A₀ ∪ B₀).biUnion
          (fun x => E.filter fun p => p.1 = x ∨ p.2 = x) := by
        intro p hp
        have hadj := (psGraph_adj_of_nodup hpath).1 (mem_orientPairs.1 hp).1.2.2
        have ord := (mem_orientPairs.1 hp).2
        rcases kindG (hG τ z) _ _ hadj with k | k | k
        · refine mem_union_left _ ?_
          rcases psAdj_union.1 k with k | k
          · rcases ((hMA τ z).2.2.2 _ _).1 k with e | e
            · exact mem_union_left _ e
            · have o := (mem_orientPairs.1 ((hMA τ z).1 e)).2
              simp only at o; omega
          · rcases ((hMB τ z).2.2.2 _ _).1 k with e | e
            · exact mem_union_right _ e
            · have o := (mem_orientPairs.1 ((hMB τ z).1 e)).2
              simp only at o; omega
        · refine mem_union_right _ (mem_biUnion.2 ⟨p.1, ?_, mem_filter.2 ⟨hp, Or.inl rfl⟩⟩)
          rcases k.1 with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact mem_union_left _ h1
          · exact mem_union_right _ h1
        · refine mem_union_right _ (mem_biUnion.2 ⟨p.2, ?_, mem_filter.2 ⟨hp, Or.inr rfl⟩⟩)
          rcases k.1 with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact mem_union_left _ h1
          · exact mem_union_right _ h1
      have hbu : #((A₀ ∪ B₀).biUnion (fun x => E.filter fun p => p.1 = x ∨ p.2 = x)) ≤
          2 * #(A₀ ∪ B₀) := by
        refine card_biUnion_le.trans ?_
        calc ∑ x ∈ A₀ ∪ B₀, #(E.filter fun p => p.1 = x ∨ p.2 = x) ≤ ∑ _x ∈ A₀ ∪ B₀, 2 := by
              refine sum_le_sum fun x _ => ?_
              have h1 : edgeDeg E x ≤ neighboursIn (psGraph (J τ z)) univ x :=
                edgeDeg_orientPairs_le univ x
              have h2 : neighboursIn (psGraph (J τ z)) univ x = (psGraph (J τ z)).degree x := by
                unfold neighboursIn
                rw [filter_true_of_mem fun _ _ => mem_univ _,
                  SimpleGraph.card_neighborFinset_eq_degree]
              have h3 := degree_psGraph_le_two hpath x
              unfold edgeDeg at h1
              omega
          _ = 2 * #(A₀ ∪ B₀) := by rw [sum_const, smul_eq_mul, mul_comm]
      have h1 := card_le_card hsub
      have h2 := card_union_le (MA τ z ∪ MB τ z) ((A₀ ∪ B₀).biUnion
        (fun x => E.filter fun p => p.1 = x ∨ p.2 = x))
      have h3 := card_union_le (MA τ z) (MB τ z)
      have h4 : (#E : ℝ) ≤ #(MA τ z) + #(MB τ z) + 2 * ((#(A₀ ∪ B₀) : ℕ) : ℝ) := by
        have : #E ≤ #(MA τ z) + #(MB τ z) + 2 * #(A₀ ∪ B₀) := by omega
        exact_mod_cast this
      linarith [(hsm τ z).1, (hsm τ z).2]
  · rcases kindG (hG τ z) u v h with k | k | k
    · rcases psAdj_union.1 k with k | k
      · exact Or.inl k
      · exact Or.inr (Or.inl k)
    · rcases k.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))
    · rcases k.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))))
  · have hij : (eqv (τ, z) : ℕ) ≠ eqv (τ', z') := by
      intro h''
      exact hne (eqv.injective (Fin.ext h''))
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact disjLt τ z τ' z' hne hlt u v h h'
    · exact disjLt τ' z' τ z (Ne.symm hne) hlt u v h' h

end CKLOT
