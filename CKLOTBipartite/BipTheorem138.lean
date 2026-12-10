/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipThm138Aux
public import CKLOTBipartite.BipThm138Num

/-!
# Theorem 1.3.8 (assembly, memoir §4.6)

`thm138_main`: for explicit constants satisfying a list of numerical relations (the memoir's
hierarchy `εex ≪ ε₀ ≪ β, ε' ≪ ε₁ ≪ ε₂ ≪ ε₃ ≪ ε₄ ≪ 1/K ≪ η, p ≪ α`), the conclusion of
Theorem 1.3.8 holds for all large `n`.

Proof (memoir §4.6): Cor 4.2.12 gives `C1` (`r` cycles) and the bi-framework `G1 = G − C1`;
`F1 = F − C1`. Lemma 4.3.1 (for `G1`, `F1`) gives the clusters; Cor 4.3.10 (for `G1`, `F1`) gives
`C2` (`k` cycles) and the balanced exceptional systems `J`; `F2 = F1 − C2`. Lemma 4.6.1 (for `F2`)
gives `C3` (`K⁴ tK` cycles, `tK = (K/2) c`, see G-B23). `|C1| + |C2| + |C3| = D/2`.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore
open scoped Classical

set_option linter.unusedSectionVars false

universe u

/-- Splitting `D1 = 2 (K⁴ (K/2) c + k)` with `k ≈ 10 ε₄ D1` (G-B23). -/
theorem exists_k_split (K D1 : ℕ) (hK : 2 ≤ K) (hD1 : Even D1) (ε₄ : ℝ) (h0 : 0 < ε₄)
    (h1 : 40 * ε₄ ≤ 1) (hD : (1 + (K : ℝ) ^ 5) ≤ 10 * ε₄ * D1) :
    ∃ c k : ℕ, D1 = 2 * (K ^ 4 * (K / 2 * c) + k) ∧ 10 * ε₄ * D1 ≤ k ∧
      (k : ℝ) ≤ 20 * ε₄ * D1 := by
  obtain ⟨h, rfl⟩ := hD1
  set k0 := ⌈10 * ε₄ * ((h + h : ℕ) : ℝ)⌉₊ with hk0
  set M := K ^ 4 * (K / 2) with hM
  have hk0h : k0 ≤ h := by
    have e1 : (k0 : ℝ) < 10 * ε₄ * ((h + h : ℕ) : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have e2 : (0 : ℝ) ≤ (K : ℝ) ^ 5 := by positivity
    have e3 : 10 * ε₄ * ((h + h : ℕ) : ℝ) ≤ ((h + h : ℕ) : ℝ) / 4 := by
      have : (0 : ℝ) ≤ ((h + h : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have : (k0 : ℝ) ≤ h := by push_cast at e1 e3 hD ⊢; linarith
    exact_mod_cast this
  refine ⟨(h - k0) / M, h - M * ((h - k0) / M), ?_, ?_, ?_⟩
  · have := Nat.div_mul_le_self (h - k0) M
    rw [mul_comm] at this
    have e : K ^ 4 * (K / 2 * ((h - k0) / M)) = M * ((h - k0) / M) := by rw [hM]; ring
    rw [e]; omega
  · have := Nat.div_mul_le_self (h - k0) M
    rw [mul_comm] at this
    have hk : k0 ≤ h - M * ((h - k0) / M) := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast hk)
  · have hlt : h - M * ((h - k0) / M) ≤ k0 + M := by
      have := Nat.lt_mul_div_succ (h - k0) (show 0 < M from Nat.mul_pos (pow_pos (by omega) _) (Nat.div_pos hK (by norm_num)))
      rw [Nat.mul_succ] at this
      omega
    have e1 : (k0 : ℝ) < 10 * ε₄ * ((h + h : ℕ) : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hMK : (M : ℝ) ≤ (K : ℝ) ^ 5 := by
      have : M ≤ K ^ 5 := by
        rw [hM, pow_succ]
        exact Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
      exact_mod_cast this
    have : ((h - M * ((h - k0) / M) : ℕ) : ℝ) ≤ k0 + M := by exact_mod_cast hlt
    linarith

section Helpers

variable {V : Type*} [DecidableEq V]

theorem psAdj_rel {R : V → V → Prop} {J : Finset (List V)} (hP : IsPathSys R J)
    (hR : ∀ a b, R a b → R b a) {u v : V} (h : psAdj J u v) : R u v := by
  obtain ⟨p, hp, h | h⟩ := h
  · exact rel_of_pair_infix (hP.chain p hp) h
  · exact hR _ _ (rel_of_pair_infix (hP.chain p hp) h)

theorem cycChain_imp' {R R' : V → V → Prop} {L : List V} (h : ∀ a b, R a b → R' a b)
    (hc : CycChain R L) : CycChain R' L := by
  unfold CycChain at hc ⊢
  exact hc.imp fun {a b} => h a b

theorem degree_le_split [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] (X Y Z : Finset V)
    (hcov : ∀ w, w ∈ X ∨ w ∈ Y ∨ w ∈ Z) (u : V) :
    H.degree u ≤ neighboursIn H X u + neighboursIn H Y u + #Z := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighboursIn_eq_card_filter_adj (G := H),
    neighboursIn_eq_card_filter_adj (G := H)]
  have hsub : H.neighborFinset u ⊆ X.filter (H.Adj u) ∪ Y.filter (H.Adj u) ∪ Z := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    rcases hcov w with h | h | h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨h, hw⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨h, hw⟩))
    · exact mem_union_right _ h
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

end Helpers

set_option maxHeartbeats 64000000 in
/-- **Theorem 1.3.8**, for explicit constants. -/
theorem thm138_main (α : ℝ) (hα : 0 < α) (hα8 : α ≤ 1 / 8) (K : ℕ) (hK : 2 ≤ K) (hKe : Even K)
    (p εg η ρ β ε' t εex ε₁ ε₂ ε₃ ε₄ ε₀ : ℝ)
    (hp : 0 < p) (hp1 : p ≤ 1 / 16) (hεg : 0 < εg) (hεg' : εg ≤ 1 / 10240)
    (hη0 : 0 ≤ η) (hηε : η ≤ εg ^ 2 / 16)
    (hρ : η + 4 * p ≤ ρ / 8) (hρ8 : ρ ≤ 1 / 8) (hρα : ρ ≤ α)
    (hKp : 384 ≤ εg ^ 2 * p * K)
    (h4 : 0 < ε₄) (h4' : 400 * ε₄ ≤ 1)
    (hγ : 8 * (εex + 3 * β + ε' + ε₁ + 20 * K * ε₄) ≤ η)
    (h3 : 0 < ε₃) (h34 : 1000 * ε₃ ≤ ε₄) (h34' : 16 * (K : ℝ) ^ 2 * ε₃ ≤ ε₄)
    (h2 : 0 < ε₂) (h21 : ε₂ ≤ 1) (h23 : 9 * ε₂ ≤ 2 * ε₃ ^ 2)
    (h1 : 0 < ε₁) (h1' : 48000 * ε₁ ≤ 1) (h14 : 1000 * ε₁ ≤ ε₄)
    (hβ : 0 < β) (hε' : 0 ≤ ε') (hβ2 : 4 * (K : ℝ) ^ 2 * β ≤ ε₂ ^ 2)
    (hε'2 : 2048 * (K : ℝ) ^ 6 * ε' ≤ ε₂ ^ 2)
    (hβ1 : 8 * (K : ℝ) ^ 4 * β ≤ ε₁ ^ 2) (hβ1' : (K : ℝ) ^ 2 * β ≤ ε₁)
    (hε'1 : (K : ℝ) ^ 2 * ε' ≤ 5 * ε₁)
    (hβ4 : 400000 * K * β ≤ ε₄) (hβ4' : 6400 * (K : ℝ) ^ 6 * β < ε₄ ^ 2)
    (hnumc : 40 * β / ε₄ + 2 * ε' + 4 * β ≤ ε₄ / 100) (hQc : 80 * β / ε₄ + β ≤ 1 / 640)
    (h0β : 803 * β ≤ ε₀) (hU : 32 * K * (ε' + β + 6 * ε₀) ≤ η)
    (hb1 : 1024 * (K : ℝ) ^ 2 * ε₀ < η) (hb2 : 256 * K * ε₀ ≤ 1) (he₀c : 512 * K * ε₀ ≤ p)
    (hℓc : 16 * K * ε₀ ≤ (p ^ 3 * εg / 32768) ^ 3)
    (ht : 0 < t) (ht1 : t ≤ 1 / 1000) (hex : 0 ≤ εex) (hext : εex ≤ t ^ 2) (h5t : 5 * t ≤ ε')
    (hexβ : 800 * εex + 8 * t ≤ β / 2) (hβs : β ≤ 1 / 1400) (hε's : ε' ≤ 1 / 200)
    (hβα : β + ε' ≤ α / 4) (h48 : 48 * β ≤ α * (1 - β)) :
    ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (F G : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel G.Adj] (D : ℕ),
      n₀ ≤ Fintype.card V → IsEpsBipartite F εex →
      (∀ v, (1 / 2 - εex) * (Fintype.card V : ℝ) ≤ F.degree v) → G ≤ F →
      G.IsRegularOfDegree D → (Fintype.card V : ℝ) / 100 ≤ D →
      (D : ℝ) ≤ (1 / 2 - α) * Fintype.card V → Even D →
      ∃ T : Fin (D / 2) → List V, ∃ E : Fin (D / 2) → V → V → Prop,
        (∀ s, (T s).Nodup ∧ (∀ v, v ∈ T s) ∧ CycChain (E s) (T s)) ∧
        (∀ s u v, E s u v → F.Adj u v) ∧ (∀ s u v, E s u v → E s v u) ∧
        (∀ s t u v, s ≠ t → E s u v → ¬ E t u v) := by
  obtain ⟨Na, hNa⟩ := cor_4_2_12.{u} α hα (by linarith)
  obtain ⟨Nb, hNb⟩ := lemma_4_3_1.{u} K (by omega) ε₁ ε₂ h1 h2 h21
  obtain ⟨Nc, hNc⟩ := cor_4_3_10.{u} K (by omega) ε₁ ε₂ h1 h2
  obtain ⟨Nd, hNd⟩ := lemma_4_6_1.{u} K (2 * K - 1) (by omega) hKe (by omega) p εg hp hp1 hεg hεg'
  set L : ℝ := 200 * (1 + (K : ℝ) ^ 5) / ε₄ + 2 / β + 128 * K / η + 4096 + 4096 * K / p ^ 2 +
    8 * K / β + 800 * (K : ℝ) ^ 4 / ε₄ + (K : ℝ) ^ 4 / (ε₃ * ε₄) + 1600 * K / ε₄ with hL
  refine ⟨4 * Na + Nb + 4 * Nc + 4 * K * Nd + ⌈L⌉₊, ?_⟩
  intro V _ _ F G _ _ D hnV hFb hFδ hGF hreg hDlo hDhi hDe
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  have hnL : L ≤ n := (Nat.le_ceil L).trans (by
    have : ⌈L⌉₊ ≤ Fintype.card V := by omega
    exact Nat.cast_le.2 this)
  have hKR : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hε₀ : 0 < ε₀ := by linarith
  have hηp : 0 < η := lt_of_le_of_lt (by positivity) hb1
  have q1 : 0 ≤ 200 * (1 + (K : ℝ) ^ 5) / ε₄ := by positivity
  have q2 : 0 ≤ 2 / β := by positivity
  have q3 : 0 ≤ 128 * (K : ℝ) / η := by positivity
  have q5 : 0 ≤ 4096 * (K : ℝ) / p ^ 2 := by positivity
  have q6 : 0 ≤ 8 * (K : ℝ) / β := by positivity
  have q7 : 0 ≤ 800 * (K : ℝ) ^ 4 / ε₄ := by positivity
  have q8 : 0 ≤ (K : ℝ) ^ 4 / (ε₃ * ε₄) := by positivity
  have q9 : 0 ≤ 1600 * (K : ℝ) / ε₄ := by positivity
  have hn0 : 0 < n := by linarith
  have hK5 : (0 : ℝ) ≤ (K : ℝ) ^ 5 := by positivity
  have l1 : 200 * (1 + (K : ℝ) ^ 5) ≤ ε₄ * n := by
    have : 200 * (1 + (K : ℝ) ^ 5) / ε₄ ≤ n := by linarith
    have := (div_le_iff₀ h4).1 this; linarith
  have l2 : 2 ≤ β * n := by
    have : 2 / β ≤ n := by linarith
    have := (div_le_iff₀ hβ).1 this; linarith
  have l3 : 128 * (K : ℝ) ≤ η * n := by
    have : 128 * (K : ℝ) / η ≤ n := by linarith
    have := (div_le_iff₀ hηp).1 this; linarith
  have l5 : 4096 * (K : ℝ) ≤ p ^ 2 * n := by
    have : 4096 * (K : ℝ) / p ^ 2 ≤ n := by linarith
    have := (div_le_iff₀ (by positivity)).1 this; linarith
  have l6 : 8 * (K : ℝ) ≤ β * n := by
    have : 8 * (K : ℝ) / β ≤ n := by linarith
    have := (div_le_iff₀ hβ).1 this; linarith
  have l7 : 800 * (K : ℝ) ^ 4 ≤ ε₄ * n := by
    have : 800 * (K : ℝ) ^ 4 / ε₄ ≤ n := by linarith
    have := (div_le_iff₀ h4).1 this; linarith
  have l8 : (K : ℝ) ^ 4 ≤ ε₃ * ε₄ * n := by
    have : (K : ℝ) ^ 4 / (ε₃ * ε₄) ≤ n := by linarith
    have := (div_le_iff₀ (by positivity)).1 this; linarith
  have l9 : 1600 * (K : ℝ) ≤ ε₄ * n := by
    have : 1600 * (K : ℝ) / ε₄ ≤ n := by linarith
    have := (div_le_iff₀ h4).1 this; linarith
  have hNn : 4 * Na + Nb + 4 * Nc + 4 * K * Nd ≤ Fintype.card V := by omega
  have hNnR : ((4 * Na + Nb + 4 * Nc + 4 * K * Nd : ℕ) : ℝ) ≤ n := Nat.cast_le.2 hNn
  push_cast at hNnR
  have hNa0 : (0 : ℝ) ≤ Na := Nat.cast_nonneg _
  have hNb0 : (0 : ℝ) ≤ Nb := Nat.cast_nonneg _
  have hNc0 : (0 : ℝ) ≤ Nc := Nat.cast_nonneg _
  have hNd0 : (0 : ℝ) ≤ (K : ℝ) * Nd := by positivity
  have hNa' : 4 * (Na : ℝ) ≤ n := by linarith
  have hNc' : 4 * (Nc : ℝ) ≤ n := by linarith
  have hNd' : 4 * (K : ℝ) * Nd ≤ n := by linarith
  have ht2 : t ^ 2 ≤ 1 / 1000000 := by
    have := pow_le_pow_left₀ ht.le ht1 2
    norm_num at this ⊢; exact this
  have hK2 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := one_le_pow₀ (by linarith)
  have hK42 : (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hβn := mul_le_mul_of_nonneg_right hβs hn0.le
  have hεg1 : εg ^ 2 ≤ 1 := pow_le_one₀ hεg.le (by linarith)
  have hη12 : η ≤ 1 / 2 := by linarith
  clear_value L
  clear q1 q2 q3 q5 q6 q7 q8 q9 hnL hL
  -- Step 1: Corollary 4.2.12
  have hδF : ∀ v, (1 / 4 + α) * n ≤ F.degree v := fun v => by
    have := hFδ v
    have : (1 / 4 + α) * n ≤ (1 / 2 - εex) * n :=
      mul_le_mul_of_nonneg_right (by linarith) hn0.le
    linarith
  obtain ⟨A, A₀, B, B₀, r, hr, hrD, T1, hBF, hFA, hFB, hT1, hT1d, hT1G, -⟩ :=
    hNa F G εex t ε' β K D (by omega) ht hex hext h5t
      (by have := mul_le_mul_of_nonneg_right ht1 hn0.le; linarith) (by linarith)
      (by have := mul_le_mul_of_nonneg_right hexβ hn0.le; linarith) (by linarith) hFb hGF hreg
      (by linarith) (by have := mul_le_mul_of_nonneg_right hε's hn0.le; linarith) hβα h48
      (by linarith) hδF
  have hT1nd : ∀ j < r, (T1 j).Nodup := fun j hj => (hT1 j hj).1
  set G1 := delCyc G T1 r with hG1
  set F1 := delCyc F T1 r with hF1
  set D1 := D - 2 * r with hD1
  have hD1R : (D1 : ℝ) = D - 2 * r := by rw [hD1, Nat.cast_sub hrD]; push_cast; ring
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hD1lo : n / 200 ≤ (D1 : ℝ) := by rw [hD1R]; linarith
  have hD1hi : (D1 : ℝ) ≤ n / 2 := by
    rw [hD1R]; have := mul_pos hα hn0; linarith
  have hdegG1 : ∀ v, D1 ≤ G1.degree v := fun v => by
    have := degree_delCyc_ge G hT1nd v
    rw [hreg v] at this
    have h' : D - 2 * r ≤ (delCyc G T1 r).degree v := by omega
    convert h' using 1
  have hdegF1 : ∀ v, (2 / 5 : ℝ) * n ≤ F1.degree v := fun v => by
    have k1 := degree_delCyc_ge F hT1nd v
    have k2 : (F.degree v : ℝ) ≤ F1.degree v + 2 * r := by exact_mod_cast k1
    have k3 := hFδ v
    have b := mul_le_mul_of_nonneg_right (hext.trans ht2) hn0.le
    linarith
  have hG1F1 : G1 ≤ F1 := delCyc_mono hGF T1 r
  have hFA1 : ∀ v ∈ A, (neighboursIn F1 (A ∪ A₀) v : ℝ) ≤ ε' * n := fun v hv =>
    (Nat.cast_le.2 (neighboursIn_mono_graph (delCyc_le F T1 r) _ v)).trans (hFA v hv)
  have hFB1 : ∀ v ∈ B, (neighboursIn F1 (B ∪ B₀) v : ℝ) ≤ ε' * n := fun v hv =>
    (Nat.cast_le.2 (neighboursIn_mono_graph (delCyc_le F T1 r) _ v)).trans (hFB v hv)
  -- Step 2: Lemma 4.3.1
  obtain ⟨Acl, Bcl, hP, hFAcl, hFBcl⟩ := hNb G1 F1 β ε' D1 A A₀ B B₀ hBF (by omega) hdegG1
    (by rw [← hndef]; linarith) hβ.le
    (by have : β ≤ (K : ℝ) ^ 2 * β := le_mul_of_one_le_left hβ.le hK2
        linarith) hε' hβ2 hε'2
  have hpart := hBF.part
  have hcs := hpart.card_sum
  have hsmall := hBF.small
  have hcAB := hBF.card_eq
  set m := #A / K with hmdef
  have hAm : #A = K * m := (Nat.mul_div_cancel' hBF.dvd).symm
  have hcsR : (#A : ℝ) + #A₀ + #B + #B₀ = n := by rw [hndef]; exact_mod_cast hcs
  have hcABR : (#A : ℝ) = #B := by exact_mod_cast hcAB
  push_cast at hsmall
  have hA0 : (0 : ℝ) ≤ #A₀ := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ #B₀ := Nat.cast_nonneg _
  have hAlo : n / 4 ≤ (#A : ℝ) := by linarith
  have hAlo' : (1 - β) * n / 2 ≤ (#A : ℝ) := by linarith
  have hAhi : (#A : ℝ) ≤ n / 2 := by linarith
  have hAmR : (#A : ℝ) = K * m := by exact_mod_cast hAm
  have hm0' : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hmlo : n / (4 * K) ≤ (m : ℝ) := by rw [div_le_iff₀ (by positivity)]; linarith
  have hmhi : (m : ℝ) ≤ n / (2 * K) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hnK : n / K ≤ 4 * m := by rw [div_le_iff₀ hK0]; linarith
  -- Step 3: Corollary 4.3.10
  have hD1e : Even D1 := (Nat.even_sub hrD).2 ⟨fun _ => even_two_mul r, fun _ => hDe⟩
  obtain ⟨c, k, hsplit, hk1, hk2⟩ := exists_k_split K D1 hK hD1e ε₄ h4 (by linarith)
    (by have := mul_le_mul_of_nonneg_left hD1lo h4.le; linarith)
  set tK := K / 2 * c with htK
  set t3 := K ^ 2 * tK with ht3
  set ε₄a : ℝ := k / (10 * D1) with hε₄a
  have hD1pos : (0 : ℝ) < D1 := lt_of_lt_of_le (by positivity) hD1lo
  have hka : (k : ℝ) = 10 * ε₄a * D1 := by rw [hε₄a]; field_simp
  have hε₄lo : ε₄ ≤ ε₄a := by rw [hε₄a, le_div_iff₀ (by positivity)]; linarith
  have hε₄hi : ε₄a ≤ 2 * ε₄ := by rw [hε₄a, div_le_iff₀ (by positivity)]; linarith
  have hD1N : (D1 : ℝ) = 2 * ((K : ℝ) ^ 4 * tK + k) := by rw [hsplit]; push_cast; ring
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have htK0 : (0 : ℝ) ≤ tK := Nat.cast_nonneg _
  obtain ⟨T2, J, hT2, hT2d, hJ, hJT2, hJd, -, -⟩ := hNc G1 F1 m β ε' ε₃ ε₄a ε₀ D1 t3 tK k
    A A₀ B B₀ Acl Bcl hBF hP (by omega)
    (by have : (Nc : ℝ) ≤ #A := by linarith
        exact_mod_cast this) hG1F1 hdegF1 hFA1 hFB1 hβ.le hε' hβ1 hβ1'
    (by have : β ≤ (K : ℝ) ^ 2 * β := le_mul_of_one_le_left hβ.le hK2
        linarith) hε'1 h1' h23 h3 (h34.trans hε₄lo) (h34'.trans hε₄lo) (by linarith)
    (h14.trans hε₄lo) (by linarith) (by linarith) (by linarith)
    (by have := mul_le_mul_of_nonneg_right hε₄lo hn0.le; linarith)
    (by have := mul_le_mul_of_nonneg_right hε₄lo hn0.le; linarith)
    (by have := mul_le_mul_of_nonneg_right hε₄lo (show 0 ≤ ε₃ * n by positivity); linarith)
    (by have a := mul_le_mul_of_nonneg_right hβ4 hn0.le
        have b := mul_le_mul_of_nonneg_left hD1lo h4.le
        have c := mul_le_mul_of_nonneg_right hε₄lo hD1pos.le
        linarith)
    (by have b := mul_le_mul_of_nonneg_left hD1lo h4.le
        have c := mul_le_mul_of_nonneg_right hε₄lo hD1pos.le
        linarith)
    (by have := mul_le_mul_of_nonneg_right h0β hn0.le; linarith)
    (by have e : (1 - 20 * ε₄a) * D1 = D1 - 2 * k := by rw [hka]; ring
        rw [e, eq_div_iff (by positivity), ht3]
        push_cast
        rw [hD1N]
        ring) rfl hka
    (by rw [hsplit, ht3]; ring)
    (by have key := num_tsplit β n D1 ε₄ ε₄a ((K : ℝ) ^ 2) tK hβ hn0 (by positivity) htK0
          (by have e : 2 * ((K : ℝ) ^ 2) ^ 2 * tK = 2 * (K : ℝ) ^ 4 * tK := by ring
              rw [e]; linarith) hD1lo h4 hε₄lo
          (by have e : ((K : ℝ) ^ 2) ^ 3 = (K : ℝ) ^ 6 := by ring
              rw [e]; exact hβ4')
        have e1 : ((t3 : ℕ) : ℝ) = (K : ℝ) ^ 2 * tK := by rw [ht3]; push_cast; ring
        have e2 : (4 * ((K : ℝ) ^ 2) ^ 2) = 4 * (K : ℝ) ^ 4 := by ring
        rw [e1, ← e2]; exact key)
    (num_hnum β ε' n D1 ε₄ ε₄a k hβ.le hε' hn0 h4 hε₄lo hD1lo hka hnumc (by linarith))
    (num_hQ β n ε₄ k #A hβ.le hn0 h4 (num_k_lo n D1 ε₄ ε₄a k hn0 h4 hε₄lo hD1lo hka) hQc
      (by linarith) hAlo)
  have hT2nd : ∀ j < k, (T2 j).Nodup := fun j hj => (hT2 j hj).1
  set F2 := delCyc F1 T2 k with hF2
  -- Step 4: Lemma 4.6.1
  set J46 : Fin (K / 2) × (Fin K × Fin K × Fin K × Fin K) × Fin c → Finset (List V) :=
    fun s => J s.2.1 (finProdFinEquiv (s.1, s.2.2)) with hJ46
  have hBnA : ∀ v ∈ B, v ∉ A := by
    intro v hv hvA
    have : v ∈ (A ∪ A₀)ᶜ := by rw [hpart.compl_eq]; exact mem_union_left _ hv
    exact (mem_compl.1 this) (mem_union_left _ hvA)
  have hAcl : ∀ i, Acl i ⊆ A := fun i v hv => by
    rw [← hP.unionA]; exact mem_biUnion.2 ⟨i, mem_univ _, hv⟩
  have hBcl : ∀ i, Bcl i ⊆ B := fun i v hv => by
    rw [← hP.unionB]; exact mem_biUnion.2 ⟨i, mem_univ _, hv⟩
  have hJ46 : ∀ s, IsPathSys F2.Adj (J46 s) ∧
      IsBES A A₀ B B₀ Acl Bcl s.2.1.1 s.2.1.2.1 s.2.1.2.2.1 s.2.1.2.2.2 ε₀ (J46 s) := fun s =>
    ⟨(hJ _ _).1.mono_used fun u v h hp =>
      ⟨⟨hGF h.1, h.2⟩, fun ⟨i, hi, hc⟩ => hJT2 _ _ i hi u v hp hc⟩, (hJ _ _).2⟩
  have hJ46d : ∀ s s', s ≠ s' → ∀ u v, psAdj (J46 s) u v → ¬ psAdj (J46 s') u v := by
    intro s s' hss u v h h'
    refine hJd _ _ _ _ (fun e => hss ?_) u v h h'
    simp only [Prod.mk.injEq] at e
    have e2 := finProdFinEquiv.injective e.2
    simp only [Prod.mk.injEq] at e2
    exact Prod.ext e2.1 (Prod.ext e.1 e2.2)
  set δ := ⌈(m : ℝ) - (εex + 3 * β + ε' + ε₁ + 20 * K * ε₄) * n / K⌉₊ with hδdef
  have hδA : ∀ a b, ∀ u ∈ Acl a, δ ≤ #((Bcl b).filter (F2.Adj u ·)) := by
    intro a b u hu
    have k1 := card_filter_delCyc_ge F1 hT2nd (Bcl b) u
    rw [← neighboursIn_eq_card_filter_adj] at k1
    have k2 := (abs_le.1 (hFBcl u b)).1
    have k3 := degree_le_split F1 (A ∪ A₀) B B₀ (fun w => by
      by_cases h : w ∈ A ∪ A₀
      · exact Or.inl h
      · have : w ∈ B ∪ B₀ := by rw [← hpart.compl_eq]; exact mem_compl.2 h
        rcases mem_union.1 this with h' | h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr h')) u
    have k4 := degree_delCyc_ge F hT1nd u
    have k5 := hFA1 u (hAcl a hu)
    refine Nat.ceil_le.2 ?_
    have k3R : (F1.degree u : ℝ) ≤ neighboursIn F1 (A ∪ A₀) u + neighboursIn F1 B u + #B₀ := by
      exact_mod_cast k3
    have k4R : (F.degree u : ℝ) ≤ F1.degree u + 2 * r := by exact_mod_cast k4
    have k1R : (neighboursIn F1 (Bcl b) u : ℝ) ≤ #((Bcl b).filter (F2.Adj u ·)) + 2 * k := by
      exact_mod_cast k1
    have k6 := hFδ u
    have hX : (1 / 2 - εex - 3 * β - ε') * n ≤ (neighboursIn F1 B u : ℝ) := by linarith
    have hkk : (2 * k : ℝ) ≤ 20 * ε₄ * n := by
      have := mul_le_mul_of_nonneg_left hD1hi h4.le; linarith
    have hdiv : (1 / 2 - εex - 3 * β - ε') * n / K ≤ (neighboursIn F1 B u : ℝ) / K :=
      div_le_div_of_nonneg_right hX hK0.le
    have e1 : (m : ℝ) - (εex + 3 * β + ε' + ε₁ + 20 * K * ε₄) * n / K =
        m - (εex + 3 * β + ε') * n / K - ε₁ * n / K - 20 * ε₄ * n := by field_simp; ring
    have e2 : (1 / 2 - εex - 3 * β - ε') * n / K = n / (2 * K) - (εex + 3 * β + ε') * n / K := by
      field_simp; ring
    rw [e1]; linarith
  have hδB : ∀ a b, ∀ w ∈ Bcl b, δ ≤ #((Acl a).filter (F2.Adj · w)) := by
    intro a b w hw
    have e : (Acl a).filter (F2.Adj · w) = (Acl a).filter (F2.Adj w ·) :=
      filter_congr fun x _ => ⟨fun h => h.symm, fun h => h.symm⟩
    rw [e]
    have k1 := card_filter_delCyc_ge F1 hT2nd (Acl a) w
    rw [← neighboursIn_eq_card_filter_adj] at k1
    have k2 := (abs_le.1 (hFAcl w a)).1
    have k3 := degree_le_split F1 (B ∪ B₀) A A₀ (fun x => by
      by_cases h : x ∈ B ∪ B₀
      · exact Or.inl h
      · have : x ∈ A ∪ A₀ := by
          by_contra h'
          have : x ∈ B ∪ B₀ := by rw [← hpart.compl_eq]; exact mem_compl.2 h'
          exact h this
        rcases mem_union.1 this with h' | h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr h')) w
    have k4 := degree_delCyc_ge F hT1nd w
    have k5 := hFB1 w (hBcl b hw)
    refine Nat.ceil_le.2 ?_
    have k3R : (F1.degree w : ℝ) ≤ neighboursIn F1 (B ∪ B₀) w + neighboursIn F1 A w + #A₀ := by
      exact_mod_cast k3
    have k4R : (F.degree w : ℝ) ≤ F1.degree w + 2 * r := by exact_mod_cast k4
    have k1R : (neighboursIn F1 (Acl a) w : ℝ) ≤ #((Acl a).filter (F2.Adj w ·)) + 2 * k := by
      exact_mod_cast k1
    have k6 := hFδ w
    have hX : (1 / 2 - εex - 3 * β - ε') * n ≤ (neighboursIn F1 A w : ℝ) := by linarith
    have hkk : (2 * k : ℝ) ≤ 20 * ε₄ * n := by
      have := mul_le_mul_of_nonneg_left hD1hi h4.le; linarith
    have hdiv : (1 / 2 - εex - 3 * β - ε') * n / K ≤ (neighboursIn F1 A w : ℝ) / K :=
      div_le_div_of_nonneg_right hX hK0.le
    have e1 : (m : ℝ) - (εex + 3 * β + ε' + ε₁ + 20 * K * ε₄) * n / K =
        m - (εex + 3 * β + ε') * n / K - ε₁ * n / K - 20 * ε₄ * n := by field_simp; ring
    have e2 : (1 / 2 - εex - 3 * β - ε') * n / K = n / (2 * K) - (εex + 3 * β + ε') * n / K := by
      field_simp; ring
    rw [e1]; linarith
  set U₁ := ⌊(ε' + β) * n⌋₊ with hU₁
  set ℓ := ⌊2 * ε₀ * n⌋₊ with hℓ
  set r46 := ⌊η * m / 4⌋₊ with hr46
  have hJG1 : ∀ s u w, psAdj (J46 s) u w → G1.Adj u w := fun s u w h =>
    psAdj_rel (hJ _ _).1 (fun a b h => h.symm) h
  have hd : ∀ v ∈ A ∪ B, #(univ.filter fun s => ∃ w, psAdj (J46 s) v w) ≤ U₁ := by
    intro v hv
    refine Nat.le_floor ?_
    rcases mem_union.1 hv with hvA | hvB
    · have k := card_cover_le G1 J46 hJG1 hJ46d Bᶜ v (fun s w h => by
        refine mem_compl.2 fun hwB => ?_
        rcases (hJ46 s).2.edgesAB v w h hv (mem_union_right _ hwB) with
          ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hBnA w hwB (hAcl _ h2)
        · exact hBnA w hwB (hAcl _ h2)
        · exact hBnA v (hBcl _ h1) hvA
        · exact hBnA v (hBcl _ h1) hvA)
      have k2 : #((Bᶜ).filter (G1.Adj v ·)) ≤ neighboursIn G1 (A ∪ A₀) v + #B₀ := by
        rw [neighboursIn_eq_card_filter_adj (G := G1)]
        refine (card_le_card fun w hw => ?_).trans (card_union_le _ _)
        rw [mem_filter, mem_compl] at hw
        by_cases h : w ∈ A ∪ A₀
        · exact mem_union_left _ (mem_filter.2 ⟨h, hw.2⟩)
        · have : w ∈ B ∪ B₀ := by rw [← hpart.compl_eq]; exact mem_compl.2 h
          rcases mem_union.1 this with h' | h'
          · exact absurd h' hw.1
          · exact mem_union_right _ h'
      have k3 := hBF.intA v hvA
      have kR : (#(univ.filter fun s => ∃ w, psAdj (J46 s) v w) : ℝ) ≤
          neighboursIn G1 (A ∪ A₀) v + #B₀ := by exact_mod_cast k.trans k2
      linarith
    · have k := card_cover_le G1 J46 hJG1 hJ46d Aᶜ v (fun s w h => by
        refine mem_compl.2 fun hwA => ?_
        rcases (hJ46 s).2.edgesAB v w h hv (mem_union_left _ hwA) with
          ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨-, h2⟩
        · exact hBnA v hvB (hAcl _ h1)
        · exact hBnA v hvB (hAcl _ h1)
        · exact hBnA w (hBcl _ h2) hwA
        · exact hBnA w (hBcl _ h2) hwA)
      have k2 : #((Aᶜ).filter (G1.Adj v ·)) ≤ neighboursIn G1 (B ∪ B₀) v + #A₀ := by
        rw [neighboursIn_eq_card_filter_adj (G := G1)]
        refine (card_le_card fun w hw => ?_).trans (card_union_le _ _)
        rw [mem_filter, mem_compl] at hw
        by_cases h : w ∈ B ∪ B₀
        · exact mem_union_left _ (mem_filter.2 ⟨h, hw.2⟩)
        · have : w ∈ A ∪ A₀ := by
            by_contra h'
            exact h (by rw [← hpart.compl_eq]; exact mem_compl.2 h')
          rcases mem_union.1 this with h' | h'
          · exact absurd h' hw.1
          · exact mem_union_right _ h'
      have k3 := hBF.intB v hvB
      have kR : (#(univ.filter fun s => ∃ w, psAdj (J46 s) v w) : ℝ) ≤
          neighboursIn G1 (B ∪ B₀) v + #A₀ := by exact_mod_cast k.trans k2
      linarith
  have hℓs : ∀ s, #(univ.filter fun v => ∃ w, psAdj (J46 s) v w) ≤ ℓ := by
    intro s
    refine Nat.le_floor ?_
    have k1 := card_psAdj_verts_le (hJ46 s).1
    have k2 := (hJ46 s).2.small
    have k3 : (#(univ.filter fun v => ∃ w, psAdj (J46 s) v w) : ℝ) ≤
        2 * #(orientPairs (psGraph (J46 s)) univ) := by exact_mod_cast k1
    linarith
  -- numerical facts for Lemma 4.6.1
  have hγ0 : 0 ≤ εex + 3 * β + ε' + ε₁ + 20 * K * ε₄ := by
    have : 0 ≤ (K : ℝ) * ε₄ := by positivity
    linarith
  have hδlo : (m : ℝ) - η * m / 2 ≤ δ := by
    have e : (εex + 3 * β + ε' + ε₁ + 20 * K * ε₄) * n / K ≤ η * m / 2 := by
      calc (εex + 3 * β + ε' + ε₁ + 20 * K * ε₄) * n / K
          = (εex + 3 * β + ε' + ε₁ + 20 * K * ε₄) * (n / K) := by ring
        _ ≤ (εex + 3 * β + ε' + ε₁ + 20 * K * ε₄) * (4 * m) :=
          mul_le_mul_of_nonneg_left hnK hγ0
        _ ≤ η * m / 2 := by
          have := mul_le_mul_of_nonneg_right hγ hm0'; linarith
    have := Nat.le_ceil ((m : ℝ) - (εex + 3 * β + ε' + ε₁ + 20 * K * ε₄) * n / K)
    rw [← hδdef] at this
    linarith
  have hr46hi : (r46 : ℝ) ≤ η * m / 4 :=
    Nat.floor_le (div_nonneg (mul_nonneg hη0 hm0') (by norm_num))
  have hr46lo : η * m / 4 - 1 < r46 := Nat.sub_one_lt_floor _
  have hηm : 32 ≤ η * m := by
    have a := mul_le_mul_of_nonneg_left hmlo hη0
    have b : 32 ≤ η * n / (4 * K) := by rw [le_div_iff₀ (by positivity)]; linarith
    have e : η * (n / (4 * K)) = η * n / (4 * K) := by ring
    linarith
  have hr46lo' : η * m / 8 ≤ r46 := by linarith
  have hU₁hi : (U₁ : ℝ) ≤ (ε' + β) * n := Nat.floor_le (by positivity)
  have hℓhi : (ℓ : ℝ) ≤ 2 * ε₀ * n := Nat.floor_le (by positivity)
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have hηm1 : η * m ≤ m / 2 := by have := mul_le_mul_of_nonneg_right hη12 hm0'; linarith
  have h2rδ : 2 * r46 ≤ δ := by
    have : (2 * r46 : ℝ) ≤ δ := by linarith
    exact_mod_cast this
  have hKcN : K * c = 2 * tK := by
    rw [htK, ← mul_assoc, Nat.two_mul_div_two_of_even hKe]
  have hKcR : (K : ℝ) * c = 2 * tK := by exact_mod_cast hKcN
  have hX : (K : ℝ) ^ 3 * tK ≤ m := by
    have a : (K : ℝ) * ((K : ℝ) ^ 3 * tK) ≤ K * m := by
      have e : (K : ℝ) * ((K : ℝ) ^ 3 * tK) = (K : ℝ) ^ 4 * tK := by ring
      rw [e]; linarith
    exact le_of_mul_le_mul_left a hK0
  have h12 : ((12 * K ^ 3 * c : ℕ) : ℝ) ≤ εg ^ 2 * p * m / 16 := by
    have e : ((12 * K ^ 3 * c : ℕ) : ℝ) = 24 * (K : ℝ) ^ 2 * tK := by
      push_cast
      rw [show (12 : ℝ) * (K : ℝ) ^ 3 * c = 12 * (K : ℝ) ^ 2 * (K * c) by ring, hKcR]; ring
    rw [e]
    have a : 384 * (K : ℝ) ^ 3 * tK ≤ εg ^ 2 * p * K * m := by
      have := mul_le_mul_of_nonneg_right hKp hm0'
      have e : 384 * (K : ℝ) ^ 3 * tK = 384 * ((K : ℝ) ^ 3 * tK) := by ring
      rw [e]; linarith
    have b : (K : ℝ) * (24 * (K : ℝ) ^ 2 * tK) ≤ K * (εg ^ 2 * p * m / 16) := by
      have e1 : (K : ℝ) * (24 * (K : ℝ) ^ 2 * tK) = 24 * (K : ℝ) ^ 3 * tK := by ring
      have e2 : (K : ℝ) * (εg ^ 2 * p * m / 16) = εg ^ 2 * p * K * m / 16 := by ring
      rw [e1, e2]; linarith
    exact le_of_mul_le_mul_left b hK0
  have hp2m : 1024 ≤ p ^ 2 * m := by
    have a := mul_le_mul_of_nonneg_left hmlo (sq_nonneg p)
    have b : 1024 ≤ p ^ 2 * n / (4 * K) := by rw [le_div_iff₀ (by positivity)]; linarith
    have e : p ^ 2 * (n / (4 * K)) = p ^ 2 * n / (4 * K) := by ring
    linarith
  have hpm : 2 ≤ p * m := by
    have a := mul_le_mul_of_nonneg_right hp1 (mul_nonneg hp.le hm0')
    have e : p * (p * m) = p ^ 2 * m := by ring
    rw [e] at a; linarith
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hmlo
  obtain ⟨T3, hT3, hT3d⟩ := hNd F2 c m r46 δ ℓ U₁ η ρ ε₀ β A A₀ B B₀ Acl Bcl J46 hpart hcAB hP.part
    hP.unionA hP.unionB
    (by have : (Nd : ℝ) ≤ m := by
          have : (Nd : ℝ) ≤ n / (4 * K) := by rw [le_div_iff₀ (by positivity)]; linarith
          linarith
        exact_mod_cast this) hδA hδB hJ46 hJ46d hd hℓs
    (by have : (m : ℝ) + 4 * r46 ≤ 2 * δ := by linarith
        exact_mod_cast this)
    (by have b : (ε' + β + 6 * ε₀) * n ≤ η * n / (32 * K) := by
          rw [le_div_iff₀ (by positivity)]
          have := mul_le_mul_of_nonneg_right hU hn0.le
          linarith
        have c : η * n / (16 * K) ≤ η * m / 4 := by
          have := mul_le_mul_of_nonneg_left hmlo hη0
          have e : η * n / (16 * K) = η * (n / (4 * K)) / 4 := by ring
          linarith
        have d : 4 ≤ η * n / (32 * K) := by rw [le_div_iff₀ (by positivity)]; linarith
        have e : η * n / (16 * K) = 2 * (η * n / (32 * K)) := by ring
        have : ((U₁ + 3 * ℓ : ℕ) : ℝ) < r46 := by push_cast; linarith
        exact_mod_cast this)
    (by have hQ : ((K / 2 * (K ^ 4 * c) : ℕ) : ℝ) ≤ n / 4 := by
          have e : K / 2 * (K ^ 4 * c) = K ^ 4 * tK := by rw [htK]; ring
          rw [e]; push_cast; linarith
        have := num_bal (r46 : ℝ) m ℓ ((K / 2 * (K ^ 4 * c) : ℕ) : ℝ) n K ε₀ η hn0 hK0 hε₀.le
          hℓ0 hℓhi (Nat.cast_nonneg _) hQ hmlo hr46lo' hb1 hb2
        exact_mod_cast this)
    h2rδ hη0
    (by rw [Nat.cast_sub h2rδ]; push_cast; linarith) hηε h12
    (by have a : 8 * ε₀ * n * (64 * K) ≤ p * n := by
          have := mul_le_mul_of_nonneg_right he₀c hn0.le; linarith
        have b : 8 * ε₀ * n ≤ p * n / (64 * K) := by rw [le_div_iff₀ (by positivity)]; exact a
        have c : p * n / (64 * K) ≤ p * m / 16 := by
          have := mul_le_mul_of_nonneg_left hmlo hp.le
          have e : p * n / (64 * K) = p * (n / (4 * K)) / 16 := by ring
          linarith
        push_cast; linarith)
    (by have a : (2 * ((12 * K ^ 3 * c : ℕ) : ℝ) + 2) / m ≤ p / 8 + p := by
          rw [div_le_iff₀ hm0]
          have := mul_le_mul_of_nonneg_right hεg1 (mul_nonneg hp.le hm0')
          linarith
        linarith) hρ8
    (by have a1 : 2 * (K : ℝ) ^ 4 * tK ≤ (1 / 2 - α) * n := by
          have : (D1 : ℝ) ≤ D := by rw [hD1R]; linarith
          linarith
        have hρ0 : 0 ≤ ρ := by linarith
        have a2 : (1 / 2 - α) * n ≤ (1 - ρ) * #A := by
          have k1 := mul_le_mul_of_nonneg_left hAlo' (show 0 ≤ 1 - ρ by linarith)
          have k2 : 0 ≤ ρ * β * n := mul_nonneg (mul_nonneg hρ0 hβ.le) hn0.le
          have k3 := mul_le_mul_of_nonneg_right hρα hn0.le
          have k4 := mul_le_mul_of_nonneg_right hβα hn0.le
          have k5 : 0 ≤ ε' * n := mul_nonneg hε' hn0.le
          linarith
        have a3 : (K : ℝ) * ((K : ℝ) ^ 4 * c) ≤ K * ((1 - ρ) * m) := by
          have e : (K : ℝ) * ((K : ℝ) ^ 4 * c) = 2 * (K : ℝ) ^ 4 * tK := by
            rw [show (K : ℝ) * ((K : ℝ) ^ 4 * c) = (K : ℝ) ^ 4 * (K * c) by ring, hKcR]; ring
          rw [e, show (K : ℝ) * ((1 - ρ) * m) = (1 - ρ) * (K * m) by ring, ← hAmR]
          linarith
        have := le_of_mul_le_mul_left a3 hK0
        push_cast; exact this)
    (by rw [div_le_iff₀ (by positivity)]; linarith)
    (by have b := mul_le_mul_of_nonneg_right hℓc hn0.le
        have c := mul_le_mul_of_nonneg_left hmlo
          (show (0 : ℝ) ≤ (p ^ 3 * εg / 32768) ^ 3 by positivity)
        have d : 2 * ε₀ * n ≤ (p ^ 3 * εg / 32768) ^ 3 * (n / (4 * K)) / 2 := by
          rw [show (p ^ 3 * εg / 32768) ^ 3 * (n / (4 * K)) / 2 =
            (p ^ 3 * εg / 32768) ^ 3 * n / 2 / (4 * K) by ring, le_div_iff₀ (by positivity)]
          linarith
        linarith)
  -- Step 5: the `D/2` cycles
  have hcard : Fintype.card (Fin r ⊕ Fin k ⊕
      (Fin (K / 2) × (Fin K × Fin K × Fin K × Fin K) × Fin c)) = D / 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have e : K / 2 * (K * (K * (K * K)) * c) = K ^ 4 * tK := by rw [htK]; ring
    have := hD1
    omega
  refine thm138_concl_of_family F (Fintype.equivFinOfCardEq hcard)
    (Sum.elim (fun i => T1 i) (Sum.elim (fun i => T2 i) T3)) ?_ ?_
  · rintro (i | i | s)
    · exact hT1 i i.2
    · exact ⟨(hT2 i i.2).1, (hT2 i i.2).2.1, cycChain_imp' (fun a b h => h.1) (hT2 i i.2).2.2⟩
    · exact ⟨(hT3 s).1, (hT3 s).2.1,
        cycChain_imp' (fun a b h => h.1.1) (hT3 s).2.2.1⟩
  · rintro (i | i | s) (i' | i' | s') hne u v h h'
    · exact hT1d i i.2 i' i'.2 (fun e => hne (congrArg Sum.inl (Fin.ext e))) u v h h'
    · exact ((hT2 i' i'.2).2.2.cycAdj_le (fun a b h => h.symm) h').2 ⟨i, i.2, h⟩
    · exact ((hT3 s').2.2.1.cycAdj_le (fun a b h => h.symm) h').1.2 ⟨i, i.2, h⟩
    · exact ((hT2 i i.2).2.2.cycAdj_le (fun a b h => h.symm) h).2 ⟨i', i'.2, h'⟩
    · exact hT2d i i.2 i' i'.2
        (fun e => hne (congrArg (fun x => Sum.inr (Sum.inl x)) (Fin.ext e))) u v h h'
    · exact ((hT3 s').2.2.1.cycAdj_le (fun a b h => h.symm) h').2 ⟨i, i.2, h⟩
    · exact ((hT3 s).2.2.1.cycAdj_le (fun a b h => h.symm) h).1.2 ⟨i', i'.2, h'⟩
    · exact ((hT3 s).2.2.1.cycAdj_le (fun a b h => h.symm) h).2 ⟨i', i'.2, h'⟩
    · exact hT3d s s' (fun e => hne (by rw [e])) u v h h'

end CKLOT
