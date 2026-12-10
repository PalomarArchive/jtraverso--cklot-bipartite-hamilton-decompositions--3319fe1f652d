/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipRandomPartition
public import CKLOTBipartite.BipLemma4211
public import CKLOTTwoCliques.TwoCliques.Candidate

/-!
# Lemma 4.3.1: a `(K, m, ε, ε₁, ε₂)`-partition for a bi-framework

`IsBipKPart G K m ε ε₁ ε₂ A A₀ B B₀ Acl Bcl` is (P1)–(P6) of the memoir (§4.3.1), with edge
numbers written as numbers of ordered pairs (`2e(X) = |pairs G X X|`, `e(X, Y) = |pairs G X Y|`
for disjoint `X, Y`), which gives (P3), (P4) in an equivalent (slightly stronger) form.

`lemma_4_3_1`: every bi-framework `(G, A, A₀, B, B₀)` with `δ(G) ≥ D ≥ n/200` has such a
partition, which moreover satisfies (ii) for a second graph `F`. Proof as in the memoir: two
applications of the random equipartition lemma (`exists_bip_equipartition`, our Lemma 1.4.7);
(P6) follows from the degree conditions, since every vertex of `B` has at least `D/3` neighbours
in `A` and vice versa ((BFR4), (BFR7)): `rel_dev`.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

set_option linter.unusedSectionVars false

universe u

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- (P1)–(P6). -/
structure IsBipKPart (G : SimpleGraph V) [DecidableRel G.Adj] (K m : ℕ) (ε ε₁ ε₂ : ℝ)
    (A A₀ B B₀ : Finset V) (Acl Bcl : Fin K → Finset V) : Prop where
  part : IsKMPartition K m ε A₀ B₀ Acl Bcl
  unionA : clusterUnion Acl = A
  unionB : clusterUnion Bcl = B
  P2A : ∀ v i, |(neighboursIn G (Acl i) v : ℝ) - neighboursIn G A v / K| ≤
    ε₁ * Fintype.card V / K
  P2B : ∀ v i, |(neighboursIn G (Bcl i) v : ℝ) - neighboursIn G B v / K| ≤
    ε₁ * Fintype.card V / K
  P3A : ∀ i j, i ≠ j → |(#(pairs G (Acl i) (Acl j)) : ℝ) - #(pairs G A A) / (K : ℝ) ^ 2| ≤
    ε₂ * max (Fintype.card V : ℝ) (#(pairs G A A)) / (K : ℝ) ^ 2
  P3B : ∀ i j, i ≠ j → |(#(pairs G (Bcl i) (Bcl j)) : ℝ) - #(pairs G B B) / (K : ℝ) ^ 2| ≤
    ε₂ * max (Fintype.card V : ℝ) (#(pairs G B B)) / (K : ℝ) ^ 2
  P4A : ∀ i, |(#(pairs G (Acl i) (Acl i)) : ℝ) - #(pairs G A A) / (K : ℝ) ^ 2| ≤
    ε₂ * max (Fintype.card V : ℝ) (#(pairs G A A)) / (K : ℝ) ^ 2
  P4B : ∀ i, |(#(pairs G (Bcl i) (Bcl i)) : ℝ) - #(pairs G B B) / (K : ℝ) ^ 2| ≤
    ε₂ * max (Fintype.card V : ℝ) (#(pairs G B B)) / (K : ℝ) ^ 2
  P5A : ∀ i, |(#(pairs G (Acl i) A₀) : ℝ) - #(pairs G A A₀) / K| ≤
    ε₂ * max (Fintype.card V : ℝ) (#(pairs G A A₀)) / K
  P5B : ∀ i, |(#(pairs G (Bcl i) B₀) : ℝ) - #(pairs G B B₀) / K| ≤
    ε₂ * max (Fintype.card V : ℝ) (#(pairs G B B₀)) / K
  P6 : ∀ i j, |(#(pairs G (Acl i) (Bcl j)) : ℝ) - #(pairs G A B) / (K : ℝ) ^ 2| ≤
    3 * ε₂ * #(pairs G A B) / (K : ℝ) ^ 2

/-- Relative deviation of a sum from pointwise deviations and a lower bound on the weights. -/
theorem rel_dev {S : Finset V} {f g : V → ℝ} {c L K : ℝ} (hK : 0 < K) (hL : 0 < L)
    (hc : 0 ≤ c) (hfg : ∀ x ∈ S, |f x - g x / K| ≤ c / K) (hg : ∀ x ∈ S, L ≤ g x) :
    |∑ x ∈ S, f x - (∑ x ∈ S, g x) / K| ≤ c / L * (∑ x ∈ S, g x) / K := by
  have h1 : |∑ x ∈ S, f x - (∑ x ∈ S, g x) / K| ≤ #S * (c / K) := by
    rw [sum_div, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ x ∈ S, |f x - g x / K| ≤ ∑ _x ∈ S, c / K := sum_le_sum hfg
      _ = #S * (c / K) := by rw [sum_const, nsmul_eq_mul]
  have h2 : (#S : ℝ) * L ≤ ∑ x ∈ S, g x := by
    calc (#S : ℝ) * L = ∑ _x ∈ S, L := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ S, g x := sum_le_sum hg
  refine h1.trans ?_
  have : (#S : ℝ) ≤ (∑ x ∈ S, g x) / L := by rw [le_div_iff₀ hL]; exact h2
  calc (#S : ℝ) * (c / K) ≤ (∑ x ∈ S, g x) / L * (c / K) :=
        mul_le_mul_of_nonneg_right this (div_nonneg hc hK.le)
    _ = c / L * (∑ x ∈ S, g x) / K := by ring

/-- Every vertex of one side of a bi-framework has at least `D/3` neighbours in the other. -/
theorem biFramework_cross_deg {G : SimpleGraph V} [DecidableRel G.Adj] {ε ε' : ℝ} {K D : ℕ}
    {A A₀ B B₀ : Finset V} (hB : IsBiFramework G ε ε' K D A A₀ B B₀)
    (hδ : ∀ v, D ≤ G.degree v) (hεD : 12 * ε * Fintype.card V ≤ D) :
    (∀ x ∈ B, (D : ℝ) / 3 ≤ neighboursIn G A x) ∧ (∀ x ∈ A, (D : ℝ) / 3 ≤ neighboursIn G B x) := by
  have hP := hB.part
  have hs := hB.small
  push_cast at hs
  have hA0 : (0 : ℝ) ≤ #A₀ := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ #B₀ := Nat.cast_nonneg _
  constructor
  · intro x hx
    have hc : (B ∪ B₀)ᶜ = A ∪ A₀ := by rw [← hP.compl_eq, compl_compl]
    have h1 := degree_eq_add G (B ∪ B₀) x
    rw [hc] at h1
    have h2 := neighboursIn_union_le_card G A A₀ x
    have h3 := hB.halfB x (mem_union_left _ hx)
    have h4 : (D : ℝ) ≤ G.degree x := by exact_mod_cast hδ x
    have h1' : (G.degree x : ℝ) = neighboursIn G (B ∪ B₀) x + neighboursIn G (A ∪ A₀) x := by
      exact_mod_cast h1
    have h2' : (neighboursIn G (A ∪ A₀) x : ℝ) ≤ neighboursIn G A x + #A₀ := by
      exact_mod_cast h2
    linarith
  · intro x hx
    have h1 := degree_eq_add G (A ∪ A₀) x
    rw [hP.compl_eq] at h1
    have h2 := neighboursIn_union_le_card G B B₀ x
    have h3 := hB.halfA x (mem_union_left _ hx)
    have h4 : (D : ℝ) ≤ G.degree x := by exact_mod_cast hδ x
    have h1' : (G.degree x : ℝ) = neighboursIn G (A ∪ A₀) x + neighboursIn G (B ∪ B₀) x := by
      exact_mod_cast h1
    have h2' : (neighboursIn G (B ∪ B₀) x : ℝ) ≤ neighboursIn G B x + #B₀ := by
      exact_mod_cast h2
    linarith

/-- Two relative errors `ρ ≤ ε₂ ≤ 1` compose to at most `3ε₂`. -/
theorem combine_rel {x y a ρ ε₂ K : ℝ} (hK : 0 < K) (ha : 0 ≤ a) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ ε₂)
    (hε : ε₂ ≤ 1) (hx0 : 0 ≤ x) (s1 : |x - a| ≤ ρ * a) (s2 : |y - x / K| ≤ ρ * x / K) :
    |y - a / K| ≤ 3 * ε₂ * a / K := by
  rw [abs_le] at s1 s2 ⊢
  obtain ⟨s11, s12⟩ := s1
  obtain ⟨s21, s22⟩ := s2
  have hρ1 : ρ ≤ 1 := hρ.trans hε
  have hxl : (1 - ρ) * a ≤ x := by linarith
  have hxu : x ≤ (1 + ρ) * a := by linarith
  have hyl : (1 - ρ) * x ≤ y * K := by
    have : x / K - ρ * x / K ≤ y := by linarith
    have h := mul_le_mul_of_nonneg_right this hK.le
    have e : (x / K - ρ * x / K) * K = (1 - ρ) * x := by field_simp
    linarith
  have hyu : y * K ≤ (1 + ρ) * x := by
    have : y ≤ x / K + ρ * x / K := by linarith
    have h := mul_le_mul_of_nonneg_right this hK.le
    have e : (x / K + ρ * x / K) * K = (1 + ρ) * x := by field_simp
    linarith
  have l1 : (1 - ρ) * ((1 - ρ) * a) ≤ (1 - ρ) * x := mul_le_mul_of_nonneg_left hxl (by linarith)
  have u1 : (1 + ρ) * x ≤ (1 + ρ) * ((1 + ρ) * a) := mul_le_mul_of_nonneg_left hxu (by linarith)
  have hρa : ρ * (ρ * a) ≤ ε₂ * a := by
    have : ρ * a ≤ ε₂ * a := mul_le_mul_of_nonneg_right hρ ha
    have : ρ * (ρ * a) ≤ 1 * (ρ * a) := mul_le_mul_of_nonneg_right hρ1 (mul_nonneg hρ0 ha)
    linarith
  have hρa' : ρ * a ≤ ε₂ * a := mul_le_mul_of_nonneg_right hρ ha
  have hlow : a - 3 * ε₂ * a ≤ y * K := by nlinarith
  have hupp : y * K ≤ a + 3 * ε₂ * a := by nlinarith
  constructor
  · have : (a - 3 * ε₂ * a) / K ≤ y := by rw [div_le_iff₀ hK]; exact hlow
    have e : (a - 3 * ε₂ * a) / K = a / K - 3 * ε₂ * a / K := by ring
    linarith
  · have : y ≤ (a + 3 * ε₂ * a) / K := by rw [le_div_iff₀ hK]; exact hupp
    have e : (a + 3 * ε₂ * a) / K = a / K + 3 * ε₂ * a / K := by ring
    linarith

theorem sum_nIn_eq (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    ∑ x ∈ S, (neighboursIn G T x : ℝ) = #(pairs G S T) := by
  rw [card_pairs]; push_cast; rfl

/-- **Lemma 4.3.1.** -/
theorem lemma_4_3_1 (K : ℕ) (hK : 0 < K) (ε₁ ε₂ : ℝ) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hε₂1 : ε₂ ≤ 1) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G F : SimpleGraph V)
      [DecidableRel G.Adj] [DecidableRel F.Adj] (ε ε' : ℝ) (D : ℕ) (A A₀ B B₀ : Finset V),
      IsBiFramework G ε ε' K D A A₀ B B₀ → N₀ ≤ Fintype.card V → (∀ v, D ≤ G.degree v) →
      (Fintype.card V : ℝ) ≤ 200 * D → 0 ≤ ε → 2400 * ε ≤ 1 → 0 ≤ ε' →
      4 * (K : ℝ) ^ 2 * ε ≤ ε₂ ^ 2 → 2048 * (K : ℝ) ^ 6 * ε' ≤ ε₂ ^ 2 →
      ∃ Acl Bcl : Fin K → Finset V, IsBipKPart G K (#A / K) ε ε₁ ε₂ A A₀ B B₀ Acl Bcl ∧
        (∀ v i, |(neighboursIn F (Acl i) v : ℝ) - neighboursIn F A v / K| ≤
          ε₁ * Fintype.card V / K) ∧
        (∀ v i, |(neighboursIn F (Bcl i) v : ℝ) - neighboursIn F B v / K| ≤
          ε₁ * Fintype.card V / K) := by
  set η := min ε₁ (ε₂ / 600) with hηdef
  have hη : 0 < η := lt_min hε₁ (by positivity)
  obtain ⟨N₁, hN₁⟩ := exists_bip_equipartition.{u} K hK η ε₂ hη hε₂
  refine ⟨4 * N₁ + 4, ?_⟩
  intro V _ _ G F _ _ ε ε' D A A₀ B B₀ hB hN hδ hnD hε hε24 hε' hεK hδK
  set n := Fintype.card V with hn
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hP := hB.part
  have hs := hB.small
  push_cast at hs
  have hsum := hP.card_sum
  have hAB := hB.card_eq
  have hnR : (n : ℝ) = #A + #A₀ + #B + #B₀ := by rw [hn]; exact_mod_cast hsum.symm
  have hAB' : (#A : ℝ) = #B := by exact_mod_cast hAB
  have hA4 : n ≤ 4 * #A := by
    have : (n : ℝ) ≤ 4 * #A := by nlinarith
    exact_mod_cast this
  have hNA : N₁ ≤ #A := by omega
  have hNB : N₁ ≤ #B := by omega
  have hAm : #A = K * (#A / K) := (Nat.mul_div_cancel' hB.dvd).symm
  have hBm : #B = K * (#A / K) := by rw [← hAB]; exact hAm
  have hDpos : (0 : ℝ) < D := by
    have : (0 : ℝ) < n := by
      exact_mod_cast (show 0 < n by omega)
    linarith
  have hεD : 12 * ε * n ≤ D := by nlinarith
  obtain ⟨hBA, hAB3⟩ := biFramework_cross_deg hB hδ hεD
  -- first application: `U = A`, `R = A₀`
  obtain ⟨Acl, hA1, hA2, hA3, hA4', hAG, hAF, hAR, hAP4, hAP3⟩ := hN₁ G F A A₀ (#A / K) ε ε'
    hNA hAm hA4 hε hε' hεK hδK
    (fun u _ => (Nat.cast_le.2 (DenseHamDecomp.neighboursIn_le_card G A₀ u)).trans
      (by have : (#A₀ : ℝ) ≤ ε * n := by linarith [show (0:ℝ) ≤ #B₀ from Nat.cast_nonneg _]
          exact this))
    (fun u hu => (Nat.cast_le.2 (neighboursIn_mono G subset_union_left u)).trans (hB.intA u hu))
  -- second application: `U = B`, `R = B₀`
  have hB4 : n ≤ 4 * #B := by rw [← hAB]; exact hA4
  obtain ⟨Bcl, hB1, hB2, hB3, hB4', hBG, hBF, hBR, hBP4, hBP3⟩ := hN₁ G F B B₀ (#A / K) ε ε'
    hNB hBm hB4 hε hε' hεK hδK
    (fun u _ => (Nat.cast_le.2 (DenseHamDecomp.neighboursIn_le_card G B₀ u)).trans
      (by have : (#B₀ : ℝ) ≤ ε * n := by linarith [show (0:ℝ) ≤ #A₀ from Nat.cast_nonneg _]
          exact this))
    (fun u hu => (Nat.cast_le.2 (neighboursIn_mono G subset_union_left u)).trans (hB.intB u hu))
  have hηε₁ : η * n / K ≤ ε₁ * n / K :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
      hKR.le
  have hdAB : Disjoint A B := disjoint_of_subset_left subset_union_left
    (disjoint_of_subset_right subset_union_left hP.disjoint_AB)
  -- (P6)
  have hρ : 3 * η * n / D ≤ ε₂ := by
    have h1 : η ≤ ε₂ / 600 := min_le_right _ _
    rw [div_le_iff₀ hDpos]
    nlinarith [mul_le_mul_of_nonneg_left hnD (by positivity : (0:ℝ) ≤ 3 * η)]
  have hρ0 : 0 ≤ 3 * η * n / D := by positivity
  have hP6 : ∀ i j, |(#(pairs G (Acl i) (Bcl j)) : ℝ) - #(pairs G A B) / (K : ℝ) ^ 2| ≤
      3 * ε₂ * #(pairs G A B) / (K : ℝ) ^ 2 := by
    intro i j
    set ρ := 3 * η * n / D
    -- step 1: `e(Aᵢ, B)`
    have s1 : |(#(pairs G (Acl i) B) : ℝ) - #(pairs G A B) / K| ≤ ρ * #(pairs G A B) / K := by
      have h := rel_dev (S := B) (f := fun x => (neighboursIn G (Acl i) x : ℝ))
        (g := fun x => (neighboursIn G A x : ℝ)) (c := η * n) hKR (by positivity : (0:ℝ) < D / 3)
        (by positivity) (fun x _ => hAG x i) (fun x hx => hBA x hx)
      rw [sum_nIn_eq, sum_nIn_eq, card_pairs_comm G B (Acl i), card_pairs_comm G B A] at h
      have e : η * n / (D / 3) = ρ := by rw [div_div_eq_mul_div]; ring
      rw [e] at h
      exact h
    -- step 2: `e(Aᵢ, Bⱼ)`
    have s2 : |(#(pairs G (Acl i) (Bcl j)) : ℝ) - #(pairs G (Acl i) B) / K| ≤
        ρ * #(pairs G (Acl i) B) / K := by
      have h := rel_dev (S := Acl i) (f := fun x => (neighboursIn G (Bcl j) x : ℝ))
        (g := fun x => (neighboursIn G B x : ℝ)) (c := η * n) hKR (by positivity : (0:ℝ) < D / 3)
        (by positivity) (fun x _ => hBG x j) (fun x hx => hAB3 x (hA1 i hx))
      rw [sum_nIn_eq, sum_nIn_eq] at h
      have e : η * n / (D / 3) = ρ := by rw [div_div_eq_mul_div]; ring
      rw [e] at h
      exact h
    have e1 : ρ * (#(pairs G A B) : ℝ) / K = ρ * ((#(pairs G A B) : ℝ) / K) := by ring
    rw [e1] at s1
    have h := combine_rel hKR (div_nonneg (Nat.cast_nonneg _) hKR.le) hρ0 hρ hε₂1 (Nat.cast_nonneg _) s1 s2
    have e2 : (#(pairs G A B) : ℝ) / (K : ℝ) ^ 2 = (#(pairs G A B) : ℝ) / K / K := by ring
    have e3 : 3 * ε₂ * (#(pairs G A B) : ℝ) / (K : ℝ) ^ 2 =
        3 * ε₂ * ((#(pairs G A B) : ℝ) / K) / K := by ring
    rw [e2, e3]
    exact h
  -- the partition
  have hpartK : IsKMPartition K (#A / K) ε A₀ B₀ Acl Bcl := by
    refine ⟨hA4', fun i => hB4' i, fun i j hij => hA2 i j hij, fun i j hij => hB2 i j hij,
      fun i j => disjoint_of_subset_left (hA1 i) (disjoint_of_subset_right (hB1 j) hdAB),
      fun i => ?_, fun i => ?_, ?_, ?_, ?_⟩
    · exact disjoint_of_subset_left (hA1 i) (by
        rw [disjoint_union_right]
        exact ⟨hP.1, disjoint_of_subset_left subset_union_left
          (disjoint_of_subset_right subset_union_right hP.disjoint_AB)⟩)
    · exact disjoint_of_subset_left (hB1 i) (by
        rw [disjoint_union_right]
        exact ⟨(disjoint_of_subset_left subset_union_right
          (disjoint_of_subset_right subset_union_left hP.disjoint_AB)).symm, hP.2.1⟩)
    · exact disjoint_of_subset_left subset_union_right
        (disjoint_of_subset_right subset_union_right hP.disjoint_AB)
    · intro v
      rcases pidx_cases hP v with h | h | h | h
      · obtain ⟨i, hi⟩ := hA3 v h; exact Or.inr (Or.inr ⟨i, Or.inl hi⟩)
      · exact Or.inl h
      · obtain ⟨i, hi⟩ := hB3 v h; exact Or.inr (Or.inr ⟨i, Or.inr hi⟩)
      · exact Or.inr (Or.inl h)
    · have := card_union_le A₀ B₀
      have : ((#(A₀ ∪ B₀) : ℕ) : ℝ) ≤ #A₀ + #B₀ := by exact_mod_cast this
      linarith
  have hunion : ∀ (C : Fin K → Finset V) (U : Finset V), (∀ i, C i ⊆ U) →
      (∀ u ∈ U, ∃ i, u ∈ C i) → clusterUnion C = U := by
    intro C U h1 h2
    ext v
    simp only [clusterUnion, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩; exact h1 i hi
    · intro hv; exact h2 v hv
  refine ⟨Acl, Bcl, ⟨hpartK, hunion Acl A hA1 hA3, hunion Bcl B hB1 hB3,
    fun v i => (hAG v i).trans hηε₁, fun v i => (hBG v i).trans hηε₁,
    hAP3, hBP3, hAP4, hBP4, hAR, hBR, hP6⟩,
    fun v i => (hAF v i).trans hηε₁, fun v i => (hBF v i).trans hηε₁⟩

end CKLOT
