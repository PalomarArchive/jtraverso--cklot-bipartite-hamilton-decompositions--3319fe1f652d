/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.WeightedSampling

/-!
# Edges inside a uniformly random subset (second moment)

For a set `E` of ordered pairs of distinct elements of `W` (`|W| = N`) in which every element lies
in at most `Δ` pairs, and a uniformly random `s`-subset `X`, the number `Y(X)` of pairs of `E`
inside `X` has mean `μ = |E| s(s−1)/(N(N−1))` and

  `∑_X (Y(X) − μ)² ≤ C(N, s) · 2Δ|E|`   (`sum_sq_dev_pairs_le`),

because pairs sharing an element contribute at most `C(N−2, s−2)` each and disjoint pairs
`C(N−4, s−4) ≤ C(N−2, s−2)²/C(N, s)` (`choose_four_le`). Chebyshev's inequality:
`probability_pairs_dev_le`. This is the second-moment computation behind Lemma 1.4.7 (iii), (iv)
of the memoir (edges inside the classes of a random partition).
-/

@[expose] public section

namespace CKLOT

open Finset
open scoped Classical
open OverfullWork.UniformSubsetSampling

/-- `C(n, j) C(n+4, j+4) ≤ C(n+2, j+2)²` for `j ≤ n`. -/
theorem choose_four_le (n j : ℕ) (h : j ≤ n) :
    n.choose j * (n + 4).choose (j + 4) ≤ (n + 2).choose (j + 2) ^ 2 := by
  have E1 := Nat.add_one_mul_choose_eq n j
  have E2 := Nat.add_one_mul_choose_eq (n + 1) (j + 1)
  have E3 := Nat.add_one_mul_choose_eq (n + 2) (j + 2)
  have E4 := Nat.add_one_mul_choose_eq (n + 3) (j + 3)
  set x0 : ℝ := (n.choose j : ℝ) with hx0
  set x1 : ℝ := ((n + 1).choose (j + 1) : ℝ) with hx1
  set x2 : ℝ := ((n + 2).choose (j + 2) : ℝ) with hx2
  set x3 : ℝ := ((n + 3).choose (j + 3) : ℝ) with hx3
  set x4 : ℝ := ((n + 4).choose (j + 4) : ℝ) with hx4
  have R1 : ((n : ℝ) + 1) * x0 = x1 * ((j : ℝ) + 1) := by
    rw [hx0, hx1]; exact_mod_cast E1
  have R2 : ((n : ℝ) + 2) * x1 = x2 * ((j : ℝ) + 2) := by
    rw [hx1, hx2]
    have : ((n + 1 + 1 : ℕ) : ℝ) * ((n + 1).choose (j + 1) : ℝ) =
        ((n + 1 + 1).choose (j + 1 + 1) : ℝ) * ((j + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast E2
    push_cast at this
    rw [show (n : ℝ) + 2 = n + 1 + 1 by ring, show (j : ℝ) + 2 = j + 1 + 1 by ring]
    exact this
  have R3 : ((n : ℝ) + 3) * x2 = x3 * ((j : ℝ) + 3) := by
    rw [hx2, hx3]
    have : ((n + 2 + 1 : ℕ) : ℝ) * ((n + 2).choose (j + 2) : ℝ) =
        ((n + 2 + 1).choose (j + 2 + 1) : ℝ) * ((j + 2 + 1 : ℕ) : ℝ) := by exact_mod_cast E3
    push_cast at this
    rw [show (n : ℝ) + 3 = n + 2 + 1 by ring, show (j : ℝ) + 3 = j + 2 + 1 by ring]
    exact this
  have R4 : ((n : ℝ) + 4) * x3 = x4 * ((j : ℝ) + 4) := by
    rw [hx3, hx4]
    have : ((n + 3 + 1 : ℕ) : ℝ) * ((n + 3).choose (j + 3) : ℝ) =
        ((n + 3 + 1).choose (j + 3 + 1) : ℝ) * ((j + 3 + 1 : ℕ) : ℝ) := by exact_mod_cast E4
    push_cast at this
    rw [show (n : ℝ) + 4 = n + 3 + 1 by ring, show (j : ℝ) + 4 = j + 3 + 1 by ring]
    exact this
  have hx2' : x2 * (((j : ℝ) + 1) * ((j : ℝ) + 2)) = x0 * (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    linear_combination (-((n : ℝ) + 2)) * R1 - ((j : ℝ) + 1) * R2
  have hx4' : x4 * (((j : ℝ) + 3) * ((j : ℝ) + 4)) = x2 * (((n : ℝ) + 3) * ((n : ℝ) + 4)) := by
    linear_combination (-((n : ℝ) + 4)) * R3 - ((j : ℝ) + 3) * R4
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast h
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hpoly : (((n : ℝ) + 3) * ((n : ℝ) + 4)) * (((j : ℝ) + 1) * ((j : ℝ) + 2)) ≤
      (((n : ℝ) + 1) * ((n : ℝ) + 2)) * (((j : ℝ) + 3) * ((j : ℝ) + 4)) := by
    have : 0 ≤ ((n : ℝ) - j) * (4 * n * j + 10 * (n + j) + 22) := by
      apply mul_nonneg <;> nlinarith
    nlinarith
  have h00 : 0 ≤ x0 := Nat.cast_nonneg _
  have h20 : 0 ≤ x2 := Nat.cast_nonneg _
  set Q := ((j : ℝ) + 1) * ((j : ℝ) + 2)
  set R := ((j : ℝ) + 3) * ((j : ℝ) + 4)
  have hQR : 0 < Q * R := by positivity
  have key : x0 * x4 * (Q * R) ≤ x2 ^ 2 * (Q * R) := by
    have e1 : x0 * x4 * (Q * R) = x0 * x2 * ((((n : ℝ) + 3) * ((n : ℝ) + 4)) * Q) := by
      linear_combination x0 * Q * hx4'
    have e2 : x2 ^ 2 * (Q * R) = x0 * x2 * ((((n : ℝ) + 1) * ((n : ℝ) + 2)) * R) := by
      linear_combination x2 * R * hx2'
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hpoly (mul_nonneg h00 h20)
  have h' : x0 * x4 ≤ x2 ^ 2 := le_of_mul_le_mul_right key hQR
  have h'' : ((n.choose j * (n + 4).choose (j + 4) : ℕ) : ℝ) ≤
      (((n + 2).choose (j + 2) ^ 2 : ℕ) : ℝ) := by
    push_cast
    exact h'
  exact_mod_cast h''

variable {W : Type*} [Fintype W]

/-- `s`-subsets containing a given set. -/
theorem card_superset_eq (s : ℕ) (T : Finset W) (hT : #T ≤ s) :
    #(((univ : Finset W).powersetCard s).filter (T ⊆ ·)) =
      (Fintype.card W - #T).choose (s - #T) := by
  rw [card_filter_powersetCard_subset T univ s (subset_univ _) hT, card_univ]

theorem card_superset_eq_zero (s : ℕ) (T : Finset W) (hT : s < #T) :
    #(((univ : Finset W).powersetCard s).filter (T ⊆ ·)) = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro X hX hTX
  have := card_le_card hTX
  rw [(mem_powersetCard.1 hX).2] at this
  omega

/-- Four elements versus two. -/
theorem card_superset_four_le (s : ℕ) (hs : s ≤ Fintype.card W) (T T₂ : Finset W) (hT : #T = 4)
    (hT₂ : #T₂ = 2) :
    #(((univ : Finset W).powersetCard s).filter (T ⊆ ·)) * (Fintype.card W).choose s ≤
      #(((univ : Finset W).powersetCard s).filter (T₂ ⊆ ·)) ^ 2 := by
  by_cases h4 : s < 4
  · rw [card_superset_eq_zero s T (by omega)]; simp
  · push Not at h4
    rw [card_superset_eq s T (by omega), card_superset_eq s T₂ (by omega), hT, hT₂]
    have hN : 4 ≤ Fintype.card W := by
      have := card_le_univ T; omega
    obtain ⟨n, hn⟩ : ∃ n, Fintype.card W = n + 4 := ⟨_, (Nat.sub_add_cancel hN).symm⟩
    obtain ⟨j, rfl⟩ : ∃ j, s = j + 4 := ⟨s - 4, (Nat.sub_add_cancel h4).symm⟩
    rw [hn] at hs ⊢
    have e1 : n + 4 - 4 = n := by omega
    have e2 : j + 4 - 4 = j := by omega
    have e3 : n + 4 - 2 = n + 2 := by omega
    have e4 : j + 4 - 2 = j + 2 := by omega
    rw [e1, e2, e3, e4]
    exact choose_four_le n j (by omega)

/-- The pairs of `E` inside `X`. -/
noncomputable def pairsIn (E : Finset (W × W)) (X : Finset W) : ℕ := #(E.filter fun p => p.1 ∈ X ∧ p.2 ∈ X)

/-- **Second moment** of the number of pairs inside a random `s`-subset. -/
theorem sum_sq_dev_pairs_le (s : ℕ) (hN : 2 ≤ Fintype.card W) (hs : s ≤ Fintype.card W)
    (E : Finset (W × W)) (hE : ∀ p ∈ E, p.1 ≠ p.2) (Δ : ℕ)
    (hΔ : ∀ v, #(E.filter fun p => p.1 = v ∨ p.2 = v) ≤ Δ) :
    ∑ X ∈ (univ : Finset W).powersetCard s,
        ((pairsIn E X : ℝ) - (s : ℝ) * ((s : ℝ) - 1) /
          ((Fintype.card W : ℝ) * ((Fintype.card W : ℝ) - 1)) * #E) ^ 2 ≤
      ((Fintype.card W).choose s : ℝ) * (2 * Δ * #E) := by
  set N := Fintype.card W with hNdef
  set P := (univ : Finset W).powersetCard s with hP
  set C : ℝ := (N.choose s : ℝ) with hC
  have hNpos : (0 : ℝ) < N := by have : (2 : ℝ) ≤ N := by exact_mod_cast hN
                                 linarith
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by have : (2 : ℝ) ≤ N := by exact_mod_cast hN
                                         linarith
  set cnt : Finset W → ℝ := fun T => (#(P.filter (T ⊆ ·)) : ℝ) with hcnt
  set c₂ : ℝ := C * ((s : ℝ) * ((s : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)) with hc₂
  have hpair : ∀ p ∈ E, cnt {p.1, p.2} = c₂ := by
    intro p hp
    rw [hc₂, eq_div_iff (mul_pos hNpos hN1).ne', hcnt]
    have hf : P.filter ({p.1, p.2} ⊆ ·) = P.filter (fun X => p.1 ∈ X ∧ p.2 ∈ X) :=
      filter_congr fun X _ => by simp [insert_subset_iff]
    simp only
    rw [hf]
    exact card_powersetCard_mem_mem_mul s (hE p hp)
  have hind : ∀ X, (pairsIn E X : ℝ) = ∑ p ∈ E, if {p.1, p.2} ⊆ X then (1 : ℝ) else 0 := by
    intro X
    rw [pairsIn, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun p _ => ?_
    simp [insert_subset_iff]
  -- first moment
  have hS1 : ∑ X ∈ P, (pairsIn E X : ℝ) = #E * c₂ := by
    simp_rw [hind]
    rw [sum_comm]
    have h : ∀ p ∈ E, ∑ X ∈ P, (if {p.1, p.2} ⊆ X then (1 : ℝ) else 0) = c₂ := by
      intro p hp
      rw [← hpair p hp, hcnt]
      simp only
      rw [sum_boole]
    rw [sum_congr rfl h, sum_const, nsmul_eq_mul]
  -- second moment
  have hS2 : ∑ X ∈ P, (pairsIn E X : ℝ) ^ 2 =
      ∑ p ∈ E, ∑ q ∈ E, cnt ({p.1, p.2} ∪ {q.1, q.2}) := by
    simp_rw [hind, sq, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    calc ∑ X ∈ P, ((if {p.1, p.2} ⊆ X then (1 : ℝ) else 0) *
          if {q.1, q.2} ⊆ X then (1 : ℝ) else 0)
        = ∑ X ∈ P, (if {p.1, p.2} ∪ {q.1, q.2} ⊆ X then (1 : ℝ) else 0) := by
          refine sum_congr rfl fun X _ => ?_
          rw [ite_zero_mul_ite_zero, one_mul]
          exact if_congr union_subset_iff.symm rfl rfl
      _ = cnt ({p.1, p.2} ∪ {q.1, q.2}) := by rw [sum_boole] <;> rfl
  -- bounding the second moment
  have hc₂0 : 0 ≤ c₂ := by
    rw [hc₂]
    apply div_nonneg _ (by positivity)
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ s := by exact_mod_cast h0
      have : 0 ≤ C := by positivity
      positivity
  have hC0 : 0 < C := by rw [hC]; exact_mod_cast Nat.choose_pos hs
  have hrow : ∀ p ∈ E, ∑ q ∈ E, cnt ({p.1, p.2} ∪ {q.1, q.2}) ≤
      2 * Δ * c₂ + #E * (c₂ ^ 2 / C) := by
    intro p hp
    set Mt := E.filter fun q => q.1 = p.1 ∨ q.2 = p.1 ∨ q.1 = p.2 ∨ q.2 = p.2
    rw [← sum_filter_add_sum_filter_not E (fun q => q.1 = p.1 ∨ q.2 = p.1 ∨ q.1 = p.2 ∨
      q.2 = p.2)]
    have hMt : (#Mt : ℝ) ≤ 2 * Δ := by
      have hsub : Mt ⊆ (E.filter fun q => q.1 = p.1 ∨ q.2 = p.1) ∪
          (E.filter fun q => q.1 = p.2 ∨ q.2 = p.2) := by
        intro q hq
        simp only [Mt, mem_filter, mem_union] at hq ⊢
        tauto
      have := (card_le_card hsub).trans (card_union_le _ _)
      have h1 := hΔ p.1
      have h2 := hΔ p.2
      have : #Mt ≤ 2 * Δ := by omega
      exact_mod_cast this
    have hA : ∑ q ∈ Mt, cnt ({p.1, p.2} ∪ {q.1, q.2}) ≤ 2 * Δ * c₂ := by
      calc ∑ q ∈ Mt, cnt ({p.1, p.2} ∪ {q.1, q.2}) ≤ ∑ _q ∈ Mt, c₂ := by
            refine sum_le_sum fun q _ => ?_
            rw [← hpair p hp, hcnt]
            simp only
            exact_mod_cast card_le_card fun X hX => by
              rw [mem_filter] at hX ⊢
              exact ⟨hX.1, subset_union_left.trans hX.2⟩
        _ = #Mt * c₂ := by rw [sum_const, nsmul_eq_mul]
        _ ≤ 2 * Δ * c₂ := mul_le_mul_of_nonneg_right hMt hc₂0
    have hB : ∑ q ∈ E.filter (fun q => ¬ (q.1 = p.1 ∨ q.2 = p.1 ∨ q.1 = p.2 ∨ q.2 = p.2)),
        cnt ({p.1, p.2} ∪ {q.1, q.2}) ≤ #E * (c₂ ^ 2 / C) := by
      calc _ ≤ ∑ _q ∈ E.filter (fun q => ¬ (q.1 = p.1 ∨ q.2 = p.1 ∨ q.1 = p.2 ∨ q.2 = p.2)),
            c₂ ^ 2 / C := by
            refine sum_le_sum fun q hq => ?_
            obtain ⟨hqE, hq⟩ := mem_filter.1 hq
            push Not at hq
            have hT4 : #({p.1, p.2} ∪ {q.1, q.2} : Finset W) = 4 := by
              have hpq : Disjoint ({p.1, p.2} : Finset W) {q.1, q.2} := by
                rw [disjoint_left]
                intro x hx hx'
                simp only [mem_insert, mem_singleton] at hx hx'
                rcases hx with rfl | rfl <;> rcases hx' with h | h
                · exact hq.1 h.symm
                · exact hq.2.1 h.symm
                · exact hq.2.2.1 h.symm
                · exact hq.2.2.2 h.symm
              rw [card_union_of_disjoint hpq, card_pair (hE p hp), card_pair (hE q hqE)]
            have h := card_superset_four_le s hs _ {p.1, p.2} hT4 (card_pair (hE p hp))
            have h' : cnt ({p.1, p.2} ∪ {q.1, q.2}) * C ≤ cnt {p.1, p.2} ^ 2 := by
              rw [hcnt, hC]; simp only; exact_mod_cast h
            rw [hpair p hp] at h'
            rw [le_div_iff₀ hC0]
            exact h'
        _ ≤ ∑ _q ∈ E, c₂ ^ 2 / C :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
        _ = #E * (c₂ ^ 2 / C) := by rw [sum_const, nsmul_eq_mul]
    linarith
  have hcardP : (#P : ℝ) = C := by rw [hP, card_powersetCard, card_univ]
  set μ := (s : ℝ) * ((s : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1)) * #E with hμ
  have hμc : μ * C = #E * c₂ := by rw [hμ, hc₂]; field_simp
  have hexp : ∑ X ∈ P, ((pairsIn E X : ℝ) - μ) ^ 2 =
      ∑ X ∈ P, (pairsIn E X : ℝ) ^ 2 - 2 * μ * ∑ X ∈ P, (pairsIn E X : ℝ) + #P * μ ^ 2 := by
    have hX : ∀ X ∈ P, ((pairsIn E X : ℝ) - μ) ^ 2 =
        (pairsIn E X : ℝ) ^ 2 - 2 * μ * (pairsIn E X : ℝ) + μ ^ 2 := fun X _ => by ring
    rw [sum_congr rfl hX, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  rw [hexp, hS1, hS2, hcardP]
  have hS2le : ∑ p ∈ E, ∑ q ∈ E, cnt ({p.1, p.2} ∪ {q.1, q.2}) ≤
      #E * (2 * Δ * c₂ + #E * (c₂ ^ 2 / C)) := by
    calc _ ≤ ∑ _p ∈ E, (2 * Δ * c₂ + #E * (c₂ ^ 2 / C)) := sum_le_sum hrow
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hc₂C : c₂ ≤ C := by
    have hsN : (s : ℝ) ≤ N := by exact_mod_cast hs
    have hss : (s : ℝ) * ((s : ℝ) - 1) ≤ N * ((N : ℝ) - 1) := by
      rcases Nat.eq_zero_or_pos s with h | h
      · simp only [h, Nat.cast_zero, zero_mul]; exact mul_nonneg hNpos.le hN1.le
      · have : (1 : ℝ) ≤ s := by exact_mod_cast h
        exact mul_le_mul hsN (by linarith) (by linarith) hNpos.le
    rw [hc₂, div_le_iff₀ (mul_pos hNpos hN1)]
    exact mul_le_mul_of_nonneg_left hss hC0.le
  have hE0 : (0 : ℝ) ≤ #E := Nat.cast_nonneg _
  have hΔ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have key : #E * (2 * Δ * c₂ + #E * (c₂ ^ 2 / C)) - 2 * μ * (#E * c₂) + C * μ ^ 2 =
      #E * (2 * Δ * c₂) := by
    have hμ' : μ = #E * c₂ / C := by rw [eq_div_iff hC0.ne']; exact hμc
    rw [hμ']
    field_simp
    ring
  have : #E * (2 * Δ * c₂) ≤ C * (2 * Δ * #E) := by
    have : 0 ≤ 2 * Δ * (#E : ℝ) := by positivity
    nlinarith
  linarith

/-- **Chebyshev** for the number of pairs inside a random `s`-subset. -/
theorem probability_pairs_dev_le (s : ℕ) (hN : 2 ≤ Fintype.card W) (hs : s ≤ Fintype.card W)
    (E : Finset (W × W)) (hE : ∀ p ∈ E, p.1 ≠ p.2) (Δ : ℕ)
    (hΔ : ∀ v, #(E.filter fun p => p.1 = v ∨ p.2 = v) ≤ Δ) {t : ℝ} (ht : 0 < t) :
    probability s (fun X : Finset W => t ≤ |(pairsIn E X : ℝ) - (s : ℝ) * ((s : ℝ) - 1) /
        ((Fintype.card W : ℝ) * ((Fintype.card W : ℝ) - 1)) * #E|) ≤
      2 * Δ * #E / t ^ 2 := by
  unfold probability
  set P := (univ : Finset W).powersetCard s
  set μ := (s : ℝ) * ((s : ℝ) - 1) / ((Fintype.card W : ℝ) * ((Fintype.card W : ℝ) - 1)) * #E
  have hC : (0 : ℝ) < ((Fintype.card W).choose s : ℝ) := by exact_mod_cast Nat.choose_pos hs
  have hbad : (#(P.filter fun X => t ≤ |(pairsIn E X : ℝ) - μ|) : ℝ) * t ^ 2 ≤
      ∑ X ∈ P, ((pairsIn E X : ℝ) - μ) ^ 2 := by
    calc (#(P.filter fun X => t ≤ |(pairsIn E X : ℝ) - μ|) : ℝ) * t ^ 2
        = ∑ X ∈ P.filter (fun X => t ≤ |(pairsIn E X : ℝ) - μ|), t ^ 2 := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ X ∈ P.filter (fun X => t ≤ |(pairsIn E X : ℝ) - μ|), ((pairsIn E X : ℝ) - μ) ^ 2 := by
          refine sum_le_sum fun X hX => ?_
          have h := (mem_filter.mp hX).2
          have : t ^ 2 ≤ |(pairsIn E X : ℝ) - μ| ^ 2 := pow_le_pow_left₀ ht.le h 2
          rwa [sq_abs] at this
      _ ≤ ∑ X ∈ P, ((pairsIn E X : ℝ) - μ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun X _ _ => sq_nonneg _
  have hvar := sum_sq_dev_pairs_le s hN hs E hE Δ hΔ
  rw [div_le_div_iff₀ hC (by positivity)]
  calc (#(P.filter fun X => t ≤ |(pairsIn E X : ℝ) - μ|) : ℝ) * t ^ 2
      ≤ ((Fintype.card W).choose s : ℝ) * (2 * Δ * #E) := hbad.trans hvar
    _ = 2 * Δ * #E * ((Fintype.card W).choose s : ℝ) := by ring

end CKLOT
