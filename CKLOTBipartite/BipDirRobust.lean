/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import OverfullWork.RealDirectedRobustHamilton

/-!
# Dense digraphs are robust outexpanders

`isRealRobust_of_minSemidegree`: if every in- and outdegree of a digraph `D` on `n` vertices is
at least `(1/2 + ε) n`, then `D` is a robust `(ν, τ)`-outexpander whenever `ν ≤ τ`, `ν ≤ ε/2` and
`ν (1 + 1/τ) ≤ ε/2`. Double counting `∑_{s ∈ S} d⁺(s) = ∑_v d⁻_S(v)` for `|S| ≤ (1/2 − ε/2) n`;
for larger `S` every vertex has at least `ε n / 2` inneighbours in `S`.

`exists_hamilton_of_minSemidegree`: hence (000032 `exists_hamilton_threshold`) large digraphs of
minimum semidegree `(1/2 + ε) n` have a Hamilton cycle.
-/

@[expose] public section

namespace CKLOT

open OverfullWork.DirectedRobustExpansion Finset
open scoped Classical

universe u

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem sum_outDegree_eq (D : Digraph V) (S : Finset V) :
    ∑ s ∈ S, outDegree D s = ∑ v, inNeighbours D S v := by
  classical
  unfold outDegree inNeighbours
  simp only [card_eq_sum_ones, sum_filter]
  exact sum_comm

theorem inNeighbours_le_card (D : Digraph V) (S : Finset V) (v : V) :
    inNeighbours D S v ≤ #S := by
  unfold inNeighbours; exact card_filter_le _ _

theorem inDegree_le_inNeighbours_add (D : Digraph V) (S : Finset V) (v : V) :
    inDegree D v ≤ inNeighbours D S v + #Sᶜ := by
  classical
  unfold inDegree inNeighbours
  calc #(univ.filter fun u => D.Adj u v)
      ≤ #((S.filter fun u => D.Adj u v) ∪ Sᶜ) := by
        refine card_le_card fun u hu => ?_
        by_cases huS : u ∈ S
        · exact mem_union_left _ (mem_filter.2 ⟨huS, (mem_filter.1 hu).2⟩)
        · exact mem_union_right _ (mem_compl.2 huS)
    _ ≤ _ := card_union_le _ _

/-- Dense digraphs are robust outexpanders. -/
theorem isRealRobust_of_minSemidegree (D : Digraph V) {ε ν τ : ℝ}
    (hτ : 0 < τ) (hν : 0 < ν) (hντ : ν ≤ τ) (hνε : ν ≤ ε / 2) (hνε' : ν * (1 + 1 / τ) ≤ ε / 2)
    (hin : ∀ v, (1 / 2 + ε) * (Fintype.card V : ℝ) ≤ inDegree D v)
    (hout : ∀ v, (1 / 2 + ε) * (Fintype.card V : ℝ) ≤ outDegree D v) : IsRealRobust D ν τ := by
  intro S hlo hhi
  set n : ℝ := (Fintype.card V : ℝ)
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  by_cases hbig : (1 / 2 - ε / 2) * n < (#S : ℝ)
  · have hall : realNeighbourhood D ν S = univ := by
      apply eq_univ_of_forall
      intro v
      unfold realNeighbourhood
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have hc : (#Sᶜ : ℝ) = n - #S := by
        rw [card_compl, Nat.cast_sub (card_le_univ S)]
      have h1 : (inDegree D v : ℝ) ≤ inNeighbours D S v + (n - #S) := by
        rw [← hc]; exact_mod_cast inDegree_le_inNeighbours_add D S v
      have h2 := hin v
      nlinarith
    rw [hall, card_univ]
    have := mul_le_mul_of_nonneg_right hντ hn0
    linarith
  · push_neg at hbig
    rcases eq_or_lt_of_le hn0 with h0 | hnpos0
    · have hS0 : (#S : ℝ) ≤ 0 := by rw [← h0] at hhi; linarith
      have h1 : (0 : ℝ) ≤ (#(realNeighbourhood D ν S) : ℝ) := Nat.cast_nonneg _
      rw [← h0]
      linarith
    have hSpos : 0 < (#S : ℝ) := lt_of_lt_of_le (mul_pos hτ hnpos0) hlo
    set R := realNeighbourhood D ν S
    have hcount : (#S : ℝ) * ((1 / 2 + ε) * n) ≤ (#R : ℝ) * #S + n * (ν * n) := by
      have hsum : ((∑ s ∈ S, outDegree D s : ℕ) : ℝ) = ((∑ v, inNeighbours D S v : ℕ) : ℝ) := by
        rw [sum_outDegree_eq]
      have hlow : (#S : ℝ) * ((1 / 2 + ε) * n) ≤ ((∑ s ∈ S, outDegree D s : ℕ) : ℝ) := by
        push_cast
        rw [mul_comm]
        calc (1 / 2 + ε) * n * (#S : ℝ) = ∑ _s ∈ S, (1 / 2 + ε) * n := by
              rw [sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ s ∈ S, (outDegree D s : ℝ) := sum_le_sum fun s _ => hout s
      have hup : ((∑ v, inNeighbours D S v : ℕ) : ℝ) ≤ (#R : ℝ) * #S + n * (ν * n) := by
        push_cast
        rw [← sum_filter_add_sum_filter_not univ (fun v => v ∈ R)]
        have hA : ∑ v ∈ univ.filter (fun v => v ∈ R), (inNeighbours D S v : ℝ) ≤
            (#R : ℝ) * #S := by
          calc _ ≤ ∑ _v ∈ univ.filter (fun v => v ∈ R), (#S : ℝ) :=
                sum_le_sum fun v _ => by exact_mod_cast inNeighbours_le_card D S v
            _ = _ := by
                rw [sum_const, nsmul_eq_mul, filter_mem_eq_inter, univ_inter]
        have hB : ∑ v ∈ univ.filter (fun v => v ∉ R), (inNeighbours D S v : ℝ) ≤
            n * (ν * n) := by
          calc _ ≤ ∑ _v ∈ univ.filter (fun v => v ∉ R), ν * n := by
                refine sum_le_sum fun v hv => ?_
                have hvR : v ∉ R := (mem_filter.1 hv).2
                simp only [R, realNeighbourhood, mem_filter, mem_univ, true_and, not_le] at hvR
                exact hvR.le
            _ ≤ ∑ _v : V, ν * n :=
                sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
                  mul_nonneg hν.le hn0
            _ = n * (ν * n) := by rw [sum_const, card_univ, nsmul_eq_mul]
        linarith
      linarith
    by_contra hcon
    push_neg at hcon
    have h3 : (#R : ℝ) * #S < ((#S : ℝ) + ν * n) * #S := mul_lt_mul_of_pos_right hcon hSpos
    have h4 : ((#S : ℝ) + ν * n) * #S ≤ ((1 / 2 - ε / 2) * n + ν * n) * #S :=
      mul_le_mul_of_nonneg_right (by linarith) hSpos.le
    have h5 : (#S : ℝ) * (3 * ε / 2 - ν) * n < ν * n * n := by nlinarith
    have h6 : (τ * n) * (3 * ε / 2 - ν) * n ≤ (#S : ℝ) * (3 * ε / 2 - ν) * n := by
      have hpos : 0 ≤ 3 * ε / 2 - ν := by linarith
      have := mul_le_mul_of_nonneg_right hlo hpos
      exact mul_le_mul_of_nonneg_right this hn0
    have h7 : τ * (3 * ε / 2 - ν) < ν := by
      have h8 : (τ * (3 * ε / 2 - ν)) * (n * n) < ν * (n * n) := by nlinarith
      exact lt_of_mul_lt_mul_right h8 (by positivity)
    have h9 : ν * (1 + 1 / τ) * τ = ν * τ + ν := by field_simp
    nlinarith

/-- Large digraphs of minimum semidegree `(1/2 + ε) n` are Hamiltonian. -/
theorem exists_hamilton_of_minSemidegree (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] (D : Digraph V), N ≤ Fintype.card V →
      (∀ v, (1 / 2 + ε) * (Fintype.card V : ℝ) ≤ inDegree D v) →
      (∀ v, (1 / 2 + ε) * (Fintype.card V : ℝ) ≤ outDegree D v) →
      ∃ T : List V, ∃ x : V, T.Nodup ∧ (∀ v, v ∈ T) ∧ T.head? = some x ∧
        (T ++ [x]).IsChain D.Adj := by
  set τ : ℝ := 1 / 32
  set ν : ℝ := min (1 / 32) (ε / 2 / 33)
  have hν : 0 < ν := lt_min (by norm_num) (by positivity)
  have hντ : ν ≤ τ := min_le_left _ _
  obtain ⟨N, hN⟩ := OverfullWork.DirectedAbsorbingLadder.exists_hamilton_threshold.{u} ν τ (1 / 2) hν hντ (by norm_num) (by norm_num)
  refine ⟨N, fun {V} _ D hV hin hout => ?_⟩
  classical
  have hR : IsRealRobust D ν τ := by
    refine isRealRobust_of_minSemidegree D (ε := ε) (by norm_num) hν hντ ?_ ?_ hin hout
    · exact (min_le_right _ _).trans (by linarith)
    · have : ν ≤ ε / 2 / 33 := min_le_right _ _
      have h33 : ν * (1 + 1 / τ) = 33 * ν := by simp only [τ]; ring
      rw [h33]; linarith
  have hn0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  refine hN D hV hR (fun v => le_trans ?_ (hin v)) (fun v => le_trans ?_ (hout v)) <;> nlinarith

end CKLOT
