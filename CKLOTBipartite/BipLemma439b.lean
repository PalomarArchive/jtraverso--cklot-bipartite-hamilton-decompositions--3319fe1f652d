/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipLemma4210

/-!
# Lemma 4.3.9 (b): extending the path systems `Q_i` to edge-disjoint Hamilton cycles

* `ham_ext_F`: Lemma 4.2.9 with hypotheses on `F` only ((WF1), (WF4), (WF5) and `δ(F)`); the
  memoir's pre-framework condition on `G` is not needed for the cycle itself (the `2`-balance of
  `C ∩ G` is the only use of `G`, and in Lemma 4.3.9 it is not needed).
* `lemma_4_3_9b`: the memoir's iteration: `C_{r}` is a Hamilton cycle of `F − (C_0 ∪ … ∪ C_{r−1})`
  containing `Q_r`, whose other edges are `AB`-edges. Since the `Q_i` contain no `AB`-edge and are
  pairwise edge-disjoint, the cycles are pairwise edge-disjoint.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

set_option linter.unusedSectionVars false

universe u

/-- **Lemma 4.2.9**, with hypotheses on `F` only. -/
theorem ham_ext_F (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1 / 2) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (F : SimpleGraph V) [DecidableRel F.Adj]
      (ε ε' : ℝ) (A A₀ B B₀ : Finset V) (R : V → V → Prop) (Q : Finset (List V)),
      IsPart4 A A₀ B B₀ → #A = #B → ((#A₀ + #B₀ : ℕ) : ℝ) ≤ ε * Fintype.card V →
      (∀ v ∈ A, (neighboursIn F (A ∪ A₀) v : ℝ) ≤ ε' * Fintype.card V) →
      (∀ v ∈ B, (neighboursIn F (B ∪ B₀) v : ℝ) ≤ ε' * Fintype.card V) →
      N₀ ≤ #A → ε + ε' ≤ α / 2 →
      (∀ v, (1 / 4 + α) * (Fintype.card V : ℝ) ≤ F.degree v) →
      IsPathSys R Q → IsA0B0Sys A A₀ B B₀ Q →
      #(A.filter fun v => ∃ p ∈ Q, v ∈ p) = #(B.filter fun v => ∃ p ∈ Q, v ∈ p) →
      (#Q : ℝ) ≤ α / 4 * #A →
      ∃ T : List V, T.Nodup ∧ (∀ v, v ∈ T) ∧
        CycChain (fun u v => psAdj Q u v ∨ abEdge F A B u v) T ∧
        ∀ p ∈ Q, p <:+: T ∨ p.reverse <:+: T := by
  obtain ⟨N₁, hN₁⟩ := exists_ham_extension.{u} α hα hα1
  refine ⟨N₁, ?_⟩
  intro V _ _ F _ ε ε' A A₀ B B₀ R Q hpart hcard hsmall hintA hintB hN hεα hδ hQ hQ0 hbal hQsize
  set n : ℝ := (Fintype.card V : ℝ)
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hAn : 2 * (#A : ℝ) ≤ n := by
    have hd : Disjoint A B := disjoint_of_subset_left subset_union_left
      (disjoint_of_subset_right subset_union_left hpart.disjoint_AB)
    have : #A + #B ≤ Fintype.card V := by rw [← card_union_of_disjoint hd]; exact card_le_univ _
    have : (#A : ℝ) + #B ≤ n := by show _ ≤ (Fintype.card V : ℝ); exact_mod_cast this
    have : (#A : ℝ) = #B := by exact_mod_cast hcard
    linarith
  push_cast at hsmall
  have hA0 : (0 : ℝ) ≤ #A₀ := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ #B₀ := Nat.cast_nonneg _
  have hcA : (B ∪ B₀)ᶜ = A ∪ A₀ := by rw [← hpart.compl_eq, compl_compl]
  have hdA : ∀ v ∈ A, ∃ S ⊆ B, (1 / 2 + α) * #A ≤ #S ∧
      ∀ w ∈ S, (SimpleGraph.fromRel (abEdge F A B)).Adj v w := by
    intro v hv
    obtain ⟨S, hSB, hS, hSw⟩ := exists_side_nbrs F hpart.compl_eq (x := v)
      (c := (1 / 2 + α) * #A) (by
        have := hδ v
        have := hintA v hv
        nlinarith)
    refine ⟨S, hSB, hS, fun w hw => ?_⟩
    rw [SimpleGraph.fromRel_adj]
    refine ⟨fun h => ?_, Or.inl ⟨hSw w hw, Or.inl ⟨hv, hSB hw⟩⟩⟩
    subst h
    exact disjoint_left.1 (disjoint_of_subset_left subset_union_left
      (disjoint_of_subset_right subset_union_left hpart.disjoint_AB)) hv (hSB hw)
  have hdB : ∀ v ∈ B, ∃ S ⊆ A, (1 / 2 + α) * #A ≤ #S ∧
      ∀ w ∈ S, (SimpleGraph.fromRel (abEdge F A B)).Adj v w := by
    intro v hv
    obtain ⟨S, hSA, hS, hSw⟩ := exists_side_nbrs F hcA (x := v)
      (c := (1 / 2 + α) * #A) (by
        have := hδ v
        have := hintB v hv
        nlinarith)
    refine ⟨S, hSA, hS, fun w hw => ?_⟩
    rw [SimpleGraph.fromRel_adj]
    refine ⟨fun h => ?_, Or.inl ⟨hSw w hw, Or.inr ⟨hv, hSA hw⟩⟩⟩
    subst h
    exact disjoint_left.1 (disjoint_of_subset_left subset_union_left
      (disjoint_of_subset_right subset_union_left hpart.disjoint_AB)) (hSA hw) hv
  obtain ⟨T, h1, h2, h3, h4⟩ := hN₁ (SimpleGraph.fromRel (abEdge F A B)) A A₀ B B₀ Q
    (fun u v => psAdj Q u v) hpart hN hcard
    ⟨hQ.len, hQ.nodup, hQ.disj, fun p hp => isChain_psAdj hp⟩ hQ0 (fun u v h => h.symm) hbal hQsize
    hdA hdB
  refine ⟨T, h1, h2, h3.imp fun u v h => ?_, h4⟩
  rcases h with h | h
  · exact Or.inl h
  · rw [SimpleGraph.fromRel_adj] at h
    rcases h.2 with h | h
    · exact Or.inr h
    · exact Or.inr h.symm

/-- **Lemma 4.3.9 (b).** Edge-disjoint Hamilton cycles `T 0, …, T (k − 1)` of `F` with
`Q i ⊆ T i` and all other edges of `T i` `AB`-edges of `F`. -/
theorem lemma_4_3_9b (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1 / 2) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (F : SimpleGraph V) [DecidableRel F.Adj]
      (ε ε' : ℝ) (A A₀ B B₀ : Finset V) (R : V → V → Prop) (k : ℕ) (Q : ℕ → Finset (List V)),
      IsPart4 A A₀ B B₀ → #A = #B → ((#A₀ + #B₀ : ℕ) : ℝ) ≤ ε * Fintype.card V →
      (∀ v ∈ A, (neighboursIn F (A ∪ A₀) v : ℝ) ≤ ε' * Fintype.card V) →
      (∀ v ∈ B, (neighboursIn F (B ∪ B₀) v : ℝ) ≤ ε' * Fintype.card V) →
      N₀ ≤ #A → ε + ε' ≤ α / 2 →
      (∀ v, (1 / 4 + α) * (Fintype.card V : ℝ) + 2 * k ≤ F.degree v) →
      (∀ i < k, IsPathSys R (Q i) ∧ IsA0B0Sys A A₀ B B₀ (Q i) ∧
        IsBalanced (psGraph (Q i)) 2 A A₀ B B₀ ∧ (#(Q i) : ℝ) ≤ α / 4 * #A) →
      (∀ i < k, ∀ j < k, i ≠ j → ∀ u v, psAdj (Q i) u v → ¬ psAdj (Q j) u v) →
      (∀ i < k, ∀ u v, psAdj (Q i) u v → ¬ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))) →
      ∃ T : ℕ → List V,
        (∀ i < k, (T i).Nodup ∧ (∀ v, v ∈ T i) ∧
          CycChain (fun u v => psAdj (Q i) u v ∨ abEdge F A B u v) (T i) ∧
          ∀ p ∈ Q i, p <:+: T i ∨ p.reverse <:+: T i) ∧
        (∀ i < k, ∀ j < k, i ≠ j → ∀ u v, CycAdj (T i) u v → ¬ CycAdj (T j) u v) := by
  obtain ⟨N₁, hN₁⟩ := ham_ext_F.{u} α hα hα1
  refine ⟨N₁, ?_⟩
  intro V _ _ F _ ε ε' A A₀ B B₀ R k Q hpart hcard hsmall hintA hintB hN hεα hδ hQ hdisj hnoAB
  set n : ℝ := (Fintype.card V : ℝ)
  have hT1of : ∀ T : ℕ → List V, ∀ j, Inv4210 F A B Q T j → ∀ u v, CycAdj (T j) u v →
      psAdj (Q j) u v ∨ abEdge F A B u v := by
    intro T j hj u v h
    rcases hj.cycAdj h with h | h
    · exact Or.inl h
    · exact Or.inr (abEdge_mono (delCyc_le F T j) h)
  have hfam : ∀ r ≤ k, ∃ T : ℕ → List V, ∀ i < r, Inv4210 F A B Q T i := by
    intro r
    induction r with
    | zero => intro _; exact ⟨fun _ => [], fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ r ih =>
      intro hr
      obtain ⟨T, hT⟩ := ih (by omega)
      have hrk : r < k := by omega
      have hδr : ∀ v, (1 / 4 + α) * n ≤ (delCyc F T r).degree v := by
        intro v
        have h1 := degree_delCyc_ge F (T := T) (r := r) (fun j hj => (hT j hj).1) v
        have h2 : (F.degree v : ℝ) ≤ (delCyc F T r).degree v + 2 * r := by exact_mod_cast h1
        have h3 : (r : ℝ) ≤ k := by exact_mod_cast hrk.le
        have := hδ v
        linarith
      obtain ⟨hQr, hQ0, hbal, hsz⟩ := hQ r hrk
      have hbalQ := (isBalanced_psGraph_iff hpart hQr hQ0 hcard).1 hbal
      obtain ⟨C, hC1, hC2, hC3, hC4⟩ := hN₁ (delCyc F T r) ε ε' A A₀ B B₀ R (Q r) hpart hcard
        hsmall
        (fun v hv => (Nat.cast_le.2 (neighboursIn_mono_graph (delCyc_le F T r) _ v)).trans
          (hintA v hv))
        (fun v hv => (Nat.cast_le.2 (neighboursIn_mono_graph (delCyc_le F T r) _ v)).trans
          (hintB v hv))
        hN hεα hδr hQr hQ0 hbalQ hsz
      refine ⟨fun j => if j = r then C else T j, fun i hi => ?_⟩
      have hTT : ∀ j < r, (fun j => if j = r then C else T j) j = T j := fun j hj => by
        simp only; rw [if_neg (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact (hT i hi).congr fun j hj => hTT j (by omega)
      · have hCi : (fun j => if j = i then C else T j) i = C := by simp
        unfold Inv4210
        rw [hCi, delCyc_congr F hTT]
        exact ⟨hC1, hC2, hC3, hC4⟩
  obtain ⟨T, hT⟩ := hfam k le_rfl
  refine ⟨T, fun i hi => ⟨(hT i hi).1, (hT i hi).2.1, ?_, (hT i hi).2.2.2⟩, ?_⟩
  · exact List.IsChain.imp (fun u v h => h.imp id fun h => abEdge_mono (delCyc_le F T i) h)
      (hT i hi).2.2.1
  · have hlt : ∀ i < k, ∀ j < k, i < j → ∀ u v, CycAdj (T i) u v → CycAdj (T j) u v → False := by
      intro i hi j hj hij u v h1 h2
      rcases (hT j hj).cycAdj h2 with h2 | h2
      · rcases hT1of T i (hT i hi) u v h1 with h1 | ⟨-, hab⟩
        · exact hdisj i hi j hj (by omega) u v h1 h2
        · exact hnoAB j hj u v h2 hab
      · exact h2.1.2 ⟨i, hij, h1⟩
    intro i hi j hj hij u v h1 h2
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact hlt i hi j hj h u v h1 h2
    · exact hlt j hj i hi h u v h2 h1

end CKLOT
