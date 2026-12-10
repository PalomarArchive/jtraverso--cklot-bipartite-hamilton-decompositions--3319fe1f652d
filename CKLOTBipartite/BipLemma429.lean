/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipHamExtend
public import CKLOTBipartite.BipFramework

/-!
# Lemma 4.2.9: Hamilton cycles through balanced `A₀B₀`-path systems in a pre-framework

If `(F, G, A, A₀, B, B₀)` is a pre-framework ((WF4), (WF5) are what is used) with
`δ(F) ≥ (1/4 + α) n`, `ε + ε' ≤ α/2`, and `Q ⊆ G` is a balanced `A₀B₀`-path system with at most
`α|A|/4` paths, then `F` has a Hamilton cycle containing every path of `Q` as a segment whose other
consecutive pairs are `AB`-edges of `F` (memoir (i), (ii); (iii) is the degree bookkeeping done
where it is used).

`abEdge F A B u v`: `u v` is an edge of `F` between `A` and `B`.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore
open scoped Classical

universe u

/-- An edge of `F` between `A` and `B`. -/
def abEdge {V : Type*} (F : SimpleGraph V) (A B : Finset V) (u v : V) : Prop :=
  F.Adj u v ∧ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))

theorem abEdge.symm {V : Type*} {F : SimpleGraph V} {A B : Finset V} {u v : V}
    (h : abEdge F A B u v) : abEdge F A B v u :=
  ⟨h.1.symm, h.2.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)⟩

/-- Many `F`-neighbours on the other side (proof of Lemma 4.2.9). -/
theorem exists_side_nbrs {V : Type*} [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    [DecidableRel F.Adj] {X X₀ Y Y₀ : Finset V} (hc : (X ∪ X₀)ᶜ = Y ∪ Y₀) {x : V} {c : ℝ}
    (h : c ≤ (F.degree x : ℝ) - neighboursIn F (X ∪ X₀) x - #Y₀) :
    ∃ S ⊆ Y, c ≤ #S ∧ ∀ w ∈ S, F.Adj x w := by
  refine ⟨Y.filter (F.Adj x), filter_subset _ _, ?_, fun w hw => (mem_filter.1 hw).2⟩
  have h1 := degree_eq_add F (X ∪ X₀) x
  rw [hc] at h1
  have h2 := neighboursIn_union_le_card F Y Y₀ x
  have h3 : neighboursIn F Y x = #(Y.filter (F.Adj x)) := by
    unfold neighboursIn
    congr 1
    ext w; simp [SimpleGraph.mem_neighborFinset, and_comm]
  have : (F.degree x : ℝ) ≤ neighboursIn F (X ∪ X₀) x + #(Y.filter (F.Adj x)) + #Y₀ := by
    rw [← h3]; exact_mod_cast (h1.le.trans (by omega))
  linarith

/-- **Lemma 4.2.9.** -/
theorem lemma_4_2_9 (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1 / 2) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (F G : SimpleGraph V)
      [DecidableRel F.Adj] [DecidableRel G.Adj] (ε ε' : ℝ) (K D : ℕ) (A A₀ B B₀ : Finset V)
      (Q : Finset (List V)),
      IsPreFramework F G ε ε' K D A A₀ B B₀ → N₀ ≤ #A → ε + ε' ≤ α / 2 →
      (∀ v, (1 / 4 + α) * (Fintype.card V : ℝ) ≤ F.degree v) →
      IsPathSys G.Adj Q → IsA0B0Sys A A₀ B B₀ Q →
      #(A.filter fun v => ∃ p ∈ Q, v ∈ p) = #(B.filter fun v => ∃ p ∈ Q, v ∈ p) →
      (#Q : ℝ) ≤ α / 4 * #A →
      ∃ T : List V, T.Nodup ∧ (∀ v, v ∈ T) ∧
        CycChain (fun u v => psAdj Q u v ∨ abEdge F A B u v) T ∧
        ∀ p ∈ Q, p <:+: T ∨ p.reverse <:+: T := by
  obtain ⟨N₁, hN₁⟩ := exists_ham_extension.{u} α hα hα1
  refine ⟨N₁, ?_⟩
  intro V _ _ F G _ _ ε ε' K D A A₀ B B₀ Q hW hN hεα hδ hQ hQ0 hbal hQsize
  set n : ℝ := (Fintype.card V : ℝ)
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hAn : 2 * (#A : ℝ) ≤ n := by
    have hd : Disjoint A B := disjoint_of_subset_left subset_union_left
      (disjoint_of_subset_right subset_union_left hW.part.disjoint_AB)
    have : #A + #B ≤ Fintype.card V := by rw [← card_union_of_disjoint hd]; exact card_le_univ _
    have : (#A : ℝ) + #B ≤ n := by show _ ≤ (Fintype.card V : ℝ); exact_mod_cast this
    have : (#A : ℝ) = #B := by exact_mod_cast hW.card_eq
    linarith
  have hsmall := hW.small
  push_cast at hsmall
  have hA0 : (0 : ℝ) ≤ #A₀ := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ #B₀ := Nat.cast_nonneg _
  have hcA : (B ∪ B₀)ᶜ = A ∪ A₀ := by rw [← hW.part.compl_eq, compl_compl]
  have hdA : ∀ v ∈ A, ∃ S ⊆ B, (1 / 2 + α) * #A ≤ #S ∧
      ∀ w ∈ S, (SimpleGraph.fromRel (abEdge F A B)).Adj v w := by
    intro v hv
    obtain ⟨S, hSB, hS, hSw⟩ := exists_side_nbrs F hW.part.compl_eq (x := v)
      (c := (1 / 2 + α) * #A) (by
        have := hδ v
        have := hW.intA v hv
        nlinarith)
    refine ⟨S, hSB, hS, fun w hw => ?_⟩
    rw [SimpleGraph.fromRel_adj]
    refine ⟨fun h => ?_, Or.inl ⟨hSw w hw, Or.inl ⟨hv, hSB hw⟩⟩⟩
    subst h
    exact disjoint_left.1 (disjoint_of_subset_left subset_union_left
      (disjoint_of_subset_right subset_union_left hW.part.disjoint_AB)) hv (hSB hw)
  have hdB : ∀ v ∈ B, ∃ S ⊆ A, (1 / 2 + α) * #A ≤ #S ∧
      ∀ w ∈ S, (SimpleGraph.fromRel (abEdge F A B)).Adj v w := by
    intro v hv
    obtain ⟨S, hSA, hS, hSw⟩ := exists_side_nbrs F hcA (x := v)
      (c := (1 / 2 + α) * #A) (by
        have := hδ v
        have := hW.intB v hv
        nlinarith)
    refine ⟨S, hSA, hS, fun w hw => ?_⟩
    rw [SimpleGraph.fromRel_adj]
    refine ⟨fun h => ?_, Or.inl ⟨hSw w hw, Or.inr ⟨hv, hSA hw⟩⟩⟩
    subst h
    exact disjoint_left.1 (disjoint_of_subset_left subset_union_left
      (disjoint_of_subset_right subset_union_left hW.part.disjoint_AB)) (hSA hw) hv
  obtain ⟨T, h1, h2, h3, h4⟩ := hN₁ (SimpleGraph.fromRel (abEdge F A B)) A A₀ B B₀ Q
    (fun u v => psAdj Q u v) hW.part hN hW.card_eq
    ⟨hQ.len, hQ.nodup, hQ.disj, fun p hp => isChain_psAdj hp⟩ hQ0 (fun u v h => h.symm) hbal hQsize
    hdA hdB
  refine ⟨T, h1, h2, h3.imp fun u v h => ?_, h4⟩
  rcases h with h | h
  · exact Or.inl h
  · rw [SimpleGraph.fromRel_adj] at h
    rcases h.2 with h | h
    · exact Or.inr h
    · exact Or.inr h.symm

end CKLOT
