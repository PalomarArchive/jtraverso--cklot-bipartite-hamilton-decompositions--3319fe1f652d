/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipLemma427
public import CKLOTBipartite.BipLemma429

/-!
# Lemma 4.2.10: Hamilton cycles covering `G[A₀, B₀]`

`delCyc G T r`: `G` without the edges of the cyclic lists `T 0, …, T (r-1)`.

* `isBalanced_delCyc`: if the cycles `T j` (`j < r`) contain the balanced `A₀B₀`-path systems
  `Q j ⊆ G` (pairwise edge-disjoint) and all their other edges are `AB`-edges, then removing them
  from a `D`-balanced `G` leaves a `(D − 2r)`-balanced graph (memoir: `G ∩ Hᵣ` is
  `2r`-balanced, Proposition 4.2.3);
* `degree_delCyc_ge`: removing `r` cycles lowers degrees by at most `2r`;
* `lemma_4_2_10`: the cycles `C₀, …, C_{r*-1}` (`r* = a + b`) of the memoir, built one at a
  time by Lemma 4.2.9 in `(F − Hᵣ, G − Hᵣ)`.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

set_option linter.unusedSectionVars false

universe u

variable {V : Type*} [DecidableEq V]

theorem cycAdj_of_pair_infix {T : List V} {u v : V} (h : [u, v] <:+: T) : CycAdj T u v :=
  rel_of_pair_infix (cycChain_cycAdj T) (h.trans (List.infix_append [] T (T.take 1)))

theorem cycAdj_of_psAdj {Q : Finset (List V)} {T : List V}
    (hQT : ∀ p ∈ Q, p <:+: T ∨ p.reverse <:+: T) {u v : V} (h : psAdj Q u v) :
    CycAdj T u v := by
  have key : ∀ a b, ∀ p ∈ Q, [a, b] <:+: p → CycAdj T a b := by
    intro a b p hp hab
    rcases hQT p hp with h | h
    · exact cycAdj_of_pair_infix (hab.trans h)
    · have : [b, a] <:+: p.reverse := by rw [← List.reverse_infix]; simpa using hab
      exact (cycAdj_of_pair_infix (this.trans h)).symm
  obtain ⟨p, hp, h | h⟩ := h
  · exact key u v p hp h
  · exact (key v u p hp h).symm

/-- `G` without the edges of the cyclic lists `T 0, …, T (r - 1)`. -/
def delCyc (G : SimpleGraph V) (T : ℕ → List V) (r : ℕ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬ ∃ j < r, CycAdj (T j) u v
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun ⟨j, hj, h'⟩ => h.2 ⟨j, hj, h'.symm⟩⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

noncomputable instance (G : SimpleGraph V) (T : ℕ → List V) (r : ℕ) :
    DecidableRel (delCyc G T r).Adj := Classical.decRel _

theorem delCyc_le (G : SimpleGraph V) (T : ℕ → List V) (r : ℕ) : delCyc G T r ≤ G :=
  fun _ _ h => h.1

theorem delCyc_mono {G G' : SimpleGraph V} (h : G ≤ G') (T : ℕ → List V) (r : ℕ) :
    delCyc G T r ≤ delCyc G' T r :=
  fun _ _ hh => ⟨h hh.1, hh.2⟩

theorem delCyc_congr (G : SimpleGraph V) {T T' : ℕ → List V} {r : ℕ}
    (hT : ∀ j < r, T' j = T j) : delCyc G T' r = delCyc G T r := by
  ext u v
  simp only [delCyc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun ⟨j, hj, h⟩ => h2 ⟨j, hj, (hT j hj) ▸ h⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun ⟨j, hj, h⟩ => h2 ⟨j, hj, (hT j hj) ▸ h⟩⟩

section Fin

variable [Fintype V]

/-- Removing `r` cycles lowers every degree by at most `2r`. -/
theorem degree_delCyc_ge (G : SimpleGraph V) [DecidableRel G.Adj] {T : ℕ → List V} {r : ℕ}
    (hT : ∀ j < r, (T j).Nodup) (v : V) :
    G.degree v ≤ (delCyc G T r).degree v + 2 * r := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  set N := (range r).biUnion fun j => (cycGraph (T j)).neighborFinset v
  have hN : #N ≤ 2 * r := by
    refine card_biUnion_le.trans ?_
    calc ∑ j ∈ range r, #((cycGraph (T j)).neighborFinset v) ≤ ∑ _j ∈ range r, 2 := by
          refine sum_le_sum fun j hj => ?_
          rw [SimpleGraph.card_neighborFinset_eq_degree]
          exact degree_cycGraph_le (hT j (mem_range.1 hj)) v
      _ = 2 * r := by rw [sum_const, card_range, smul_eq_mul, mul_comm]
  have hsub : G.neighborFinset v ⊆ (delCyc G T r).neighborFinset v ∪ N := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    by_cases h : ∃ j < r, CycAdj (T j) v w
    · obtain ⟨j, hj, h⟩ := h
      refine mem_union_right _ (mem_biUnion.2 ⟨j, mem_range.2 hj, ?_⟩)
      rw [SimpleGraph.mem_neighborFinset, cycGraph_adj]
      exact ⟨hw.ne, h⟩
    · exact mem_union_left _ ((SimpleGraph.mem_neighborFinset _ _ _).2 ⟨hw, h⟩)
  have := (card_le_card hsub).trans (card_union_le _ _)
  omega

theorem delCyc_degree_le (G : SimpleGraph V) [DecidableRel G.Adj] (T : ℕ → List V) (r : ℕ)
    (v : V) : (delCyc G T r).degree v ≤ G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  exact card_le_card fun w hw => by
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢; exact hw.1

end Fin

/-! ### Balance after removing the cycles -/

section Bal

variable [Fintype V] {G F : SimpleGraph V} [DecidableRel G.Adj] {A A₀ B B₀ : Finset V} {r : ℕ}
  {Q : ℕ → Finset (List V)} {T : ℕ → List V}

theorem card_pairs_delCyc (X : Finset V) (hQ : ∀ j < r, IsPathSys G.Adj (Q j))
    (hdisj : ∀ i < r, ∀ j < r, i ≠ j → ∀ u v, psAdj (Q i) u v → ¬ psAdj (Q j) u v)
    (hT1 : ∀ j < r, ∀ u v, CycAdj (T j) u v → psAdj (Q j) u v ∨ abEdge F A B u v)
    (hT2 : ∀ j < r, ∀ u v, psAdj (Q j) u v → CycAdj (T j) u v)
    (hcross : ∀ u v, u ∈ X → v ∈ X → ¬ abEdge F A B u v) :
    #(pairs (delCyc G T r) X X) + ∑ j ∈ range r, #(pairs (psGraph (Q j)) X X) =
      #(pairs G X X) := by
  set S := (range r).biUnion fun j => pairs (psGraph (Q j)) X X with hSdef
  have hS : #S = ∑ j ∈ range r, #(pairs (psGraph (Q j)) X X) := by
    rw [card_biUnion]
    intro i hi j hj hij
    rw [Function.onFun, disjoint_left]
    intro p h1 h2
    rw [mem_pairs, psGraph_adj_of_nodup (hQ i (mem_range.1 hi))] at h1
    rw [mem_pairs, psGraph_adj_of_nodup (hQ j (mem_range.1 hj))] at h2
    exact hdisj i (mem_range.1 hi) j (mem_range.1 hj) hij _ _ h1.2.2 h2.2.2
  have hsplit : pairs G X X = pairs (delCyc G T r) X X ∪ S := by
    ext p
    rw [mem_union, mem_pairs, mem_pairs, hSdef, mem_biUnion]
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases hc : ∃ j < r, CycAdj (T j) p.1 p.2
      · obtain ⟨j, hj, hc⟩ := hc
        rcases hT1 j hj _ _ hc with h | h
        · refine Or.inr ⟨j, mem_range.2 hj, ?_⟩
          rw [mem_pairs, psGraph_adj_of_nodup (hQ j hj)]
          exact ⟨h1, h2, h⟩
        · exact absurd h (hcross _ _ h1 h2)
      · exact Or.inl ⟨h1, h2, h3, hc⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨j, hj, h⟩)
      · exact ⟨h1, h2, h3.1⟩
      · rw [mem_pairs] at h
        exact ⟨h.1, h.2.1, psGraph_le (hQ j (mem_range.1 hj)) (fun _ _ h => h) h.2.2⟩
  have hd : Disjoint (pairs (delCyc G T r) X X) S := by
    rw [disjoint_left]
    intro p h1 h2
    rw [mem_pairs] at h1
    rw [hSdef, mem_biUnion] at h2
    obtain ⟨j, hj, h2⟩ := h2
    rw [mem_pairs, psGraph_adj_of_nodup (hQ j (mem_range.1 hj))] at h2
    exact h1.2.2.2 ⟨j, mem_range.1 hj, hT2 j (mem_range.1 hj) _ _ h2.2.2⟩
  rw [← hS, ← card_union_of_disjoint hd, ← hsplit]

theorem degree_delCyc_of_noAB (hQ : ∀ j < r, IsPathSys G.Adj (Q j))
    (hdisj : ∀ i < r, ∀ j < r, i ≠ j → ∀ u v, psAdj (Q i) u v → ¬ psAdj (Q j) u v)
    (hT1 : ∀ j < r, ∀ u v, CycAdj (T j) u v → psAdj (Q j) u v ∨ abEdge F A B u v)
    (hT2 : ∀ j < r, ∀ u v, psAdj (Q j) u v → CycAdj (T j) u v) {v : V}
    (hv : ∀ w, ¬ abEdge F A B v w) (hdeg : ∀ j < r, (psGraph (Q j)).degree v = 2) :
    (delCyc G T r).degree v + 2 * r = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  set N := (range r).biUnion fun j => (psGraph (Q j)).neighborFinset v with hNdef
  have hN : #N = 2 * r := by
    rw [hNdef, card_biUnion]
    · rw [sum_congr rfl fun j hj => by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg j (mem_range.1 hj)]]
      rw [sum_const, card_range, smul_eq_mul, mul_comm]
    · intro i hi j hj hij
      rw [Function.onFun, disjoint_left]
      intro w h1 h2
      rw [SimpleGraph.mem_neighborFinset, psGraph_adj_of_nodup (hQ i (mem_range.1 hi))] at h1
      rw [SimpleGraph.mem_neighborFinset, psGraph_adj_of_nodup (hQ j (mem_range.1 hj))] at h2
      exact hdisj i (mem_range.1 hi) j (mem_range.1 hj) hij _ _ h1 h2
  have hsplit : G.neighborFinset v = (delCyc G T r).neighborFinset v ∪ N := by
    ext w
    rw [mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset, hNdef,
      mem_biUnion]
    constructor
    · intro h
      by_cases hc : ∃ j < r, CycAdj (T j) v w
      · obtain ⟨j, hj, hc⟩ := hc
        rcases hT1 j hj _ _ hc with h' | h'
        · refine Or.inr ⟨j, mem_range.2 hj, ?_⟩
          rw [SimpleGraph.mem_neighborFinset, psGraph_adj_of_nodup (hQ j hj)]
          exact h'
        · exact absurd h' (hv w)
      · exact Or.inl ⟨h, hc⟩
    · rintro (h | ⟨j, hj, h⟩)
      · exact h.1
      · rw [SimpleGraph.mem_neighborFinset] at h
        exact psGraph_le (hQ j (mem_range.1 hj)) (fun _ _ h => h) h
  have hd : Disjoint ((delCyc G T r).neighborFinset v) N := by
    rw [disjoint_left]
    intro w h1 h2
    rw [SimpleGraph.mem_neighborFinset] at h1
    rw [hNdef, mem_biUnion] at h2
    obtain ⟨j, hj, h2⟩ := h2
    rw [SimpleGraph.mem_neighborFinset, psGraph_adj_of_nodup (hQ j (mem_range.1 hj))] at h2
    exact h1.2 ⟨j, mem_range.1 hj, hT2 j (mem_range.1 hj) _ _ h2⟩
  rw [hsplit, card_union_of_disjoint hd, hN]

/-- Removing cycles through balanced `A₀B₀`-path systems keeps balancedness. -/
theorem isBalanced_delCyc {D : ℕ} (hpart : IsPart4 A A₀ B B₀) (hG : IsBalanced G D A A₀ B B₀)
    (h2r : 2 * r ≤ D)
    (hQ : ∀ j < r, IsPathSys G.Adj (Q j) ∧ IsA0B0Sys A A₀ B B₀ (Q j) ∧
      IsBalanced (psGraph (Q j)) 2 A A₀ B B₀)
    (hdisj : ∀ i < r, ∀ j < r, i ≠ j → ∀ u v, psAdj (Q i) u v → ¬ psAdj (Q j) u v)
    (hT1 : ∀ j < r, ∀ u v, CycAdj (T j) u v → psAdj (Q j) u v ∨ abEdge F A B u v)
    (hT2 : ∀ j < r, ∀ u v, psAdj (Q j) u v → CycAdj (T j) u v) :
    IsBalanced (delCyc G T r) (D - 2 * r) A A₀ B B₀ := by
  have hQ1 : ∀ j < r, IsPathSys G.Adj (Q j) := fun j hj => (hQ j hj).1
  have hcA : ∀ u v, u ∈ A ∪ A₀ → v ∈ A ∪ A₀ → ¬ abEdge F A B u v := by
    rintro u v hu hv ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
    · have := pidx_X hpart hv; have := pidx_B hpart h; omega
    · have := pidx_X hpart hu; have := pidx_B hpart h; omega
  have hcB : ∀ u v, u ∈ B ∪ B₀ → v ∈ B ∪ B₀ → ¬ abEdge F A B u v := by
    rintro u v hu hv ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩
    · have := pidx_Y hpart hu; have := pidx_A hpart h; omega
    · have := pidx_Y hpart hv; have := pidx_A hpart h; omega
  refine ⟨?_, fun v hv => ?_⟩
  · have eA := card_pairs_delCyc (A ∪ A₀) hQ1 hdisj hT1 hT2 hcA
    have eB := card_pairs_delCyc (B ∪ B₀) hQ1 hdisj hT1 hT2 hcB
    have eG := hG.b1
    have hj : ∀ j ∈ range r, ((#(pairs (psGraph (Q j)) (A ∪ A₀) (A ∪ A₀)) : ℤ) -
        #(pairs (psGraph (Q j)) (B ∪ B₀) (B ∪ B₀))) = ((#(A ∪ A₀) : ℤ) - #(B ∪ B₀)) * 2 := by
      intro j hj
      have := (hQ j (mem_range.1 hj)).2.2.b1
      push_cast at this
      exact this
    have eS : (∑ j ∈ range r, ((#(pairs (psGraph (Q j)) (A ∪ A₀) (A ∪ A₀)) : ℤ) -
        #(pairs (psGraph (Q j)) (B ∪ B₀) (B ∪ B₀)))) =
        r * (((#(A ∪ A₀) : ℤ) - #(B ∪ B₀)) * 2) := by
      rw [sum_congr rfl hj, sum_const, card_range, nsmul_eq_mul]
    rw [sum_sub_distrib] at eS
    have eA' : (#(pairs (delCyc G T r) (A ∪ A₀) (A ∪ A₀)) : ℤ) +
        (∑ j ∈ range r, (#(pairs (psGraph (Q j)) (A ∪ A₀) (A ∪ A₀)) : ℤ)) =
        #(pairs G (A ∪ A₀) (A ∪ A₀)) := by exact_mod_cast eA
    have eB' : (#(pairs (delCyc G T r) (B ∪ B₀) (B ∪ B₀)) : ℤ) +
        (∑ j ∈ range r, (#(pairs (psGraph (Q j)) (B ∪ B₀) (B ∪ B₀)) : ℤ)) =
        #(pairs G (B ∪ B₀) (B ∪ B₀)) := by exact_mod_cast eB
    push_cast [Nat.cast_sub h2r]
    linear_combination eA' - eB' + eG - eS
  · have hvW := pidx_W hpart hv
    have hnab : ∀ w, ¬ abEdge F A B v w := by
      rintro w ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩
      · have := pidx_A hpart h; omega
      · have := pidx_B hpart h; omega
    have := degree_delCyc_of_noAB hQ1 hdisj hT1 hT2 hnab
      (fun j hj => (hQ j hj).2.2.b2 v hv)
    rw [hG.b2 v hv] at this
    omega

end Bal

/-! ### Lemma 4.2.10 -/

/-- The invariant of the inductive construction: `T i` is a Hamilton cycle through the paths of
`Q i` whose other edges are `AB`-edges of `F` avoiding the earlier cycles. -/
def Inv4210 (F : SimpleGraph V) (A B : Finset V) (Q : ℕ → Finset (List V)) (T : ℕ → List V)
    (i : ℕ) : Prop :=
  (T i).Nodup ∧ (∀ v, v ∈ T i) ∧
    CycChain (fun u v => psAdj (Q i) u v ∨ abEdge (delCyc F T i) A B u v) (T i) ∧
    ∀ p ∈ Q i, p <:+: T i ∨ p.reverse <:+: T i

theorem Inv4210.congr {F : SimpleGraph V} {A B : Finset V} {Q : ℕ → Finset (List V)}
    {T T' : ℕ → List V} {i : ℕ} (h : Inv4210 F A B Q T i) (hT : ∀ j ≤ i, T' j = T j) :
    Inv4210 F A B Q T' i := by
  unfold Inv4210 at *
  rw [hT i le_rfl, delCyc_congr F (fun j hj => hT j hj.le)]
  exact h

theorem Inv4210.cycAdj {F : SimpleGraph V} {A B : Finset V} {Q : ℕ → Finset (List V)}
    {T : ℕ → List V} {i : ℕ} (h : Inv4210 F A B Q T i) {u v : V} (huv : CycAdj (T i) u v) :
    psAdj (Q i) u v ∨ abEdge (delCyc F T i) A B u v :=
  h.2.2.1.cycAdj_le (fun a b h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)) huv

theorem abEdge_mono {F F' : SimpleGraph V} (hF : F ≤ F') {A B : Finset V} {u v : V}
    (h : abEdge F A B u v) : abEdge F' A B u v := ⟨hF h.1, h.2⟩

/-- **Lemma 4.2.10.** For `r* = a + b` (`≤ εn` by (WF4)) there are edge-disjoint Hamilton
cycles `T 0, …, T (r* - 1)` of `F` covering `G[A₀, B₀]` such that `G` minus their edges is
`(D − 2r*)`-balanced. -/
theorem lemma_4_2_10 (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (F G : SimpleGraph V)
      [DecidableRel F.Adj] [DecidableRel G.Adj] (ε ε' : ℝ) (K D : ℕ) (A A₀ B B₀ : Finset V),
      IsWeakFramework F G ε ε' K D A A₀ B B₀ → #B₀ ≤ #A₀ → N₀ ≤ #A →
      14 * (#A₀ + #B₀) ≤ D → 2 * ε' * Fintype.card V ≤ D → ε + ε' ≤ α / 4 →
      24 * ((#A₀ + #B₀ : ℕ) : ℝ) ≤ α * #A →
      (∀ v, (1 / 4 + α) * (Fintype.card V : ℝ) ≤ F.degree v) →
      ∃ T : ℕ → List V,
        (∀ i < #A₀ + #B₀, (T i).Nodup ∧ (∀ v, v ∈ T i) ∧ CycChain F.Adj (T i)) ∧
        (∀ i < #A₀ + #B₀, ∀ j < #A₀ + #B₀, i ≠ j → ∀ u v, CycAdj (T i) u v →
          ¬ CycAdj (T j) u v) ∧
        (∀ x ∈ A₀, ∀ y ∈ B₀, G.Adj x y → ∃ i < #A₀ + #B₀, CycAdj (T i) x y) ∧
        IsBalanced (delCyc G T (#A₀ + #B₀)) (D - 2 * (#A₀ + #B₀)) A A₀ B B₀ := by
  obtain ⟨N₁, hN₁⟩ := lemma_4_2_9.{u} (α / 2) (by linarith) (by linarith)
  refine ⟨N₁, ?_⟩
  intro V _ _ F G _ _ ε ε' K D A A₀ B B₀ hW hba hN hD hD' hεα hR hδ
  have hP := hW.part
  obtain ⟨Q, hQ, hcov, hdisj, hnoAB⟩ := lemma_4_2_7 hW hba hD hD'
  set R := #A₀ + #B₀ with hRdef
  set n : ℝ := (Fintype.card V : ℝ)
  have hAn : (#A : ℝ) ≤ n := by
    show (#A : ℝ) ≤ (Fintype.card V : ℝ); exact_mod_cast card_le_univ A
  have hRn : 4 * (R : ℝ) ≤ α * n := by
    have : α * #A ≤ α * n := mul_le_mul_of_nonneg_left hAn hα.le
    have : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    nlinarith
  have hT1of : ∀ T : ℕ → List V, ∀ j, Inv4210 F A B Q T j → ∀ u v, CycAdj (T j) u v →
      psAdj (Q j) u v ∨ abEdge F A B u v := by
    intro T j hj u v h
    rcases hj.cycAdj h with h | h
    · exact Or.inl h
    · exact Or.inr (abEdge_mono (delCyc_le F T j) h)
  have hT2of : ∀ T : ℕ → List V, ∀ j, Inv4210 F A B Q T j → ∀ u v, psAdj (Q j) u v →
      CycAdj (T j) u v := fun T j hj u v h => cycAdj_of_psAdj hj.2.2.2 h
  -- the inductive construction
  have hfam : ∀ r ≤ R, ∃ T : ℕ → List V, ∀ i < r, Inv4210 F A B Q T i := by
    intro r
    induction r with
    | zero => intro _; exact ⟨fun _ => [], fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ r ih =>
      intro hr
      obtain ⟨T, hT⟩ := ih (by omega)
      have hrR : r < R := by omega
      -- the pre-framework `(F - Hᵣ, G - Hᵣ)`
      have hbal := isBalanced_delCyc (T := T) (F := F) (Q := Q) hP hW.bal (r := r) (by omega)
        (fun j hj => ⟨(hQ j (by omega)).1, (hQ j (by omega)).2.1, (hQ j (by omega)).2.2.1⟩)
        (fun i hi j hj hij => hdisj i (by omega) j (by omega) hij)
        (fun j hj => hT1of T j (hT j hj)) (fun j hj => hT2of T j (hT j hj))
      have hPF : IsPreFramework (delCyc F T r) (delCyc G T r) ε ε' K (D - 2 * r) A A₀ B B₀ := by
        refine ⟨hP, delCyc_mono hW.le T r, hbal, ?_, ?_, hW.card_eq, hW.dvd, hW.small, ?_, ?_⟩
        · exact (Nat.cast_le.2 (card_le_card (pairs_mono (delCyc_le G T r) _ _))).trans hW.eA
        · exact (Nat.cast_le.2 (card_le_card (pairs_mono (delCyc_le G T r) _ _))).trans hW.eB
        · intro v hv
          exact (Nat.cast_le.2 (neighboursIn_mono_graph (delCyc_le F T r) _ v)).trans (hW.intA v hv)
        · intro v hv
          exact (Nat.cast_le.2 (neighboursIn_mono_graph (delCyc_le F T r) _ v)).trans (hW.intB v hv)
      have hδr : ∀ v, (1 / 4 + α / 2) * n ≤ (delCyc F T r).degree v := by
        intro v
        have h1 := degree_delCyc_ge F (T := T) (r := r) (fun j hj => (hT j hj).1) v
        have h2 : (F.degree v : ℝ) ≤ (delCyc F T r).degree v + 2 * r := by exact_mod_cast h1
        have h3 : (r : ℝ) ≤ R := by exact_mod_cast hrR.le
        have := hδ v
        nlinarith
      -- `Q r` lies in `G - Hᵣ`
      have hQr : IsPathSys (delCyc G T r).Adj (Q r) := by
        have h0 := (hQ r hrR).1
        refine ⟨h0.len, h0.nodup, h0.disj, fun p hp => (isChain_psAdj hp).imp fun u v h => ?_⟩
        refine ⟨psGraph_le h0 (fun _ _ h => h) ((psGraph_adj_of_nodup h0).2 h), ?_⟩
        rintro ⟨j, hj, hc⟩
        rcases hT1of T j (hT j hj) u v hc with h' | ⟨-, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
        · exact hdisj r hrR j (by omega) (by omega) u v h h'
        · exact hnoAB r hrR u v h hu hv
        · exact hnoAB r hrR v u h.symm hv hu
      have hbalQ := (isBalanced_psGraph_iff hP hQr (hQ r hrR).2.1 hW.card_eq).1
        (hQ r hrR).2.2.1
      have hQsize : (#(Q r) : ℝ) ≤ α / 2 / 4 * #A := by
        have : ((#(Q r) : ℕ) : ℝ) ≤ ((3 * R : ℕ) : ℝ) := by exact_mod_cast (hQ r hrR).2.2.2
        push_cast at this
        linarith
      obtain ⟨C, hC1, hC2, hC3, hC4⟩ := hN₁ (delCyc F T r) (delCyc G T r) ε ε' K (D - 2 * r)
        A A₀ B B₀ (Q r) hPF hN (by linarith) hδr hQr (hQ r hrR).2.1 hbalQ hQsize
      refine ⟨fun j => if j = r then C else T j, fun i hi => ?_⟩
      have hTT : ∀ j < r, (fun j => if j = r then C else T j) j = T j := fun j hj => by
        simp only; rw [if_neg (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact (hT i hi).congr fun j hj => hTT j (by omega)
      · have hCi : (fun j => if j = i then C else T j) i = C := by simp
        unfold Inv4210
        rw [hCi, delCyc_congr F hTT]
        exact ⟨hC1, hC2, hC3, hC4⟩
  obtain ⟨T, hT⟩ := hfam R le_rfl
  refine ⟨T, fun i hi => ⟨(hT i hi).1, (hT i hi).2.1, ?_⟩, ?_, ?_, ?_⟩
  · refine List.IsChain.imp (fun u v h => ?_) (hT i hi).2.2.1
    · rcases h with h | h
      · exact hW.le (psGraph_le (hQ i hi).1 (fun _ _ h => h) ((psGraph_adj_of_nodup (hQ i hi).1).2 h))
      · exact (delCyc_le F T i) h.1
  · -- edge-disjointness
    have hlt : ∀ i < R, ∀ j < R, i < j → ∀ u v, CycAdj (T i) u v → CycAdj (T j) u v → False := by
      intro i hi j hj hij u v h1 h2
      rcases (hT j hj).cycAdj h2 with h2 | h2
      · rcases hT1of T i (hT i hi) u v h1 with h1 | ⟨-, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
        · exact hdisj i hi j hj (by omega) u v h1 h2
        · exact hnoAB j hj u v h2 hu hv
        · exact hnoAB j hj v u h2.symm hv hu
      · exact h2.1.2 ⟨i, hij, h1⟩
    intro i hi j hj hij u v h1 h2
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact hlt i hi j hj h u v h1 h2
    · exact hlt j hj i hi h u v h2 h1
  · intro x hx y hy hxy
    obtain ⟨i, hi, h⟩ := hcov x hx y hy hxy
    exact ⟨i, hi, hT2of T i (hT i hi) x y h⟩
  · exact isBalanced_delCyc hP hW.bal (by omega)
      (fun j hj => ⟨(hQ j hj).1, (hQ j hj).2.1, (hQ j hj).2.2.1⟩) hdisj
      (fun j hj => hT1of T j (hT j hj)) (fun j hj => hT2of T j (hT j hj))

end CKLOT
