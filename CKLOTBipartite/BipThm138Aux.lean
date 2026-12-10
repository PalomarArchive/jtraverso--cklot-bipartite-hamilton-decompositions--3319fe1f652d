/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipLemma461
public import CKLOTBipartite.BipCor4310
public import CKLOTBipartite.BipLemma4211
public import CKLOTBipartite.BipPartition431
public import CKLOTBipartite.BipStatement
public import CKLOTBipartite.BipSliceCore

/-!
# Auxiliary facts for Theorem 1.3.8

* `IsPathSys.mono_used`: a path system for `R` is one for `R'` if `R ⊆ R'` on its edges.
* `card_filter_delCyc_ge`: deleting `r` Hamilton cycles lowers every degree into a set by `≤ 2r`.
* `card_cover_le`: if pairwise edge-disjoint path systems `J s` (edges in `G`) only use edges from
  `v` into `W`, then at most `d_G(v, W)` of them cover `v` (condition (d) of Lemma 4.6.1).
* `thm138_concl_of_family`: pairwise edge-disjoint Hamilton cycles indexed by a type of size `D/2`
  give the conclusion of `Theorem138`.
-/

@[expose] public section

namespace CKLOT

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V]

theorem IsPathSys.mono_used {R R' : V → V → Prop} {P : Finset (List V)} (h : IsPathSys R P)
    (hR : ∀ u v, R u v → psAdj P u v → R' u v) : IsPathSys R' P :=
  ⟨h.len, h.nodup, h.disj, fun p hp => chain_of_pairs fun u v huv =>
    hR u v (rel_of_pair_infix (h.chain p hp) huv) ⟨p, hp, Or.inl huv⟩⟩

section Fin

variable [Fintype V]

theorem card_filter_delCyc_ge (G : SimpleGraph V) [DecidableRel G.Adj] {T : ℕ → List V} {r : ℕ}
    (hT : ∀ j < r, (T j).Nodup) (S : Finset V) (v : V) :
    #(S.filter (G.Adj v ·)) ≤ #(S.filter ((delCyc G T r).Adj v ·)) + 2 * r := by
  set N := (range r).biUnion fun j => (cycGraph (T j)).neighborFinset v
  have hN : #N ≤ 2 * r := by
    refine card_biUnion_le.trans ?_
    calc ∑ j ∈ range r, #((cycGraph (T j)).neighborFinset v) ≤ ∑ _j ∈ range r, 2 := by
          refine sum_le_sum fun j hj => ?_
          rw [SimpleGraph.card_neighborFinset_eq_degree]
          exact degree_cycGraph_le (hT j (mem_range.1 hj)) v
      _ = 2 * r := by rw [sum_const, card_range, smul_eq_mul, mul_comm]
  have hsub : S.filter (G.Adj v ·) ⊆ S.filter ((delCyc G T r).Adj v ·) ∪ N := by
    intro w hw
    rw [mem_filter] at hw
    by_cases h : ∃ j < r, CycAdj (T j) v w
    · obtain ⟨j, hj, h⟩ := h
      refine mem_union_right _ (mem_biUnion.2 ⟨j, mem_range.2 hj, ?_⟩)
      rw [SimpleGraph.mem_neighborFinset, cycGraph_adj]
      exact ⟨hw.2.ne, h⟩
    · exact mem_union_left _ (mem_filter.2 ⟨hw.1, hw.2, h⟩)
  have := (card_le_card hsub).trans (card_union_le _ _)
  omega

theorem card_cover_le {ι : Type*} [Fintype ι] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : ι → Finset (List V)) (hJ : ∀ s u w, psAdj (J s) u w → G.Adj u w)
    (hd : ∀ s s', s ≠ s' → ∀ u w, psAdj (J s) u w → ¬ psAdj (J s') u w)
    (W : Finset V) (v : V) (hW : ∀ s w, psAdj (J s) v w → w ∈ W) :
    #(univ.filter fun s => ∃ w, psAdj (J s) v w) ≤ #(W.filter (G.Adj v ·)) := by
  haveI : Nonempty V := ⟨v⟩
  choose! f hf using fun s (h : ∃ w, psAdj (J s) v w) => h
  refine card_le_card_of_injOn f (by
    intro s hs
    have hs' : ∃ w, psAdj (J s) v w := by simpa using hs
    simp only [coe_filter, Set.mem_setOf_eq, mem_filter]
    exact ⟨hW s _ (hf s hs'), hJ s _ _ (hf s hs')⟩) (by
    intro s hs s' hs' h
    have k : ∃ w, psAdj (J s) v w := by simpa using hs
    have k' : ∃ w, psAdj (J s') v w := by simpa using hs'
    by_contra hne
    refine hd s s' hne v (f s) (hf s k) ?_
    rw [h]; exact hf s' k')

end Fin

theorem thm138_concl_of_family {ι : Type*} (F : SimpleGraph V) {D : ℕ}
    (e : ι ≃ Fin (D / 2)) (T : ι → List V)
    (hT : ∀ s, (T s).Nodup ∧ (∀ v, v ∈ T s) ∧ CycChain F.Adj (T s))
    (hd : ∀ s s', s ≠ s' → ∀ u v, CycAdj (T s) u v → ¬ CycAdj (T s') u v) :
    ∃ T : Fin (D / 2) → List V, ∃ E : Fin (D / 2) → V → V → Prop,
      (∀ s, (T s).Nodup ∧ (∀ v, v ∈ T s) ∧ CycChain (E s) (T s)) ∧
      (∀ s u v, E s u v → F.Adj u v) ∧ (∀ s u v, E s u v → E s v u) ∧
      (∀ s t u v, s ≠ t → E s u v → ¬ E t u v) :=
  ⟨fun s => T (e.symm s), fun s => CycAdj (T (e.symm s)),
    fun s => ⟨(hT _).1, (hT _).2.1, cycChain_cycAdj _⟩,
    fun s u v h => (hT _).2.2.cycAdj_le (fun a b h => h.symm) h, fun s u v h => h.symm,
    fun s t u v hst h => hd _ _ (e.symm.injective.ne hst) u v h⟩

end CKLOT
