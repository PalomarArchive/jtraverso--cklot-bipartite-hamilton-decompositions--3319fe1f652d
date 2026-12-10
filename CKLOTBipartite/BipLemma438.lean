/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipBES
public import CKLOTTwoCliques.TwoCliques.Lemma261Basic

/-!
# Lemma 4.3.8: extending the pairs of Corollary 4.3.7 to balanced exceptional systems

Input: families `MA, MB : T → Z → Finset (V × V)` (`T = [K]⁴`, `|Z| = t_K`) with path systems
`PA, PB` as produced by `cor_4_3_7` ((a)(i), (a)(ii), (a)(iii), (c)). Output: for every `(τ, z)` an
`(i₁, i₂, i₃, i₄)`-BES `J τ z ⊇ PA τ z ∪ PB τ z` whose other edges lie in `G[A₀, B_{i₃}] ∪
G[B₀, A_{i₁}]`, all `J τ z` pairwise edge-disjoint.

Proof: the greedy construction `exists_bes_family` along an enumeration of `T × Z`. The number of
`B_{i₃}`-neighbours of `x ∈ A₀` blocked by earlier systems is at most
`Σ_{(τ', z) : i₃' = i₃} (2 − d_{MA τ' z}(x)) ≤ K³(2t_K − (d(x, A) − 15ε₄D)/K⁴)`
(`blocked_le`), since every earlier system meets `x` in at most `2 − d_{MA}(x)` pendant edges, all
going to `B_{i₃'}`.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem exists_psAdj_of_mem {R : V → V → Prop} {P : Finset (List V)} (hP : IsPathSys R P)
    {p : List V} (hp : p ∈ P) {v : V} (hv : v ∈ p) : ∃ w, psAdj P v w := by
  by_cases hl : p.getLast? = some v
  · have hh : p.head? ≠ some v := by
      intro hh
      exact head_ne_last (hP.len p hp) (hP.nodup p hp) hh hl rfl
    obtain ⟨b, hb⟩ := exists_pred hv hh
    exact ⟨b, p, hp, Or.inr hb⟩
  · obtain ⟨b, hb⟩ := exists_succ hv hl
    exact ⟨b, p, hp, Or.inl hb⟩

theorem psAdj_union {P₁ P₂ : Finset (List V)} {u v : V} :
    psAdj (P₁ ∪ P₂) u v ↔ psAdj P₁ u v ∨ psAdj P₂ u v := by
  unfold psAdj
  simp only [mem_union]
  constructor
  · rintro ⟨p, hp | hp, h⟩
    · exact Or.inl ⟨p, hp, h⟩
    · exact Or.inr ⟨p, hp, h⟩
  · rintro (⟨p, hp, h⟩ | ⟨p, hp, h⟩)
    · exact ⟨p, Or.inl hp, h⟩
    · exact ⟨p, Or.inr hp, h⟩

/-- The union of two vertex-disjoint path systems is a path system. -/
theorem IsPathSys.union {R : V → V → Prop} {P₁ P₂ : Finset (List V)} (h₁ : IsPathSys R P₁)
    (h₂ : IsPathSys R P₂) (hd : ∀ p ∈ P₁, ∀ q ∈ P₂, ∀ v ∈ p, v ∉ q) : IsPathSys R (P₁ ∪ P₂) := by
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp q hq hpq => ?_, fun p hp => ?_⟩
  · rcases mem_union.1 hp with h | h
    · exact h₁.len p h
    · exact h₂.len p h
  · rcases mem_union.1 hp with h | h
    · exact h₁.nodup p h
    · exact h₂.nodup p h
  · rcases mem_union.1 hp with h | h <;> rcases mem_union.1 hq with h' | h'
    · exact h₁.disj p h q h' hpq
    · exact hd p h q h'
    · intro v hv hvq; exact hd q h' p h v hvq hv
    · exact h₂.disj p h q h' hpq
  · rcases mem_union.1 hp with h | h
    · exact h₁.chain p h
    · exact h₂.chain p h

/-- `d_{M}(x) ≤ d_{psGraph P}(x)` when `M` is the edge set of `P`. -/
theorem edgeDeg_le_degree_psGraph {H : SimpleGraph V} [DecidableRel H.Adj] {R : V → V → Prop}
    {Q : Finset (V × V)} {P : Finset (List V)} (hQ : Q ⊆ orientPairs H univ)
    (hP : IsPathSys R P) (hE : ∀ u v, psAdj P u v ↔ (u, v) ∈ Q ∨ (v, u) ∈ Q) (x : V) :
    edgeDeg Q x ≤ (psGraph P).degree x := by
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
  omega

theorem card_filter_tuple3 {K : ℕ} (c : Fin K) :
    #(univ.filter fun τ : Fin K × Fin K × Fin K × Fin K => τ.2.2.1 = c) = K ^ 3 := by
  let e : {τ : Fin K × Fin K × Fin K × Fin K // τ.2.2.1 = c} ≃ Fin K × Fin K × Fin K :=
    { toFun := fun τ => (τ.1.1, τ.1.2.1, τ.1.2.2.2)
      invFun := fun x => ⟨(x.1, x.2.1, c, x.2.2), rfl⟩
      left_inv := by
        rintro ⟨⟨a, b, c', d⟩, h⟩
        simp only at h
        subst h
        rfl
      right_inv := by rintro ⟨a, b, d⟩; rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e]
  simp [Fintype.card_prod, Fintype.card_fin]
  ring

theorem card_filter_tuple0 {K : ℕ} (c : Fin K) :
    #(univ.filter fun τ : Fin K × Fin K × Fin K × Fin K => τ.1 = c) = K ^ 3 := by
  let e : {τ : Fin K × Fin K × Fin K × Fin K // τ.1 = c} ≃ Fin K × Fin K × Fin K :=
    { toFun := fun τ => τ.1.2
      invFun := fun x => ⟨(c, x), rfl⟩
      left_inv := by
        rintro ⟨⟨a, x⟩, h⟩
        simp only at h
        subst h
        rfl
      right_inv := fun x => rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e]
  simp [Fintype.card_prod, Fintype.card_fin]
  ring

/-- **Counting the blocked neighbours.** -/
theorem blocked_count {K : ℕ} {T Z : Type*} [Fintype T] [Fintype Z] [DecidableEq T]
    [DecidableEq Z] (qq : ℕ → T × Z) {R i : ℕ} (hi : i ≤ R)
    (hinj : ∀ a < R, ∀ b < R, qq a = qq b → a = b) (κ : T → Fin K) (c : Fin K)
    (f : T → Z → ℕ) (hf2 : ∀ τ z, f τ z ≤ 2) (blk : Finset V) (NB : ℕ → Finset V)
    (hblk : blk ⊆ ((range i).filter fun j => κ (qq j).1 = c).biUnion NB)
    (hNB : ∀ j < i, #(NB j) + f (qq j).1 (qq j).2 ≤ 2) (L : ℝ)
    (hL : ∀ τ, κ τ = c → L ≤ ∑ z, (f τ z : ℝ)) (N : ℕ)
    (hN : #(univ.filter fun τ => κ τ = c) = N) :
    (#blk : ℝ) ≤ N * (2 * Fintype.card Z - L) := by
  classical
  set S := (range i).filter fun j => κ (qq j).1 = c with hS
  have h1 : #blk ≤ ∑ j ∈ S, (2 - f (qq j).1 (qq j).2) := by
    refine (card_le_card hblk).trans (card_biUnion_le.trans (sum_le_sum fun j hj => ?_))
    have := hNB j (mem_range.1 (mem_filter.1 hj).1)
    omega
  have h2 : ∑ j ∈ S, (2 - f (qq j).1 (qq j).2) =
      ∑ q ∈ S.image qq, (2 - f q.1 q.2) := by
    rw [sum_image]
    intro a ha b hb hab
    exact hinj a (by have := mem_range.1 (mem_filter.1 ha).1; omega) b
      (by have := mem_range.1 (mem_filter.1 hb).1; omega) hab
  have h3 : ∑ q ∈ S.image qq, (2 - f q.1 q.2) ≤
      ∑ q ∈ univ.filter (fun q : T × Z => κ q.1 = c), (2 - f q.1 q.2) := by
    refine sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) (fun _ _ _ => Nat.zero_le _)
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hq
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hj).2⟩
  have hprod : univ.filter (fun q : T × Z => κ q.1 = c) =
      (univ.filter fun τ => κ τ = c) ×ˢ (univ : Finset Z) := by
    ext q; simp
  have h4 : ((∑ q ∈ univ.filter (fun q : T × Z => κ q.1 = c), (2 - f q.1 q.2) : ℕ) : ℝ) ≤
      N * (2 * Fintype.card Z - L) := by
    rw [hprod, sum_product]
    push_cast
    calc ∑ τ ∈ univ.filter (fun τ => κ τ = c), ∑ z, ((2 - f τ z : ℕ) : ℝ)
        ≤ ∑ _τ ∈ univ.filter (fun τ => κ τ = c), (2 * (Fintype.card Z : ℝ) - L) := by
          refine sum_le_sum fun τ hτ => ?_
          have e : ∑ z, ((2 - f τ z : ℕ) : ℝ) = 2 * Fintype.card Z - ∑ z, (f τ z : ℝ) := by
            rw [show (2 * (Fintype.card Z : ℝ)) = ∑ _z : Z, (2 : ℝ) by
              rw [sum_const, card_univ, nsmul_eq_mul]; ring, ← sum_sub_distrib]
            refine sum_congr rfl fun z _ => ?_
            rw [Nat.cast_sub (hf2 τ z)]; push_cast; ring
          rw [e]
          linarith [hL τ (mem_filter.1 hτ).2]
      _ = N * (2 * Fintype.card Z - L) := by rw [sum_const, hN, nsmul_eq_mul]
  have : (#blk : ℝ) ≤ ((∑ q ∈ univ.filter (fun q : T × Z => κ q.1 = c), (2 - f q.1 q.2) : ℕ) : ℝ) := by
    exact_mod_cast h1.trans (h2 ▸ h3)
  linarith

end CKLOT
