/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipStatement

/-!
# Balanced graphs (CKLOT, §4.2: (B1), (B2), Propositions 4.2.1–4.2.3)

`A, A₀, B, B₀` partition the vertex set (`IsPart4`: `A ∩ A₀ = ∅`, `B ∩ B₀ = ∅`,
`(A ∪ A₀)ᶜ = B ∪ B₀`); `A' = A ∪ A₀`, `B' = B ∪ B₀`. `G` is `D`-balanced if
(B1) `2e(A') − 2e(B') = (|A'| − |B'|) D` (with `2e(X) = |pairs G X X|`) and
(B2) every vertex of `A₀ ∪ B₀` has degree `D`.

* `pairs_self_sub_compl`: `|pairs X X| − |pairs Xᶜ Xᶜ| = ∑_X deg − ∑_{Xᶜ} deg`;
* `isBalanced_iff`: under (B2), (B1) ⇔ `∑_A deg − ∑_B deg = (|A| − |B|) D`;
* `isBalanced_of_degrees` (Proposition 4.2.1);
* `IsBalanced.repartition` (Proposition 4.2.2: `A₀, B₀` may be re-split);
* `IsBalanced.sdiff` (the computation behind Proposition 4.2.3: removing a `D_H`-balanced
  subgraph leaves a `(D_G − D_H)`-balanced graph).
-/

@[expose] public section

namespace CKLOT

open OverfullWork.PrunedCore Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `A, A₀, B, B₀` partition the vertex set. -/
def IsPart4 (A A₀ B B₀ : Finset V) : Prop :=
  Disjoint A A₀ ∧ Disjoint B B₀ ∧ (A ∪ A₀)ᶜ = B ∪ B₀

/-- `G` is `D`-balanced with respect to `(A, A₀, B, B₀)` ((B1), (B2)). -/
structure IsBalanced (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (A A₀ B B₀ : Finset V) :
    Prop where
  b1 : (#(pairs G (A ∪ A₀) (A ∪ A₀)) : ℤ) - #(pairs G (B ∪ B₀) (B ∪ B₀)) =
    ((#(A ∪ A₀) : ℤ) - #(B ∪ B₀)) * D
  b2 : ∀ v ∈ A₀ ∪ B₀, G.degree v = D

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem card_pairs_self_add_compl (X : Finset V) :
    #(pairs G X X) + #(pairs G X Xᶜ) = ∑ x ∈ X, G.degree x := by
  rw [card_pairs, card_pairs, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => (degree_eq_add G X x).symm

theorem pairs_self_sub_compl (X : Finset V) :
    (#(pairs G X X) : ℤ) - #(pairs G Xᶜ Xᶜ) = ∑ x ∈ X, (G.degree x : ℤ) - ∑ x ∈ Xᶜ, (G.degree x : ℤ) := by
  have h1 := card_pairs_self_add_compl G X
  have h2 := card_pairs_self_add_compl G Xᶜ
  rw [compl_compl] at h2
  have h3 := card_pairs_comm G X Xᶜ
  have e1 : ((∑ x ∈ X, G.degree x : ℕ) : ℤ) = ∑ x ∈ X, (G.degree x : ℤ) := by push_cast; rfl
  have e2 : ((∑ x ∈ Xᶜ, G.degree x : ℕ) : ℤ) = ∑ x ∈ Xᶜ, (G.degree x : ℤ) := by push_cast; rfl
  rw [← e1, ← e2, ← h1, ← h2, h3]
  push_cast
  ring

variable {G}

theorem IsPart4.compl_eq {A A₀ B B₀ : Finset V} (h : IsPart4 A A₀ B B₀) :
    (A ∪ A₀)ᶜ = B ∪ B₀ := h.2.2

theorem IsPart4.disjoint_AB {A A₀ B B₀ : Finset V} (h : IsPart4 A A₀ B B₀) :
    Disjoint (A ∪ A₀) (B ∪ B₀) := by
  rw [← h.2.2]; exact disjoint_compl_right

/-- Sum over `X ∪ Y` of disjoint sets, integer version. -/
theorem sum_union_int {X Y : Finset V} (h : Disjoint X Y) (f : V → ℤ) :
    ∑ x ∈ X ∪ Y, f x = ∑ x ∈ X, f x + ∑ x ∈ Y, f x := sum_union h

/-- Under (B2), (B1) is equivalent to `∑_A deg − ∑_B deg = (|A| − |B|) D`. -/
theorem isBalanced_iff {D : ℕ} {A A₀ B B₀ : Finset V} (hP : IsPart4 A A₀ B B₀)
    (hb2 : ∀ v ∈ A₀ ∪ B₀, G.degree v = D) :
    IsBalanced G D A A₀ B B₀ ↔
      ∑ x ∈ A, (G.degree x : ℤ) - ∑ x ∈ B, (G.degree x : ℤ) = ((#A : ℤ) - #B) * D := by
  have key := pairs_self_sub_compl G (A ∪ A₀)
  rw [hP.compl_eq] at key
  have hA0 : ∑ x ∈ A₀, (G.degree x : ℤ) = #A₀ * D := by
    rw [sum_congr rfl fun x hx => (show (G.degree x : ℤ) = D by
      rw [hb2 x (mem_union_left _ hx)])]
    simp
  have hB0 : ∑ x ∈ B₀, (G.degree x : ℤ) = #B₀ * D := by
    rw [sum_congr rfl fun x hx => (show (G.degree x : ℤ) = D by
      rw [hb2 x (mem_union_right _ hx)])]
    simp
  rw [sum_union_int hP.1, sum_union_int hP.2.1, hA0, hB0] at key
  constructor
  · intro h
    have := h.b1
    rw [card_union_of_disjoint hP.1, card_union_of_disjoint hP.2.1] at this
    push_cast at this
    linarith
  · intro h
    refine ⟨?_, hb2⟩
    rw [card_union_of_disjoint hP.1, card_union_of_disjoint hP.2.1]
    push_cast
    linarith

/-- **Proposition 4.2.1.** -/
theorem isBalanced_of_degrees {D D' : ℕ} {A A₀ B B₀ : Finset V} (hP : IsPart4 A A₀ B B₀)
    (hAB : #A = #B) (hb2 : ∀ v ∈ A₀ ∪ B₀, G.degree v = D) (hd : ∀ v ∈ A ∪ B, G.degree v = D') :
    IsBalanced G D A A₀ B B₀ := by
  rw [isBalanced_iff hP hb2]
  rw [sum_congr rfl fun x hx => (show (G.degree x : ℤ) = D' by rw [hd x (mem_union_left _ hx)]),
    sum_congr rfl fun x hx => (show (G.degree x : ℤ) = D' by rw [hd x (mem_union_right _ hx)])]
  simp [hAB]

/-- **Proposition 4.2.2.** Re-splitting `A₀ ∪ B₀` keeps balancedness. -/
theorem IsBalanced.repartition {D : ℕ} {A A₀ B B₀ A₀' B₀' : Finset V} (hP : IsPart4 A A₀ B B₀)
    (hP' : IsPart4 A A₀' B B₀') (hV : A₀' ∪ B₀' = A₀ ∪ B₀) (h : IsBalanced G D A A₀ B B₀) :
    IsBalanced G D A A₀' B B₀' := by
  have hb2' : ∀ v ∈ A₀' ∪ B₀', G.degree v = D := fun v hv => h.b2 v (hV ▸ hv)
  rw [isBalanced_iff hP' hb2']
  exact (isBalanced_iff hP h.b2).1 h

theorem degree_sdiff_of_le {H : SimpleGraph V} [DecidableRel H.Adj] (hHG : H ≤ G) (v : V) :
    (G \ H).degree v + H.degree v = G.degree v := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : H.neighborFinset v ⊆ G.neighborFinset v := fun w hw => by
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢; exact hHG hw
  have heq : (G \ H).neighborFinset v = G.neighborFinset v \ H.neighborFinset v := by
    ext w; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.sdiff_adj]
  rw [heq, card_sdiff_of_subset hsub, Nat.sub_add_cancel (card_le_card hsub)]

/-- Removing a `D_H`-balanced subgraph `H ≤ G` from a `D_G`-balanced `G` (computation behind
Proposition 4.2.3). -/
theorem IsBalanced.sdiff {DG DH : ℕ} {A A₀ B B₀ : Finset V} (hP : IsPart4 A A₀ B B₀)
    {H : SimpleGraph V} [DecidableRel H.Adj] (hHG : H ≤ G) (hG : IsBalanced G DG A A₀ B B₀)
    (hH : IsBalanced H DH A A₀ B B₀) (hle : DH ≤ DG) :
    IsBalanced (G \ H) (DG - DH) A A₀ B B₀ := by
  have hdeg : ∀ v, ((G \ H).degree v : ℤ) = G.degree v - H.degree v := by
    intro v; have := degree_sdiff_of_le hHG v; omega
  have hb2 : ∀ v ∈ A₀ ∪ B₀, (G \ H).degree v = DG - DH := by
    intro v hv
    have := degree_sdiff_of_le hHG v
    rw [hG.b2 v hv, hH.b2 v hv] at this
    omega
  rw [isBalanced_iff hP hb2]
  have h1 := (isBalanced_iff hP hG.b2).1 hG
  have h2 := (isBalanced_iff hP hH.b2).1 hH
  simp only [hdeg, sum_sub_distrib]
  push_cast [hle]
  linarith

end CKLOT
