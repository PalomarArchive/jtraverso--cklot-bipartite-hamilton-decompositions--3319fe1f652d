/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipPathSys

/-!
# Counting edges of explicit path systems (Proposition 4.2.5)

For a vertex list `l` and a set `X`, `pairCount X l` counts the consecutive pairs of `l` with both
vertices in `X` and `crossCount X l` those with exactly one vertex in `X`.

* `two_pairCount_add`: `2·pairCount + crossCount + [head ∈ X] + [last ∈ X] = 2·#(l ∩ X)`;
* `ps_balance` (**Proposition 4.2.5**, edge form): for an `A₀B₀`-path system `P`,
  `2e_P(A') + #(B-endpoints) + 2b = 2e_P(B') + #(A-endpoints) + 2a`, where
  `e_P(X) = ∑_p pairCount X p`; so `e_P(A') − e_P(B') = a − b` iff `P` has as many endpoints in
  `A` as in `B`.
-/

@[expose] public section

namespace CKLOT

open Finset

variable {V : Type*} [DecidableEq V]

/-- Consecutive pairs of `l` inside `X`. -/
def pairCount (X : Finset V) : List V → ℕ
  | a :: b :: t => (if a ∈ X ∧ b ∈ X then 1 else 0) + pairCount X (b :: t)
  | _ => 0

/-- Consecutive pairs of `l` with exactly one vertex in `X`. -/
def crossCount (X : Finset V) : List V → ℕ
  | a :: b :: t => (if (a ∈ X ∧ b ∉ X) ∨ (a ∉ X ∧ b ∈ X) then 1 else 0) + crossCount X (b :: t)
  | _ => 0

/-- `1` if the first vertex of `l` is in `X`. -/
def headIn (X : Finset V) (l : List V) : ℕ := if ∃ a ∈ l.head?, a ∈ X then 1 else 0

/-- `1` if the last vertex of `l` is in `X`. -/
def lastIn (X : Finset V) (l : List V) : ℕ := if ∃ a ∈ l.getLast?, a ∈ X then 1 else 0

theorem two_pairCount_add (X : Finset V) : ∀ l : List V,
    2 * pairCount X l + crossCount X l + headIn X l + lastIn X l = 2 * l.countP (· ∈ X)
  | [] => by simp [pairCount, crossCount, headIn, lastIn]
  | [a] => by
    by_cases ha : a ∈ X <;> simp [pairCount, crossCount, headIn, lastIn, ha]
  | a :: b :: t => by
    have ih := two_pairCount_add X (b :: t)
    have hl : lastIn X (a :: b :: t) = lastIn X (b :: t) := by
      simp [lastIn, List.getLast?_cons_cons]
    have hh : headIn X (b :: t) = if b ∈ X then 1 else 0 := by simp [headIn]
    have hh' : headIn X (a :: b :: t) = if a ∈ X then 1 else 0 := by simp [headIn]
    simp only [pairCount, crossCount] at ih ⊢
    rw [hl, hh']
    rw [hh] at ih
    rw [List.countP_cons]
    by_cases ha : a ∈ X <;> by_cases hb : b ∈ X <;> simp [ha, hb] at ih ⊢ <;> omega

/-- For a path whose interior lies outside `S`, the vertices of `S` on it are its endpoints. -/
theorem countP_eq_ends {S : Finset V} {p : List V} (hp : 2 ≤ p.length) (hnd : p.Nodup)
    (hin : ∀ v ∈ p.tail.dropLast, v ∉ S) : p.countP (· ∈ S) = headIn S p + lastIn S p := by
  have h := card_toFinset_filter hp hnd hin
  unfold headIn lastIn
  rw [← h, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _),
    List.toFinset_filter]
  rfl

/-- Edges of `P` inside `X`. -/
def psPairs (X : Finset V) (P : Finset (List V)) : ℕ := ∑ p ∈ P, pairCount X p

theorem sum_headIn [Fintype V] (P : Finset (List V)) (X : Finset V) :
    ∑ p ∈ P, headIn X p = #(P.filter fun p => ∃ a ∈ p.head?, a ∈ X) := by
  simp only [headIn]; rw [sum_boole]; simp

theorem sum_lastIn [Fintype V] (P : Finset (List V)) (X : Finset V) :
    ∑ p ∈ P, lastIn X p = #(P.filter fun p => ∃ a ∈ p.getLast?, a ∈ X) := by
  simp only [lastIn]; rw [sum_boole]; simp

theorem sum_countP_eq [Fintype V] {R : V → V → Prop} {P : Finset (List V)} (hP : IsPathSys R P)
    (S : Finset V) : ∑ p ∈ P, p.countP (· ∈ S) = #(S.filter fun v => ∃ p ∈ P, v ∈ p) := by
  classical
  have hU : S.filter (fun v => ∃ p ∈ P, v ∈ p) = P.biUnion fun p => p.toFinset.filter (· ∈ S) := by
    ext v
    simp only [mem_filter, mem_biUnion, List.mem_toFinset]
    constructor
    · rintro ⟨hvS, p, hp, hv⟩; exact ⟨p, hp, hv, hvS⟩
    · rintro ⟨p, hp, hv, hvS⟩; exact ⟨hvS, p, hp, hv⟩
  rw [hU, card_biUnion]
  · refine sum_congr rfl fun p hp => ?_
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((hP.nodup p hp).filter _),
      List.toFinset_filter]
    rfl
  · intro p hp q hq hpq
    rw [Function.onFun, disjoint_left]
    intro v hv hv'
    simp only [mem_filter, List.mem_toFinset] at hv hv'
    exact hP.disj p hp q hq hpq v hv.1 hv'.1

theorem crossCount_compl [Fintype V] (X : Finset V) : ∀ l : List V,
    crossCount Xᶜ l = crossCount X l
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    simp only [crossCount, crossCount_compl X (b :: t), mem_compl]
    congr 1
    by_cases ha : a ∈ X <;> by_cases hb : b ∈ X <;> simp [ha, hb]


/-- Summed form of `two_pairCount_add` for an `A₀B₀`-path system and one side `X ∪ X₀`. -/
theorem ps_side_identity [Fintype V] {R : V → V → Prop} {X X₀ : Finset V}
    {P : Finset (List V)} (hP : IsPathSys R P) (hXX : Disjoint X X₀)
    (hX₀ : ∀ v ∈ X₀, ∃ p ∈ P, v ∈ p)
    (hin : ∀ p ∈ P, ∀ v ∈ p.tail.dropLast, v ∉ X)
    (hhead : ∀ p ∈ P, ∀ a ∈ p.head?, a ∉ X₀) (hlast : ∀ p ∈ P, ∀ a ∈ p.getLast?, a ∉ X₀) :
    2 * psPairs (X ∪ X₀) P + ∑ p ∈ P, crossCount (X ∪ X₀) p =
      (#(P.filter fun p => ∃ a ∈ p.head?, a ∈ X) +
        #(P.filter fun p => ∃ a ∈ p.getLast?, a ∈ X)) + 2 * #X₀ := by
  have hend : ∀ p ∈ P, headIn (X ∪ X₀) p = headIn X p ∧ lastIn (X ∪ X₀) p = lastIn X p := by
    intro p hp
    constructor
    · unfold headIn; congr 1; apply propext
      constructor
      · rintro ⟨a, ha, h⟩; exact ⟨a, ha, (mem_union.1 h).resolve_right (hhead p hp a ha)⟩
      · rintro ⟨a, ha, h⟩; exact ⟨a, ha, mem_union_left _ h⟩
    · unfold lastIn; congr 1; apply propext
      constructor
      · rintro ⟨a, ha, h⟩; exact ⟨a, ha, (mem_union.1 h).resolve_right (hlast p hp a ha)⟩
      · rintro ⟨a, ha, h⟩; exact ⟨a, ha, mem_union_left _ h⟩
  have hsum := sum_congr rfl fun p (_ : p ∈ P) => two_pairCount_add (X ∪ X₀) p
  simp only [sum_add_distrib, ← mul_sum] at hsum
  rw [sum_countP_eq hP] at hsum
  have h1 : ∑ p ∈ P, headIn (X ∪ X₀) p = ∑ p ∈ P, headIn X p :=
    sum_congr rfl fun p hp => (hend p hp).1
  have h2 : ∑ p ∈ P, lastIn (X ∪ X₀) p = ∑ p ∈ P, lastIn X p :=
    sum_congr rfl fun p hp => (hend p hp).2
  rw [h1, h2, sum_headIn, sum_lastIn] at hsum
  have hcov := card_filter_mem_paths hP hin
  have hfilter : (X ∪ X₀).filter (fun v => ∃ p ∈ P, v ∈ p) =
      X.filter (fun v => ∃ p ∈ P, v ∈ p) ∪ X₀ := by
    rw [filter_union, filter_true_of_mem hX₀]
  rw [hfilter, card_union_of_disjoint (disjoint_of_subset_left (filter_subset _ _) hXX)] at hsum
  unfold psPairs
  omega

/-- **Proposition 4.2.5** (edge form). For an `A₀B₀`-path system,
`2e(A') + #B-ends + 2|B₀| = 2e(B') + #A-ends + 2|A₀|`. -/
theorem ps_balance [Fintype V] {R : V → V → Prop} {A A₀ B B₀ : Finset V} {P : Finset (List V)}
    (hpart : IsPart4 A A₀ B B₀) (hP : IsPathSys R P) (hQ : IsA0B0Sys A A₀ B B₀ P) :
    2 * psPairs (A ∪ A₀) P + (#(P.filter fun p => ∃ a ∈ p.head?, a ∈ B) +
        #(P.filter fun p => ∃ a ∈ p.getLast?, a ∈ B)) + 2 * #B₀ =
      2 * psPairs (B ∪ B₀) P + (#(P.filter fun p => ∃ a ∈ p.head?, a ∈ A) +
        #(P.filter fun p => ∃ a ∈ p.getLast?, a ∈ A)) + 2 * #A₀ := by
  have hAB := hpart.disjoint_AB
  have hdA : Disjoint A A₀ := hpart.1
  have hdB : Disjoint B B₀ := hpart.2.1
  have inner_not : ∀ p ∈ P, ∀ v ∈ p.tail.dropLast, v ∉ A ∧ v ∉ B := by
    intro p hp v hv
    rcases mem_union.1 (hQ.inner p hp v hv) with h | h
    · exact ⟨fun hvA => disjoint_left.1 hdA hvA h,
        fun hvB => disjoint_left.1 hAB (mem_union_right _ h) (mem_union_left _ hvB)⟩
    · exact ⟨fun hvA => disjoint_left.1 hAB (mem_union_left _ hvA) (mem_union_right _ h),
        fun hvB => disjoint_left.1 hdB hvB h⟩
  have end_not : ∀ a, a ∈ A ∪ B → a ∉ A₀ ∧ a ∉ B₀ := by
    intro a ha
    rcases mem_union.1 ha with h | h
    · exact ⟨fun h' => disjoint_left.1 hdA h h',
        fun h' => disjoint_left.1 hAB (mem_union_left _ h) (mem_union_right _ h')⟩
    · exact ⟨fun h' => disjoint_left.1 hAB (mem_union_right _ h') (mem_union_left _ h),
        fun h' => disjoint_left.1 hdB h h'⟩
  have hA := ps_side_identity hP hdA (fun v hv => hQ.cover v (mem_union_left _ hv))
    (fun p hp v hv => (inner_not p hp v hv).1)
    (fun p hp a ha => (end_not a (hQ.head_mem p hp a ha)).1)
    (fun p hp a ha => (end_not a (hQ.last_mem p hp a ha)).1)
  have hB := ps_side_identity hP hdB (fun v hv => hQ.cover v (mem_union_right _ hv))
    (fun p hp v hv => (inner_not p hp v hv).2)
    (fun p hp a ha => (end_not a (hQ.head_mem p hp a ha)).2)
    (fun p hp a ha => (end_not a (hQ.last_mem p hp a ha)).2)
  have hcr : ∑ p ∈ P, crossCount (B ∪ B₀) p = ∑ p ∈ P, crossCount (A ∪ A₀) p := by
    rw [← hpart.compl_eq]
    exact sum_congr rfl fun p _ => crossCount_compl _ p
  omega

end CKLOT
