/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipPathCount
public import CKLOTTwoCliques.TwoCliques.BridgeCycAdj

/-!
# Degrees in explicit path systems and cycles

* consecutive pairs of lists: `pair_infix_cons`, `pair_infix_append`, uniqueness of successors
  and predecessors in a list without repetition (`succ_unique`, `pred_unique`, `not_pair_both`),
  existence (`exists_succ`, `exists_pred`);
* `psGraph P`: the graph of a path system; `degree_psGraph` (`2` at interior vertices, `1` at
  endpoints, `0` off the system);
* `isBalanced_psGraph_iff`: an `A₀B₀`-path system (with `|A| = |B|`) is `2`-balanced iff it has as
  many endpoints in `A` as in `B` (Proposition 4.2.5, graph form);
* `cycGraph T`, `degree_cycGraph_le`: a cyclic list without repetition has maximum degree `≤ 2`.
-/

@[expose] public section

namespace CKLOT

open Finset

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V]

/-! ### Consecutive pairs in lists -/

theorem pair_infix_cons {a b x : V} {l : List V} :
    [a, b] <:+: x :: l ↔ (x = a ∧ l.head? = some b) ∨ [a, b] <:+: l := by
  rw [List.infix_cons_iff]
  constructor
  · rintro (h | h)
    · left
      rw [List.cons_prefix_cons] at h
      exact ⟨h.1.symm, List.singleton_prefix_iff_head?_eq_some.1 h.2⟩
    · exact Or.inr h
  · rintro (⟨rfl, h⟩ | h)
    · left
      rw [List.cons_prefix_cons]
      exact ⟨rfl, List.singleton_prefix_iff_head?_eq_some.2 h⟩
    · exact Or.inr h

theorem mem_of_pair_infix {a b : V} {l : List V} (h : [a, b] <:+: l) : a ∈ l ∧ b ∈ l :=
  ⟨h.subset (by simp), h.subset (by simp)⟩

theorem ne_of_pair_infix {a b : V} {l : List V} (hl : l.Nodup) (h : [a, b] <:+: l) : a ≠ b := by
  rintro rfl
  have := hl.sublist h.sublist
  simp at this

theorem pair_infix_append {a b : V} : ∀ {l₁ l₂ : List V},
    [a, b] <:+: l₁ ++ l₂ ↔ [a, b] <:+: l₁ ∨ [a, b] <:+: l₂ ∨
      (l₁.getLast? = some a ∧ l₂.head? = some b)
  | [], l₂ => by simp
  | [x], l₂ => by
    rw [List.singleton_append, pair_infix_cons]
    constructor
    · rintro (⟨rfl, h⟩ | h)
      · exact Or.inr (Or.inr ⟨rfl, h⟩)
      · exact Or.inr (Or.inl h)
    · rintro (h | h | ⟨h1, h2⟩)
      · exfalso
        have := h.sublist.length_le
        simp at this
      · exact Or.inr h
      · simp only [List.getLast?_singleton, Option.some.injEq] at h1
        exact Or.inl ⟨h1, h2⟩
  | x :: y :: t, l₂ => by
    have ih := @pair_infix_append a b (y :: t) l₂
    rw [List.cons_append, pair_infix_cons, pair_infix_cons, ih, List.getLast?_cons_cons]
    simp only [List.cons_append, List.head?_cons]
    tauto

theorem succ_unique {a b c : V} : ∀ {l : List V}, l.Nodup → [a, b] <:+: l → [a, c] <:+: l →
    b = c
  | [], _, h, _ => by simp at h
  | x :: l, hl, h1, h2 => by
    rw [pair_infix_cons] at h1 h2
    have hx := (List.nodup_cons.1 hl).1
    rcases h1 with ⟨rfl, h1⟩ | h1 <;> rcases h2 with ⟨e, h2⟩ | h2
    · exact Option.some_inj.1 (h1.symm.trans h2)
    · exact absurd (mem_of_pair_infix h2).1 hx
    · exact absurd (mem_of_pair_infix h1).1 (e ▸ hx)
    · exact succ_unique (List.nodup_cons.1 hl).2 h1 h2

theorem pred_unique {a b c : V} {l : List V} (hl : l.Nodup) (h1 : [b, a] <:+: l)
    (h2 : [c, a] <:+: l) : b = c := by
  rw [← List.reverse_infix] at h1 h2
  exact succ_unique (List.nodup_reverse.2 hl) (by simpa using h1) (by simpa using h2)

theorem not_pair_both {a b : V} : ∀ {l : List V}, l.Nodup → [a, b] <:+: l → [b, a] <:+: l →
    False
  | [], _, h, _ => by simp at h
  | x :: l, hl, h1, h2 => by
    rw [pair_infix_cons] at h1 h2
    have hx := (List.nodup_cons.1 hl).1
    rcases h1 with ⟨rfl, h1⟩ | h1 <;> rcases h2 with ⟨e, h2⟩ | h2
    · subst e
      exact hx (List.mem_of_mem_head? h1)
    · exact hx (mem_of_pair_infix h2).2
    · exact (e ▸ hx) (mem_of_pair_infix h1).2
    · exact not_pair_both (List.nodup_cons.1 hl).2 h1 h2

theorem exists_succ {a : V} : ∀ {l : List V}, a ∈ l → l.getLast? ≠ some a →
    ∃ b, [a, b] <:+: l
  | [], h, _ => by simp at h
  | [x], h, h' => by simp_all
  | x :: y :: t, h, h' => by
    by_cases hx : x = a
    · exact ⟨y, pair_infix_cons.2 (Or.inl ⟨hx, rfl⟩)⟩
    · have hm : a ∈ y :: t := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm hx
        · exact h
      rw [List.getLast?_cons_cons] at h'
      obtain ⟨b, hb⟩ := exists_succ hm h'
      exact ⟨b, pair_infix_cons.2 (Or.inr hb)⟩

theorem exists_pred {a : V} {l : List V} (h : a ∈ l) (h' : l.head? ≠ some a) :
    ∃ b, [b, a] <:+: l := by
  obtain ⟨b, hb⟩ := exists_succ (l := l.reverse) (List.mem_reverse.2 h)
    (by rw [List.getLast?_reverse]; exact h')
  refine ⟨b, ?_⟩
  rw [← List.reverse_infix]
  simpa using hb

theorem exists_eq_append_of_getLast? {l : List V} {a : V} (h : l.getLast? = some a) :
    ∃ l', l = l' ++ [a] := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l', y, rfl⟩
  · simp at h
  · refine ⟨l', ?_⟩
    rw [List.concat_eq_append, List.getLast?_append] at h
    simp at h
    rw [List.concat_eq_append, h]

/-- A vertex with a successor is not the last vertex. -/
theorem getLast?_ne_of_pair_infix {a b : V} {l : List V} (hl : l.Nodup) (h : [a, b] <:+: l) :
    l.getLast? ≠ some a := by
  intro hlast
  have hne := ne_of_pair_infix hl h
  obtain ⟨l', rfl⟩ := exists_eq_append_of_getLast? hlast
  rw [pair_infix_append] at h
  have haL : a ∉ l' := fun h' => (List.nodup_append.1 hl).2.2 a h' a (by simp) rfl
  rcases h with h | h | ⟨-, h⟩
  · exact haL (mem_of_pair_infix h).1
  · have := h.sublist.length_le; simp at this
  · simp at h; exact hne h

/-- A vertex with a predecessor is not the first vertex. -/
theorem head?_ne_of_pair_infix {a b : V} {l : List V} (hl : l.Nodup) (h : [b, a] <:+: l) :
    l.head? ≠ some a := by
  have h' : [a, b] <:+: l.reverse := by rw [← List.reverse_infix]; simpa using h
  have := getLast?_ne_of_pair_infix (List.nodup_reverse.2 hl) h'
  rwa [List.getLast?_reverse] at this

/-! ### The graph of a path system -/

/-- The graph of a path system. -/
def psGraph (P : Finset (List V)) : SimpleGraph V := SimpleGraph.fromRel (psAdj P)

noncomputable instance (P : Finset (List V)) : DecidableRel (psGraph P).Adj :=
  Classical.decRel _

theorem psGraph_adj {P : Finset (List V)} {u v : V} :
    (psGraph P).Adj u v ↔ u ≠ v ∧ psAdj P u v := by
  rw [psGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h, h' | h'⟩
    · exact ⟨h, h'⟩
    · exact ⟨h, h'.symm⟩
  · rintro ⟨h, h'⟩; exact ⟨h, Or.inl h'⟩

theorem psGraph_adj_of_nodup {R : V → V → Prop} {P : Finset (List V)} (hP : IsPathSys R P)
    {u v : V} : (psGraph P).Adj u v ↔ psAdj P u v := by
  rw [psGraph_adj]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨p, hp, h | h⟩ := h
  · exact ne_of_pair_infix (hP.nodup p hp) h
  · exact (ne_of_pair_infix (hP.nodup p hp) h).symm

theorem rel_of_pair_infix {R : V → V → Prop} {a b : V} : ∀ {l : List V}, l.IsChain R →
    [a, b] <:+: l → R a b
  | [], _, h => by simp at h
  | [x], _, h => by
    have := h.sublist.length_le; simp at this
  | x :: y :: t, hc, h => by
    rw [List.isChain_cons_cons] at hc
    rcases pair_infix_cons.1 h with ⟨rfl, h'⟩ | h'
    · obtain rfl : y = b := by simpa using h'
      exact hc.1
    · exact rel_of_pair_infix hc.2 h'

theorem psGraph_le {R : V → V → Prop} {P : Finset (List V)} (hP : IsPathSys R P)
    {G : SimpleGraph V} (hR : ∀ u v, R u v → G.Adj u v) : psGraph P ≤ G := by
  intro u v h
  rw [psGraph_adj_of_nodup hP] at h
  obtain ⟨p, hp, h | h⟩ := h
  · exact hR u v (rel_of_pair_infix (hP.chain p hp) h)
  · exact (hR v u (rel_of_pair_infix (hP.chain p hp) h)).symm

section Deg

variable [Fintype V] {R : V → V → Prop} {P : Finset (List V)}

theorem psAdj_iff_of_mem (hP : IsPathSys R P) {p : List V} (hp : p ∈ P) {v w : V} (hv : v ∈ p) :
    psAdj P v w ↔ [v, w] <:+: p ∨ [w, v] <:+: p := by
  constructor
  · rintro ⟨q, hq, h⟩
    by_cases hpq : p = q
    · subst hpq; exact h
    · exfalso
      rcases h with h | h
      · exact hP.disj p hp q hq hpq v hv (mem_of_pair_infix h).1
      · exact hP.disj p hp q hq hpq v hv (mem_of_pair_infix h).2
  · intro h; exact ⟨p, hp, h⟩

theorem card_filter_succ {p : List V} (hnd : p.Nodup) {v : V}
    (hv : v ∈ p) :
    #(univ.filter fun w => [v, w] <:+: p) = if p.getLast? = some v then 0 else 1 := by
  split_ifs with h
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro w _ hw
    exact getLast?_ne_of_pair_infix hnd hw h
  · obtain ⟨b, hb⟩ := exists_succ hv h
    rw [card_eq_one]
    refine ⟨b, ?_⟩
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun hw => succ_unique hnd hw hb, fun hw => hw ▸ hb⟩

theorem card_filter_pred {p : List V} (hnd : p.Nodup) {v : V} (hv : v ∈ p) :
    #(univ.filter fun w => [w, v] <:+: p) = if p.head? = some v then 0 else 1 := by
  split_ifs with h
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro w _ hw
    exact head?_ne_of_pair_infix hnd hw h
  · obtain ⟨b, hb⟩ := exists_pred hv h
    rw [card_eq_one]
    refine ⟨b, ?_⟩
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun hw => pred_unique hnd hw hb, fun hw => hw ▸ hb⟩

/-- Degree of a vertex on a path of a path system. -/
theorem degree_psGraph (hP : IsPathSys R P) {p : List V} (hp : p ∈ P) {v : V} (hv : v ∈ p) :
    (psGraph P).degree v = (if p.getLast? = some v then 0 else 1) +
      (if p.head? = some v then 0 else 1) := by
  have hnd := hP.nodup p hp
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : (psGraph P).neighborFinset v = (univ.filter fun w => [v, w] <:+: p) ∪
      (univ.filter fun w => [w, v] <:+: p) := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, psGraph_adj_of_nodup hP, psAdj_iff_of_mem hP hp hv,
      mem_union, mem_filter, mem_filter]
    simp
  rw [heq, card_union_of_disjoint, card_filter_succ hnd hv,
    card_filter_pred hnd hv]
  rw [disjoint_left]
  intro w h1 h2
  simp only [mem_filter, mem_univ, true_and] at h1 h2
  exact not_pair_both hnd h1 h2

theorem degree_psGraph_of_not_mem {v : V} (hv : ∀ p ∈ P, v ∉ p) : (psGraph P).degree v = 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, card_eq_zero]
  ext w
  simp only [SimpleGraph.mem_neighborFinset, psGraph_adj, Finset.notMem_empty, iff_false]
  rintro ⟨-, p, hp, h | h⟩
  · exact hv p hp (mem_of_pair_infix h).1
  · exact hv p hp (mem_of_pair_infix h).2

theorem degree_psGraph_le_two (hP : IsPathSys R P) (v : V) : (psGraph P).degree v ≤ 2 := by
  by_cases h : ∃ p ∈ P, v ∈ p
  · obtain ⟨p, hp, hv⟩ := h
    rw [degree_psGraph hP hp hv]
    split_ifs <;> omega
  · push Not at h
    rw [degree_psGraph_of_not_mem h]; omega

/-- Interior vertices have degree `2`. -/
theorem degree_psGraph_inner (hP : IsPathSys R P) {p : List V} (hp : p ∈ P) {v : V}
    (hv : v ∈ p.tail.dropLast) : (psGraph P).degree v = 2 := by
  have hvp : v ∈ p := List.mem_of_mem_tail (List.dropLast_subset _ hv)
  rw [degree_psGraph hP hp hvp]
  have hnd := hP.nodup p hp
  have h1 : p.getLast? ≠ some v := by
    intro h
    obtain ⟨l', rfl⟩ := exists_eq_append_of_getLast? h
    have hvl : v ∈ l' := by
      rcases l' with _ | ⟨x, t⟩
      · simp at hv
      · simp only [List.cons_append, List.tail_cons, List.dropLast_concat] at hv
        exact List.mem_cons_of_mem _ hv
    exact (List.nodup_append.1 hnd).2.2 v hvl v (by simp) rfl
  have h2 : p.head? ≠ some v := by
    intro h
    obtain ⟨t, rfl⟩ : ∃ t, p = v :: t := by
      cases p with
      | nil => simp at h
      | cons x t => simp at h; exact ⟨t, by rw [h]⟩
    simp only [List.tail_cons] at hv
    exact (List.nodup_cons.1 hnd).1 (List.dropLast_subset _ hv)
  simp [h1, h2]

/-- Non-interior vertices on a path have degree `1`. -/
theorem degree_psGraph_end (hP : IsPathSys R P) {p : List V} (hp : p ∈ P) {v : V} (hvp : v ∈ p)
    (hv : v ∉ p.tail.dropLast) : (psGraph P).degree v = 1 := by
  rw [degree_psGraph hP hp hvp]
  have hnd := hP.nodup p hp
  obtain ⟨a, b, ha, hb⟩ := exists_head_last (hP.len p hp)
  have hab := head_ne_last (hP.len p hp) hnd ha hb
  rcases mem_iff_head_last_inner.1 hvp with h | h | h
  · rw [ha] at h
    obtain rfl := Option.some_inj.1 h
    rw [ha, hb]
    simp [Ne.symm hab]
  · rw [hb] at h
    obtain rfl := Option.some_inj.1 h
    rw [ha, hb]
    simp [hab]
  · exact absurd h hv

/-- **Proposition 4.2.5, graph form.** An `A₀B₀`-path system with `|A| = |B|` is `2`-balanced iff
it covers as many vertices of `A` as of `B`. -/
theorem isBalanced_psGraph_iff {A A₀ B B₀ : Finset V} (hpart : IsPart4 A A₀ B B₀)
    (hP : IsPathSys R P) (hQ : IsA0B0Sys A A₀ B B₀ P) (hAB : #A = #B) :
    IsBalanced (psGraph P) 2 A A₀ B B₀ ↔
      #(A.filter fun v => ∃ p ∈ P, v ∈ p) = #(B.filter fun v => ∃ p ∈ P, v ∈ p) := by
  have hAB' := hpart.disjoint_AB
  have hb2 : ∀ v ∈ A₀ ∪ B₀, (psGraph P).degree v = 2 := by
    intro v hv
    obtain ⟨p, hp, hvp⟩ := hQ.cover v hv
    rcases mem_iff_head_last_inner.1 hvp with h | h | h
    · exfalso
      have := hQ.head_mem p hp v h
      rcases mem_union.1 this with h1 | h1 <;> rcases mem_union.1 hv with h2 | h2
      · exact disjoint_left.1 hpart.1 h1 h2
      · exact disjoint_left.1 hAB' (mem_union_left _ h1) (mem_union_right _ h2)
      · exact disjoint_left.1 hAB' (mem_union_right _ h2) (mem_union_left _ h1)
      · exact disjoint_left.1 hpart.2.1 h1 h2
    · exfalso
      have := hQ.last_mem p hp v h
      rcases mem_union.1 this with h1 | h1 <;> rcases mem_union.1 hv with h2 | h2
      · exact disjoint_left.1 hpart.1 h1 h2
      · exact disjoint_left.1 hAB' (mem_union_left _ h1) (mem_union_right _ h2)
      · exact disjoint_left.1 hAB' (mem_union_right _ h2) (mem_union_left _ h1)
      · exact disjoint_left.1 hpart.2.1 h1 h2
    · exact degree_psGraph_inner hP hp h
  have hside : ∀ S : Finset V, (∀ v ∈ S, v ∉ A₀ ∪ B₀) →
      ∑ x ∈ S, ((psGraph P).degree x : ℤ) = #(S.filter fun v => ∃ p ∈ P, v ∈ p) := by
    intro S hS
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun x hx => ?_
    split_ifs with h
    · obtain ⟨p, hp, hxp⟩ := h
      rw [degree_psGraph_end hP hp hxp fun hin => hS x hx (hQ.inner p hp x hin)]
    · push Not at h
      rw [degree_psGraph_of_not_mem h]
  have hA : ∀ v ∈ A, v ∉ A₀ ∪ B₀ := by
    intro v hv h
    rcases mem_union.1 h with h | h
    · exact disjoint_left.1 hpart.1 hv h
    · exact disjoint_left.1 hAB' (mem_union_left _ hv) (mem_union_right _ h)
  have hB : ∀ v ∈ B, v ∉ A₀ ∪ B₀ := by
    intro v hv h
    rcases mem_union.1 h with h | h
    · exact disjoint_left.1 hAB' (mem_union_right _ h) (mem_union_left _ hv)
    · exact disjoint_left.1 hpart.2.1 hv h
  rw [isBalanced_iff hpart hb2, hside A hA, hside B hB, hAB]
  constructor
  · intro h; simp at h; omega
  · intro h; rw [h]; simp

end Deg

/-! ### Cycles -/

/-- The graph of a cyclic list. -/
def cycGraph (T : List V) : SimpleGraph V := SimpleGraph.fromRel (CycAdj T)

noncomputable instance (T : List V) : DecidableRel (cycGraph T).Adj := Classical.decRel _

theorem cycGraph_adj {T : List V} {u v : V} : (cycGraph T).Adj u v ↔ u ≠ v ∧ CycAdj T u v := by
  rw [cycGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h, h' | h'⟩
    · exact ⟨h, h'⟩
    · exact ⟨h, h'.symm⟩
  · rintro ⟨h, h'⟩; exact ⟨h, Or.inl h'⟩

/-- A cyclic list without repetition: every vertex has at most two cyclic neighbours. -/
theorem degree_cycGraph_le [Fintype V] {T : List V} (hT : T.Nodup) (v : V) :
    (cycGraph T).degree v ≤ 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hv : v ∈ T
  · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hv
    have hsub : (cycGraph T).neighborFinset (T.get i) ⊆
        {T.get (finRotate _ i), T.get ((finRotate _).symm i)} := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset, cycGraph_adj] at hw
      obtain ⟨j, h | h⟩ := hw.2
      · have hij : j = i := List.nodup_iff_injective_get.mp hT h.1
        subst hij
        rw [← h.2]; exact mem_insert_self _ _
      · have hij : finRotate _ j = i := List.nodup_iff_injective_get.mp hT h.2
        have : j = (finRotate _).symm i := by rw [← hij, Equiv.symm_apply_apply]
        subst this
        rw [← h.1]
        exact mem_insert_of_mem (mem_singleton_self _)
    exact (card_le_card hsub).trans card_le_two
  · have : (cycGraph T).neighborFinset v = ∅ := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, cycGraph_adj, Finset.notMem_empty, iff_false]
      rintro ⟨-, j, h | h⟩
      · exact hv (h.1 ▸ List.get_mem _ _)
      · exact hv (h.2 ▸ List.get_mem _ _)
    rw [this]; simp

end CKLOT
