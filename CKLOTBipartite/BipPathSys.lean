/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipBalanced

/-!
# Path systems and `A₀B₀`-path systems (CKLOT, §4.2)

A path system is recorded explicitly as a finite set `P` of vertex lists (`IsPathSys R P`: each has
at least two vertices, no repetition, consecutive vertices `R`-related, distinct paths
vertex-disjoint). Its edge relation is `psAdj P` (consecutive in some path, either orientation).

`IsA0B0Sys A A₀ B B₀ P` (memoir before Proposition 4.2.5): endpoints in `A ∪ B`, interior
vertices in `A₀ ∪ B₀`, and every vertex of `A₀ ∪ B₀` lies on a path (hence is interior).

* `mem_iff_head_last_inner`: a vertex of a path is its first or last vertex or interior;
* `card_filter_mem_paths`: the vertices of `A` covered by an `A₀B₀`-path system are exactly its
  endpoints in `A`: `|A ∩ V(P)| = #{p : head p ∈ A} + #{p : last p ∈ A}`.
-/

@[expose] public section

namespace CKLOT

open Finset

variable {V : Type*} [DecidableEq V]

/-- A path system with edges in `R`. -/
structure IsPathSys (R : V → V → Prop) (P : Finset (List V)) : Prop where
  len : ∀ p ∈ P, 2 ≤ p.length
  nodup : ∀ p ∈ P, p.Nodup
  disj : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ v ∈ p, v ∉ q
  chain : ∀ p ∈ P, p.IsChain R

/-- `u, v` are consecutive on some path of `P`. -/
def psAdj (P : Finset (List V)) (u v : V) : Prop :=
  ∃ p ∈ P, [u, v] <:+: p ∨ [v, u] <:+: p

theorem isChain_infix_pair : ∀ l : List V, l.IsChain (fun u v => [u, v] <:+: l)
  | [] => List.isChain_nil
  | [a] => List.isChain_singleton a
  | a :: b :: t => by
    rw [List.isChain_cons_cons]
    refine ⟨⟨[], t, rfl⟩, ?_⟩
    exact (isChain_infix_pair (b :: t)).imp fun u v h => h.trans (List.suffix_cons a _).isInfix

theorem isChain_psAdj {P : Finset (List V)} {p : List V} (hp : p ∈ P) : p.IsChain (psAdj P) :=
  (isChain_infix_pair p).imp fun _ _ h => ⟨p, hp, Or.inl h⟩

theorem psAdj.symm {P : Finset (List V)} {u v : V} (h : psAdj P u v) : psAdj P v u := by
  obtain ⟨p, hp, h⟩ := h; exact ⟨p, hp, h.symm⟩

/-- An `A₀B₀`-path system. -/
structure IsA0B0Sys (A A₀ B B₀ : Finset V) (P : Finset (List V)) : Prop where
  head_mem : ∀ p ∈ P, ∀ a ∈ p.head?, a ∈ A ∪ B
  last_mem : ∀ p ∈ P, ∀ a ∈ p.getLast?, a ∈ A ∪ B
  inner : ∀ p ∈ P, ∀ v ∈ p.tail.dropLast, v ∈ A₀ ∪ B₀
  cover : ∀ v ∈ A₀ ∪ B₀, ∃ p ∈ P, v ∈ p

theorem mem_iff_head_last_inner {p : List V} {v : V} :
    v ∈ p ↔ p.head? = some v ∨ p.getLast? = some v ∨ v ∈ p.tail.dropLast := by
  constructor
  · intro hv
    cases p with
    | nil => simp at hv
    | cons a l =>
      rcases List.mem_cons.1 hv with rfl | hl
      · exact Or.inl rfl
      · right
        rcases List.eq_nil_or_concat l with rfl | ⟨l', b, rfl⟩
        · exact absurd hl List.not_mem_nil
        · simp only [List.concat_eq_append, List.mem_append, List.mem_singleton] at hl
          rcases hl with h | rfl
          · right; simpa using h
          · left
            have e : ∀ w : List V, w = (a :: l') ++ [v] → w.getLast? = some v := fun w hw => by
              rw [hw, List.getLast?_append]; simp
            exact e _ (by simp)
  · rintro (h | h | h)
    · exact List.mem_of_mem_head? h
    · exact List.mem_of_mem_getLast? h
    · exact List.mem_of_mem_tail (List.dropLast_subset _ h)

/-- In a path with at least two vertices and no repetition, the first and last vertices differ. -/
theorem head_ne_last {p : List V} (hp : 2 ≤ p.length) (hnd : p.Nodup) {a b : V}
    (ha : p.head? = some a) (hb : p.getLast? = some b) : a ≠ b := by
  rintro rfl
  cases p with
  | nil => simp at hp
  | cons x l =>
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    have hl : l ≠ [] := by rintro rfl; simp at hp
    rw [List.getLast?_cons, List.getLast?_eq_getLast hl] at hb
    simp only [Option.getD_some, Option.some.injEq] at hb
    have : l.getLast hl ∈ l := List.getLast_mem hl
    rw [hb] at this
    exact (List.nodup_cons.1 hnd).1 this

theorem exists_head_last {p : List V} (hp : 2 ≤ p.length) :
    ∃ a b, p.head? = some a ∧ p.getLast? = some b := by
  have hne : p ≠ [] := by rintro rfl; simp at hp
  cases p with
  | nil => exact absurd rfl hne
  | cons a l => exact ⟨a, _, rfl, List.getLast?_eq_getLast hne⟩

/-- The vertices of `S` on a path whose interior avoids `S` are its endpoints in `S`. -/
theorem card_toFinset_filter {S : Finset V} {p : List V} (hp : 2 ≤ p.length) (hnd : p.Nodup)
    (hin : ∀ v ∈ p.tail.dropLast, v ∉ S) :
    #(p.toFinset.filter (· ∈ S)) = (if ∃ a ∈ p.head?, a ∈ S then 1 else 0) +
      (if ∃ a ∈ p.getLast?, a ∈ S then 1 else 0) := by
  obtain ⟨a, b, ha, hb⟩ := exists_head_last hp
  have hab := head_ne_last hp hnd ha hb
  have heq : p.toFinset.filter (· ∈ S) = ({a, b} : Finset V).filter (· ∈ S) := by
    ext v
    simp only [mem_filter, List.mem_toFinset, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hv, hvS⟩
      refine ⟨?_, hvS⟩
      rcases mem_iff_head_last_inner.1 hv with h | h | h
      · exact Or.inl (Option.some_inj.1 (ha.symm.trans h)).symm
      · exact Or.inr (Option.some_inj.1 (hb.symm.trans h)).symm
      · exact absurd hvS (hin v h)
    · rintro ⟨rfl | rfl, hvS⟩
      · exact ⟨List.mem_of_mem_head? ha, hvS⟩
      · exact ⟨List.mem_of_mem_getLast? hb, hvS⟩
  have h1 : (∃ x ∈ p.head?, x ∈ S) ↔ a ∈ S := by simp [ha]
  have h2 : (∃ x ∈ p.getLast?, x ∈ S) ↔ b ∈ S := by simp [hb]
  rw [heq]
  simp only [h1, h2]
  by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S
  · have hsub : ∀ x ∈ ({a, b} : Finset V), x ∈ S := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact haS
      · rw [mem_singleton.1 hx]; exact hbS
    rw [filter_true_of_mem hsub, card_pair hab]
    simp [haS, hbS]
  · rw [filter_insert, filter_singleton]; simp [haS, hbS]
  · rw [filter_insert, filter_singleton]; simp [haS, hbS]
  · rw [filter_insert, filter_singleton]; simp [haS, hbS]

theorem tail_dropLast_reverse (l : List V) :
    l.reverse.tail.dropLast = l.tail.dropLast.reverse := by
  rcases List.eq_nil_or_concat l with rfl | ⟨m, y, rfl⟩
  · rfl
  · rcases m with _ | ⟨x, m'⟩
    · simp
    · simp [List.dropLast_concat]

/-- Reversing some of the paths of a path system (with a symmetric edge relation). -/
theorem IsPathSys.orient {R : V → V → Prop} (hR : ∀ u v, R u v → R v u) {P : Finset (List V)}
    (hP : IsPathSys R P) (c : List V → Prop) [DecidablePred c] :
    IsPathSys R (P.image fun p => if c p then p.reverse else p) := by
  have hmem : ∀ p : List V, ∀ v, v ∈ (if c p then p.reverse else p) ↔ v ∈ p := by
    intro p v; split_ifs <;> simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p' hp'
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hp'
    split_ifs <;> simp [hP.len p hp]
  · intro p' hp'
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hp'
    split_ifs
    · exact List.nodup_reverse.2 (hP.nodup p hp)
    · exact hP.nodup p hp
  · intro p' hp' q' hq' hne v hv hv'
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hp'
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hq'
    have hpq : p ≠ q := by rintro rfl; exact hne rfl
    exact hP.disj p hp q hq hpq v ((hmem p v).1 hv) ((hmem q v).1 hv')
  · intro p' hp'
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hp'
    split_ifs
    · rw [List.isChain_reverse]
      exact (hP.chain p hp).imp fun a b h => hR a b h
    · exact hP.chain p hp

theorem IsA0B0Sys.orient {A A₀ B B₀ : Finset V} {P : Finset (List V)} (hQ : IsA0B0Sys A A₀ B B₀ P)
    (c : List V → Prop) [DecidablePred c] :
    IsA0B0Sys A A₀ B B₀ (P.image fun p => if c p then p.reverse else p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p' hp' a ha
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hp'
    split_ifs at ha
    · rw [List.head?_reverse] at ha; exact hQ.last_mem p hp a ha
    · exact hQ.head_mem p hp a ha
  · intro p' hp' a ha
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hp'
    split_ifs at ha
    · rw [List.getLast?_reverse] at ha; exact hQ.head_mem p hp a ha
    · exact hQ.last_mem p hp a ha
  · intro p' hp' v hv
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hp'
    split_ifs at hv
    · rw [tail_dropLast_reverse, List.mem_reverse] at hv; exact hQ.inner p hp v hv
    · exact hQ.inner p hp v hv
  · intro v hv
    obtain ⟨p, hp, hvp⟩ := hQ.cover v hv
    refine ⟨_, mem_image_of_mem _ hp, ?_⟩
    split_ifs <;> simp [hvp]

theorem mem_orient_iff {c : List V → Prop} [DecidablePred c] {P : Finset (List V)} {v : V} :
    (∃ p ∈ P.image (fun p => if c p then p.reverse else p), v ∈ p) ↔ ∃ p ∈ P, v ∈ p := by
  constructor
  · rintro ⟨p', hp', hv⟩
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hp'
    refine ⟨p, hp, ?_⟩
    split_ifs at hv <;> simpa using hv
  · rintro ⟨p, hp, hv⟩
    refine ⟨_, mem_image_of_mem _ hp, ?_⟩
    split_ifs <;> simp [hv]

/-- **Endpoint count.** The vertices of `S` covered by a path system whose interiors avoid `S`
are its endpoints in `S`. -/
theorem card_filter_mem_paths [Fintype V] {R : V → V → Prop} {P : Finset (List V)}
    (hP : IsPathSys R P) {S : Finset V} (hin : ∀ p ∈ P, ∀ v ∈ p.tail.dropLast, v ∉ S) :
    #(S.filter fun v => ∃ p ∈ P, v ∈ p) =
      #(P.filter fun p => ∃ a ∈ p.head?, a ∈ S) + #(P.filter fun p => ∃ a ∈ p.getLast?, a ∈ S) := by
  classical
  have hU : S.filter (fun v => ∃ p ∈ P, v ∈ p) = P.biUnion fun p => p.toFinset.filter (· ∈ S) := by
    ext v
    simp only [mem_filter, mem_biUnion, List.mem_toFinset]
    constructor
    · rintro ⟨hvS, p, hp, hv⟩; exact ⟨p, hp, hv, hvS⟩
    · rintro ⟨p, hp, hv, hvS⟩; exact ⟨hvS, p, hp, hv⟩
  rw [hU, card_biUnion]
  · rw [sum_congr rfl fun p hp => card_toFinset_filter (hP.len p hp) (hP.nodup p hp) (hin p hp),
      sum_add_distrib, sum_boole, sum_boole]
    simp
  · intro p hp q hq hpq
    rw [Function.onFun, disjoint_left]
    intro v hv hv'
    simp only [mem_filter, List.mem_toFinset] at hv hv'
    exact hP.disj p hp q hq hpq v hv.1 hv'.1

end CKLOT
