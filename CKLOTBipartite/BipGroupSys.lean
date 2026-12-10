/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipCyclicSys

/-!
# The cyclic systems `(G_{j,dir}, Q, C_j)` of Lemma 5.5.2 (a6)

For a group `j < K/2`, `grpCl K j Acl Bcl t` is the cluster at position `t` of `C_j`, and
`grpRel R j u w` keeps the arcs `u → w` of `R` (the leftover graph, reserves removed) from a
cluster of `C_j` to the next one. Since every pair of clusters is an arc of exactly one `C_j`, in
exactly one direction (`arc_AB_unique`, `arc_BA_unique`, `arc_AB_BA`), the `G_{j,dir}` are
pairwise disjoint even as undirected graphs (`grpRel_unique`, `grpRel_antisymm`): this is
(a4) of Lemma 5.5.2. `card_grpRel_out/in`: the degree bounds of (a6).
-/

@[expose] public section

namespace CKLOT

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The cluster at position `t` of the cycle `C_j`. -/
def grpCl (K j : ℕ) (Acl Bcl : Fin K → Finset V) (t : Fin (2 * K)) : Finset V :=
  Sum.elim Acl Bcl (cycLab K j t)

/-- The arcs of `R` along `C_j`. -/
def grpRel (K j : ℕ) (Acl Bcl : Fin K → Finset V) (R : V → V → Prop) (u w : V) : Prop :=
  R u w ∧ ∃ t, u ∈ grpCl K j Acl Bcl t ∧ w ∈ grpCl K j Acl Bcl (finRotate (2 * K) t)

section

variable {K : ℕ} {Acl Bcl : Fin K → Finset V}

omit [Fintype V] in
theorem label_unique (hAA : Pairwise fun i j => Disjoint (Acl i) (Acl j))
    (hBB : Pairwise fun i j => Disjoint (Bcl i) (Bcl j)) (hAB : ∀ i j, Disjoint (Acl i) (Bcl j))
    {v : V} {l l' : Fin K ⊕ Fin K} (h : v ∈ Sum.elim Acl Bcl l) (h' : v ∈ Sum.elim Acl Bcl l') :
    l = l' := by
  rcases l with a | b <;> rcases l' with a' | b' <;> simp only [Sum.elim_inl, Sum.elim_inr] at h h'
  · by_contra hne
    exact disjoint_left.1 (hAA fun e => hne (by rw [e])) h h'
  · exact absurd h' (disjoint_left.1 (hAB a b') h)
  · exact absurd h (disjoint_left.1 (hAB a' b) h')
  · by_contra hne
    exact disjoint_left.1 (hBB fun e => hne (by rw [e])) h h'

omit [Fintype V] in
theorem grpCl_disjoint (hAA : Pairwise fun i j => Disjoint (Acl i) (Acl j))
    (hBB : Pairwise fun i j => Disjoint (Bcl i) (Bcl j)) (hAB : ∀ i j, Disjoint (Acl i) (Bcl j))
    (j : ℕ) : Pairwise fun t t' => Disjoint (grpCl K j Acl Bcl t) (grpCl K j Acl Bcl t') := by
  intro t t' hne
  refine disjoint_left.2 fun v h h' => hne ?_
  exact cycLab_injective K j (label_unique hAA hBB hAB h h')

omit [Fintype V] in
theorem exists_grpCl {j : ℕ} {v : V} (hv : (∃ a, v ∈ Acl a) ∨ ∃ b, v ∈ Bcl b) :
    ∃ t, v ∈ grpCl K j Acl Bcl t := by
  rcases hv with ⟨a, ha⟩ | ⟨b, hb⟩
  · obtain ⟨t, ht⟩ := cycLab_surjective K j (Sum.inl a)
    exact ⟨t, by simp [grpCl, ht, ha]⟩
  · obtain ⟨t, ht⟩ := cycLab_surjective K j (Sum.inr b)
    exact ⟨t, by simp [grpCl, ht, hb]⟩

omit [Fintype V] in
theorem grpRel_arc {j : ℕ} {R : V → V → Prop} {u w : V} (h : grpRel K j Acl Bcl R u w) :
    ∃ l₁ l₂, IsCArc K j l₁ l₂ ∧ u ∈ Sum.elim Acl Bcl l₁ ∧ w ∈ Sum.elim Acl Bcl l₂ := by
  obtain ⟨-, t, h1, h2⟩ := h
  exact ⟨_, _, ⟨t, rfl, rfl⟩, h1, h2⟩

omit [Fintype V] in
/-- An undirected pair is an arc of at most one `G_{j,dir}`. -/
theorem grpRel_unique (hAA : Pairwise fun i j => Disjoint (Acl i) (Acl j))
    (hBB : Pairwise fun i j => Disjoint (Bcl i) (Bcl j)) (hAB : ∀ i j, Disjoint (Acl i) (Bcl j))
    {j j' : ℕ} (hj : 2 * j < K) (hj' : 2 * j' < K) {R R' : V → V → Prop} {u w : V}
    (h : grpRel K j Acl Bcl R u w) (h' : grpRel K j' Acl Bcl R' u w) : j = j' := by
  obtain ⟨l₁, l₂, hc, h1, h2⟩ := grpRel_arc h
  obtain ⟨l₁', l₂', hc', h1', h2'⟩ := grpRel_arc h'
  have e1 := label_unique hAA hBB hAB h1 h1'
  have e2 := label_unique hAA hBB hAB h2 h2'
  subst e1 e2
  rcases isCArc_side hc with ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩
  · exact arc_AB_unique hj hj' hc hc'
  · exact arc_BA_unique hj hj' hc hc'

omit [Fintype V] in
/-- No undirected pair is an arc of two `G_{j,dir}` in opposite directions (`K` even). -/
theorem grpRel_antisymm (hK : Even K) (hAA : Pairwise fun i j => Disjoint (Acl i) (Acl j))
    (hBB : Pairwise fun i j => Disjoint (Bcl i) (Bcl j)) (hAB : ∀ i j, Disjoint (Acl i) (Bcl j))
    {j j' : ℕ} {R R' : V → V → Prop} {u w : V}
    (h : grpRel K j Acl Bcl R u w) (h' : grpRel K j' Acl Bcl R' w u) : False := by
  obtain ⟨l₁, l₂, hc, h1, h2⟩ := grpRel_arc h
  obtain ⟨l₁', l₂', hc', h1', h2'⟩ := grpRel_arc h'
  have e1 := label_unique hAA hBB hAB h1 h2'
  have e2 := label_unique hAA hBB hAB h2 h1'
  subst e1 e2
  rcases isCArc_side hc with ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩
  · exact arc_AB_BA hK hc hc'
  · exact arc_AB_BA hK hc' hc

omit [Fintype V] in
/-- Out-degrees of `G_{j,dir}`: the `R`-degree minus the reserve degrees. -/
theorem card_grpRel_out (hAA : Pairwise fun i j => Disjoint (Acl i) (Acl j))
    (hBB : Pairwise fun i j => Disjoint (Bcl i) (Bcl j)) (hAB : ∀ i j, Disjoint (Acl i) (Bcl j))
    (j : ℕ) (R : V → V → Prop) (Hs Hb : V → V → Prop) {t : Fin (2 * K)} {u : V}
    (hu : u ∈ grpCl K j Acl Bcl t) :
    #((grpCl K j Acl Bcl (finRotate (2 * K) t)).filter (R u ·)) ≤
      #((grpCl K j Acl Bcl (finRotate (2 * K) t)).filter
        (grpRel K j Acl Bcl (fun x y => R x y ∧ ¬ Hs x y ∧ ¬ Hb x y) u ·)) +
      #((grpCl K j Acl Bcl (finRotate (2 * K) t)).filter (Hs u ·)) +
      #((grpCl K j Acl Bcl (finRotate (2 * K) t)).filter (Hb u ·)) := by
  set C := grpCl K j Acl Bcl (finRotate (2 * K) t)
  have hs : C.filter (R u ·) ⊆ C.filter (grpRel K j Acl Bcl (fun x y => R x y ∧ ¬ Hs x y ∧
      ¬ Hb x y) u ·) ∪ C.filter (Hs u ·) ∪ C.filter (Hb u ·) := by
    intro w hw
    rw [mem_filter] at hw
    by_cases h1 : Hs u w
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hw.1, h1⟩))
    by_cases h2 : Hb u w
    · exact mem_union_right _ (mem_filter.2 ⟨hw.1, h2⟩)
    exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hw.1, ⟨hw.2, h1, h2⟩, t, hu, hw.1⟩))
  refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
  have := card_union_le (C.filter (grpRel K j Acl Bcl (fun x y => R x y ∧ ¬ Hs x y ∧
      ¬ Hb x y) u ·)) (C.filter (Hs u ·))
  omega

omit [Fintype V] in
/-- In-degrees of `G_{j,dir}`. -/
theorem card_grpRel_in (j : ℕ) (R : V → V → Prop) (Hs Hb : V → V → Prop) {t : Fin (2 * K)} {w : V}
    (hw : w ∈ grpCl K j Acl Bcl (finRotate (2 * K) t)) :
    #((grpCl K j Acl Bcl t).filter (R · w)) ≤
      #((grpCl K j Acl Bcl t).filter
        (grpRel K j Acl Bcl (fun x y => R x y ∧ ¬ Hs x y ∧ ¬ Hb x y) · w)) +
      #((grpCl K j Acl Bcl t).filter (Hs · w)) +
      #((grpCl K j Acl Bcl t).filter (Hb · w)) := by
  set C := grpCl K j Acl Bcl t
  have hs : C.filter (R · w) ⊆ C.filter (grpRel K j Acl Bcl (fun x y => R x y ∧ ¬ Hs x y ∧
      ¬ Hb x y) · w) ∪ C.filter (Hs · w) ∪ C.filter (Hb · w) := by
    intro u hu
    rw [mem_filter] at hu
    by_cases h1 : Hs u w
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hu.1, h1⟩))
    by_cases h2 : Hb u w
    · exact mem_union_right _ (mem_filter.2 ⟨hu.1, h2⟩)
    exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hu.1, ⟨hu.2, h1, h2⟩, t, hu.1, hw⟩))
  refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
  have := card_union_le (C.filter (grpRel K j Acl Bcl (fun x y => R x y ∧ ¬ Hs x y ∧
      ¬ Hb x y) · w)) (C.filter (Hs · w))
  omega

end

end CKLOT
