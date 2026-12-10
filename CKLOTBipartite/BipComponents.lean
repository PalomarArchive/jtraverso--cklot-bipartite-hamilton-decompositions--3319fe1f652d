/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipPendant

/-!
# The path system `M' ∪ M''` of Lemma 4.2.7

`M'` is a matching of `A₀B₀`-edges (pairs `(x, y)`, `x ∈ A₀`, `y ∈ B₀`) and `M''` a matching of
edges inside `A' = A ∪ A₀`. Their union is a path system (memoir proof of Lemma 4.2.7; the memoir
does not argue this — `B₀` vertices have degree `≤ 1` in `M' ∪ M''` and `A`-vertices are not
covered by `M'`): every `M''`-edge `uv` gives the path `μ(u)? u v μ(v)?` (`μ` = `M'`-partner),
and every `M'`-edge `xy` with `x` not covered by `M''` the path `x y`. Interior vertices are
`M''`-vertices with an `M'`-partner, hence in `A₀`.
-/

@[expose] public section

namespace CKLOT

open Finset

variable {V : Type*} [DecidableEq V]

/-- The `M'`-partners of `x` (at most one). -/
noncomputable def partnerList (M₁ : Finset (V × V)) (x : V) : List V :=
  ((M₁.filter fun e => e.1 = x).image Prod.snd).toList

/-- The vertices covered by a set of pairs. -/
def bipPairVerts (M : Finset (V × V)) : Finset V := M.biUnion fun e => {e.1, e.2}

/-- The path through an `M''`-edge. -/
noncomputable def compPath (M₁ : Finset (V × V)) (e : V × V) : List V :=
  partnerList M₁ e.1 ++ [e.1, e.2] ++ partnerList M₁ e.2

/-- The path system `M' ∪ M''`. -/
noncomputable def compSys (M₁ M₂ : Finset (V × V)) : Finset (List V) :=
  M₂.image (compPath M₁) ∪ (M₁.filter fun e => e.1 ∉ bipPairVerts M₂).image fun e => [e.1, e.2]

theorem mem_partnerList {M₁ : Finset (V × V)} {x y : V} :
    y ∈ partnerList M₁ x ↔ (x, y) ∈ M₁ := by
  simp only [partnerList, Finset.mem_toList, mem_image, mem_filter]
  constructor
  · rintro ⟨e, ⟨he, rfl⟩, rfl⟩; exact he
  · intro h; exact ⟨(x, y), ⟨h, rfl⟩, rfl⟩

theorem length_partnerList_le {M₁ : Finset (V × V)}
    (hM₁ : ∀ e ∈ M₁, ∀ e' ∈ M₁, e ≠ e' → e.1 ≠ e'.1 ∧ e.2 ≠ e'.2) (x : V) :
    (partnerList M₁ x).length ≤ 1 := by
  unfold partnerList
  rw [Finset.length_toList]
  refine card_le_one.2 fun a ha b hb => ?_
  obtain ⟨e, he, rfl⟩ := mem_image.1 ha
  obtain ⟨e', he', rfl⟩ := mem_image.1 hb
  rw [mem_filter] at he he'
  by_contra hne
  have hee : e ≠ e' := by rintro rfl; exact hne rfl
  exact (hM₁ e he.1 e' he'.1 hee).1 (he.2.trans he'.2.symm)

theorem mem_bipPairVerts {M : Finset (V × V)} {v : V} :
    v ∈ bipPairVerts M ↔ ∃ e ∈ M, v = e.1 ∨ v = e.2 := by
  simp [bipPairVerts]


theorem mem_compPath {M₁ : Finset (V × V)} {e : V × V} {v : V} :
    v ∈ compPath M₁ e ↔ v = e.1 ∨ v = e.2 ∨ (e.1, v) ∈ M₁ ∨ (e.2, v) ∈ M₁ := by
  simp only [compPath, List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false, mem_partnerList]
  tauto

section Spec

variable [Fintype V] {A A₀ B B₀ : Finset V} {M₁ M₂ : Finset (V × V)}

/-- Hypotheses on `M'` (`M₁`) and `M''` (`M₂`). -/
structure CompHyp (G : SimpleGraph V) (A A₀ B B₀ : Finset V) (M₁ M₂ : Finset (V × V)) : Prop where
  part : IsPart4 A A₀ B B₀
  h1 : ∀ e ∈ M₁, e.1 ∈ A₀ ∧ e.2 ∈ B₀ ∧ G.Adj e.1 e.2
  h1m : ∀ e ∈ M₁, ∀ e' ∈ M₁, e ≠ e' → e.1 ≠ e'.1 ∧ e.2 ≠ e'.2
  h2 : ∀ e ∈ M₂, e.1 ∈ A ∪ A₀ ∧ e.2 ∈ A ∪ A₀ ∧ G.Adj e.1 e.2
  h2m : ∀ e ∈ M₂, ∀ e' ∈ M₂, e ≠ e' → e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2

variable {G : SimpleGraph V}

theorem CompHyp.B0_notA (hC : CompHyp G A A₀ B B₀ M₁ M₂) {y : V} (hy : y ∈ B₀) : y ∉ A ∪ A₀ :=
  fun h => disjoint_left.1 hC.part.disjoint_AB h (mem_union_right _ hy)

theorem CompHyp.src_eq (hC : CompHyp G A A₀ B B₀ M₁ M₂) {x x' y : V} (h : (x, y) ∈ M₁)
    (h' : (x', y) ∈ M₁) : x = x' := by
  by_contra hne
  exact (hC.h1m _ h _ h' (by simpa using hne)).2 rfl

theorem CompHyp.eq_of_meet (hC : CompHyp G A A₀ B B₀ M₁ M₂) {e e' : V × V} (he : e ∈ M₂)
    (he' : e' ∈ M₂) (h : e.1 = e'.1 ∨ e.1 = e'.2 ∨ e.2 = e'.1 ∨ e.2 = e'.2) : e = e' := by
  by_contra hne
  have := hC.h2m e he e' he' hne
  tauto

/-- A vertex lies on at most one path through an `M''`-edge. -/
theorem CompHyp.compPath_unique (hC : CompHyp G A A₀ B B₀ M₁ M₂) {e e' : V × V} (he : e ∈ M₂)
    (he' : e' ∈ M₂) {v : V} (hv : v ∈ compPath M₁ e) (hv' : v ∈ compPath M₁ e') : e = e' := by
  have hA : ∀ f ∈ M₂, ∀ w, (w = f.1 ∨ w = f.2) → w ∈ A ∪ A₀ := by
    rintro f hf w (rfl | rfl)
    · exact (hC.h2 f hf).1
    · exact (hC.h2 f hf).2.1
  rcases mem_compPath.1 hv with h | h | h | h <;> rcases mem_compPath.1 hv' with h' | h' | h' | h'
  all_goals first
    | exact hC.eq_of_meet he he' (by subst h; tauto)
    | exact absurd (hA e he v (by tauto)) (hC.B0_notA (hC.h1 _ h').2.1)
    | exact absurd (hA e' he' v (by tauto)) (hC.B0_notA (hC.h1 _ h).2.1)
    | exact hC.eq_of_meet he he' (by have := hC.src_eq h h'; tauto)

/-- A path `x y` of an `M'`-edge off `V(M'')` meets no path through an `M''`-edge. -/
theorem compPath_disjoint_edge (hC : CompHyp G A A₀ B B₀ M₁ M₂) {e f : V × V} (he : e ∈ M₂)
    (hf : f ∈ M₁.filter fun e => e.1 ∉ bipPairVerts M₂) (v : V) (hv : v ∈ [f.1, f.2]) :
    v ∉ compPath M₁ e := by
  intro hve
  obtain ⟨hfM, hfV⟩ := mem_filter.1 hf
  have hfx := hC.h1 f hfM
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · rcases mem_compPath.1 hve with h | h | h | h
    · exact hfV (mem_bipPairVerts.2 ⟨e, he, Or.inl h⟩)
    · exact hfV (mem_bipPairVerts.2 ⟨e, he, Or.inr h⟩)
    · exact hC.B0_notA (hC.h1 _ h).2.1 (mem_union_right _ hfx.1)
    · exact hC.B0_notA (hC.h1 _ h).2.1 (mem_union_right _ hfx.1)
  · rcases mem_compPath.1 hve with h | h | h | h
    · exact hC.B0_notA hfx.2.1 (h ▸ (hC.h2 e he).1)
    · exact hC.B0_notA hfx.2.1 (h ▸ (hC.h2 e he).2.1)
    · have := hC.src_eq h (show (f.1, f.2) ∈ M₁ from hfM)
      exact hfV (mem_bipPairVerts.2 ⟨e, he, Or.inl this.symm⟩)
    · have := hC.src_eq h (show (f.1, f.2) ∈ M₁ from hfM)
      exact hfV (mem_bipPairVerts.2 ⟨e, he, Or.inr this.symm⟩)

/-- `M' ∪ M''` is a path system whose interior vertices lie in `A₀`. -/
theorem compSys_spec (hC : CompHyp G A A₀ B B₀ M₁ M₂) :
    IsPathSys G.Adj (compSys M₁ M₂) ∧
      ∀ p ∈ compSys M₁ M₂, ∀ v ∈ p.tail.dropLast, v ∈ A₀ ∪ B₀ := by
  have hpl := length_partnerList_le hC.h1m
  have hne12 : ∀ e ∈ M₂, e.1 ≠ e.2 := fun e he => (hC.h2 e he).2.2.ne
  have n1 : ∀ l : List V, l.length ≤ 1 → l.Nodup := by
    intro l hl
    match l, hl with
    | [], _ => exact List.nodup_nil
    | [_], _ => exact List.nodup_singleton _
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro L hL
    rcases mem_union.1 hL with h | h
    · obtain ⟨e, -, rfl⟩ := mem_image.1 h; simp [compPath]; omega
    · obtain ⟨e, -, rfl⟩ := mem_image.1 h; simp
  · intro L hL
    rcases mem_union.1 hL with h | h
    · obtain ⟨e, he, rfl⟩ := mem_image.1 h
      have he1 := (hC.h2 e he).1
      have he2 := (hC.h2 e he).2.1
      refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨n1 _ (hpl _), ?_, ?_⟩, n1 _ (hpl _), ?_⟩
      · simp [hne12 e he]
      · intro a ha b hb hab
        subst hab
        have hy := (hC.h1 _ (mem_partnerList.1 ha)).2.1
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact hC.B0_notA hy he1
        · exact hC.B0_notA hy he2
      · intro a ha b hb hab
        subst hab
        have hy := (hC.h1 _ (mem_partnerList.1 hb)).2.1
        rcases List.mem_append.1 ha with ha | ha
        · exact hne12 e he (hC.src_eq (mem_partnerList.1 ha) (mem_partnerList.1 hb))
        · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact hC.B0_notA hy he1
          · exact hC.B0_notA hy he2
    · obtain ⟨e, he, rfl⟩ := mem_image.1 h
      have := hC.h1 e (mem_filter.1 he).1
      simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]
      exact this.2.2.ne
  · intro L hL L' hL' hne v hv hv'
    rcases mem_union.1 hL with h | h <;> rcases mem_union.1 hL' with h' | h'
    · obtain ⟨e, he, rfl⟩ := mem_image.1 h
      obtain ⟨e', he', rfl⟩ := mem_image.1 h'
      exact hne (congrArg _ (hC.compPath_unique he he' hv hv'))
    · obtain ⟨e, he, rfl⟩ := mem_image.1 h
      obtain ⟨f, hf, rfl⟩ := mem_image.1 h'
      exact absurd hv (compPath_disjoint_edge hC he hf v hv')
    · obtain ⟨f, hf, rfl⟩ := mem_image.1 h
      obtain ⟨e, he, rfl⟩ := mem_image.1 h'
      exact absurd hv' (compPath_disjoint_edge hC he hf v hv)
    · obtain ⟨f, hf, rfl⟩ := mem_image.1 h
      obtain ⟨f', hf', rfl⟩ := mem_image.1 h'
      have hff : f ≠ f' := by rintro rfl; exact hne rfl
      have hm := hC.h1m f (mem_filter.1 hf).1 f' (mem_filter.1 hf').1 hff
      have hA0 := (hC.h1 f (mem_filter.1 hf).1)
      have hA0' := (hC.h1 f' (mem_filter.1 hf').1)
      have hdA0B0 : ∀ w, w ∈ A₀ → w ∈ B₀ → False := fun w h1 h2 =>
        hC.B0_notA h2 (mem_union_right _ h1)
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv hv'
      rcases hv with rfl | rfl <;> rcases hv' with e1 | e1
      · exact hm.1 e1
      · exact hdA0B0 _ hA0.1 (e1 ▸ hA0'.2.1)
      · exact hdA0B0 _ (e1 ▸ hA0'.1) hA0.2.1
      · exact hm.2 e1
  · intro L hL
    rcases mem_union.1 hL with h | h
    · obtain ⟨e, he, rfl⟩ := mem_image.1 h
      have hR : ∀ a b, (a, b) ∈ M₁ → G.Adj a b := fun a b hab => (hC.h1 _ hab).2.2
      refine List.isChain_append.2 ⟨List.isChain_append.2 ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · have := hpl e.1
        match hl : partnerList M₁ e.1, this with
        | [], _ => exact List.isChain_nil
        | [_], _ => exact List.isChain_singleton _
      · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact (hC.h2 e he).2.2
      · intro a ha b hb
        have ha' := mem_partnerList.1 (List.mem_of_mem_getLast? ha)
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        subst hb
        exact (hR _ _ ha').symm
      · have := hpl e.2
        match hl : partnerList M₁ e.2, this with
        | [], _ => exact List.isChain_nil
        | [_], _ => exact List.isChain_singleton _
      · intro a ha b hb
        have hb' := mem_partnerList.1 (List.mem_of_mem_head? hb)
        rw [List.getLast?_append] at ha
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some_or,
          Option.mem_def, Option.some.injEq] at ha
        subst ha
        exact hR _ _ hb'
    · obtain ⟨f, hf, rfl⟩ := mem_image.1 h
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact (hC.h1 f (mem_filter.1 hf).1).2.2
  · intro L hL v hv
    rcases mem_union.1 hL with h | h
    · obtain ⟨e, he, rfl⟩ := mem_image.1 h
      rcases mem_tail_dropLast_ext (hpl e.1) (hpl e.2) (by simp) hv with h | ⟨hne, hh⟩ | ⟨hne, hh⟩
      · simp at h
      · simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
        exact mem_union_left _ (hC.h1 _ (mem_partnerList.1 hy)).1
      · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hh
        subst hh
        obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
        exact mem_union_left _ (hC.h1 _ (mem_partnerList.1 hy)).1
    · obtain ⟨f, -, rfl⟩ := mem_image.1 h
      simp at hv

end Spec

end CKLOT
