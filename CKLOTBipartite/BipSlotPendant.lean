/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipLemma438Main

/-!
# Pendant extension with prescribed pendant vertices (for Lemma 4.3.9)

`slot_extension`: every `x ∈ W` of a path system `P` has *slots* `slotUsed P W x k` (`k : Fin 2`):
slot `0` if `x` is a head of a path of `P` or lies on no path, slot `1` if `x` is a last vertex or
lies on no path; interior vertices have no slot. Given prescribed vertices `f x k` for the used
slots (injective, fresh, `R`-adjacent to `x`), the lists `pendExt W f p` and `[f x 0, x, f x 1]`
form a path system `P'` whose edges are those of `P` plus exactly the pendant edges `x f(x,k)` of
the used slots, and in which every `x ∈ W` is an interior vertex. Unlike
`exists_pendant_extension`, the pendant vertices are prescribed (and only the used slots need to
be fresh), as needed in Lemma 4.3.9, where *all* edges of `G*[A₀, B]` must be used.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The slot `k` of `x ∈ W` is used. -/
def slotUsed (P : Finset (List V)) (W : Finset V) (x : V) (k : Fin 2) : Prop :=
  x ∈ W ∧ ((k = 0 ∧ ∃ p ∈ P, p.head? = some x) ∨ (k = 1 ∧ ∃ p ∈ P, p.getLast? = some x) ∨
    ¬ ∃ p ∈ P, x ∈ p)

theorem slotUsed_head {P : Finset (List V)} {W : Finset V} {x : V} (hx : x ∈ W) {p : List V}
    (hp : p ∈ P) (h : p.head? = some x) : slotUsed P W x 0 :=
  ⟨hx, Or.inl ⟨rfl, p, hp, h⟩⟩

theorem slotUsed_last {P : Finset (List V)} {W : Finset V} {x : V} (hx : x ∈ W) {p : List V}
    (hp : p ∈ P) (h : p.getLast? = some x) : slotUsed P W x 1 :=
  ⟨hx, Or.inr (Or.inl ⟨rfl, p, hp, h⟩)⟩

theorem slotUsed_free {P : Finset (List V)} {W : Finset V} {x : V} (hx : x ∈ W)
    (h : ¬ ∃ p ∈ P, x ∈ p) (k : Fin 2) : slotUsed P W x k :=
  ⟨hx, Or.inr (Or.inr h)⟩

theorem mem_tail_dropLast_of_split {P S : List V} {x : V} (hP : P ≠ []) (hS : S ≠ []) :
    x ∈ (P ++ x :: S).tail.dropLast := by
  obtain ⟨p, P', rfl⟩ := List.exists_cons_of_ne_nil hP
  obtain ⟨S', s, rfl⟩ := (List.eq_nil_or_concat S).resolve_left hS
  simp only [List.cons_append, List.tail_cons, List.concat_eq_append]
  rw [show P' ++ x :: (S' ++ [s]) = (P' ++ x :: S') ++ [s] by simp, List.dropLast_concat]
  simp

/-- **Pendant extension with prescribed pendant vertices.** -/
theorem slot_extension {R : V → V → Prop} (hRs : ∀ u v, R u v → R v u) {P : Finset (List V)}
    (hP : IsPathSys R P) (W : Finset V) (f : V → Fin 2 → V)
    (hfinj : ∀ x k y l, slotUsed P W x k → slotUsed P W y l → f x k = f y l → x = y ∧ k = l)
    (hfP : ∀ x k, slotUsed P W x k → ∀ p ∈ P, f x k ∉ p)
    (hfW : ∀ x k, slotUsed P W x k → f x k ∉ W)
    (hfR : ∀ x k, slotUsed P W x k → R x (f x k)) :
    ∃ P' : Finset (List V), IsPathSys R P' ∧ (∀ p ∈ P, ∃ p' ∈ P', p <:+: p') ∧
      (∀ p' ∈ P', ∀ v ∈ p', (∃ p ∈ P, v ∈ p) ∨ v ∈ W ∨ ∃ x k, slotUsed P W x k ∧ v = f x k) ∧
      (∀ p' ∈ P', ∀ u v, [u, v] <:+: p' → psAdj P u v ∨
        (∃ k, slotUsed P W u k ∧ v = f u k) ∨ (∃ k, slotUsed P W v k ∧ u = f v k)) ∧
      (∀ x k, slotUsed P W x k → psAdj P' x (f x k)) ∧
      (∀ p' ∈ P', ∀ v ∈ p'.tail.dropLast, (∃ p ∈ P, v ∈ p.tail.dropLast) ∨ v ∈ W) ∧
      (∀ x ∈ W, ∃ p' ∈ P', x ∈ p'.tail.dropLast) ∧ #P' ≤ #P + #W := by
  classical
  set U := W.filter fun x => ¬ ∃ p ∈ P, x ∈ p with hU
  let newP : V → List V := fun x => [f x 0, x, f x 1]
  have hU0 : ∀ x ∈ U, slotUsed P W x 0 := fun x hx =>
    slotUsed_free (mem_filter.1 hx).1 (mem_filter.1 hx).2 0
  have hU1 : ∀ x ∈ U, slotUsed P W x 1 := fun x hx =>
    slotUsed_free (mem_filter.1 hx).1 (mem_filter.1 hx).2 1
  -- front/back vertices come from used slots
  have hfront : ∀ p ∈ P, ∀ v ∈ frontExt W f p, ∃ h, p.head? = some h ∧ slotUsed P W h 0 ∧
      v = f h 0 := by
    intro p hp v hv
    obtain ⟨h, hh, hhW, rfl⟩ := mem_frontExt.1 hv
    exact ⟨h, hh, slotUsed_head hhW hp hh, rfl⟩
  have hback : ∀ p ∈ P, ∀ v ∈ backExt W f p, ∃ h, p.getLast? = some h ∧ slotUsed P W h 1 ∧
      v = f h 1 := by
    intro p hp v hv
    obtain ⟨h, hh, hhW, rfl⟩ := mem_backExt.1 hv
    exact ⟨h, hh, slotUsed_last hhW hp hh, rfl⟩
  have anchor_p : ∀ p ∈ P, ∀ v ∈ pendExt W f p, v ∈ p ∨ ∃ h k, h ∈ p ∧ slotUsed P W h k ∧
      v = f h k := by
    intro p hp v hv
    rcases List.mem_append.1 hv with hv | hv
    · rcases List.mem_append.1 hv with hv | hv
      · obtain ⟨h, hh, hu, rfl⟩ := hfront p hp v hv
        exact Or.inr ⟨h, 0, List.mem_of_mem_head? hh, hu, rfl⟩
      · exact Or.inl hv
    · obtain ⟨h, hh, hu, rfl⟩ := hback p hp v hv
      exact Or.inr ⟨h, 1, List.mem_of_mem_getLast? hh, hu, rfl⟩
  have anchor_x : ∀ x ∈ U, ∀ v ∈ newP x, v = x ∨ ∃ k, v = f x k := by
    intro x _ v hv
    simp only [newP, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact Or.inr ⟨0, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨1, rfl⟩
  refine ⟨P.image (pendExt W f) ∪ U.image newP, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- lengths
    intro L hL
    rcases mem_union.1 hL with h | h
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 h
      have := hP.len p hp
      simp only [pendExt, List.length_append]; omega
    · obtain ⟨x, -, rfl⟩ := mem_image.1 h; simp [newP]
  · -- no repetition
    intro L hL
    rcases mem_union.1 hL with h | h
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 h
      have n1 : ∀ l : List V, l.length ≤ 1 → l.Nodup := by
        intro l hl
        match l, hl with
        | [], _ => exact List.nodup_nil
        | [_], _ => exact List.nodup_singleton _
      refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨n1 _ (length_frontExt_le W f p),
        hP.nodup p hp, ?_⟩, n1 _ (length_backExt_le W f p), ?_⟩
      · intro a ha b hb hab
        obtain ⟨h, -, hu, rfl⟩ := hfront p hp a ha
        exact hfP h 0 hu p hp (hab ▸ hb)
      · intro a ha b hb hab
        obtain ⟨l, -, hu, rfl⟩ := hback p hp b hb
        rcases List.mem_append.1 ha with ha | ha
        · obtain ⟨h, -, hu', rfl⟩ := hfront p hp a ha
          exact absurd (hfinj h 0 l 1 hu' hu hab).2 (by decide)
        · exact hfP l 1 hu p hp (hab ▸ ha)
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 h
      have hxW := (mem_filter.1 hx).1
      have h01 : f x 0 ≠ f x 1 := fun e => by
        have := (hfinj x 0 x 1 (hU0 x hx) (hU1 x hx) e).2; exact absurd this (by decide)
      simp only [newP, List.nodup_cons, List.mem_cons, List.mem_singleton, not_or,
        List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨fun e => hfW x 0 (hU0 x hx) (by rw [e]; exact hxW), h01⟩,
        fun e => hfW x 1 (hU1 x hx) (by rw [← e]; exact hxW)⟩
  · -- distinct paths are vertex-disjoint
    intro L hL L' hL' hne v hv hv'
    rcases mem_union.1 hL with h1 | h1 <;> rcases mem_union.1 hL' with h2 | h2
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 h1
      obtain ⟨q, hq, rfl⟩ := mem_image.1 h2
      have hpq : p ≠ q := by rintro rfl; exact hne rfl
      rcases anchor_p p hp v hv with h | ⟨h, k, hhp, hu, rfl⟩ <;>
        rcases anchor_p q hq _ hv' with h' | ⟨h', k', hhq, hu', e⟩
      · exact hP.disj p hp q hq hpq v h h'
      · exact hfP h' k' hu' p hp (e ▸ h)
      · exact hfP h k hu q hq h'
      · obtain ⟨rfl, -⟩ := hfinj h k h' k' hu hu' e
        exact hP.disj p hp q hq hpq h hhp hhq
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 h1
      obtain ⟨x, hx, rfl⟩ := mem_image.1 h2
      have hxW := (mem_filter.1 hx).1
      have hxP := (mem_filter.1 hx).2
      rcases anchor_p p hp v hv with h | ⟨h, k, hhp, hu, rfl⟩ <;>
        rcases anchor_x x hx _ hv' with e | ⟨k', e⟩
      · exact hxP ⟨p, hp, e ▸ h⟩
      · exact hfP x k' (slotUsed_free hxW hxP k') p hp (e ▸ h)
      · exact hfW h k hu (e ▸ hxW)
      · obtain ⟨rfl, -⟩ := hfinj h k x k' hu (slotUsed_free hxW hxP k') e
        exact hxP ⟨p, hp, hhp⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 h1
      obtain ⟨p, hp, rfl⟩ := mem_image.1 h2
      have hxW := (mem_filter.1 hx).1
      have hxP := (mem_filter.1 hx).2
      rcases anchor_p p hp v hv' with h | ⟨h, k, hhp, hu, rfl⟩ <;>
        rcases anchor_x x hx _ hv with e | ⟨k', e⟩
      · exact hxP ⟨p, hp, e ▸ h⟩
      · exact hfP x k' (slotUsed_free hxW hxP k') p hp (e ▸ h)
      · exact hfW h k hu (e ▸ hxW)
      · obtain ⟨rfl, -⟩ := hfinj h k x k' hu (slotUsed_free hxW hxP k') e
        exact hxP ⟨p, hp, hhp⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 h1
      obtain ⟨y, hy, rfl⟩ := mem_image.1 h2
      have hxW := (mem_filter.1 hx).1
      have hyW := (mem_filter.1 hy).1
      have hxy : x ≠ y := by rintro rfl; exact hne rfl
      rcases anchor_x x hx v hv with e | ⟨k, e⟩ <;> rcases anchor_x y hy v hv' with e' | ⟨k', e'⟩
      · exact hxy (e.symm.trans e')
      · exact hfW y k' (slotUsed_free hyW (mem_filter.1 hy).2 k') (e' ▸ e ▸ hxW)
      · exact hfW x k (slotUsed_free hxW (mem_filter.1 hx).2 k) (e ▸ e' ▸ hyW)
      · exact hxy (hfinj x k y k' (slotUsed_free hxW (mem_filter.1 hx).2 k)
          (slotUsed_free hyW (mem_filter.1 hy).2 k') (e.symm.trans e')).1
  · -- chains
    intro L hL
    rcases mem_union.1 hL with h | h
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 h
      have hFc : (frontExt W f p ++ p).IsChain R := by
        refine List.isChain_append.2 ⟨?_, hP.chain p hp, ?_⟩
        · have := length_frontExt_le W f p
          match frontExt W f p, this with
          | [], _ => exact List.isChain_nil
          | [_], _ => exact List.isChain_singleton _
        · intro a ha b hb
          obtain ⟨h, hh, hu, rfl⟩ := hfront p hp a (List.mem_of_mem_getLast? ha)
          have : b = h := Option.some_inj.1 (hb.symm.trans hh)
          subst this
          exact hRs _ _ (hfR _ _ hu)
      show (frontExt W f p ++ p ++ backExt W f p).IsChain R
      refine List.isChain_append.2 ⟨hFc, ?_, ?_⟩
      · have := length_backExt_le W f p
        match backExt W f p, this with
        | [], _ => exact List.isChain_nil
        | [_], _ => exact List.isChain_singleton _
      · intro a ha b hb
        obtain ⟨l, hl, hu, rfl⟩ := hback p hp b (List.mem_of_mem_head? hb)
        rw [List.getLast?_append, hl] at ha
        have : a = l := by simpa using ha.symm
        subst this
        exact hfR _ _ hu
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 h
      simp only [newP, List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨hRs _ _ (hfR _ _ (hU0 x hx)), hfR _ _ (hU1 x hx)⟩
  · intro p hp
    exact ⟨pendExt W f p, mem_union_left _ (mem_image_of_mem _ hp),
      ⟨frontExt W f p, backExt W f p, rfl⟩⟩
  · intro L hL v hv
    rcases mem_union.1 hL with h | h
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 h
      rcases anchor_p p hp v hv with h | ⟨x, k, -, hu, rfl⟩
      · exact Or.inl ⟨p, hp, h⟩
      · exact Or.inr (Or.inr ⟨x, k, hu, rfl⟩)
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 h
      rcases anchor_x x hx v hv with rfl | ⟨k, rfl⟩
      · exact Or.inr (Or.inl (mem_filter.1 hx).1)
      · exact Or.inr (Or.inr ⟨x, k, slotUsed_free (mem_filter.1 hx).1 (mem_filter.1 hx).2 k, rfl⟩)
  · intro L hL u v huv
    rcases mem_union.1 hL with h | h
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 h
      simp only [pendExt] at huv
      rcases pair_infix_append.1 huv with h1 | h1 | ⟨h1, h2⟩
      · rcases pair_infix_append.1 h1 with h3 | h3 | ⟨h3, h4⟩
        · exfalso
          have := h3.sublist.length_le
          have := length_frontExt_le W f p
          simp at *; omega
        · exact Or.inl ⟨p, hp, Or.inl h3⟩
        · obtain ⟨x, hx, hu, rfl⟩ := hfront p hp _ (List.mem_of_mem_getLast? h3)
          have : v = x := Option.some_inj.1 (h4.symm.trans hx)
          subst this
          exact Or.inr (Or.inr ⟨0, hu, rfl⟩)
      · exfalso
        have := h1.sublist.length_le
        have := length_backExt_le W f p
        simp at *; omega
      · obtain ⟨l, hl, hu, rfl⟩ := hback p hp _ (List.mem_of_mem_head? h2)
        rw [List.getLast?_append, hl] at h1
        have : u = l := by simpa using h1.symm
        subst this
        exact Or.inr (Or.inl ⟨1, hu, rfl⟩)
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 h
      simp only [newP] at huv
      rcases pair_infix_cons.1 huv with ⟨rfl, h1⟩ | h1
      · obtain rfl := Option.some_inj.1 h1
        exact Or.inr (Or.inr ⟨0, hU0 _ hx, rfl⟩)
      · rcases pair_infix_cons.1 h1 with ⟨rfl, h2⟩ | h2
        · obtain rfl := Option.some_inj.1 h2
          exact Or.inr (Or.inl ⟨1, hU1 _ hx, rfl⟩)
        · exfalso
          have := h2.sublist.length_le
          simp at this
  · -- every used slot gives an edge
    intro x k hu
    obtain ⟨hxW, h⟩ := hu
    rcases h with ⟨rfl, p, hp, hh⟩ | ⟨rfl, p, hp, hl⟩ | hfree
    · refine ⟨pendExt W f p, mem_union_left _ (mem_image_of_mem _ hp), Or.inr ?_⟩
      have e : frontExt W f p = [f x 0] := by simp [frontExt, hh, hxW, Option.filter_some]
      obtain ⟨t, rfl⟩ : ∃ t, p = x :: t := by
        cases p with
        | nil => simp at hh
        | cons a t => simp at hh; exact ⟨t, by rw [hh]⟩
      show [f x 0, x] <:+: frontExt W f (x :: t) ++ (x :: t) ++ backExt W f (x :: t)
      rw [e]
      exact ⟨[], t ++ backExt W f (x :: t), by simp⟩
    · refine ⟨pendExt W f p, mem_union_left _ (mem_image_of_mem _ hp), Or.inl ?_⟩
      have e : backExt W f p = [f x 1] := by simp [backExt, hl, hxW, Option.filter_some]
      obtain ⟨s, rfl⟩ := exists_eq_append_of_getLast? hl
      show [x, f x 1] <:+: frontExt W f (s ++ [x]) ++ (s ++ [x]) ++ backExt W f (s ++ [x])
      rw [e]
      exact ⟨frontExt W f (s ++ [x]) ++ s, [], by simp⟩
    · have hxU : x ∈ U := mem_filter.2 ⟨hxW, hfree⟩
      refine ⟨newP x, mem_union_right _ (mem_image_of_mem _ hxU), ?_⟩
      fin_cases k
      · exact Or.inr ⟨[], [f x 1], by simp [newP]⟩
      · exact Or.inl ⟨[f x 0], [], by simp [newP]⟩
  · -- interior vertices
    intro L hL v hv
    rcases mem_union.1 hL with h | h
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 h
      rcases mem_tail_dropLast_ext (length_frontExt_le W f p) (length_backExt_le W f p)
          (hP.len p hp) hv with h | ⟨hne, hh⟩ | ⟨hne, hh⟩
      · exact Or.inl ⟨p, hp, h⟩
      · by_contra hvW
        push Not at hvW
        exact hne (by unfold frontExt; rw [hh, Option.filter_some]; simp [hvW.2])
      · by_contra hvW
        push Not at hvW
        exact hne (by unfold backExt; rw [hh, Option.filter_some]; simp [hvW.2])
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 h
      simp only [newP, List.tail_cons, List.dropLast_cons₂, List.dropLast_singleton,
        List.mem_singleton] at hv
      exact Or.inr (hv ▸ (mem_filter.1 hx).1)
  · -- every vertex of `W` is interior
    intro x hxW
    by_cases hc : ∃ p ∈ P, x ∈ p
    · obtain ⟨p, hp, hxp⟩ := hc
      refine ⟨pendExt W f p, mem_union_left _ (mem_image_of_mem _ hp), ?_⟩
      have hlen := hP.len p hp
      rcases mem_iff_head_last_inner.1 hxp with hh | hl | hin
      · have e : frontExt W f p = [f x 0] := by simp [frontExt, hh, hxW, Option.filter_some]
        obtain ⟨t, rfl⟩ : ∃ t, p = x :: t := by
          cases p with
          | nil => simp at hh
          | cons a t => simp at hh; exact ⟨t, by rw [hh]⟩
        show x ∈ (frontExt W f (x :: t) ++ (x :: t) ++ backExt W f (x :: t)).tail.dropLast
        rw [e]
        have ht : t ≠ [] := by rintro rfl; simp at hlen
        have e2 : [f x 0] ++ (x :: t) ++ backExt W f (x :: t) =
            [f x 0] ++ x :: (t ++ backExt W f (x :: t)) := by simp
        rw [e2]
        exact mem_tail_dropLast_of_split (by simp) (by simp [ht])
      · have e : backExt W f p = [f x 1] := by simp [backExt, hl, hxW, Option.filter_some]
        obtain ⟨s, rfl⟩ := exists_eq_append_of_getLast? hl
        show x ∈ (frontExt W f (s ++ [x]) ++ (s ++ [x]) ++ backExt W f (s ++ [x])).tail.dropLast
        rw [e]
        have hs : s ≠ [] := by rintro rfl; simp at hlen
        have e2 : frontExt W f (s ++ [x]) ++ (s ++ [x]) ++ [f x 1] =
            (frontExt W f (s ++ [x]) ++ s) ++ x :: [f x 1] := by simp
        rw [e2]
        exact mem_tail_dropLast_of_split (by simp [hs]) (by simp)
      · obtain ⟨F, Bk, hFB⟩ : ∃ F Bk, pendExt W f p = F ++ p ++ Bk := ⟨_, _, rfl⟩
        have key : ∀ (F Bk : List V), x ∈ p.tail.dropLast → x ∈ (F ++ p ++ Bk).tail.dropLast := by
          intro F Bk h
          have hpne : p ≠ [] := by rintro rfl; simp at hlen
          obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hpne
          have ht : t ≠ [] := by rintro rfl; simp at hlen
          simp only [List.tail_cons] at h
          have h' : x ∈ t := List.mem_of_mem_dropLast h
          cases F with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.tail_cons]
            rcases List.eq_nil_or_concat Bk with rfl | ⟨B', b, rfl⟩
            · simpa using h
            · rw [List.concat_eq_append, ← List.append_assoc, List.dropLast_concat]
              exact List.mem_append_left _ h'
          | cons c F' =>
            simp only [List.cons_append, List.tail_cons]
            rcases List.eq_nil_or_concat Bk with rfl | ⟨B', b, rfl⟩
            · rw [List.append_nil]
              have : (F' ++ a :: t).dropLast = F' ++ a :: t.dropLast := by
                rw [List.dropLast_append_of_ne_nil (by simp), List.dropLast_cons_of_ne_nil ht]
              rw [this]; simp [h]
            · rw [List.concat_eq_append, ← List.append_assoc, List.dropLast_concat]
              simp [h']
        exact key _ _ hin
    · have hxU : x ∈ U := mem_filter.2 ⟨hxW, hc⟩
      exact ⟨newP x, mem_union_right _ (mem_image_of_mem _ hxU), by simp [newP]⟩
  · -- number of paths
    refine (card_union_le _ _).trans (add_le_add card_image_le (card_image_le.trans ?_))
    exact card_le_card (filter_subset _ _)

end CKLOT
