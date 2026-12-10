/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipPathDeg

/-!
# Pendant extension of path systems (memoir Lemma 4.2.6, also used in Lemmas 4.3.8, 4.3.9)

Given a path system `P` whose interior vertices lie in `V₀ = A₀ ∪ B₀` and, for every `x ∈ V₀`, a
set `Cand x` of fresh candidate neighbours (in `B` for `x ∈ A₀`, in `A` for `x ∈ B₀`) with
`|Cand x| ≥ 2|V₀|`, there is an `A₀B₀`-path system `P'` obtained by prepending/appending a fresh
candidate at every endpoint of `P` in `V₀` and adding a path `w, x, w'` through every uncovered
`x ∈ V₀` (`exists_pendant_extension`). The fresh vertices are chosen injectively over the slots
`V₀ × Fin 2` (Hall's theorem). Pendant edges join `V₀` to `A ∪ B` across the partition, so
`e(A')` and `e(B')` do not change (`psPairs`).
-/

@[expose] public section

namespace CKLOT

open Finset

variable {V : Type*} [DecidableEq V]

/-- Injective choice from large candidate sets (Hall). -/
theorem exists_injective_choice {ι : Type*} [Fintype ι] [DecidableEq ι] (cand : ι → Finset V)
    (h : ∀ i, Fintype.card ι ≤ #(cand i)) :
    ∃ f : ι → V, Function.Injective f ∧ ∀ i, f i ∈ cand i := by
  refine (Finset.all_card_le_biUnion_card_iff_exists_injective cand).1 fun s => ?_
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  · calc #s ≤ Fintype.card ι := card_le_univ s
      _ ≤ #(cand i) := h i
      _ ≤ #(s.biUnion cand) := card_le_card (subset_biUnion_of_mem cand hi)


/-- The fresh vertex prepended to a path starting in `W`. -/
def frontExt (W : Finset V) (f : V → Fin 2 → V) (p : List V) : List V :=
  ((p.head?.filter fun h => decide (h ∈ W)).map fun h => f h 0).toList

/-- The fresh vertex appended to a path ending in `W`. -/
def backExt (W : Finset V) (f : V → Fin 2 → V) (p : List V) : List V :=
  ((p.getLast?.filter fun h => decide (h ∈ W)).map fun h => f h 1).toList

/-- A path with pendant vertices at its endpoints in `W`. -/
def pendExt (W : Finset V) (f : V → Fin 2 → V) (p : List V) : List V :=
  frontExt W f p ++ p ++ backExt W f p

theorem mem_frontExt {W : Finset V} {f : V → Fin 2 → V} {p : List V} {v : V} :
    v ∈ frontExt W f p ↔ ∃ h, p.head? = some h ∧ h ∈ W ∧ v = f h 0 := by
  unfold frontExt
  cases hh : p.head? with
  | none => simp
  | some h => by_cases hW : h ∈ W <;> simp [hW, eq_comm, Option.filter_some]

theorem mem_backExt {W : Finset V} {f : V → Fin 2 → V} {p : List V} {v : V} :
    v ∈ backExt W f p ↔ ∃ h, p.getLast? = some h ∧ h ∈ W ∧ v = f h 1 := by
  unfold backExt
  cases hh : p.getLast? with
  | none => simp
  | some h => by_cases hW : h ∈ W <;> simp [hW, eq_comm, Option.filter_some]

theorem length_frontExt_le (W : Finset V) (f : V → Fin 2 → V) (p : List V) :
    (frontExt W f p).length ≤ 1 := by
  unfold frontExt
  cases (p.head?.filter fun h => decide (h ∈ W)) <;> simp

theorem length_backExt_le (W : Finset V) (f : V → Fin 2 → V) (p : List V) :
    (backExt W f p).length ≤ 1 := by
  unfold backExt
  cases (p.getLast?.filter fun h => decide (h ∈ W)) <;> simp


theorem mem_pendExt {W : Finset V} {f : V → Fin 2 → V} {p : List V} {v : V} :
    v ∈ pendExt W f p ↔ v ∈ p ∨ (∃ h, p.head? = some h ∧ h ∈ W ∧ v = f h 0) ∨
      ∃ h, p.getLast? = some h ∧ h ∈ W ∧ v = f h 1 := by
  simp only [pendExt, List.mem_append, mem_frontExt, mem_backExt]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h

theorem mem_tail_dropLast_ext {F Bk p : List V} (hF : F.length ≤ 1) (hB : Bk.length ≤ 1)
    (hp : 2 ≤ p.length) {v : V} (hv : v ∈ (F ++ p ++ Bk).tail.dropLast) :
    v ∈ p.tail.dropLast ∨ (F ≠ [] ∧ p.head? = some v) ∨ (Bk ≠ [] ∧ p.getLast? = some v) := by
  have hpne : p ≠ [] := by rintro rfl; simp at hp
  have key : v ∈ p → v ∈ p.tail.dropLast ∨ p.head? = some v ∨ p.getLast? = some v := by
    intro h
    rcases mem_iff_head_last_inner.1 h with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  match F, Bk, hF, hB with
  | [], [], _, _ =>
    left; simpa using hv
  | [a], [], _, _ =>
    simp only [List.singleton_append, List.append_nil, List.tail_cons] at hv
    obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil hpne
    rw [List.dropLast_cons_of_ne_nil (by rintro rfl; simp at hp)] at hv
    rcases List.mem_cons.1 hv with rfl | h
    · exact Or.inr (Or.inl ⟨by simp, rfl⟩)
    · exact Or.inl (by simpa using h)
  | [], [b], _, _ =>
    simp only [List.nil_append] at hv
    rw [List.tail_append_of_ne_nil hpne, List.dropLast_concat] at hv
    obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil hpne
    rcases List.eq_nil_or_concat t with rfl | ⟨t', y, rfl⟩
    · simp at hp
    · simp only [List.concat_eq_append, List.tail_cons, List.mem_append,
        List.mem_singleton] at hv
      rcases hv with h | rfl
      · left; simpa using h
      · right; right
        refine ⟨by simp, ?_⟩
        have e : ∀ w : List V, w = (x :: t') ++ [v] → w.getLast? = some v := fun w hw => by
          rw [hw, List.getLast?_append]; simp
        exact e _ (by simp)
  | [a], [b], _, _ =>
    have e : ([a] ++ p ++ [b]).tail.dropLast = p := by
      rw [List.singleton_append, List.cons_append, List.tail_cons, List.dropLast_concat]
    rw [e] at hv
    rcases key hv with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨by simp, h⟩)
    · exact Or.inr (Or.inr ⟨by simp, h⟩)

/-- **Pendant extension** (memoir Lemma 4.2.6, generic form). -/
theorem exists_pendant_extension [Fintype V] {R : V → V → Prop} (hR : ∀ u v, R u v → R v u)
    {A A₀ B B₀ : Finset V} (hpart : IsPart4 A A₀ B B₀) {P : Finset (List V)}
    (hP : IsPathSys R P) (hin : ∀ p ∈ P, ∀ v ∈ p.tail.dropLast, v ∈ A₀ ∪ B₀)
    (Cand : V → Finset V) (hCandA : ∀ x ∈ A₀, Cand x ⊆ B) (hCandB : ∀ y ∈ B₀, Cand y ⊆ A)
    (hCandR : ∀ x ∈ A₀ ∪ B₀, ∀ w ∈ Cand x, R x w)
    (hfresh : ∀ x ∈ A₀ ∪ B₀, ∀ w ∈ Cand x, ∀ p ∈ P, w ∉ p)
    (hsize : ∀ x ∈ A₀ ∪ B₀, 2 * #(A₀ ∪ B₀) ≤ #(Cand x)) :
    ∃ P' : Finset (List V), IsPathSys R P' ∧ IsA0B0Sys A A₀ B B₀ P' ∧
      (∀ p ∈ P, ∃ p' ∈ P', p <:+: p') ∧
      (∀ p' ∈ P', ∀ v ∈ p', (∃ p ∈ P, v ∈ p) ∨ v ∈ A₀ ∪ B₀ ∨
        ∃ x ∈ A₀ ∪ B₀, v ∈ Cand x) ∧
      (∀ p' ∈ P', ∀ u v, [u, v] <:+: p' → psAdj P u v ∨ (u ∈ A₀ ∪ B₀ ∧ v ∈ Cand u) ∨
        (v ∈ A₀ ∪ B₀ ∧ u ∈ Cand v)) ∧
      #P' ≤ #P + #(A₀ ∪ B₀) := by
  classical
  set W := A₀ ∪ B₀ with hW
  -- injective choice of the fresh vertices over the slots `W × Fin 2`
  obtain ⟨g, hg, hgC⟩ := exists_injective_choice (ι := {x // x ∈ W} × Fin 2)
    (fun i => Cand i.1.1) (fun i => by
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, mul_comm]
      exact hsize i.1.1 i.1.2)
  let f : V → Fin 2 → V := fun x k => if hx : x ∈ W then g (⟨x, hx⟩, k) else x
  have hfC : ∀ x ∈ W, ∀ k, f x k ∈ Cand x := by
    intro x hx k; simp only [f, hx, dif_pos]; exact hgC _
  have hfinj : ∀ x ∈ W, ∀ y ∈ W, ∀ k l, f x k = f y l → x = y ∧ k = l := by
    intro x hx y hy k l h
    simp only [f, hx, hy, dif_pos] at h
    have := hg h
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at this
    exact this
  have hfnotP : ∀ x ∈ W, ∀ k, ∀ p ∈ P, f x k ∉ p := fun x hx k p hp => hfresh x hx _ (hfC x hx k) p hp
  have hAB := hpart.disjoint_AB
  have hfAB : ∀ x ∈ W, ∀ k, f x k ∈ A ∪ B := by
    intro x hx k
    rcases mem_union.1 hx with h | h
    · exact mem_union_right _ (hCandA x h (hfC x hx k))
    · exact mem_union_left _ (hCandB x h (hfC x hx k))
  have hABW : ∀ v, v ∈ A ∪ B → v ∉ W := by
    intro v hv hvW
    rcases mem_union.1 hv with h | h <;> rcases mem_union.1 hvW with h' | h'
    · exact disjoint_left.1 hpart.1 h h'
    · exact disjoint_left.1 hAB (mem_union_left _ h) (mem_union_right _ h')
    · exact disjoint_left.1 hAB (mem_union_right _ h') (mem_union_left _ h)
    · exact disjoint_left.1 hpart.2.1 h h'
  have hnotW : ∀ v, v ∉ W → v ∈ A ∪ B := by
    intro v hv
    by_cases h : v ∈ A ∪ A₀
    · rcases mem_union.1 h with h | h
      · exact mem_union_left _ h
      · exact absurd (mem_union_left _ h) hv
    · have : v ∈ B ∪ B₀ := hpart.compl_eq ▸ mem_compl.2 h
      rcases mem_union.1 this with h | h
      · exact mem_union_right _ h
      · exact absurd (mem_union_right _ h) hv
  have hfW : ∀ x ∈ W, ∀ k, f x k ∉ W := fun x hx k => hABW _ (hfAB x hx k)
  set U := W.filter fun x => ¬ ∃ p ∈ P, x ∈ p with hU
  let newP : V → List V := fun x => [f x 0, x, f x 1]
  refine ⟨P.image (pendExt W f) ∪ U.image newP, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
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
        obtain ⟨h, -, hhW, rfl⟩ := mem_frontExt.1 ha
        exact hfnotP h hhW 0 p hp (hab ▸ hb)
      · intro a ha b hb hab
        obtain ⟨l, -, hlW, rfl⟩ := mem_backExt.1 hb
        rcases List.mem_append.1 ha with ha | ha
        · obtain ⟨h, -, hhW, rfl⟩ := mem_frontExt.1 ha
          exact absurd (hfinj h hhW l hlW 0 1 hab).2 (by decide)
        · exact hfnotP l hlW 1 p hp (hab ▸ ha)
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 h
      have hxW := (mem_filter.1 hx).1
      have h01 : f x 0 ≠ f x 1 := fun e => by
        have := (hfinj x hxW x hxW 0 1 e).2; exact absurd this (by decide)
      simp only [newP, List.nodup_cons, List.mem_cons, List.mem_singleton, not_or,
        List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨fun e => hfW x hxW 0 (by rw [e]; exact hxW), h01⟩,
        fun e => hfW x hxW 1 (by rw [← e]; exact hxW)⟩
  · -- distinct paths are vertex-disjoint
    have anchor_p : ∀ p ∈ P, ∀ v ∈ pendExt W f p, v ∈ p ∨ ∃ h ∈ W, ∃ k, h ∈ p ∧ v = f h k := by
      intro p hp v hv
      rcases mem_pendExt.1 hv with h | ⟨h, hh, hhW, rfl⟩ | ⟨h, hh, hhW, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, hhW, 0, List.mem_of_mem_head? hh, rfl⟩
      · exact Or.inr ⟨h, hhW, 1, List.mem_of_mem_getLast? hh, rfl⟩
    have anchor_x : ∀ x ∈ U, ∀ v ∈ newP x, v = x ∨ ∃ k, v = f x k := by
      intro x hx v hv
      simp only [newP, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact Or.inr ⟨0, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨1, rfl⟩
    intro L hL L' hL' hne v hv hv'
    rcases mem_union.1 hL with h1 | h1 <;> rcases mem_union.1 hL' with h2 | h2
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 h1
      obtain ⟨q, hq, rfl⟩ := mem_image.1 h2
      have hpq : p ≠ q := by rintro rfl; exact hne rfl
      rcases anchor_p p hp v hv with h | ⟨h, hhW, k, hhp, rfl⟩ <;>
        rcases anchor_p q hq _ hv' with h' | ⟨h', hhW', k', hhq, e⟩
      · exact hP.disj p hp q hq hpq v h h'
      · exact hfnotP h' hhW' k' p hp (e ▸ h)
      · exact hfnotP h hhW k q hq h'
      · obtain ⟨rfl, -⟩ := hfinj h hhW h' hhW' k k' e
        exact hP.disj p hp q hq hpq h hhp hhq
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 h1
      obtain ⟨x, hx, rfl⟩ := mem_image.1 h2
      have hxW := (mem_filter.1 hx).1
      have hxP := (mem_filter.1 hx).2
      rcases anchor_p p hp v hv with h | ⟨h, hhW, k, hhp, rfl⟩ <;>
        rcases anchor_x x hx _ hv' with e | ⟨k', e⟩
      · exact hxP ⟨p, hp, e ▸ h⟩
      · exact hfnotP x hxW k' p hp (e ▸ h)
      · exact hfW h hhW k (e ▸ hxW)
      · obtain ⟨rfl, -⟩ := hfinj h hhW x hxW k k' e
        exact hxP ⟨p, hp, hhp⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 h1
      obtain ⟨p, hp, rfl⟩ := mem_image.1 h2
      have hxW := (mem_filter.1 hx).1
      have hxP := (mem_filter.1 hx).2
      rcases anchor_p p hp v hv' with h | ⟨h, hhW, k, hhp, rfl⟩ <;>
        rcases anchor_x x hx _ hv with e | ⟨k', e⟩
      · exact hxP ⟨p, hp, e ▸ h⟩
      · exact hfnotP x hxW k' p hp (e ▸ h)
      · exact hfW h hhW k (e ▸ hxW)
      · obtain ⟨rfl, -⟩ := hfinj h hhW x hxW k k' e
        exact hxP ⟨p, hp, hhp⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 h1
      obtain ⟨y, hy, rfl⟩ := mem_image.1 h2
      have hxW := (mem_filter.1 hx).1
      have hyW := (mem_filter.1 hy).1
      have hxy : x ≠ y := by rintro rfl; exact hne rfl
      rcases anchor_x x hx v hv with e | ⟨k, e⟩ <;> rcases anchor_x y hy v hv' with e' | ⟨k', e'⟩
      · exact hxy (e.symm.trans e')
      · exact hfW y hyW k' (e' ▸ e ▸ hxW)
      · exact hfW x hxW k (e ▸ e' ▸ hyW)
      · exact hxy (hfinj x hxW y hyW k k' (e.symm.trans e')).1



  · intro L hL
    rcases mem_union.1 hL with h | h
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 h
      have hFc : (frontExt W f p ++ p).IsChain R := by
        refine List.isChain_append.2 ⟨?_, hP.chain p hp, ?_⟩
        · have := length_frontExt_le W f p
          match frontExt W f p, this with
          | [], _ => exact List.isChain_nil
          | [_], _ => exact List.isChain_singleton _
        · intro a ha b hb
          obtain ⟨h, hh, hhW, rfl⟩ := mem_frontExt.1 (List.mem_of_mem_getLast? ha)
          have : b = h := Option.some_inj.1 (hb.symm.trans hh)
          subst this
          exact hR _ _ (hCandR _ hhW _ (hfC _ hhW 0))
      show (frontExt W f p ++ p ++ backExt W f p).IsChain R
      refine List.isChain_append.2 ⟨hFc, ?_, ?_⟩
      · have := length_backExt_le W f p
        match backExt W f p, this with
        | [], _ => exact List.isChain_nil
        | [_], _ => exact List.isChain_singleton _
      · intro a ha b hb
        obtain ⟨l, hl, hlW, rfl⟩ := mem_backExt.1 (List.mem_of_mem_head? hb)
        rw [List.getLast?_append, hl] at ha
        have : a = l := by simpa using ha.symm
        subst this
        exact hCandR _ hlW _ (hfC _ hlW 1)
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 h
      have hxW := (mem_filter.1 hx).1
      simp only [newP, List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨hR _ _ (hCandR _ hxW _ (hfC _ hxW 0)), hCandR _ hxW _ (hfC _ hxW 1)⟩
  · intro L hL a ha
    rcases mem_union.1 hL with h | h
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 h
      obtain ⟨x, b, hx, -⟩ := exists_head_last (hP.len p hp)
      by_cases hxW : x ∈ W
      · have e : frontExt W f p = [f x 0] := by simp [frontExt, hx, hxW, Option.filter_some]
        simp only [pendExt, e, List.singleton_append, List.cons_append, List.head?_cons,
          Option.mem_def, Option.some.injEq] at ha
        exact ha ▸ hfAB x hxW 0
      · have e : frontExt W f p = [] := by simp [frontExt, hx, hxW, Option.filter_some]
        simp only [pendExt, e, List.nil_append, List.head?_append, hx, Option.some_or,
          Option.mem_def, Option.some.injEq] at ha
        exact ha ▸ hnotW x hxW
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 h
      simp only [newP, List.head?_cons, Option.mem_def, Option.some.injEq] at ha
      exact ha ▸ hfAB x (mem_filter.1 hx).1 0
  · intro L hL a ha
    rcases mem_union.1 hL with h | h
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 h
      obtain ⟨b, x, -, hx⟩ := exists_head_last (hP.len p hp)
      by_cases hxW : x ∈ W
      · have e : backExt W f p = [f x 1] := by simp [backExt, hx, hxW, Option.filter_some]
        simp only [pendExt, e, List.getLast?_append, List.getLast?_singleton, Option.some_or,
          Option.mem_def, Option.some.injEq] at ha
        exact ha ▸ hfAB x hxW 1
      · have e : backExt W f p = [] := by simp [backExt, hx, hxW, Option.filter_some]
        simp only [pendExt, e, List.append_nil, List.getLast?_append, hx, Option.some_or,
          Option.mem_def, Option.some.injEq] at ha
        exact ha ▸ hnotW x hxW
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 h
      simp only [newP, Option.mem_def] at ha
      simp at ha
      exact ha ▸ hfAB x (mem_filter.1 hx).1 1
  · intro L hL v hv
    rcases mem_union.1 hL with h | h
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 h
      rcases mem_tail_dropLast_ext (length_frontExt_le W f p) (length_backExt_le W f p)
          (hP.len p hp) hv with h | ⟨hne, hh⟩ | ⟨hne, hh⟩
      · exact hin p hp v h
      · by_contra hvW
        exact hne (by unfold frontExt; rw [hh, Option.filter_some]; simp [show v ∉ W from hvW])
      · by_contra hvW
        exact hne (by unfold backExt; rw [hh, Option.filter_some]; simp [show v ∉ W from hvW])
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 h
      simp only [newP, List.tail_cons, List.dropLast_cons₂, List.dropLast_singleton,
        List.mem_singleton] at hv
      exact hv ▸ (mem_filter.1 hx).1
  · intro v hv
    by_cases hc : ∃ p ∈ P, v ∈ p
    · obtain ⟨p, hp, hvp⟩ := hc
      exact ⟨pendExt W f p, mem_union_left _ (mem_image_of_mem _ hp),
        List.mem_append_left _ (List.mem_append_right _ hvp)⟩
    · exact ⟨newP v, mem_union_right _ (mem_image_of_mem _ (mem_filter.2 ⟨hv, hc⟩)),
        by simp [newP]⟩
  · intro p hp
    exact ⟨pendExt W f p, mem_union_left _ (mem_image_of_mem _ hp),
      ⟨frontExt W f p, backExt W f p, rfl⟩⟩
  · intro L hL v hv
    rcases mem_union.1 hL with h | h
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 h
      rcases mem_pendExt.1 hv with h | ⟨x, hx, hxW, rfl⟩ | ⟨x, hx, hxW, rfl⟩
      · exact Or.inl ⟨p, hp, h⟩
      · exact Or.inr (Or.inr ⟨x, hxW, hfC x hxW 0⟩)
      · exact Or.inr (Or.inr ⟨x, hxW, hfC x hxW 1⟩)
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 h
      have hxW := (mem_filter.1 hx).1
      simp only [newP, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact Or.inr (Or.inr ⟨x, hxW, hfC x hxW 0⟩)
      · exact Or.inr (Or.inl hxW)
      · exact Or.inr (Or.inr ⟨x, hxW, hfC x hxW 1⟩)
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
        · obtain ⟨x, hx, hxW, rfl⟩ := mem_frontExt.1 (List.mem_of_mem_getLast? h3)
          have : v = x := Option.some_inj.1 (h4.symm.trans hx)
          subst this
          exact Or.inr (Or.inr ⟨hxW, hfC _ hxW 0⟩)
      · exfalso
        have := h1.sublist.length_le
        have := length_backExt_le W f p
        simp at *; omega
      · obtain ⟨l, hl, hlW, rfl⟩ := mem_backExt.1 (List.mem_of_mem_head? h2)
        rw [List.getLast?_append, hl] at h1
        have : u = l := by simpa using h1.symm
        subst this
        exact Or.inr (Or.inl ⟨hlW, hfC _ hlW 1⟩)
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 h
      have hxW := (mem_filter.1 hx).1
      simp only [newP] at huv
      rcases pair_infix_cons.1 huv with ⟨rfl, h1⟩ | h1
      · obtain rfl := Option.some_inj.1 h1
        exact Or.inr (Or.inr ⟨hxW, hfC _ hxW 0⟩)
      · rcases pair_infix_cons.1 h1 with ⟨rfl, h2⟩ | h2
        · obtain rfl := Option.some_inj.1 h2
          exact Or.inr (Or.inl ⟨hxW, hfC _ hxW 1⟩)
        · exfalso
          have := h2.sublist.length_le
          simp at this
  · calc #(P.image (pendExt W f) ∪ U.image newP)
        ≤ #(P.image (pendExt W f)) + #(U.image newP) := card_union_le _ _
      _ ≤ #P + #U := add_le_add card_image_le card_image_le
      _ ≤ #P + #W := Nat.add_le_add_left (card_filter_le _ _) _

end CKLOT
