/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipSlotPendant
public import CKLOTTwoCliques.TwoCliques.NonCrit9

/-!
# Lemma 4.3.9 (a), Claims 1 and 3: the pendant assignment

`claim_pendant`: the generic form of Claims 1 and 3. Given `k` path systems `P i` (one side), a
set `X₀` of exceptional vertices, the available graph `Gs` (`= G*`) and forbidden sets `VB i`
(the vertices of the partner systems `Q_{i,B}`), assign to every used slot `(i, r)` of every
`x ∈ X₀` (`slotUsed (P i) X₀ x r`) a `Gs`-neighbour `F i x r ∈ Y` of `x` outside `VB i`, injectively
within each `i` and, for each `x`, bijectively between its used slots and `N_{Gs}(x) ∩ Y`. This is
the memoir's induction over `x₁, …, x_a` with a perfect matching of the auxiliary graph `H_{j+1}`
(Claim 2), via `exists_perfect_of_mindeg` (Hall with large minimum degrees).
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The invariant of the induction for a set `Done` of processed vertices. -/
def PendInv {k : ℕ} (Gs : SimpleGraph V) (X₀ Y : Finset V) (P : Fin k → Finset (List V))
    (VB : Fin k → Finset V) (Done : Finset V) (F : Fin k → V → Fin 2 → V) : Prop :=
  (∀ i, ∀ x ∈ Done, ∀ r, slotUsed (P i) X₀ x r →
    F i x r ∈ Y ∧ Gs.Adj x (F i x r) ∧ F i x r ∉ VB i) ∧
  (∀ i, ∀ x ∈ Done, ∀ y ∈ Done, ∀ r r', slotUsed (P i) X₀ x r → slotUsed (P i) X₀ y r' →
    F i x r = F i y r' → x = y ∧ r = r') ∧
  (∀ x ∈ Done, ∀ v ∈ Y, Gs.Adj x v → ∃ i r, slotUsed (P i) X₀ x r ∧ F i x r = v) ∧
  (∀ x ∈ Done, ∀ i r i' r', slotUsed (P i) X₀ x r → slotUsed (P i') X₀ x r' →
    F i x r = F i' x r' → i = i' ∧ r = r')

open scoped Classical in
/-- **Claims 1/3 of Lemma 4.3.9**, the pendant assignment. -/
theorem claim_pendant {k : ℕ} (Gs : SimpleGraph V) [DecidableRel Gs.Adj] (X₀ Y : Finset V)
    (P : Fin k → Finset (List V)) (VB : Fin k → Finset V) {d₁ d₂ : ℕ}
    (hcount : ∀ x ∈ X₀, #(univ.filter fun ir : Fin k × Fin 2 => slotUsed (P ir.1) X₀ x ir.2) =
      #(Y.filter (Gs.Adj x)))
    (hVB : ∀ i, #(VB i) + 2 * #X₀ ≤ d₂)
    (hVBv : ∀ v, 2 * #(univ.filter fun i => v ∈ VB i) + 2 * #X₀ ≤ d₁)
    (hhall : ∀ x ∈ X₀, d₁ + d₂ < #(Y.filter (Gs.Adj x))) :
    ∃ F : Fin k → V → Fin 2 → V, PendInv Gs X₀ Y P VB X₀ F := by
  classical
  suffices h : ∀ Done ⊆ X₀, ∃ F, PendInv Gs X₀ Y P VB Done F from h X₀ subset_rfl
  intro Done
  induction Done using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨fun _ y _ => y, fun i x hx => absurd hx (notMem_empty x),
      fun i x hx => absurd hx (notMem_empty x), fun x hx => absurd hx (notMem_empty x),
      fun x hx => absurd hx (notMem_empty x)⟩
  | insert x Done hxD ih =>
    intro hsub
    obtain ⟨F, h1, h2, h3, h4⟩ := ih ((subset_insert x Done).trans hsub)
    have hxX : x ∈ X₀ := hsub (mem_insert_self x Done)
    have hDX : Done ⊆ X₀ := (subset_insert x Done).trans hsub
    set S := univ.filter fun ir : Fin k × Fin 2 => slotUsed (P ir.1) X₀ x ir.2 with hS
    set T := Y.filter (Gs.Adj x) with hT
    let ok : Fin k × Fin 2 → V → Prop := fun ir v =>
      v ∉ VB ir.1 ∧ ∀ y ∈ Done, ∀ r', slotUsed (P ir.1) X₀ y r' → F ir.1 y r' ≠ v
    -- bad values for a slot
    have hSbad : ∀ a ∈ S, #(T.filter fun v => ¬ ok a v) ≤ d₂ := by
      intro a _
      have hsub' : T.filter (fun v => ¬ ok a v) ⊆
          VB a.1 ∪ (Done ×ˢ (univ : Finset (Fin 2))).image (fun yr => F a.1 yr.1 yr.2) := by
        intro v hv
        have hv' := (mem_filter.1 hv).2
        simp only [ok, not_and_or, not_not, not_forall] at hv'
        rcases hv' with hv' | ⟨y, hy, r', -, hF⟩
        · exact mem_union_left _ hv'
        · exact mem_union_right _ (mem_image.2 ⟨(y, r'), mem_product.2 ⟨hy, mem_univ _⟩, hF⟩)
      have c1 := card_le_card hsub'
      have c2 := card_union_le (VB a.1) ((Done ×ˢ (univ : Finset (Fin 2))).image
        (fun yr => F a.1 yr.1 yr.2))
      have c3 : #((Done ×ˢ (univ : Finset (Fin 2))).image (fun yr => F a.1 yr.1 yr.2)) ≤
          2 * #X₀ := by
        refine card_image_le.trans ?_
        rw [card_product, card_univ, Fintype.card_fin]
        have := card_le_card hDX
        omega
      have := hVB a.1
      omega
    -- bad slots for a value
    have hTbad : ∀ v ∈ T, #(S.filter fun a => ¬ ok a v) ≤ d₁ := by
      intro v _
      set I₁ := univ.filter fun i : Fin k => v ∈ VB i
      set I₂ := Done.biUnion fun y => (univ.filter fun ir : Fin k × Fin 2 =>
        slotUsed (P ir.1) X₀ y ir.2 ∧ F ir.1 y ir.2 = v).image Prod.fst
      have hsub' : S.filter (fun a => ¬ ok a v) ⊆ (I₁ ∪ I₂) ×ˢ (univ : Finset (Fin 2)) := by
        intro a ha
        have ha' := (mem_filter.1 ha).2
        simp only [ok, not_and_or, not_not, not_forall] at ha'
        refine mem_product.2 ⟨?_, mem_univ _⟩
        rcases ha' with ha' | ⟨y, hy, r', hu, hF⟩
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, ha'⟩)
        · exact mem_union_right _ (mem_biUnion.2 ⟨y, hy, mem_image.2 ⟨(a.1, r'),
            mem_filter.2 ⟨mem_univ _, hu, hF⟩, rfl⟩⟩)
      have hI₂ : #I₂ ≤ #X₀ := by
        refine card_biUnion_le.trans ?_
        calc ∑ y ∈ Done, #((univ.filter fun ir : Fin k × Fin 2 =>
              slotUsed (P ir.1) X₀ y ir.2 ∧ F ir.1 y ir.2 = v).image Prod.fst)
            ≤ ∑ _y ∈ Done, 1 := by
              refine sum_le_sum fun y hy => card_image_le.trans ?_
              rw [card_le_one]
              intro a ha b hb
              have ha' := (mem_filter.1 ha).2
              have hb' := (mem_filter.1 hb).2
              obtain ⟨e1, e2⟩ := h4 y hy a.1 a.2 b.1 b.2 ha'.1 hb'.1 (ha'.2.trans hb'.2.symm)
              exact Prod.ext e1 e2
          _ = #Done := by rw [sum_const, smul_eq_mul, mul_one]
          _ ≤ #X₀ := card_le_card hDX
      have c1 := card_le_card hsub'
      rw [card_product, card_univ, Fintype.card_fin] at c1
      have c2 := card_union_le I₁ I₂
      have := hVBv v
      have e : #I₁ = #(univ.filter fun i : Fin k => v ∈ VB i) := rfl
      nlinarith
    have hcard : #S = #T := hcount x hxX
    obtain ⟨ψ, hψ, hψinj, hψsurj⟩ := exists_perfect_of_mindeg S T ok hcard (hhall x hxX) hSbad hTbad
    let F' : Fin k → V → Fin 2 → V := fun i y r => if y = x then ψ (i, r) else F i y r
    have hF'x : ∀ i r, F' i x r = ψ (i, r) := fun i r => by simp [F']
    have hF'y : ∀ i, ∀ y ∈ Done, ∀ r, F' i y r = F i y r := fun i y hy r => by
      have : y ≠ x := fun e => hxD (e ▸ hy)
      simp [F', this]
    have hmemS : ∀ i r, slotUsed (P i) X₀ x r → (i, r) ∈ S := fun i r h =>
      mem_filter.2 ⟨mem_univ _, h⟩
    refine ⟨F', fun i y hy r hu => ?_, fun i y hy z hz r r' hu hu' he => ?_,
      fun y hy v hv hadj => ?_, fun y hy i r i' r' hu hu' he => ?_⟩
    · by_cases hyx : y = x
      · subst hyx
        rw [hF'x]
        obtain ⟨hT', hok⟩ := hψ _ (hmemS i r hu)
        exact ⟨(mem_filter.1 hT').1, (mem_filter.1 hT').2, hok.1⟩
      · have hyD := (mem_insert.1 hy).resolve_left hyx
        rw [hF'y i y hyD]; exact h1 i y hyD r hu
    · by_cases hyx : y = x <;> by_cases hzx : z = x
      · subst hyx; subst hzx
        rw [hF'x, hF'x] at he
        have := hψinj (mem_coe.2 (hmemS i r hu)) (mem_coe.2 (hmemS i r' hu')) he
        exact ⟨rfl, (Prod.mk.inj this).2⟩
      · subst hyx
        have hzD := (mem_insert.1 hz).resolve_left hzx
        rw [hF'x, hF'y i z hzD] at he
        exact ((hψ _ (hmemS i r hu)).2.2 z hzD r' hu' he.symm).elim
      · subst hzx
        have hyD := (mem_insert.1 hy).resolve_left hyx
        rw [hF'x, hF'y i y hyD] at he
        exact ((hψ _ (hmemS i r' hu')).2.2 y hyD r hu he).elim
      · have hyD := (mem_insert.1 hy).resolve_left hyx
        have hzD := (mem_insert.1 hz).resolve_left hzx
        rw [hF'y i y hyD, hF'y i z hzD] at he
        exact h2 i y hyD z hzD r r' hu hu' he
    · by_cases hyx : y = x
      · subst hyx
        obtain ⟨a, ha, hψa⟩ := hψsurj v (mem_filter.2 ⟨hv, hadj⟩)
        exact ⟨a.1, a.2, (mem_filter.1 ha).2, by rw [hF'x]; exact hψa⟩
      · have hyD := (mem_insert.1 hy).resolve_left hyx
        obtain ⟨i, r, hu, hF⟩ := h3 y hyD v hv hadj
        exact ⟨i, r, hu, by rw [hF'y i y hyD]; exact hF⟩
    · by_cases hyx : y = x
      · subst hyx
        rw [hF'x, hF'x] at he
        have := hψinj (mem_coe.2 (hmemS i r hu)) (mem_coe.2 (hmemS i' r' hu')) he
        exact ⟨(Prod.mk.inj this).1, (Prod.mk.inj this).2⟩
      · have hyD := (mem_insert.1 hy).resolve_left hyx
        rw [hF'y i y hyD, hF'y i' y hyD] at he
        exact h4 y hyD i r i' r' hu hu' he

end CKLOT
