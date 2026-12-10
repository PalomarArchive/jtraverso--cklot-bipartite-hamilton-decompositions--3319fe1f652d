/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTBipartite.BipLemma439

/-!
# Lemma 4.3.9 (a), combinatorial core

`cover_439`: let `Gs` (the memoir's `G* = G − G(J)`) have no `A₀B₀`-edges and degree exactly `2k`
at every vertex of `V₀ = A₀ ∪ B₀`, and let `Gs[A']`, `Gs[B']` be decomposed (as oriented edge sets)
into `k` path systems `Q_{i,A}`, `Q_{i,B}` with interior vertices in `A₀`, `B₀` and
`e(Q_{i,A}) + b = e(Q_{i,B}) + a`. Then `Gs − Gs[A, B]` decomposes into `k` edge-disjoint
`2`-balanced `A₀B₀`-path systems `Q_i ⊇ Q_{i,A} ∪ Q_{i,B}`.

The proof is the memoir's: Claims 1 and 3 (`side_439`, one side at a time, via `claim_pendant` and
`slot_extension`) extend `Q_{i,A}` by `A₀B`-edges and `Q_{i,B}` by `B₀A`-edges, using all of them.
The memoir's identity (4.3.15) is `slot count = |N_{Gs}(x) ∩ B|` (`hcount` in `side_439`), obtained
from `d_{Gs}(x) = 2k`, `Σ_i d_{Q_{i,A}}(x) = d_{Gs}(x, A')` and the slot count
`#slots + d_{Q_{i,A}}(x) = 2` (`slot_count`). The forbidden sets are the `B`-vertices of `Q_{i,B}`
(Claim 1) and the `A`-vertices of `Q_{i,A}` (Claim 3); since new `A₀B`-pendant vertices lie in `B`
and new `B₀A`-pendant vertices in `A`, the two claims are independent.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The vertices of a path system. -/
def vertsPS (P : Finset (List V)) : Finset V := P.biUnion List.toFinset

theorem mem_vertsPS {P : Finset (List V)} {v : V} : v ∈ vertsPS P ↔ ∃ p ∈ P, v ∈ p := by
  simp [vertsPS]

theorem card_le_card_vertsPS {R : V → V → Prop} {P : Finset (List V)} (hP : IsPathSys R P) :
    #P ≤ #(vertsPS P) := by
  refine card_le_card_biUnion ?_ ?_
  · intro p hp q hq hpq
    show Disjoint p.toFinset q.toFinset
    rw [disjoint_left]
    intro v hv hv'
    exact hP.disj p hp q hq hpq v (List.mem_toFinset.1 hv) (List.mem_toFinset.1 hv')
  · intro p hp
    have hl := hP.len p hp
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil (show p ≠ [] by rintro rfl; simp at hl)
    exact ⟨a, by simp⟩

theorem vertsPS_sub {R : V → V → Prop} {P : Finset (List V)} (hP : IsPathSys R P)
    {Q : Finset (V × V)} (hE : ∀ u v, psAdj P u v ↔ (u, v) ∈ Q ∨ (v, u) ∈ Q) :
    vertsPS P ⊆ Q.image Prod.fst ∪ Q.image Prod.snd := by
  intro v hv
  obtain ⟨p, hp, hvp⟩ := mem_vertsPS.1 hv
  obtain ⟨w, hw⟩ := exists_psAdj_of_mem hP hp hvp
  rcases (hE v w).1 hw with h | h
  · exact mem_union_left _ (mem_image.2 ⟨_, h, rfl⟩)
  · exact mem_union_right _ (mem_image.2 ⟨_, h, rfl⟩)

theorem card_vertsPS_le {R : V → V → Prop} {P : Finset (List V)} (hP : IsPathSys R P)
    {Q : Finset (V × V)} (hE : ∀ u v, psAdj P u v ↔ (u, v) ∈ Q ∨ (v, u) ∈ Q) :
    #(vertsPS P) ≤ 2 * #Q := by
  refine (card_le_card (vertsPS_sub hP hE)).trans ((card_union_le _ _).trans ?_)
  have h1 := card_image_le (s := Q) (f := Prod.fst)
  have h2 := card_image_le (s := Q) (f := Prod.snd)
  omega

theorem one_le_edgeDeg_of_mem {R : V → V → Prop} {P : Finset (List V)} (hP : IsPathSys R P)
    {Q : Finset (V × V)} (hE : ∀ u v, psAdj P u v ↔ (u, v) ∈ Q ∨ (v, u) ∈ Q) {v : V}
    (hv : v ∈ vertsPS P) : 1 ≤ edgeDeg Q v := by
  obtain ⟨p, hp, hvp⟩ := mem_vertsPS.1 hv
  obtain ⟨w, hw⟩ := exists_psAdj_of_mem hP hp hvp
  unfold edgeDeg
  rcases (hE v w).1 hw with h | h
  · exact card_pos.2 ⟨_, mem_filter.2 ⟨h, Or.inl rfl⟩⟩
  · exact card_pos.2 ⟨_, mem_filter.2 ⟨h, Or.inr rfl⟩⟩

theorem card_filter_mem_vertsPS_le {k : ℕ} {R : V → V → Prop} {P : Fin k → Finset (List V)}
    {Q : Fin k → Finset (V × V)} (hP : ∀ i, IsPathSys R (P i))
    (hE : ∀ i u v, psAdj (P i) u v ↔ (u, v) ∈ Q i ∨ (v, u) ∈ Q i) (v : V) :
    #(univ.filter fun i => v ∈ vertsPS (P i)) ≤ ∑ i, edgeDeg (Q i) v := by
  calc #(univ.filter fun i => v ∈ vertsPS (P i))
      = ∑ i ∈ univ.filter (fun i => v ∈ vertsPS (P i)), 1 := by rw [card_eq_sum_ones]
    _ ≤ ∑ i ∈ univ.filter (fun i => v ∈ vertsPS (P i)), edgeDeg (Q i) v :=
        sum_le_sum fun i hi => one_le_edgeDeg_of_mem (hP i) (hE i) (mem_filter.1 hi).2
    _ ≤ ∑ i, edgeDeg (Q i) v := sum_le_sum_of_subset (filter_subset _ _)

/-- `d_{psGraph P}(x) = d_Q(x)` when `Q` is the (oriented) edge set of `P`. -/
theorem degree_psGraph_eq_edgeDeg {H : SimpleGraph V} [DecidableRel H.Adj] {R : V → V → Prop}
    {Q : Finset (V × V)} {P : Finset (List V)} (hQ : Q ⊆ orientPairs H univ)
    (hP : IsPathSys R P) (hE : ∀ u v, psAdj P u v ↔ (u, v) ∈ Q ∨ (v, u) ∈ Q) (x : V) :
    (psGraph P).degree x = edgeDeg Q x := by
  classical
  refine le_antisymm ?_ (edgeDeg_le_degree_psGraph hQ hP hE x)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  unfold edgeDeg
  refine card_le_card_of_injOn (fun w => if (x, w) ∈ Q then (x, w) else (w, x)) ?_ ?_
  · intro w hw
    have hw' := (SimpleGraph.mem_neighborFinset _ _ _).1 (mem_coe.1 hw)
    rw [psGraph_adj_of_nodup hP] at hw'
    refine mem_coe.2 (mem_filter.2 ?_)
    dsimp only
    split_ifs with h
    · exact ⟨h, Or.inl rfl⟩
    · exact ⟨((hE x w).1 hw').resolve_left h, Or.inr rfl⟩
  · intro w hw w' hw' h
    have n1 := (psGraph P).ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).1 (mem_coe.1 hw))
    have n2 := (psGraph P).ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).1 (mem_coe.1 hw'))
    simp only at h
    split_ifs at h <;> simp only [Prod.mk.injEq] at h
    · exact h.2
    · exact absurd h.1 n2
    · exact absurd h.1.symm n1
    · exact h.1

open scoped Classical in
/-- Slots and degree: `#{r | slot r of x used} + d_{psGraph P}(x) = 2`. -/
theorem slot_count {R : V → V → Prop} {P : Finset (List V)} (hP : IsPathSys R P) {W : Finset V}
    {x : V} (hx : x ∈ W) :
    #(univ.filter fun r : Fin 2 => slotUsed P W x r) + (psGraph P).degree x = 2 := by
  classical
  rw [card_filter, Fin.sum_univ_two]
  by_cases hc : ∃ p ∈ P, x ∈ p
  · obtain ⟨p, hp, hxp⟩ := hc
    rw [degree_psGraph hP hp hxp]
    have h0 : slotUsed P W x 0 ↔ p.head? = some x := by
      constructor
      · rintro ⟨-, ⟨-, q, hq, hh⟩ | ⟨h, -⟩ | h⟩
        · by_cases hqp : q = p
          · exact hqp ▸ hh
          · exact absurd hxp (hP.disj q hq p hp hqp x (List.mem_of_mem_head? hh))
        · exact absurd h (by decide)
        · exact absurd ⟨p, hp, hxp⟩ h
      · intro h; exact slotUsed_head hx hp h
    have h1 : slotUsed P W x 1 ↔ p.getLast? = some x := by
      constructor
      · rintro ⟨-, ⟨h, -⟩ | ⟨-, q, hq, hh⟩ | h⟩
        · exact absurd h (by decide)
        · by_cases hqp : q = p
          · exact hqp ▸ hh
          · exact absurd hxp (hP.disj q hq p hp hqp x (List.mem_of_mem_getLast? hh))
        · exact absurd ⟨p, hp, hxp⟩ h
      · intro h; exact slotUsed_last hx hp h
    simp only [h0, h1]
    split_ifs <;> omega
  · push Not at hc
    rw [degree_psGraph_of_not_mem hc, if_pos (slotUsed_free hx (by push Not; exact hc) 0),
      if_pos (slotUsed_free hx (by push Not; exact hc) 1)]

theorem card_filter_prod_fin2 {k : ℕ} (p : Fin k → Fin 2 → Prop) [∀ i r, Decidable (p i r)] :
    #(univ.filter fun ir : Fin k × Fin 2 => p ir.1 ir.2) = ∑ i, #(univ.filter fun r => p i r) := by
  rw [card_filter, Fintype.sum_prod_type]
  simp only [card_filter]

/-- `d_{G[X]}(v) = |E(G[X])|` at `v`, for `v ∈ X`. -/
theorem edgeDeg_orientPairs_eq (G : SimpleGraph V) [DecidableRel G.Adj] {X : Finset V} {v : V}
    (hv : v ∈ X) : edgeDeg (orientPairs G X) v = neighboursIn G X v := by
  refine le_antisymm (edgeDeg_orientPairs_le X v) ?_
  unfold edgeDeg neighboursIn
  refine card_le_card_of_injOn (fun w => if (Fintype.equivFin V v : ℕ) < Fintype.equivFin V w
    then (v, w) else (w, v)) ?_ ?_
  · intro w hw
    have hw' := mem_filter.1 (mem_coe.1 hw)
    have hadj := (G.mem_neighborFinset _ _).1 hw'.1
    have hne : (Fintype.equivFin V v : ℕ) ≠ Fintype.equivFin V w := fun h =>
      hadj.ne ((Fintype.equivFin V).injective (Fin.ext h))
    refine mem_coe.2 (mem_filter.2 ⟨?_, ?_⟩)
    · dsimp only
      split_ifs with h
      · exact mem_orientPairs.2 ⟨⟨hv, hw'.2, hadj⟩, h⟩
      · exact mem_orientPairs.2 ⟨⟨hw'.2, hv, hadj.symm⟩, by simp only; omega⟩
    · dsimp only
      split_ifs <;> simp
  · intro w hw w' hw' h
    have n1 := G.ne_of_adj ((G.mem_neighborFinset _ _).1 (mem_filter.1 (mem_coe.1 hw)).1)
    simp only at h
    split_ifs at h <;> simp only [Prod.mk.injEq] at h
    · exact h.2
    · exact absurd h.2.symm n1
    · exact absurd h.1 n1.symm
    · exact h.1

theorem degree_split {Gs : SimpleGraph V} [DecidableRel Gs.Adj] {X X₀ Y Y₀ : Finset V}
    (hpart : IsPart4 X X₀ Y Y₀) {x : V} (hno : ∀ y ∈ Y₀, ¬ Gs.Adj x y) :
    Gs.degree x = neighboursIn Gs (X ∪ X₀) x + #(Y.filter (Gs.Adj x)) := by
  rw [degree_eq_add Gs (X ∪ X₀) x, hpart.compl_eq, neighboursIn_union_disj Gs hpart.2.1 x,
    neighboursIn_eq_card_filter_adj (G := Gs) Y x, neighboursIn_eq_card_filter_adj (G := Gs) Y₀ x]
  have : Y₀.filter (Gs.Adj x) = ∅ := filter_false_of_mem fun y hy => hno y hy
  rw [this, card_empty, add_zero]

theorem head_not_inner {R : V → V → Prop} {P : Finset (List V)} (hP : IsPathSys R P)
    {p : List V} (hp : p ∈ P) {a : V} (ha : a ∈ p.head?) : ∀ q ∈ P, a ∉ q.tail.dropLast := by
  intro q hq hq'
  have haq : a ∈ q := List.mem_of_mem_tail (List.dropLast_subset _ hq')
  have hap : a ∈ p := List.mem_of_mem_head? ha
  by_cases hpq : p = q
  · subst hpq
    have h2 := degree_psGraph_inner hP hp hq'
    rw [degree_psGraph hP hp hap] at h2
    have : p.head? = some a := Option.mem_def.1 ha
    rw [this, if_pos rfl] at h2
    split_ifs at h2 <;> omega
  · exact hP.disj p hp q hq hpq a hap haq

theorem last_not_inner {R : V → V → Prop} {P : Finset (List V)} (hP : IsPathSys R P)
    {p : List V} (hp : p ∈ P) {a : V} (ha : a ∈ p.getLast?) : ∀ q ∈ P, a ∉ q.tail.dropLast := by
  intro q hq hq'
  have haq : a ∈ q := List.mem_of_mem_tail (List.dropLast_subset _ hq')
  have hap : a ∈ p := List.mem_of_mem_getLast? ha
  by_cases hpq : p = q
  · subst hpq
    have h2 := degree_psGraph_inner hP hp hq'
    rw [degree_psGraph hP hp hap] at h2
    have : p.getLast? = some a := Option.mem_def.1 ha
    rw [this, if_pos rfl] at h2
    split_ifs at h2 <;> omega
  · exact hP.disj p hp q hq hpq a hap haq

/-- An `A`-side edge is never a `B`-side edge. -/
theorem side_type_excl {A A₀ B B₀ : Finset V} (hpart : IsPart4 A A₀ B B₀) {u v : V}
    (h1 : (u ∈ A ∪ A₀ ∧ v ∈ A ∪ A₀) ∨ (u ∈ A₀ ∧ v ∈ B) ∨ (v ∈ A₀ ∧ u ∈ B))
    (h2 : (u ∈ B ∪ B₀ ∧ v ∈ B ∪ B₀) ∨ (u ∈ B₀ ∧ v ∈ A) ∨ (v ∈ B₀ ∧ u ∈ A)) : False := by
  have hd := hpart.disjoint_AB
  have hA0 := hpart.1
  have n : ∀ w, w ∈ A ∪ A₀ → w ∈ B ∪ B₀ → False := fun w h h' => disjoint_left.1 hd h h'
  rcases h1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases h2 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ | ⟨h2, h2'⟩
  · exact n u h1 h2
  · exact n u h1 (mem_union_right _ h2)
  · exact n v h1' (mem_union_right _ h2)
  · exact n u (mem_union_right _ h1) h2
  · exact n u (mem_union_right _ h1) (mem_union_right _ h2)
  · exact disjoint_left.1 hA0 h2' h1
  · exact n v (mem_union_right _ h1) h2'
  · exact disjoint_left.1 hA0 h2' h1
  · exact n v (mem_union_right _ h1) (mem_union_right _ h2)

open scoped Classical in
/-- **Claims 1/3 of Lemma 4.3.9 (a)**, one side, with the pendant edges attached. -/
theorem side_439 {k : ℕ} (Gs : SimpleGraph V) [DecidableRel Gs.Adj] {X X₀ Y Y₀ : Finset V}
    (hpart : IsPart4 X X₀ Y Y₀) (hno : ∀ x ∈ X₀, ∀ y ∈ Y₀, ¬ Gs.Adj x y)
    (hdeg : ∀ x ∈ X₀, Gs.degree x = 2 * k)
    {R : V → V → Prop} {L ts : ℕ} {QX : Fin k → Finset (V × V)} {PX : Fin k → Finset (List V)}
    (hX : IsPSDecomp R (orientPairs Gs (X ∪ X₀)) X₀ k L ts QX PX)
    (VY : Fin k → Finset V) {cv dv : ℕ} (hVY : ∀ i, #(VY i) ≤ cv)
    (hVYv : ∀ v, #(univ.filter fun i => v ∈ VY i) ≤ dv)
    (hhall : ∀ x ∈ X₀, neighboursIn Gs (X ∪ X₀) x + cv + 2 * dv + 4 * #X₀ < 2 * k) :
    ∃ PX' : Fin k → Finset (List V),
      (∀ i, IsPathSys Gs.Adj (PX' i)) ∧
      (∀ i u v, (u, v) ∈ QX i → psAdj (PX' i) u v) ∧
      (∀ i, ∀ p ∈ PX' i, ∀ v ∈ p,
        (v ∈ X ∪ X₀ ∧ (v ∈ X → v ∈ vertsPS (PX i))) ∨ (v ∈ Y ∧ v ∉ VY i)) ∧
      (∀ i u v, psAdj (PX' i) u v →
        (u, v) ∈ QX i ∨ (v, u) ∈ QX i ∨ (u ∈ X₀ ∧ v ∈ Y) ∨ (v ∈ X₀ ∧ u ∈ Y)) ∧
      (∀ i j, i ≠ j → ∀ u v, psAdj (PX' i) u v → ¬ psAdj (PX' j) u v) ∧
      (∀ u v, Gs.Adj u v → (u ∈ X ∪ X₀ ∧ v ∈ X ∪ X₀) ∨ (u ∈ X₀ ∧ v ∈ Y) →
        ∃ i, psAdj (PX' i) u v) ∧
      (∀ i, ∀ p ∈ PX' i, ∀ v ∈ p.tail.dropLast, v ∈ X₀) ∧
      (∀ i, ∀ x ∈ X₀, ∃ p ∈ PX' i, x ∈ p.tail.dropLast) ∧
      (∀ i, #(PX' i) ≤ #(PX i) + #X₀) := by
  classical
  have hdis : Disjoint (X ∪ X₀) (Y ∪ Y₀) := hpart.disjoint_AB
  have hXY : ∀ v, v ∈ X ∪ X₀ → v ∈ Y → False := fun v h1 h2 =>
    disjoint_left.1 hdis h1 (mem_union_left _ h2)
  have hQsub : ∀ i, QX i ⊆ orientPairs Gs (X ∪ X₀) := hX.part_sub
  have hQin : ∀ i, ∀ e ∈ QX i, e.1 ∈ X ∪ X₀ ∧ e.2 ∈ X ∪ X₀ ∧ Gs.Adj e.1 e.2 := fun i e he =>
    (mem_orientPairs.1 (hQsub i he)).1
  have hPG : ∀ i, IsPathSys Gs.Adj (PX i) := fun i => by
    have h0 := hX.path i
    refine ⟨h0.len, h0.nodup, h0.disj, fun p hp => (isChain_psAdj hp).imp fun u v h => ?_⟩
    rcases (hX.edges i u v).1 h with h | h
    · exact (hQin i _ h).2.2
    · exact (hQin i _ h).2.2.symm
  have hvX : ∀ i, ∀ p ∈ PX i, ∀ v ∈ p, v ∈ X ∪ X₀ := fun i p hp v hv => by
    obtain ⟨w, hw⟩ := exists_psAdj_of_mem (hX.path i) hp hv
    rcases (hX.edges i v w).1 hw with h | h
    · exact (hQin i _ h).1
    · exact (hQin i _ h).2.1
  have hpsX : ∀ i u v, psAdj (PX i) u v → u ∈ X ∪ X₀ ∧ v ∈ X ∪ X₀ := by
    rintro i u v ⟨p, hp, h | h⟩
    · exact ⟨hvX i p hp u (mem_of_pair_infix h).1, hvX i p hp v (mem_of_pair_infix h).2⟩
    · exact ⟨hvX i p hp u (mem_of_pair_infix h).2, hvX i p hp v (mem_of_pair_infix h).1⟩
  -- degrees
  have hsumdeg : ∀ x ∈ X ∪ X₀, ∑ i, (psGraph (PX i)).degree x = neighboursIn Gs (X ∪ X₀) x := by
    intro x hx
    have hsub : ∀ i, QX i ⊆ orientPairs Gs univ := fun i e he => by
      have h := mem_orientPairs.1 (hQsub i he)
      exact mem_orientPairs.2 ⟨⟨mem_univ _, mem_univ _, h.1.2.2⟩, h.2⟩
    rw [Finset.sum_congr rfl fun i _ =>
      degree_psGraph_eq_edgeDeg (hsub i) (hX.path i) (hX.edges i) x,
      sum_edgeDeg_parts hX.part_sub hX.part x, edgeDeg_orientPairs_eq Gs hx]
  have hNY : ∀ x ∈ X₀, Gs.degree x = neighboursIn Gs (X ∪ X₀) x + #(Y.filter (Gs.Adj x)) :=
    fun x hx => degree_split hpart (hno x hx)
  have hcount : ∀ x ∈ X₀, #(univ.filter fun ir : Fin k × Fin 2 => slotUsed (PX ir.1) X₀ x ir.2) =
      #(Y.filter (Gs.Adj x)) := by
    intro x hx
    rw [card_filter_prod_fin2 (fun i r => slotUsed (PX i) X₀ x r)]
    have h2 : ∑ i, (#(univ.filter fun r : Fin 2 => slotUsed (PX i) X₀ x r) +
        (psGraph (PX i)).degree x) = 2 * k := by
      rw [sum_congr rfl fun i _ => slot_count (hX.path i) hx, sum_const, card_univ,
        Fintype.card_fin, smul_eq_mul, mul_comm]
    rw [sum_add_distrib, hsumdeg x (mem_union_right _ hx)] at h2
    have h3 := hNY x hx
    rw [hdeg x hx] at h3
    omega
  obtain ⟨F, hF1, hF2, hF3, hF4⟩ := claim_pendant Gs X₀ Y PX VY (d₁ := 2 * dv + 2 * #X₀)
    (d₂ := cv + 2 * #X₀) hcount (fun i => by have := hVY i; omega)
    (fun v => by have := hVYv v; omega)
    (fun x hx => by
      have := hhall x hx
      have h3 := hNY x hx
      rw [hdeg x hx] at h3
      omega)
  have hext := fun i => slot_extension (R := Gs.Adj) (fun u v h => h.symm) (hPG i) X₀ (F i)
    (fun x r y l hx hy he => hF2 i x hx.1 y hy.1 r l hx hy he)
    (fun x r hu p hp hfp => hXY _ (hvX i p hp _ hfp) (hF1 i x hu.1 r hu).1)
    (fun x r hu hfW => hXY _ (mem_union_right _ hfW) (hF1 i x hu.1 r hu).1)
    (fun x r hu => (hF1 i x hu.1 r hu).2.1)
  choose PX' hP1 hP2 hP3 hP4 hP5 hP6 hP7 hP8 using hext
  have hmono : ∀ i u v, psAdj (PX i) u v → psAdj (PX' i) u v := by
    rintro i u v ⟨p, hp, h⟩
    obtain ⟨p', hp', hpp'⟩ := hP2 i p hp
    exact ⟨p', hp', h.imp (fun h => h.trans hpp') (fun h => h.trans hpp')⟩
  have hedge : ∀ i u v, psAdj (PX' i) u v →
      (u, v) ∈ QX i ∨ (v, u) ∈ QX i ∨ (u ∈ X₀ ∧ v ∈ Y) ∨ (v ∈ X₀ ∧ u ∈ Y) := by
    have key : ∀ i, ∀ p' ∈ PX' i, ∀ u v, [u, v] <:+: p' →
        (u, v) ∈ QX i ∨ (v, u) ∈ QX i ∨ (u ∈ X₀ ∧ v ∈ Y) ∨ (v ∈ X₀ ∧ u ∈ Y) := by
      intro i p' hp' u v h
      rcases hP4 i p' hp' u v h with h | ⟨r, hu, rfl⟩ | ⟨r, hv, rfl⟩
      · rcases (hX.edges i u v).1 h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl ⟨hu.1, (hF1 i u hu.1 r hu).1⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hv.1, (hF1 i v hv.1 r hv).1⟩))
    rintro i u v ⟨p', hp', h | h⟩
    · exact key i p' hp' u v h
    · rcases key i p' hp' v u h with h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))
  have hpend : ∀ i u v, u ∈ X₀ → v ∈ Y → psAdj (PX' i) u v →
      ∃ r, slotUsed (PX i) X₀ u r ∧ v = F i u r := by
    rintro i u v hu hv ⟨p', hp', h | h⟩
    · rcases hP4 i p' hp' u v h with h | ⟨r, hr, e⟩ | ⟨r, hr, e⟩
      · exact (hXY v (hpsX i u v h).2 hv).elim
      · exact ⟨r, hr, e⟩
      · exact (hXY v (mem_union_right _ hr.1) hv).elim
    · rcases hP4 i p' hp' v u h with h | ⟨r, hr, e⟩ | ⟨r, hr, e⟩
      · exact (hXY v (hpsX i v u h).1 hv).elim
      · exact (hXY v (mem_union_right _ hr.1) hv).elim
      · exact ⟨r, hr, e⟩
  have huniq : ∀ i j u v, (u, v) ∈ QX i → (u, v) ∈ QX j → i = j := fun i j u v h h' =>
    (hX.part _ (hQsub i h)).unique h h'
  refine ⟨PX', hP1, fun i u v h => hmono i u v ((hX.edges i u v).2 (Or.inl h)), ?_, hedge, ?_, ?_,
    ?_, hP7, hP8⟩
  · intro i p hp v hv
    rcases hP3 i p hp v hv with ⟨q, hq, hvq⟩ | hv0 | ⟨x, r, hu, rfl⟩
    · exact Or.inl ⟨hvX i q hq v hvq, fun _ => mem_vertsPS.2 ⟨q, hq, hvq⟩⟩
    · exact Or.inl ⟨mem_union_right _ hv0, fun hvX' => (disjoint_left.1 hpart.1 hvX' hv0).elim⟩
    · exact Or.inr ⟨(hF1 i x hu.1 r hu).1, (hF1 i x hu.1 r hu).2.2⟩
  · intro i j hij u v h h'
    rcases hedge i u v h with h1 | h1 | h1 | h1 <;> rcases hedge j u v h' with h2 | h2 | h2 | h2
    · exact hij (huniq i j u v h1 h2)
    · exact swap_not_mem_orientPairs (hQsub i h1) (hQsub j h2)
    · exact hXY v (hQin i _ h1).2.1 h2.2
    · exact hXY u (hQin i _ h1).1 h2.2
    · exact swap_not_mem_orientPairs (hQsub i h1) (hQsub j h2)
    · exact hij (huniq i j v u h1 h2)
    · exact hXY v (hQin i _ h1).1 h2.2
    · exact hXY u (hQin i _ h1).2.1 h2.2
    · exact hXY v (hQin j _ h2).2.1 h1.2
    · exact hXY v (hQin j _ h2).1 h1.2
    · obtain ⟨r, hr, e⟩ := hpend i u v h1.1 h1.2 h
      obtain ⟨r', hr', e'⟩ := hpend j u v h2.1 h2.2 h'
      exact hij (hF4 u h1.1 i r j r' hr hr' (e.symm.trans e')).1
    · exact hXY u (mem_union_right _ h1.1) h2.2
    · exact hXY u (hQin j _ h2).1 h1.2
    · exact hXY u (hQin j _ h2).2.1 h1.2
    · exact hXY v (mem_union_right _ h1.1) h2.2
    · obtain ⟨r, hr, e⟩ := hpend i v u h1.1 h1.2 h.symm
      obtain ⟨r', hr', e'⟩ := hpend j v u h2.1 h2.2 h'.symm
      exact hij (hF4 v h1.1 i r j r' hr hr' (e.symm.trans e')).1
  · intro u v hadj h
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have : (u, v) ∈ orientPairs Gs (X ∪ X₀) ∨ (v, u) ∈ orientPairs Gs (X ∪ X₀) := by
        rcases lt_or_gt_of_ne (show (Fintype.equivFin V u : ℕ) ≠ Fintype.equivFin V v from
          fun h => hadj.ne ((Fintype.equivFin V).injective (Fin.ext h))) with h | h
        · exact Or.inl (mem_orientPairs.2 ⟨⟨hu, hv, hadj⟩, h⟩)
        · exact Or.inr (mem_orientPairs.2 ⟨⟨hv, hu, hadj.symm⟩, h⟩)
      rcases this with h | h
      · obtain ⟨i, hi, -⟩ := hX.part _ h
        exact ⟨i, hmono i u v ((hX.edges i u v).2 (Or.inl hi))⟩
      · obtain ⟨i, hi, -⟩ := hX.part _ h
        exact ⟨i, hmono i u v ((hX.edges i u v).2 (Or.inr hi))⟩
    · obtain ⟨i, r, hr, e⟩ := hF3 u hu v hv hadj
      exact ⟨i, by rw [← e]; exact hP5 i u r hr⟩
  · intro i p hp v hv
    rcases hP6 i p hp v hv with ⟨q, hq, h⟩ | h
    · exact hX.inner i q hq v h
    · exact h

/-- **Lemma 4.3.9 (a)**, combinatorial core. -/
theorem cover_439 {k : ℕ} (Gs : SimpleGraph V) [DecidableRel Gs.Adj] {A A₀ B B₀ : Finset V}
    (hpart : IsPart4 A A₀ B B₀) (hAB : #A = #B)
    (hno : ∀ x ∈ A₀, ∀ y ∈ B₀, ¬ Gs.Adj x y)
    (hdeg : ∀ x ∈ A₀ ∪ B₀, Gs.degree x = 2 * k)
    {RA RB : V → V → Prop} {LA tA LB tB : ℕ} {QA QB : Fin k → Finset (V × V)}
    {PA PB : Fin k → Finset (List V)}
    (hA : IsPSDecomp RA (orientPairs Gs (A ∪ A₀)) A₀ k LA tA QA PA)
    (hB : IsPSDecomp RB (orientPairs Gs (B ∪ B₀)) B₀ k LB tB QB PB)
    (hsz : ∀ i, #(QA i) + #B₀ = #(QB i) + #A₀)
    {c d : ℕ} (hcA : ∀ i, #(QA i) ≤ c) (hcB : ∀ i, #(QB i) ≤ c)
    (hdA : ∀ v ∈ A, neighboursIn Gs (A ∪ A₀) v ≤ d)
    (hdB : ∀ v ∈ B, neighboursIn Gs (B ∪ B₀) v ≤ d)
    (hhA : ∀ x ∈ A₀, neighboursIn Gs (A ∪ A₀) x + 2 * c + 2 * d + 4 * #A₀ < 2 * k)
    (hhB : ∀ y ∈ B₀, neighboursIn Gs (B ∪ B₀) y + 2 * c + 2 * d + 4 * #B₀ < 2 * k) :
    ∃ Q : Fin k → Finset (List V),
      (∀ i, IsPathSys Gs.Adj (Q i) ∧ IsA0B0Sys A A₀ B B₀ (Q i) ∧
        IsBalanced (psGraph (Q i)) 2 A A₀ B B₀) ∧
      (∀ i u v, (u, v) ∈ QA i ∨ (u, v) ∈ QB i → psAdj (Q i) u v) ∧
      (∀ i j, i ≠ j → ∀ u v, psAdj (Q i) u v → ¬ psAdj (Q j) u v) ∧
      (∀ u v, Gs.Adj u v → ¬ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) → ∃ i, psAdj (Q i) u v) ∧
      (∀ i u v, psAdj (Q i) u v → ¬ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))) ∧
      (∀ i, #(Q i) ≤ 2 * (#(QA i) + #(QB i)) + #A₀ + #B₀) := by
  classical
  have hpartB : IsPart4 B B₀ A A₀ :=
    ⟨hpart.2.1, hpart.1, by rw [← hpart.compl_eq, compl_compl]⟩
  have hdisj := hpart.disjoint_AB
  have nAB : ∀ v, v ∈ A ∪ A₀ → v ∈ B ∪ B₀ → False := fun v h1 h2 => disjoint_left.1 hdisj h1 h2
  have hdAB : Disjoint A B :=
    disjoint_of_subset_left subset_union_left (disjoint_of_subset_right subset_union_left hdisj)
  -- how often a vertex lies on the systems of one side
  have hcnt : ∀ {X X₀ : Finset V} {R : V → V → Prop} {L ts : ℕ} {Q : Fin k → Finset (V × V)}
      {P : Fin k → Finset (List V)}, IsPSDecomp R (orientPairs Gs (X ∪ X₀)) X₀ k L ts Q P →
      (∀ v ∈ X, neighboursIn Gs (X ∪ X₀) v ≤ d) →
      ∀ v, #(univ.filter fun i => v ∈ vertsPS (P i) ∩ X) ≤ d := by
    intro X X₀ R L ts Q P h hd v
    by_cases hv : v ∈ X
    · calc #(univ.filter fun i => v ∈ vertsPS (P i) ∩ X)
          ≤ #(univ.filter fun i => v ∈ vertsPS (P i)) := card_le_card fun i hi =>
            mem_filter.2 ⟨mem_univ _, (mem_inter.1 (mem_filter.1 hi).2).1⟩
        _ ≤ ∑ i, edgeDeg (Q i) v := card_filter_mem_vertsPS_le h.path h.edges v
        _ = edgeDeg (orientPairs Gs (X ∪ X₀)) v := sum_edgeDeg_parts h.part_sub h.part v
        _ ≤ neighboursIn Gs (X ∪ X₀) v := edgeDeg_orientPairs_le _ v
        _ ≤ d := hd v hv
    · have : univ.filter (fun i => v ∈ vertsPS (P i) ∩ X) = ∅ :=
        filter_false_of_mem fun i _ h => hv (mem_inter.1 h).2
      rw [this, card_empty]; exact Nat.zero_le _
  have hcv : ∀ {X X₀ : Finset V} {R : V → V → Prop} {L ts : ℕ} {Q : Fin k → Finset (V × V)}
      {P : Fin k → Finset (List V)}, IsPSDecomp R (orientPairs Gs (X ∪ X₀)) X₀ k L ts Q P →
      (∀ i, #(Q i) ≤ c) → ∀ i, #(vertsPS (P i) ∩ X) ≤ 2 * c := by
    intro X X₀ R L ts Q P h hc i
    refine (card_le_card inter_subset_left).trans ((card_vertsPS_le (h.path i) (h.edges i)).trans ?_)
    have := hc i; omega
  obtain ⟨PA', a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := side_439 Gs hpart hno
    (fun x hx => hdeg x (mem_union_left _ hx)) hA (fun i => vertsPS (PB i) ∩ B)
    (hcv hB hcB) (hcnt hB hdB) (fun x hx => by have := hhA x hx; omega)
  obtain ⟨PB', b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := side_439 Gs hpartB
    (fun y hy x hx h => hno x hx y hy h.symm) (fun y hy => hdeg y (mem_union_right _ hy)) hB
    (fun i => vertsPS (PA i) ∩ A) (hcv hA hcA) (hcnt hA hdA) (fun y hy => by
      have := hhB y hy; omega)
  have tA : ∀ i u v, psAdj (PA' i) u v →
      (u ∈ A ∪ A₀ ∧ v ∈ A ∪ A₀) ∨ (u ∈ A₀ ∧ v ∈ B) ∨ (v ∈ A₀ ∧ u ∈ B) := by
    intro i u v h
    rcases a4 i u v h with h | h | h | h
    · exact Or.inl ⟨(mem_orientPairs.1 (hA.part_sub i h)).1.1,
        (mem_orientPairs.1 (hA.part_sub i h)).1.2.1⟩
    · exact Or.inl ⟨(mem_orientPairs.1 (hA.part_sub i h)).1.2.1,
        (mem_orientPairs.1 (hA.part_sub i h)).1.1⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have tB : ∀ i u v, psAdj (PB' i) u v →
      (u ∈ B ∪ B₀ ∧ v ∈ B ∪ B₀) ∨ (u ∈ B₀ ∧ v ∈ A) ∨ (v ∈ B₀ ∧ u ∈ A) := by
    intro i u v h
    rcases b4 i u v h with h | h | h | h
    · exact Or.inl ⟨(mem_orientPairs.1 (hB.part_sub i h)).1.1,
        (mem_orientPairs.1 (hB.part_sub i h)).1.2.1⟩
    · exact Or.inl ⟨(mem_orientPairs.1 (hB.part_sub i h)).1.2.1,
        (mem_orientPairs.1 (hB.part_sub i h)).1.1⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hd : ∀ i, ∀ p ∈ PA' i, ∀ q ∈ PB' i, ∀ v ∈ p, v ∉ q := by
    intro i p hp q hq v hv hvq
    rcases a3 i p hp v hv with ⟨hvA, hvA2⟩ | ⟨hvB, hvVB⟩ <;>
      rcases b3 i q hq v hvq with ⟨hvB', hvB2⟩ | ⟨hvA', hvVA⟩
    · exact nAB v hvA hvB'
    · exact hvVA (mem_inter.2 ⟨hvA2 hvA', hvA'⟩)
    · exact hvVB (mem_inter.2 ⟨hvB2 hvB, hvB⟩)
    · exact disjoint_left.1 hdAB hvA' hvB
  have hQP : ∀ i, IsPathSys Gs.Adj (PA' i ∪ PB' i) := fun i => (a1 i).union (b1 i) (hd i)
  have hQ0 : ∀ i, IsA0B0Sys A A₀ B B₀ (PA' i ∪ PB' i) := by
    intro i
    refine ⟨fun p hp a ha => ?_, fun p hp a ha => ?_, fun p hp v hv => ?_, fun v hv => ?_⟩
    · rcases mem_union.1 hp with hp | hp
      · rcases a3 i p hp a (List.mem_of_mem_head? ha) with ⟨h1, -⟩ | ⟨h1, -⟩
        · rcases mem_union.1 h1 with h1 | h1
          · exact mem_union_left _ h1
          · obtain ⟨q, hq, hq'⟩ := a8 i a h1
            exact (head_not_inner (a1 i) hp ha q hq hq').elim
        · exact mem_union_right _ h1
      · rcases b3 i p hp a (List.mem_of_mem_head? ha) with ⟨h1, -⟩ | ⟨h1, -⟩
        · rcases mem_union.1 h1 with h1 | h1
          · exact mem_union_right _ h1
          · obtain ⟨q, hq, hq'⟩ := b8 i a h1
            exact (head_not_inner (b1 i) hp ha q hq hq').elim
        · exact mem_union_left _ h1
    · rcases mem_union.1 hp with hp | hp
      · rcases a3 i p hp a (List.mem_of_mem_getLast? ha) with ⟨h1, -⟩ | ⟨h1, -⟩
        · rcases mem_union.1 h1 with h1 | h1
          · exact mem_union_left _ h1
          · obtain ⟨q, hq, hq'⟩ := a8 i a h1
            exact (last_not_inner (a1 i) hp ha q hq hq').elim
        · exact mem_union_right _ h1
      · rcases b3 i p hp a (List.mem_of_mem_getLast? ha) with ⟨h1, -⟩ | ⟨h1, -⟩
        · rcases mem_union.1 h1 with h1 | h1
          · exact mem_union_right _ h1
          · obtain ⟨q, hq, hq'⟩ := b8 i a h1
            exact (last_not_inner (b1 i) hp ha q hq hq').elim
        · exact mem_union_left _ h1
    · rcases mem_union.1 hp with hp | hp
      · exact mem_union_left _ (a7 i p hp v hv)
      · exact mem_union_right _ (b7 i p hp v hv)
    · rcases mem_union.1 hv with hv | hv
      · obtain ⟨p, hp, h⟩ := a8 i v hv
        exact ⟨p, mem_union_left _ hp, List.mem_of_mem_tail (List.dropLast_subset _ h)⟩
      · obtain ⟨p, hp, h⟩ := b8 i v hv
        exact ⟨p, mem_union_right _ hp, List.mem_of_mem_tail (List.dropLast_subset _ h)⟩
  refine ⟨fun i => PA' i ∪ PB' i, fun i => ⟨hQP i, hQ0 i, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine isBalanced_psGraph_of_inside2 hpart (hQP i) (hQ0 i) hAB (QA i) (QB i)
      (fun e he => ⟨(mem_orientPairs.1 (hA.part_sub i he)).1.1,
        (mem_orientPairs.1 (hA.part_sub i he)).1.2.1, psAdj_union.2 (Or.inl (a2 i e.1 e.2 he))⟩)
      (fun e he h => swap_not_mem_orientPairs (hA.part_sub i he) (hA.part_sub i h))
      (fun u v hu hv h => ?_)
      (fun e he => ⟨(mem_orientPairs.1 (hB.part_sub i he)).1.1,
        (mem_orientPairs.1 (hB.part_sub i he)).1.2.1, psAdj_union.2 (Or.inr (b2 i e.1 e.2 he))⟩)
      (fun e he h => swap_not_mem_orientPairs (hB.part_sub i he) (hB.part_sub i h))
      (fun u v hu hv h => ?_) (hsz i)
    · rcases psAdj_union.1 h with h | h
      · rcases a4 i u v h with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact (nAB v hv (mem_union_left _ h.2)).elim
        · exact (nAB u hu (mem_union_left _ h.2)).elim
      · rcases tB i u v h with h | h | h
        · exact (nAB u hu h.1).elim
        · exact (nAB u hu (mem_union_right _ h.1)).elim
        · exact (nAB v hv (mem_union_right _ h.1)).elim
    · rcases psAdj_union.1 h with h | h
      · rcases tA i u v h with h | h | h
        · exact (nAB u h.1 hu).elim
        · exact (nAB u (mem_union_right _ h.1) hu).elim
        · exact (nAB v (mem_union_right _ h.1) hv).elim
      · rcases b4 i u v h with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact (nAB v (mem_union_left _ h.2) hv).elim
        · exact (nAB u (mem_union_left _ h.2) hu).elim
  · rintro i u v (h | h)
    · exact psAdj_union.2 (Or.inl (a2 i u v h))
    · exact psAdj_union.2 (Or.inr (b2 i u v h))
  · intro i j hij u v h h'
    rcases psAdj_union.1 h with h | h <;> rcases psAdj_union.1 h' with h' | h'
    · exact a5 i j hij u v h h'
    · exact side_type_excl hpart (tA i u v h) (tB j u v h')
    · exact side_type_excl hpart (tA j u v h') (tB i u v h)
    · exact b5 i j hij u v h h'
  · intro u v hadj hnAB
    have hside : ∀ w, w ∈ A ∪ A₀ ∨ w ∈ B ∪ B₀ := fun w => by
      by_cases h : w ∈ A ∪ A₀
      · exact Or.inl h
      · right; rw [← hpart.compl_eq]; exact mem_compl.2 h
    rcases hside u with hu | hu <;> rcases hside v with hv | hv
    · obtain ⟨i, hi⟩ := a6 u v hadj (Or.inl ⟨hu, hv⟩)
      exact ⟨i, psAdj_union.2 (Or.inl hi)⟩
    · rcases mem_union.1 hu with hu | hu <;> rcases mem_union.1 hv with hv | hv
      · exact (hnAB (Or.inl ⟨hu, hv⟩)).elim
      · obtain ⟨i, hi⟩ := b6 v u hadj.symm (Or.inr ⟨hv, hu⟩)
        exact ⟨i, psAdj_union.2 (Or.inr hi.symm)⟩
      · obtain ⟨i, hi⟩ := a6 u v hadj (Or.inr ⟨hu, hv⟩)
        exact ⟨i, psAdj_union.2 (Or.inl hi)⟩
      · exact (hno u hu v hv hadj).elim
    · rcases mem_union.1 hu with hu | hu <;> rcases mem_union.1 hv with hv | hv
      · exact (hnAB (Or.inr ⟨hu, hv⟩)).elim
      · obtain ⟨i, hi⟩ := a6 v u hadj.symm (Or.inr ⟨hv, hu⟩)
        exact ⟨i, psAdj_union.2 (Or.inl hi.symm)⟩
      · obtain ⟨i, hi⟩ := b6 u v hadj (Or.inr ⟨hu, hv⟩)
        exact ⟨i, psAdj_union.2 (Or.inr hi)⟩
      · exact (hno v hv u hu hadj.symm).elim
    · obtain ⟨i, hi⟩ := b6 u v hadj (Or.inl ⟨hu, hv⟩)
      exact ⟨i, psAdj_union.2 (Or.inr hi)⟩
  · intro i u v h hAB'
    have hA0 := hpart.1
    have hB0 := hpart.2.1
    rcases psAdj_union.1 h with h | h
    · rcases tA i u v h with h | h | h <;> rcases hAB' with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact nAB v h.2 (mem_union_left _ hv)
      · exact nAB u h.1 (mem_union_left _ hu)
      · exact disjoint_left.1 hA0 hu h.1
      · exact disjoint_left.1 hdAB hv h.2
      · exact disjoint_left.1 hdAB hu h.2
      · exact disjoint_left.1 hA0 hv h.1
    · rcases tB i u v h with h | h | h <;> rcases hAB' with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact nAB u (mem_union_left _ hu) h.1
      · exact nAB v (mem_union_left _ hv) h.2
      · exact disjoint_left.1 hdAB h.2 hv
      · exact disjoint_left.1 hB0 hu h.1
      · exact disjoint_left.1 hB0 hv h.1
      · exact disjoint_left.1 hdAB h.2 hu
  · intro i
    have e1 := card_le_card_vertsPS (hA.path i)
    have e2 := card_vertsPS_le (hA.path i) (hA.edges i)
    have e3 := card_le_card_vertsPS (hB.path i)
    have e4 := card_vertsPS_le (hB.path i) (hB.edges i)
    have := card_union_le (PA' i) (PB' i)
    have := a9 i
    have := b9 i
    show #(PA' i ∪ PB' i) ≤ _
    omega

end CKLOT
